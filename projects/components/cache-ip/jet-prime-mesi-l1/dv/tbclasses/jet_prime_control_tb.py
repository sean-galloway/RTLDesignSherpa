"""
jet_prime_control lookup+commit+snoop testbench

The jet control core (MAS ch02_blocks/01): the lookup stage classifies one
request in one window (tag read + MSHR CAM + WB match + set claims) into
HIT / MERGE / MISS_ALLOC / STALL, and the commit pipeline retires fills in
completion order: D-4 store-data merge onto the just-filled beats, tag
install (amber #106: S for RNSD unless PassDirty, M otherwise), deferred
snoop effects applied AFTER the install, one response deposit per merge-list
sequence tag in tag order, then the MSHR retire.  The harness
(dv/tb/jet_prime_control_th.sv) wires the DUT to the REAL l1_tag_array /
l1_data_array / l1_repl / jet_prime_mshr / jet_prime_wb_buffer / jet_prime_rsp_seq; this TB
models the partner handshakes timing-only (fill engine incl. PassDirty,
drain engine) and drives the snoop side through the l1_snoop_resp
core-facing contract (sn_want held from the AC until the grant, sn_req
presented only when sn_safe; the grant-cycle CRRESP
sampled combinationally; CD beats on cdvalid/cdready -- the transport is
amber's, unit-verified in amber-mesi-l1).

Snoop answer sources scored (MAS ch02_blocks/05, match order WB > MSHR >
array): the WB snarf (snapshot at the grant; the BRESP-cycle race corner),
the pending-fill bypass (post-fill install state; PF_GUARD: DataTransfer
and PassDirty suppressed unless every fill beat has landed; never the
Invalid row), and the array hit (installed state; downgrade/invalidate on
the tag write port).  pend_eff I-sticks is pinned by
snoop_hit_pending_entry; the anti-livelock hold-off (sn_safe low from the
CLEAN_UNIQUE grant to the commit) is measured in cycles.

Timing convention (same rhythm as the amber control TB): every coroutine
drives at negedge+500ps and samples at negedge+900ps, so combinational
responses to this cycle's drives are always seen settled.

Model inventory (independent of the RTL, updated from the taps):
  slot_state[(set,way)] / tags[(set,way)]  -- tag-array mirror (init walk,
                                              backdoor installs, hit
                                              promotions, commit installs,
                                              snoop downgrades)
  array_data[(set,way)]  -- data-array mirror, maintained ONLY by the
                            passive W-port monitor (fill beats, hit merges,
                            commit merges, backdoor writes; all byte-exact)
  mem[line]              -- memory side; fill source, drain sink
  entries                -- MSHR mirror (alloc/merge from the accept taps,
                            pend effects from the snoop driver, commit
                            state from the commit watcher)
  wb_expect              -- expected WB capture FIFO (checked at drain)
  deposits / rel order   -- jet_prime_rsp_seq deposit map + release order check

Commit observability: the _commit_watch coroutine consumes the commit queue
(in fill-done order = commit order) and scores, per fill: the D-4 W-port
store merges (way/addr/data/be, in merge-list order), the tag install value
and the optional pend_eff write landing AFTER it, exactly one deposit per
requester in tag order (consecutive cycles), and the retire.

Author: RTL Design Sherpa
Created: 2026-10-28
"""

import os
import random
from collections import deque

import cocotb
from cocotb.triggers import RisingEdge, FallingEdge, Timer

from TBClasses.shared.tbbase import TBBase

# jet_prime_pkg encodings (kept as ints; the TB must not import the SV package)
CLS_RNSD, CLS_RU, CLS_CU = 0, 1, 2
# jet_prime_pend_eff_t encodings
PEND_NONE, PEND_DOWNGRADE_S, PEND_INVALIDATE_I = 0, 1, 2
# l1_pkg amber_snoop_t encodings (the core-facing 3-bit snoop type)
SN_READ_SHARED, SN_READ_ONCE, SN_READ_UNIQUE, SN_CLEAN_SHARED, \
    SN_CLEAN_INVALID, SN_MAKE_INVALID, SN_DVM = range(7)
# SN_DVM (AMBER_SNOOP_DVM, ACSNOOP 0xE/0xF; common-ip BUG-003): CRRESP 0 in
# every state and no effect on the line -- next state = reference state.
# jet_prime_control stall sub-reasons (jet_prime_control.sv localparams)
STALL_NONE, STALL_MSHR_FULL, STALL_WB, STALL_SET_OVERSUB, STALL_XCLASS, \
    STALL_TAG_FULL, STALL_COMMIT = range(7)

STATE_CODE = {'I': 0x0, 'S': 0x1, 'E': 0x2, 'M': 0x3}
CODE_STATE = {v: k for k, v in STATE_CODE.items()}

# HAS Table 3.0 (l1_pkg amber_snoop_crresp / amber_snoop_next_state),
# ported bit-exactly for the snoop scoreboard.
_CRRESP_DT, _CRRESP_PD, _CRRESP_IS, _CRRESP_WU = 1, 4, 8, 16
_CRRESP_TABLE = {
    'M': {SN_READ_SHARED: _CRRESP_DT | _CRRESP_PD | _CRRESP_IS | _CRRESP_WU,
          SN_READ_ONCE: _CRRESP_DT | _CRRESP_PD | _CRRESP_WU,
          SN_READ_UNIQUE: _CRRESP_DT | _CRRESP_PD | _CRRESP_WU,
          SN_CLEAN_SHARED: _CRRESP_DT | _CRRESP_PD | _CRRESP_IS | _CRRESP_WU,
          SN_CLEAN_INVALID: _CRRESP_DT | _CRRESP_PD | _CRRESP_WU,
          SN_MAKE_INVALID: 0},
    'E': {SN_READ_SHARED: _CRRESP_DT | _CRRESP_IS | _CRRESP_WU,
          SN_READ_ONCE: _CRRESP_DT | _CRRESP_IS | _CRRESP_WU,
          SN_READ_UNIQUE: _CRRESP_DT | _CRRESP_WU,
          SN_CLEAN_SHARED: _CRRESP_IS | _CRRESP_WU,
          SN_CLEAN_INVALID: 0,
          SN_MAKE_INVALID: 0},
    'S': {SN_READ_SHARED: _CRRESP_IS, SN_READ_ONCE: _CRRESP_IS},
    'I': {},
}
_NEXT_STATE_TABLE = {
    'M': {SN_READ_SHARED: 'S', SN_CLEAN_SHARED: 'S'},
    'E': {SN_READ_SHARED: 'S', SN_READ_ONCE: 'S', SN_CLEAN_SHARED: 'E'},
    'S': {SN_READ_SHARED: 'S', SN_READ_ONCE: 'S', SN_CLEAN_SHARED: 'S'},
}


def _sn_crresp(ref_state, stype):
    """HAS Table 3.0 CRRESP at a reference state (IHI0022 bit order:
    {WU, IS, PD, Err, DT})."""
    return _CRRESP_TABLE.get(ref_state, {}).get(stype, 0)


def _sn_next_state(ref_state, stype):
    """HAS Table 3.0 next state at a reference state."""
    if stype == SN_DVM:
        return ref_state
    return _NEXT_STATE_TABLE.get(ref_state, {}).get(stype, 'I')


class LruModel:
    """Rank array parity with l1_repl LRU: 0 = MRU, WAYS-1 = victim."""

    def __init__(self, sets, ways):
        self.sets, self.ways = sets, ways
        self.rank = [[w for w in range(ways)] for _ in range(sets)]

    def victim(self, s):
        for w in range(self.ways):
            if self.rank[s][w] == self.ways - 1:
                return w
        raise RuntimeError("LruModel: no victim")

    def update(self, s, way):
        old = self.rank[s][way]
        for w in range(self.ways):
            if w == way:
                self.rank[s][w] = 0
            elif self.rank[s][w] < old:
                self.rank[s][w] += 1


class JetControlTB(TBBase):
    """Drives the lookup stage and scores every observable against the model."""

    def __init__(self, dut, **kwargs):
        super().__init__(dut)
        self.SEED = self.convert_to_int(os.environ.get('SEED', '12345'))
        self.TEST_LEVEL = os.environ.get('TEST_LEVEL', 'gate').lower()
        random.seed(self.SEED)

        self.SETS = self.convert_to_int(os.environ.get('SETS', '128'))
        self.WAYS = self.convert_to_int(os.environ.get('WAYS', '4'))
        self.MSHR_COUNT = self.convert_to_int(os.environ.get('MSHR_COUNT', '8'))
        self.RSP_DEPTH = self.MSHR_COUNT + 2
        self.VICTIM_DEPTH = self.convert_to_int(os.environ.get('VICTIM_DEPTH', '2'))
        self.ADDR_WIDTH = 32
        self.LINE_BYTES = 64
        self.STRB_W = 8
        self.BUS_WIDTH = 64
        self.FILL_BEATS = self.LINE_BYTES // self.STRB_W
        self.SET_BITS = (self.SETS - 1).bit_length()
        self.OFFSET_BITS = (self.LINE_BYTES - 1).bit_length()
        self.BEAT_BITS = (self.FILL_BEATS - 1).bit_length()
        self.SET_MASK = self.SETS - 1
        self.LINE_MASK = (1 << (self.ADDR_WIDTH - self.OFFSET_BITS)) - 1
        self.TAG_W = self.ADDR_WIDTH - self.SET_BITS - self.OFFSET_BITS

        self.REQ_TIMEOUT = 400

        # partner stub knobs (handshake timing only)
        self.fill_accept_latency = 0
        self.fill_beat_latency = 2
        self.fill_done_latency = 3
        # fill engine model (jet_prime_fill, TASK-001 step 2): launches are
        # accepted while fewer than fill_inflight fills are outstanding;
        # each accepted fill's AR issues fill_ar_latency cycles later (in
        # accept order, one per cycle; lines in fill_ar_hold wait until
        # released); bursts are served one at a time by the burst server
        # in fill_order ('inorder' | 'reverse' | 'random' -- the memory
        # side's completion order), held while fill_burst_hold; the done
        # pulse lands with the last beat when fill_done_with_last and the
        # done latency is 0 (the engine's own alignment), else
        # fill_done_latency cycles after it -- a scenario that raises the
        # latency to open a post-beats window keeps it in every pass
        self.fill_inflight = self.MSHR_COUNT + 1
        self.fill_ar_latency = 0
        self.fill_ar_hold = set()
        self.fill_order = 'inorder'
        self.fill_burst_hold = False
        self.fill_done_with_last = False
        self.drain_latency = 6
        # PassDirty knob: consumed by the fill stub for the NEXT fill served
        self.pass_dirty_next = False
        # CD backpressure knob (the FUNC pass turns it on): drop cdready
        # for one cycle mid-stream of every data-carrying snoop
        self.sn_cd_gap = False
        # snoop_starvation_bound streams misses while commits deposit: a
        # merge/alloc accept may legitimately coincide with a commit's
        # deposit (the commit owns the port), and with the ISSUE-001 v2
        # serve pend a previous hit's deposit may fire in any later cycle --
        # the "no deposit" checks are tag-qualified instead of absolute
        self.deposit_overlap_ok = False

        # golden models
        self.tags = {}
        self.slot_state = {}
        self.array_data = {}
        self.mem = {}
        self.arch_data = {}
        self.lru = LruModel(self.SETS, self.WAYS)
        self.entries = []        # MSHR mirror, alloc order
        self.wb_expect = deque()  # (line, full-line int) capture order
        # drain progress (jet-prime BUG-002, the control liveness find):
        # the line of the snoop this TB has in flight (presented .. its
        # trailing effect cycles), and the run of cycles an eligible head
        # waited for its drain start with no snoop on its own line
        self._sn_active_line = None
        self._drain_lag = 0
        self._drain_lag_max = 0
        self.deposits = {}       # tag -> response data (outstanding)
        # tags released straight off the deposit (jet_prime_rsp_seq head-deposit
        # bypass, TASK-003 step 3): the release watcher sees the release in
        # the deposit's own cycle, possibly before the scenario coroutine
        # has recorded the deposit -- the record then consumes this mark
        # instead of adding an outstanding deposit
        self._bypass_rel = set()
        self.release_count = 0
        self.next_tag = 0
        self.rel_tag = 0

        # event log for _wait_event cursors
        self.events = []
        self._ev_pos = 0
        self.cyc = 0

        # stub state
        self._fills_started = []   # (line, cls) in launch order
        self._fill_ar_q = deque()     # accepted fills awaiting their AR issue
        self._fill_serve_q = deque()  # AR-issued fills awaiting their burst
        self._fills_in_flight = 0

        # commit tracking: fills become commits in completion order; the
        # watcher pops one item per commit ({'entry': e} or {'cu': True})
        self._commit_queue = deque()
        self._commit_active = False
        self._pending_upgrade = None   # rec of the in-flight upgrade (CU)

        self.checks = 0
        # TASK-002: hits answered in the accept cycle (direct read serve,
        # early write ack) vs from the record
        self.direct_serves = 0
        self.record_serves = 0
        self.mismatches = 0
        self.scenarios = {}

        self.log.info(f"JetControlTB sets={self.SETS} ways={self.WAYS} "
                      f"mshr={self.MSHR_COUNT} victim={self.VICTIM_DEPTH} "
                      f"level={self.TEST_LEVEL} seed={self.SEED}")

    # ------------------------------------------------------------------
    # helpers
    # ------------------------------------------------------------------
    async def _wb_drain_line(self):
        """The WB head's line, read by beat through the harness's
        wb_drain_beat_idx_i / wb_drain_beat_data_o (beat-addressed RAM)."""
        d = self.dut
        n = self.LINE_BYTES * 8 // self.BUS_WIDTH
        val = 0
        for b in range(n):
            d.wb_drain_beat_idx_i.value = b
            await Timer(1, units='ps')
            val |= int(d.wb_drain_beat_data_o.value) << (b * self.BUS_WIDTH)
        return val

    def _score(self, what, got, exp):
        self.checks += 1
        if got != exp:
            self.mismatches += 1
            if self.mismatches <= 30:
                self.log.error(f"CHECK FAIL: {what}: got {got!r} expected {exp!r}")

    def _note(self, kind, payload=None):
        self.events.append((self.cyc, kind, payload))

    def _line_of(self, addr):
        return (addr >> self.OFFSET_BITS) & self.LINE_MASK

    def _set_of_line(self, line):
        return line & self.SET_MASK

    def _compose_addr(self, tag, set_idx, beat=0):
        return ((tag << (self.SET_BITS + self.OFFSET_BITS))
                | ((set_idx & self.SET_MASK) << self.OFFSET_BITS)
                | (beat << 3))

    def _default_line(self, line):
        return bytes(((line + 0x5A * i) & 0xFF) for i in range(self.LINE_BYTES))

    def _mem_line(self, line):
        if line not in self.mem:
            self.mem[line] = bytearray(self._default_line(line))
        return self.mem[line]

    def _beat_of(self, line_data, beat):
        lo = beat * self.STRB_W
        return int.from_bytes(bytes(line_data[lo:lo + self.STRB_W]), 'little')

    def _line_int(self, line_data):
        return int.from_bytes(bytes(line_data), 'little')

    def _hit_way(self, set_idx, line):
        for w in range(self.WAYS):
            if (self.tags.get((set_idx, w)) == line
                    and self.slot_state.get((set_idx, w), 'I') != 'I'):
                return w
        return None

    @staticmethod
    def _apply_store(line_bytes, beat, be, wdata, strb_w):
        """D-4 byte-enable merge of one store beat onto a line image."""
        lo = beat * strb_w
        for i in range(strb_w):
            if be & (1 << i):
                line_bytes[lo + i] = (wdata >> (8 * i)) & 0xFF

    # ------------------------------------------------------------------
    # clock/reset + timing points
    # ------------------------------------------------------------------
    async def setup_clocks_and_reset(self, period_ns=10):
        await self.start_clock('clk', freq=period_ns, units='ns')
        self._drive_idle()
        cocotb.start_soon(self._fill_accept_stub())
        cocotb.start_soon(self._fill_ar_stub())
        cocotb.start_soon(self._fill_serve_stub())
        cocotb.start_soon(self._drain_stub())
        cocotb.start_soon(self._release_watch())
        cocotb.start_soon(self._wport_model())
        cocotb.start_soon(self._commit_watch())
        await self.assert_reset()
        await self.wait_clocks('clk', 3)
        await self.deassert_reset()
        await self._await_init(stray_check=True)

    async def assert_reset(self):
        self.dut.rst_n.value = 0

    async def deassert_reset(self):
        self.dut.rst_n.value = 1

    def _drive_idle(self):
        d = self.dut
        d.lkup_valid_i.value = 0
        d.lkup_addr_i.value = 0
        d.lkup_we_i.value = 0
        d.lkup_be_i.value = 0
        d.lkup_wdata_i.value = 0
        d.rsp_ready_i.value = 1
        d.fill_accept_i.value = 0
        d.fill_pass_dirty_i.value = 0
        d.fill_beat_valid_i.value = 0
        d.fill_beat_idx_i.value = 0
        d.fill_beat_num_i.value = 0
        d.fill_done_i.value = 0
        d.fill_done_idx_i.value = 0
        d.fill_done_cls_i.value = 0
        d.fill_ar_done_i.value = 0
        d.fill_ar_done_idx_i.value = 0
        d.fillbeat_wr_en.value = 0
        d.fillbeat_wr_addr.value = 0
        d.fillbeat_wr_way.value = 0
        d.fillbeat_wr_data.value = 0
        d.fillbeat_wr_be.value = 0
        d.drain_done_i.value = 0
        d.sn_req_i.value = 0
        d.sn_want_i.value = 0
        d.sn_addr_i.value = 0
        d.sn_type_i.value = 0
        d.sn_cdready_i.value = 0
        d.bd_tag_wr_en.value = 0
        d.bd_tag_wr_way.value = 0
        d.bd_tag_wr_set.value = 0
        d.bd_tag_wr_tag_state.value = 0
        d.tag_b_set_i.value = 0

    async def _drive_pt(self):
        """Advance to this cycle's drive point (negedge + 500ps)."""
        await FallingEdge(self.dut.clk)
        await Timer(500, units='ps')
        self.cyc += 1

    async def _settle(self):
        """Same-cycle sample point (negedge + 900ps), after the drives."""
        await Timer(400, units='ps')

    # ------------------------------------------------------------------
    # init walk (D-3): exactly SETS all-ways STATE_I writes; a stray
    # request during the walk is ignored (ready stays low).
    # ------------------------------------------------------------------
    async def _await_init(self, stray_check=False):
        d = self.dut
        seen = []
        stray_left = 3 if stray_check else 0
        if stray_left:
            d.lkup_valid_i.value = 1
            d.lkup_addr_i.value = self._compose_addr(0x77, 1)
            d.lkup_we_i.value = 1
            d.lkup_be_i.value = 0xFF
            d.lkup_wdata_i.value = 0x5A5A5A5A5A5A5A5A
        for _ in range(self.SETS * 4 + 100):
            await self._drive_pt()
            await self._settle()
            if stray_left:
                self._score("init: stray req not accepted",
                            int(d.lkup_ready_o.value), 0)
                stray_left -= 1
                if stray_left == 0:
                    d.lkup_valid_i.value = 0
            if not int(d.init_busy_o.value):
                break
            if int(d.tag_wr_en_o.value):
                seen.append((int(d.tag_wr_set_o.value),
                             int(d.tag_wr_way_onehot_o.value),
                             int(d.tag_wr_tag_state_o.value) & 0x7))
        else:
            raise RuntimeError("init walk never completed")
        # The walk covers every set exactly once, ascending, all ways,
        # STATE_I.  The first write can land in the reset-deassertion
        # half-cycle -- before this loop's first sample point -- so anchor
        # the count on the tail (the readback below is the full proof).
        self._score("init: walk length", len(seen) in (self.SETS - 1,
                                                       self.SETS), True)
        for i, (st_set, way_oh, st) in enumerate(seen):
            self._score(f"init: all-ways[{i}]", way_oh, (1 << self.WAYS) - 1)
            self._score(f"init: STATE_I[{i}]", st, 0)
            self._score(f"init: consecutive[{i}]", st_set, seen[0][0] + i)
        self._score("init: walk covers the top set", seen[-1][0],
                    self.SETS - 1)
        # readback: every set/way is Invalid (port-B backdoor)
        tsw = self.TAG_W + 3
        for s in range(self.SETS):
            d.tag_b_set_i.value = s
            await Timer(1, units='ns')
            ts = int(d.tag_b_tag_state_o.value)
            for w in range(self.WAYS):
                self._score(f"init: readback set {s} way {w}",
                            (ts >> (w * tsw)) & 0x7, 0)
        # models: every slot Invalid
        self.tags = {}
        self.slot_state = {}
        for s in range(self.SETS):
            for w in range(self.WAYS):
                self.slot_state[(s, w)] = 'I'

    # ------------------------------------------------------------------
    # partner stubs (timing only)
    # ------------------------------------------------------------------
    async def _fill_accept_stub(self):
        """Fill engine accept side (jet_prime_fill): a launch is accepted
        after fill_accept_latency while fewer than fill_inflight fills are
        outstanding (one AXI4 read ID per entry -- the engine never waits
        for an earlier fill's done), and queued for the AR issuer."""
        d = self.dut
        while True:
            await self._drive_pt()
            await self._settle()
            if not int(d.fill_start_o.value):
                continue
            if self._fills_in_flight >= self.fill_inflight:
                continue
            addr = int(d.fill_addr_o.value)
            cls = int(d.fill_cls_o.value)
            line = self._line_of(addr)
            self._fills_started.append((line, cls))
            self._note('fill_start', {'line': line, 'cls': cls})
            for _ in range(self.fill_accept_latency):
                await self._drive_pt()
                await self._settle()
                self._score("fill: start held until accept",
                            int(d.fill_start_o.value), 1)
            # the launch names the entry and its claimed set/way (the
            # engine places the beats itself)
            launch_idx = int(d.fill_idx_o.value)
            launch_set = int(d.fill_set_o.value)
            launch_way = int(d.fill_way_o.value)
            d.fill_accept_i.value = 1
            await self._drive_pt()
            d.fill_accept_i.value = 0
            # PassDirty (RRESP[2]) is consumed by the burst server; the
            # DUT samples it at fill_done
            pd = self.pass_dirty_next
            self.pass_dirty_next = False
            entry = None
            if cls != CLS_CU:
                cands = [e for e in self.entries
                         if e['line'] == line and not e['fill_accepted']]
                assert cands, f"fill for unknown line {line:#x}"
                entry = cands[0]
                entry['fill_accepted'] = True
                entry['pass_dirty'] = pd
                self._score(f"fill launch carries the entry index "
                            f"line={line:#x}", launch_idx, entry['idx'])
                self._score(f"fill launch carries the claimed set "
                            f"line={line:#x}", launch_set, entry['set'])
                self._score(f"fill launch carries the claimed way "
                            f"line={line:#x}", launch_way, entry['way'])
            self._fill_ar_q.append((line, cls, entry))
            self._fills_in_flight += 1

    async def _fill_ar_stub(self):
        """AR issuer: each accepted fill's AR handshakes on the memory side
        fill_ar_latency cycles after its accept, in accept order, one per
        cycle (the transport carries one AR handshake a cycle).  A data
        fill's handshake pulses fill_ar_done_i with the entry index (the
        pre-AR rule's per-entry progress input); a CU's AR is not an
        entry's.  Lines in fill_ar_hold wait at the head until released
        (a scenario's pre-AR window for one entry while others proceed)."""
        d = self.dut
        pending = deque()   # (cycle accepted, line, cls, entry)
        while True:
            await self._drive_pt()
            d.fill_ar_done_i.value = 0
            while self._fill_ar_q:
                pending.append((self.cyc,) + self._fill_ar_q.popleft())
            if pending:
                acc, line, cls, entry = pending[0]
                if (self.cyc - acc >= self.fill_ar_latency
                        and line not in self.fill_ar_hold):
                    pending.popleft()
                    if entry is not None:
                        d.fill_ar_done_i.value = 1
                        d.fill_ar_done_idx_i.value = entry['idx']
                        entry['ar_issued'] = True
                    self._note('fill_ar', {'line': line, 'cls': cls})
                    self._fill_serve_q.append((line, cls, entry))
            await self._settle()

    def _pick_burst(self):
        if self.fill_order == 'reverse':
            return self._fill_serve_q.pop()
        if self.fill_order == 'random':
            k = random.randrange(len(self._fill_serve_q))
            item = self._fill_serve_q[k]
            del self._fill_serve_q[k]
            return item
        return self._fill_serve_q.popleft()

    async def _fill_serve_stub(self):
        """Fill engine burst server: one burst at a time (the memory port
        returns one line at a time), picked from the AR-issued fills in
        fill_order -- the memory side's completion order, which with one
        read ID per entry need not be the accept order.  Delivers
        FILL_BEATS beats into the entry's claimed way (never before the
        victim capture completes -- the fill-engine contract), strobes the
        MSHR beat marks, then fill_done naming the entry and class (with
        PassDirty) either with the last beat or fill_done_latency cycles
        later.  Each fill_done enqueues the commit the DUT must now
        perform, in done order."""
        d = self.dut
        while True:
            await self._drive_pt()
            await self._settle()
            if not self._fill_serve_q or self.fill_burst_hold:
                continue
            line, cls, entry = self._pick_burst()
            # the done rides the last beat (the engine's own alignment)
            # only when the pass asks for it AND no scenario has raised the
            # done latency to open a post-beats window
            with_last = (self.fill_done_with_last and entry is not None
                         and self.fill_done_latency == 0)
            if entry is not None:
                # never write fill beats while a victim capture is reading
                # the data array (the fill-engine contract)
                for _ in range(self.fill_beat_latency):
                    await self._drive_pt()
                    await self._settle()
                while int(d.cap_busy_o.value):
                    await self._drive_pt()
                    await self._settle()
                full_be = (1 << self.STRB_W) - 1
                set_idx = entry['set']
                way = entry['way']
                entry['fill_line_data'] = bytes(self._mem_line(line))
                # align the first beat to the +500ps drive point (the wait
                # loop ends at the +900ps sample point; driving there would
                # race the W-port monitor's sample)
                await self._drive_pt()
                d.fill_pass_dirty_i.value = 1 if entry['pass_dirty'] else 0
                for b in range(self.FILL_BEATS):
                    beat_data = self._beat_of(entry['fill_line_data'], b)
                    d.fillbeat_wr_en.value = 1
                    d.fillbeat_wr_addr.value = (set_idx << self.BEAT_BITS) | b
                    d.fillbeat_wr_way.value = way
                    d.fillbeat_wr_data.value = beat_data
                    d.fillbeat_wr_be.value = full_be
                    d.fill_beat_valid_i.value = 1
                    d.fill_beat_idx_i.value = entry['idx']
                    d.fill_beat_num_i.value = b
                    self._note('fill_beat', {'line': line, 'beat': b})
                    if with_last and b == self.FILL_BEATS - 1:
                        self._raise_done(line, cls, entry)
                    await self._drive_pt()
                d.fillbeat_wr_en.value = 0
                d.fillbeat_wr_be.value = 0
                d.fill_beat_valid_i.value = 0
            if not with_last:
                # the done is driven at a drive point: a CU (no beat loop)
                # needs at least one from the pick's settle point
                for _ in range(max(self.fill_done_latency,
                                   1 if entry is None else 0)):
                    await self._drive_pt()
                self._raise_done(line, cls, entry)
                await self._drive_pt()
            d.fill_done_i.value = 0
            d.fill_pass_dirty_i.value = 0
            # enqueue the commit one cycle after the done: the watcher
            # reads the requester list only after this append, and its
            # first sample is this very cycle (the RTL starts the commit
            # in the done cycle when the queue is empty, step 5, so this
            # cycle may already be C_MERGE); a merge in the done cycle
            # itself is held by the RTL (the snapshot owns the probe)
            if entry is not None:
                self._commit_queue.append({'entry': entry})
            else:
                self._commit_queue.append({'cu': True})

    def _raise_done(self, line, cls, entry):
        d = self.dut
        d.fill_done_i.value = 1
        d.fill_done_cls_i.value = cls
        d.fill_done_idx_i.value = entry['idx'] if entry is not None else 0
        self._note('fill_done', {'line': line, 'cls': cls})
        if entry is not None:
            entry['fill_done'] = True
        self._fills_in_flight -= 1

    async def _drain_stub(self):
        """Drain engine timing model: drain_start -> drain_latency ->
        drain_done.  The WB head is checked against the expected capture
        FIFO and retired to memory at the done.  Samples EVERY cycle -- the
        drain_start pulse is one cycle and a new one can land the cycle
        after a done.  _drain_cd exposes the countdown (post-decrement, at
        the settle) so a scenario can present a snoop in the exact BRESP
        cycle (the drive point after a settle that saw _drain_cd == 0)."""
        d = self.dut
        countdown = -1
        done_active = False
        self._drain_cd = -1
        while True:
            await self._drive_pt()
            if done_active:
                d.drain_done_i.value = 0
                done_active = False
            if countdown == 0:
                d.drain_done_i.value = 1
                done_active = True
                countdown = -1
            elif countdown > 0:
                countdown -= 1
            self._drain_cd = countdown
            await self._settle()
            self._drain_progress_watch(countdown)
            if int(d.drain_done_i.value):
                # the done lands on the posedge ending this cycle; retire
                # the expected head to the memory model
                self._note('drain_done', None)
                if self.wb_expect:
                    line, data = self.wb_expect.popleft()
                    self.mem[line] = bytearray(
                        data.to_bytes(self.LINE_BYTES, 'little'))
            elif countdown < 0 and int(d.drain_start_o.value):
                self._note('drain_start', None)
                self._score("drain: a capture was expected",
                            len(self.wb_expect) > 0, True)
                if self.wb_expect:
                    exp_line, exp_data = self.wb_expect[0]
                    self._score("drain: head addr",
                                int(d.wb_drain_addr_o.value),
                                exp_line << self.OFFSET_BITS)
                    self._score("drain: head data",
                                await self._wb_drain_line(), exp_data)
                countdown = self.drain_latency
            elif countdown >= 0 and self.wb_expect:
                # address held until BRESP (Chinnakonda 10.10.1)
                self._score("drain: addr held",
                            int(d.wb_drain_addr_o.value),
                            self.wb_expect[0][0] << self.OFFSET_BITS)

    DRAIN_LAG_MAX = 2   # cycles: the done-to-busy-clear turnaround

    def _drain_progress_watch(self, countdown):
        """A drain may wait only for a snoop on its own line (jet-prime
        BUG-002: a snoop between its grant and its effect on the head entry
        must not see the head's drain start -- and nothing else may hold
        it).  Judged from the TB's own records: the head is wb_expect[0],
        the snooped line is the one _snoop presented.  The first fix held
        every drain start through any WB-sourced snoop; a snarf granted in
        its entry's BRESP cycle then held the NEXT entry's drain through
        the whole service, and the control liveness proof failed its
        24-cycle drain bound (ap_drain_progress).  The suites had no check
        on drain-start latency at all."""
        d = self.dut
        if int(d.rst_n.value) == 0 or not self.wb_expect:
            self._drain_lag = 0
            return
        eligible = (int(d.wb_drain_valid_o.value)
                    and countdown < 0
                    and not int(d.drain_done_i.value)
                    and self._sn_active_line != self.wb_expect[0][0])
        if eligible and not int(d.drain_start_o.value):
            self._drain_lag += 1
            self._drain_lag_max = max(self._drain_lag_max, self._drain_lag)
            if self._drain_lag == self.DRAIN_LAG_MAX + 1:
                self._score(f"drain: head 0x{self.wb_expect[0][0]:x} start "
                            f"not held off-line (snoop on "
                            f"{self._sn_active_line})",
                            self._drain_lag, self.DRAIN_LAG_MAX)
        else:
            self._drain_lag = 0

    async def _release_watch(self):
        """GAXI response channel: every release must match the outstanding
        deposit at the release pointer, in tag order."""
        d = self.dut
        while True:
            await self._drive_pt()
            await self._settle()
            if int(d.rst_n.value) == 0:
                continue
            if int(d.rsp_valid_o.value) and int(d.rsp_ready_i.value):
                # releases leave in tag order, independent of deposit order
                bypass = (int(d.cpl_valid_o.value)
                          and int(d.cpl_tag_o.value) == self.rel_tag
                          and self.rel_tag not in self.deposits)
                if bypass:
                    # the head-deposit bypass: released in the deposit's
                    # own cycle, straight from cpl_data_o
                    self._score(f"release: bypass data tag {self.rel_tag}",
                                int(d.rsp_data_o.value),
                                int(d.cpl_data_o.value))
                    self._bypass_rel.add(self.rel_tag)
                else:
                    self._score("release: a deposit is outstanding",
                                self.rel_tag in self.deposits, True)
                    if self.rel_tag in self.deposits:
                        self._score(f"release: data tag {self.rel_tag}",
                                    int(d.rsp_data_o.value),
                                    self.deposits.pop(self.rel_tag))
                self._note('release', {'tag': self.rel_tag})
                self.rel_tag = (self.rel_tag + 1) % self.RSP_DEPTH
                self.release_count += 1

    def _record_deposit(self, tag, data):
        """Record an outstanding deposit -- unless the release watcher
        already saw it leave in its deposit cycle (the bypass mark)."""
        if tag in self._bypass_rel:
            self._bypass_rel.discard(tag)
            return
        self.deposits[tag] = data

    # ------------------------------------------------------------------
    # passive data-array model: EVERY muxed W-port write lands here
    # (fill beats, hit merges, commit store merges, backdoor installs).
    # ------------------------------------------------------------------
    async def _wport_model(self):
        d = self.dut
        while True:
            await self._drive_pt()
            await self._settle()
            if int(d.rst_n.value) == 0:
                continue
            if int(d.dat_wr_en_o.value):
                way = int(d.dat_wr_way_onehot_o.value).bit_length() - 1
                addr = int(d.dat_wr_addr_o.value)
                set_idx = (addr >> self.BEAT_BITS) & self.SET_MASK
                beat = addr & (self.FILL_BEATS - 1)
                data = int(d.dat_wr_wdata_o.value)
                be = int(d.dat_wr_be_o.value)
                key = (set_idx, way)
                if key not in self.array_data:
                    self.array_data[key] = bytearray(self.LINE_BYTES)
                self._apply_store(self.array_data[key], beat, be, data,
                                  self.STRB_W)

    # ------------------------------------------------------------------
    # commit watcher: consumes the commit queue in fill-done order (= the
    # DUT's commit order) and scores each commit's observable sequence:
    # D-4 store merges on the W port, the tag install (and the deferred
    # snoop effect AFTER it), one deposit per requester in tag order on
    # consecutive cycles, and the MSHR retire.
    # ------------------------------------------------------------------
    async def _commit_watch(self):
        while True:
            await self._drive_pt()
            await self._settle()
            if not self._commit_queue:
                continue
            cur = self._commit_queue.popleft()
            self._commit_active = True
            if cur.get('cu'):
                await self._watch_cu_commit()
            else:
                await self._watch_entry_commit(cur['entry'])
            self._commit_active = False

    def _exp_read_data(self, entry, upto_slot):
        """Read-deposit golden for the requester at upto_slot: the fill
        image with the D-4 merges of all EARLIER writes applied (request
        order -- a read must not observe a later write)."""
        arch = bytearray(entry['fill_line_data'])
        for r in entry['requesters'][:upto_slot]:
            if r['we']:
                self._apply_store(arch, r['beat'], r['be'], r['wdata'],
                                  self.STRB_W)
        return self._beat_of(arch, entry['requesters'][upto_slot]['beat'])

    async def _watch_entry_commit(self, entry):
        d = self.dut
        reqs = entry['requesters']
        exp_tags = [r['tag'] for r in reqs]
        exp_writes = [r for r in reqs if r['we']]
        exp_state = ('M' if (entry['fill_cls'] == CLS_RU
                             or entry['pass_dirty']) else 'S')
        exp_tag_writes = [((entry['line'] >> self.SET_BITS), exp_state)]
        if entry['pend'] == 'S':
            exp_tag_writes.append((entry['line'] >> self.SET_BITS, 'S'))
        elif entry['pend'] == 'I':
            exp_tag_writes.append((entry['line'] >> self.SET_BITS, 'I'))
        got_tags = []        # deposit tags in order (+ watch cycle, adjacency)
        got_writes = []      # (beat, be, wdata) commit store merges
        got_tag_writes = []  # (tag, state) on the entry's (set, way)
        retired = False
        wcyc = 0             # local watch-cycle count (self.cyc is shared)
        start = self.cyc
        first = True
        while not retired:
            if self.cyc - start > 4000:
                raise RuntimeError(f"commit watch: entry {entry['idx']} "
                                   f"(line {entry['line']:#x}) never retired")
            # the cycle the watch starts is already settled and may be the
            # commit's first (step 5: a completion on an empty queue is
            # snapshot in the done cycle, so C_MERGE is the very next one)
            if not first:
                await self._drive_pt()
                await self._settle()
            first = False
            wcyc += 1
            # D-4 store merge on the W port: control-attributed write to
            # the entry's claimed (set, way) -- hits on claimed ways are
            # suppressed, so no lookup merge can alias this
            if int(d.ctrl_dat_wr_en_o.value):
                way_oh = int(d.dat_wr_way_onehot_o.value)
                addr = int(d.dat_wr_addr_o.value)
                if (way_oh == (1 << entry['way'])
                        and ((addr >> self.BEAT_BITS) & self.SET_MASK)
                            == entry['set']):
                    got_writes.append(
                        (addr & (self.FILL_BEATS - 1),
                         int(d.dat_wr_be_o.value),
                         int(d.dat_wr_wdata_o.value)))
            # tag install + deferred snoop effect, in that order
            if int(d.ctrl_tag_wr_en_o.value):
                if (int(d.tag_wr_way_onehot_o.value) == (1 << entry['way'])
                        and int(d.tag_wr_set_o.value) == entry['set']):
                    ts = int(d.tag_wr_tag_state_o.value)
                    got_tag_writes.append((ts >> 3, ts & 0x7))
            # response deposits: one per requester, in tag order.  Only
            # the commit's own deposits (w_cmt_cpl): a hit served in the
            # same window may carry one of these tags -- the sequencer
            # releases a deposited tag the next cycle and re-grants it
            # (step 5 made that reachable: the retire follows the last
            # deposit by one cycle, and a hit granted the reused tag
            # deposits right there)
            if int(d.cpl_valid_o.value) and int(d.u_control.w_cmt_cpl.value):
                tag = int(d.cpl_tag_o.value)
                data = int(d.cpl_data_o.value)
                if tag in exp_tags:
                    k = len(got_tags)
                    self._score(f"commit[{entry['idx']}]: deposit order "
                                f"(tag {tag})", k < len(exp_tags)
                                and tag == exp_tags[k], True)
                    if k < len(reqs):
                        r = reqs[k]
                        exp_data = (r['wdata'] if r['we']
                                    else self._exp_read_data(entry, k))
                        self._score(f"commit[{entry['idx']}]: deposit data "
                                    f"tag {tag}", data, exp_data)
                    got_tags.append((tag, wcyc))
                    self._score(f"commit[{entry['idx']}]: no double deposit "
                                f"tag {tag}", tag in self.deposits, False)
                    self._record_deposit(tag, data)
            if int(d.mshr_retire_o.value) \
                    and int(d.mshr_retire_idx_o.value) == entry['idx']:
                retired = True
        # whole-commit sequence checks
        self._score(f"commit[{entry['idx']}]: one deposit per requester",
                    [t for t, _ in got_tags], exp_tags)
        self._score(f"commit[{entry['idx']}]: deposits consecutive",
                    [c for _, c in got_tags],
                    [got_tags[0][1] + i for i in range(len(got_tags))]
                    if got_tags else [])
        exp_w = [(r['beat'], r['be'], r['wdata']) for r in exp_writes]
        self._score(f"commit[{entry['idx']}]: D-4 store merges "
                    f"(order + payload)", got_writes, exp_w)
        exp_tw = [(t, STATE_CODE[s]) for t, s in exp_tag_writes]
        self._score(f"commit[{entry['idx']}]: install state "
                    f"{exp_state} (pend {entry['pend'] or 'none'}) "
                    f"applied after install", got_tag_writes, exp_tw)
        # arch model: fill image + all stores, in requester order
        arch = bytearray(entry['fill_line_data'])
        for r in reqs:
            if r['we']:
                self._apply_store(arch, r['beat'], r['be'], r['wdata'],
                                  self.STRB_W)
        self.arch_data[entry['line']] = arch
        self.tags[(entry['set'], entry['way'])] = entry['line']
        self.slot_state[(entry['set'], entry['way'])] = \
            entry['pend'] or exp_state
        entry['committed'] = True
        entry['commit_cyc'] = self.cyc
        self._note('commit', {'line': entry['line'], 'idx': entry['idx']})

    async def _watch_cu_commit(self):
        """The upgrade (CLEAN_UNIQUE) commit: one D-4 store merge of the
        held write, a tag write installing M at the resident way, one
        deposit echoing the write data, and the tracker clears (a
        subsequent access to the line proceeds)."""
        d = self.dut
        rec = self._pending_upgrade
        assert rec is not None, "CU commit with no pending upgrade"
        got_writes = []
        got_tag_writes = []
        deposited = False
        start = self.cyc
        first = True
        while not deposited:
            if self.cyc - start > 4000:
                raise RuntimeError("commit watch: CU commit never deposited")
            if not first:
                await self._drive_pt()
                await self._settle()
            first = False
            if int(d.ctrl_dat_wr_en_o.value):
                way_oh = int(d.dat_wr_way_onehot_o.value)
                addr = int(d.dat_wr_addr_o.value)
                if (way_oh == (1 << rec['way'])
                        and ((addr >> self.BEAT_BITS) & self.SET_MASK)
                            == rec['set']):
                    got_writes.append(
                        (addr & (self.FILL_BEATS - 1),
                         int(d.dat_wr_be_o.value),
                         int(d.dat_wr_wdata_o.value)))
            if int(d.ctrl_tag_wr_en_o.value):
                if (int(d.tag_wr_way_onehot_o.value) == (1 << rec['way'])
                        and int(d.tag_wr_set_o.value) == rec['set']):
                    ts = int(d.tag_wr_tag_state_o.value)
                    got_tag_writes.append((ts >> 3, ts & 0x7))
            if int(d.cpl_valid_o.value) and int(d.u_control.w_cmt_cpl.value) \
                    and int(d.cpl_tag_o.value) == rec['tag']:
                self._score("cu commit: deposit data (write echo)",
                            int(d.cpl_data_o.value), rec['wdata'])
                self._score("cu commit: no double deposit",
                            rec['tag'] in self.deposits, False)
                self._record_deposit(rec['tag'], rec['wdata'])
                deposited = True
        self._score("cu commit: one D-4 store merge",
                    got_writes, [(rec['beat'], rec['be'], rec['wdata'])])
        self._score("cu commit: tag install M",
                    got_tag_writes,
                    [(rec['line'] >> self.SET_BITS, STATE_CODE['M'])])
        # models: the held write merged onto the resident line, state M
        self._apply_store(self.array_data[(rec['set'], rec['way'])],
                          rec['beat'], rec['be'], rec['wdata'], self.STRB_W)
        # (the W-port monitor already applied the same merge; idempotent)
        self.arch_data[rec['line']] = bytearray(
            self.array_data[(rec['set'], rec['way'])])
        self.slot_state[(rec['set'], rec['way'])] = 'M'
        self._pending_upgrade = None
        self._note('cu_commit', {'line': rec['line']})

    async def _await_commit(self, entry, label='commit'):
        start = self.cyc
        while not entry['committed']:
            if self.cyc - start > 6000:
                raise RuntimeError(f"{label}: entry {entry['idx']} never "
                                   f"committed")
            await self._drive_pt()
            await self._settle()

    async def _await_cu_commit(self, label='cu_commit'):
        start = self.cyc
        while self._pending_upgrade is not None:
            if self.cyc - start > 6000:
                raise RuntimeError(f"{label}: upgrade never committed")
            await self._drive_pt()
            await self._settle()

    # ------------------------------------------------------------------
    # snoop driver: the l1_snoop_resp core-facing contract (the AC accept
    # cycle IS the grant -- sn_want held from the AC until the grant, sn_req
    # presented only when sn_safe; CRRESP is
    # combinational at the grant; CD beats handshake on cdvalid/cdready).
    # ------------------------------------------------------------------
    async def _snoop(self, line, stype, label, ref, deliver, exp_cd=None,
                     max_wait=400, sync_drain_cd=False):
        """Issue one snoop at the core-facing interface and score it.

        ref:     the reference state the DUT must resolve (the WB match is
                 M; an MSHR match is the post-fill install state -- M for an
                 RU fill, S for RNSD; an array hit is the installed state;
                 an absent/stale line is I).
        deliver: whether the DUT may promise DataTransfer (a WB snarf or an
                 array answer: always; an MSHR match: only with every fill
                 beat landed -- PF_GUARD).  When False, DT and PD are masked
                 off the Table 3.0 decode (the answer still carries the
                 post-fill row's IsShared/WasUnique -- never the Invalid
                 row).
        exp_cd:  expected CD beat values (implies a full-line transfer).
        sync_drain_cd: present the request in the drain engine's BRESP
                 cycle (the drive point after the settle that observed the
                 drain stub's countdown at 0) -- the ships-in-the-night
                 corner.

        Returns {'crresp', 'beats', 'wb_eff', 'bresp'}: the grant-cycle
        CRRESP, the CD beats, the wb_sn_eff values ORed over the service,
        and the sn_bresp_cycle flag at the grant.
        """
        d = self.dut
        addr = (line & self.LINE_MASK) << self.OFFSET_BITS
        wb_eff = 0
        bresp = 0
        granted = False
        present_next = False
        # the transport raises want with the AC and holds it until the
        # grant (the ACVALID rule); req is presented only in a safe cycle
        d.sn_want_i.value = 1
        self._sn_active_line = line & self.LINE_MASK
        for _ in range(max_wait * 4):
            await self._drive_pt()
            if sync_drain_cd and not present_next:
                # wait at the settle for the countdown to hit 0; the next
                # drive point is the BRESP cycle
                await self._settle()
                if self._drain_cd == 0:
                    present_next = True
                continue
            if int(d.sn_safe_o.value):
                d.sn_req_i.value = 1
                d.sn_addr_i.value = addr
                d.sn_type_i.value = stype
                await self._settle()
                self._score(f"{label} grant cycle marked ready",
                            int(d.sn_ready_o.value), 1)
                crresp = int(d.sn_crresp_o.value)
                wb_eff |= int(d.wb_sn_eff_o.value)
                bresp |= int(d.wb_sn_bresp_cycle_o.value)
                self._note('sn_grant', {'line': line, 'type': stype})
                granted = True
                break
            await self._settle()
        if not granted:
            raise RuntimeError(f"{label}: snoop never became safe")
        exp = _sn_crresp(ref, stype)
        if not deliver:
            exp &= _CRRESP_IS | _CRRESP_WU   # PF_GUARD: never promise DT/PD
        self._score(f"{label} crresp (ref {ref}, deliver {deliver})",
                    crresp, exp)
        beats = []
        gap_done = False
        if crresp & _CRRESP_DT:
            for _ in range(max_wait * 4):
                await self._drive_pt()
                d.sn_req_i.value = 0
                d.sn_want_i.value = 0
                ready = 1
                if self.sn_cd_gap and len(beats) == 1 and not gap_done:
                    ready = 0
                    gap_done = True
                d.sn_cdready_i.value = ready
                await self._settle()
                wb_eff |= int(d.wb_sn_eff_o.value)
                bresp |= int(d.wb_sn_bresp_cycle_o.value)
                if int(d.sn_cdvalid_o.value) and ready:
                    beats.append(int(d.sn_cddata_o.value))
                    self._score(f"{label} cdlast on the final beat only",
                                int(d.sn_cdlast_o.value),
                                1 if len(beats) == self.FILL_BEATS else 0)
                    if int(d.sn_cdlast_o.value):
                        break
            else:
                raise RuntimeError(f"{label}: CD stream never completed")
        else:
            for _ in range(3):
                await self._drive_pt()
                d.sn_req_i.value = 0
                d.sn_want_i.value = 0
                await self._settle()
                self._score(f"{label} no CD beat for a non-DT answer",
                            int(d.sn_cdvalid_o.value), 0)
                wb_eff |= int(d.wb_sn_eff_o.value)
                bresp |= int(d.wb_sn_bresp_cycle_o.value)
        # trailing cycle(s): the effect slot follows the CD stream
        for _ in range(2):
            await self._drive_pt()
            d.sn_cdready_i.value = 0
            await self._settle()
            wb_eff |= int(d.wb_sn_eff_o.value)
            bresp |= int(d.wb_sn_bresp_cycle_o.value)
        if exp_cd is not None:
            self._score(f"{label} cd beat count", len(beats), self.FILL_BEATS)
            for i, got in enumerate(beats):
                self._score(f"{label} cd[{i}]", got, exp_cd[i])
        else:
            self._score(f"{label} no CD beats", len(beats), 0)
        self._sn_active_line = None
        return {'crresp': crresp, 'beats': beats, 'wb_eff': wb_eff,
                'bresp': bresp}

    def _snoop_eff_model(self, entry, ref, stype):
        """Mirror the pend_eff record of a snoop that matched `entry`
        (invalidate sticks over an armed downgrade -- amber's rule)."""
        nxt = _sn_next_state(ref, stype)
        if nxt == ref:
            return
        if nxt == 'I':
            entry['pend'] = 'I'
        elif entry['pend'] is None:
            entry['pend'] = 'S'

    # ------------------------------------------------------------------
    # backdoor line install (models a committed line for scenario setup)
    # ------------------------------------------------------------------
    async def _install_line(self, line, state, data=None, way=None):
        set_idx = self._set_of_line(line)
        if way is None:
            way = self._hit_way(set_idx, line)
        if way is None:
            way = next(w for w in range(self.WAYS)
                       if self.slot_state.get((set_idx, w), 'I') == 'I')
        if data is None:
            data = self._mem_line(line)
        d = self.dut
        full_be = (1 << self.STRB_W) - 1
        for b in range(self.FILL_BEATS):
            beat = self._beat_of(data, b)
            await self._drive_pt()
            d.fillbeat_wr_en.value = 1
            d.fillbeat_wr_addr.value = (set_idx << self.BEAT_BITS) | b
            d.fillbeat_wr_way.value = way
            d.fillbeat_wr_data.value = beat
            d.fillbeat_wr_be.value = full_be
        await self._drive_pt()
        d.fillbeat_wr_en.value = 0
        d.fillbeat_wr_be.value = 0
        d.bd_tag_wr_en.value = 1
        d.bd_tag_wr_way.value = way
        d.bd_tag_wr_set.value = set_idx
        d.bd_tag_wr_tag_state.value = ((line >> self.SET_BITS)
                                       << 3) | STATE_CODE[state]
        await self._drive_pt()
        d.bd_tag_wr_en.value = 0
        self.tags[(set_idx, way)] = line
        self.slot_state[(set_idx, way)] = state
        self.arch_data[line] = bytearray(data)
        return way

    # ------------------------------------------------------------------
    # request driver: present one request, hold until accept, score the
    # accept-cycle observables against the model.
    # ------------------------------------------------------------------
    async def _req(self, addr, we, be, wdata, label='', exp_stall=None,
                   max_stall_cycles=400):
        """v3 lookup pipeline: phase 1 waits for the structural capture
        (lkup_ready_o), phase 2 for the class pulse one cycle later at the
        earliest (the classify runs on the captured register; its stall is
        reported on lkup_stall_o while the occupant holds)."""
        d = self.dut
        line = self._line_of(addr)
        set_idx = self._set_of_line(line)
        beat = (addr >> 3) & (self.FILL_BEATS - 1)
        await self._drive_pt()
        d.lkup_valid_i.value = 1
        d.lkup_addr_i.value = addr
        d.lkup_we_i.value = we
        d.lkup_be_i.value = be
        d.lkup_wdata_i.value = wdata
        stalls = 0
        yields = 0
        # phase 1: capture (the rsp_seq tag is allocated here)
        cap_tag = None
        for _ in range(self.REQ_TIMEOUT * 4):
            await self._settle()
            if int(d.lkup_stall_o.value):
                stalls += 1
                if exp_stall is not None:
                    self._score(f"{label} stall reason",
                                int(d.lkup_stall_reason_o.value), exp_stall)
            if int(d.lkup_ready_o.value):
                cap_tag = self.next_tag
                self.next_tag = (self.next_tag + 1) % self.RSP_DEPTH
                break
            await self._drive_pt()
        else:
            raise RuntimeError(f"{label}: request timeout (capture)")
        await RisingEdge(d.clk)
        d.lkup_valid_i.value = 0
        # phase 2: the classify fires >= 1 cycle after the capture
        for _ in range(self.REQ_TIMEOUT * 4):
            await self._drive_pt()
            await self._settle()
            cls = {'hit': int(d.lkup_hit_o.value),
                   'merge': int(d.lkup_merge_o.value),
                   'alloc': int(d.lkup_miss_alloc_o.value),
                   'upgrade': int(d.lkup_upgrade_o.value)}
            if any(cls.values()):
                rec = self._accept(addr, we, be, wdata, label, stalls,
                                   yields, tag=cap_tag)
                rec['line'] = line
                rec['set'] = set_idx
                rec['beat'] = beat
                if rec['deposit'] is not None:
                    self._score(f"{label} no double deposit",
                                rec['tag'] in self.deposits, False)
                    self._record_deposit(rec['tag'], rec['deposit'])
                rec['srv_wait'] = await self._await_serve(rec, label)
                if rec.get('pend_srv') is not None:
                    if rec.get('early_rsp'):
                        self.direct_serves += 1
                    else:
                        self.record_serves += 1
                return rec
            if int(d.lkup_stall_o.value):
                stalls += 1
                if exp_stall is not None:
                    self._score(f"{label} stall reason",
                                int(d.lkup_stall_reason_o.value), exp_stall)
        raise RuntimeError(f"{label}: request never classified")

    def _accept(self, addr, we, be, wdata, label, stalls, yields, tag=None):
        """Score every classify-cycle observable; update the models.

        v3: `tag` is the rsp_seq tag allocated at the CAPTURE (the caller
        advanced next_tag then); the class pulses fire at the classify,
        one cycle later at the earliest."""
        d = self.dut
        line = self._line_of(addr)
        set_idx = self._set_of_line(line)
        beat = (addr >> 3) & (self.FILL_BEATS - 1)
        cls = {'hit': int(d.lkup_hit_o.value),
               'merge': int(d.lkup_merge_o.value),
               'alloc': int(d.lkup_miss_alloc_o.value),
               'upgrade': int(d.lkup_upgrade_o.value)}
        self._score(f"{label} exactly one class",
                    sum(cls.values()), 1)
        assert tag is not None
        rec = {'tag': tag, 'cls': cls, 'stalls': stalls, 'yields': yields,
               'we': we, 'be': be, 'wdata': wdata, 'deposit': None}

        # repl policy taps -> LRU parity
        if int(d.repl_update_o.value):
            way = int(d.repl_hit_way_o.value)
            self._score(f"{label} alloc victim way",
                        int(d.repl_victim_way_o.value), way)
            exp_victim = self.lru.victim(set_idx)
            self._score(f"{label} victim way vs LRU model",
                        way, exp_victim)
            rec['victim_way'] = way
            self.lru.update(set_idx, way)
        if int(d.repl_hit_o.value):
            way = int(d.repl_hit_way_o.value)
            if cls['hit']:
                exp_way = self._hit_way(set_idx, line)
                self._score(f"{label} repl_hit way", way, exp_way)
            self.lru.update(set_idx, way)

        if cls['hit']:
            way = self._hit_way(set_idx, line)
            self._score(f"{label} hit: line resident", way is not None, True)
            # The serve (deposit + W-port write + E->M tag write) fires one
            # cycle after the accept at the earliest (ISSUE-001 v2 serve
            # pend) and can wait on the commit/fill ports.  Record the
            # expectation; _await_serve checks it at the fire cycle.
            if we:
                exp_data = wdata
            else:
                exp_data = self._beat_of(self.array_data[(set_idx, way)],
                                         beat)
            rec['deposit'] = exp_data
            rec['pend_srv'] = {'way': way, 'exp_data': exp_data,
                               'e2m': we and
                                      self.slot_state[(set_idx, way)] == 'E'}
        elif cls['merge']:
            cands = [e for e in self.entries
                     if e['line'] == line and not e['committed']]
            self._score(f"{label} merge: entry exists",
                        len(cands) == 1, True)
            self._score(f"{label} merge: no alloc",
                        int(d.mshr_alloc_gnt_o.value), 0)
            if not self.deposit_overlap_ok:
                # a previous hit's serve pend may fire in this cycle; the
                # invariant is no deposit for THIS request's fresh tag
                self._score(f"{label} merge: no deposit",
                            int(d.cpl_valid_o.value)
                            and int(d.cpl_tag_o.value) == tag, 0)
            if cands:
                cands[0]['requesters'].append(
                    {'tag': tag, 'we': we, 'beat': beat, 'be': be,
                     'wdata': wdata})
        elif cls['alloc']:
            self._score(f"{label} alloc gnt",
                        int(d.mshr_alloc_gnt_o.value), 1)
            if not self.deposit_overlap_ok:
                self._score(f"{label} alloc: no deposit",
                            int(d.cpl_valid_o.value)
                            and int(d.cpl_tag_o.value) == tag, 0)
            way = rec['victim_way']
            vline = self.tags.get((set_idx, way))
            vdirty = (vline is not None
                      and self.slot_state.get((set_idx, way), 'I') == 'M')
            rec['victim_dirty'] = vdirty
            if vdirty:
                # the victim is captured to the WB buffer (J5)
                self.wb_expect.append(
                    (vline,
                     self._line_int(self.array_data[(set_idx, way)])))
            self.entries.append({
                'idx': int(d.mshr_alloc_idx_o.value),
                'line': line, 'set': set_idx, 'way': way,
                'fill_cls': CLS_RU if we else CLS_RNSD,
                'fill_accepted': False, 'ar_issued': False,
                'fill_done': False, 'committed': False,
                'pass_dirty': False, 'pend': None, 'fill_line_data': None,
                'requesters': [{'tag': tag, 'we': we, 'beat': beat,
                                'be': be, 'wdata': wdata}],
            })
        elif cls['upgrade']:
            self._score(f"{label} upgrade: no alloc",
                        int(d.mshr_alloc_gnt_o.value), 0)
            self._score(f"{label} upgrade: no deposit",
                        int(d.cpl_valid_o.value)
                        and int(d.cpl_tag_o.value) == tag, 0)
            way = self._hit_way(set_idx, line)
            self._score(f"{label} upgrade: line resident S",
                        self.slot_state.get((set_idx, way)), 'S')
            self._pending_upgrade = {
                'tag': tag, 'line': line, 'set': set_idx, 'way': way,
                'beat': beat, 'be': be, 'wdata': wdata}
        return rec

    async def _await_serve(self, rec, label, max_cycles=20):
        """Hit serve (TASK-002, 2026-11-19).  The RESPONSE of a hit leaves
        in the accept cycle itself whenever the completion port is free: a
        read hit straight from port A when its own capture-cycle lead
        landed (the direct serve), a write hit as the early ack (its data
        is its own store).  Otherwise the serve record deposits it a cycle
        later at the earliest (ISSUE-001 v2 pend).  A write hit's ARRAY
        write and E->M promotion always come from the record, in the
        accept cycle at the earliest plus one, and can wait on the W/tag
        ports.  The accept cycle is sampled first (the caller has settled
        it), then the following cycles.  Returns the wait count of the
        serve proper: for a read the deposit (-1 = the accept cycle, 0 =
        the first cycle after), for a write the array write (0 = the first
        cycle after the accept)."""
        d = self.dut
        exp = rec.get('pend_srv')
        if exp is None:
            return 0
        got_dep = None
        got_wr = None
        for wait in range(-1, max_cycles):
            if wait >= 0:
                await self._drive_pt()
                await self._settle()
            if (got_dep is None and int(d.cpl_valid_o.value)
                    and int(d.cpl_tag_o.value) == rec['tag']):
                got_dep = wait
                self._score(f"{label} hit deposit data",
                            int(d.cpl_data_o.value), exp['exp_data'])
                if wait < 0:
                    rec['early_rsp'] = True
            if rec['we'] and got_wr is None and wait >= 0:
                way = exp['way']
                if (int(d.ctrl_dat_wr_en_o.value)
                        and int(d.dat_wr_way_onehot_o.value) == (1 << way)
                        and int(d.dat_wr_addr_o.value)
                            == ((rec['set'] << self.BEAT_BITS) | rec['beat'])):
                    got_wr = wait
                    self._score(f"{label} write merge data",
                                int(d.dat_wr_wdata_o.value), rec['wdata'])
                    self._score(f"{label} write merge be",
                                int(d.dat_wr_be_o.value), rec['be'])
                    # arch model (the W-port monitor maintains array_data)
                    self._apply_store(self.arch_data[rec['line']],
                                      rec['beat'], rec['be'], rec['wdata'],
                                      self.STRB_W)
                    # E -> M promotion on the tag port (suppressed when M)
                    self._score(f"{label} promotion write",
                                int(d.ctrl_tag_wr_en_o.value),
                                1 if exp['e2m'] else 0)
                    if exp['e2m']:
                        exp_ts = ((rec['line'] >> self.SET_BITS) << 3) \
                                 | STATE_CODE['M']
                        self._score(f"{label} promotion tag_state",
                                    int(d.tag_wr_tag_state_o.value), exp_ts)
                        self.slot_state[(rec['set'], way)] = 'M'
            if got_dep is not None and (not rec['we'] or got_wr is not None):
                # a write's response never follows its array write
                if rec['we']:
                    self._score(f"{label} write ack not after the array write",
                                got_dep <= got_wr, True)
                return got_wr if rec['we'] else got_dep
        self._score(f"{label} hit served (deposit "
                    f"{'seen' if got_dep is not None else 'missing'}, "
                    f"array write "
                    f"{'seen' if got_wr is not None or not rec['we'] else 'missing'})",
                    0, 1)
        return max_cycles

    # ------------------------------------------------------------------
    # misc sync helpers
    # ------------------------------------------------------------------
    async def _wait_event(self, kind, pred=None, timeout=2000):
        start = self.cyc
        while True:
            while self._ev_pos < len(self.events):
                cyc, k, p = self.events[self._ev_pos]
                self._ev_pos += 1
                if k == kind and (pred is None or pred(p)):
                    return cyc, p
            if self.cyc - start > timeout:
                raise RuntimeError(f"_wait_event({kind}) timed out")
            await self._drive_pt()
            await self._settle()

    async def _wait_releases(self, mark, n, timeout=6000):
        """Wait until release_count reaches mark + n (the watcher scores each
        release).  Mark-based because releases can land while the scenario is
        doing other work (e.g. during a commit)."""
        start = self.cyc
        while self.release_count < mark + n:
            if self.cyc - start > timeout:
                raise RuntimeError(f"release timeout ({self.release_count} "
                                   f"< {mark + n})")
            await self._drive_pt()
            await self._settle()

    async def _idle_cycles(self, n):
        for _ in range(n):
            await self._drive_pt()
            await self._settle()

    async def _reset_pipeline(self):
        """Quiesce and reset the control state (the arrays keep their data;
        the init walk re-invalidates every tag)."""
        d = self.dut
        for _ in range(self.REQ_TIMEOUT * 40):
            await self._drive_pt()
            await self._settle()
            if (self._fills_in_flight == 0
                    and not self._commit_queue
                    and not self._commit_active
                    and self._pending_upgrade is None
                    and int(d.mshr_occupancy_o.value) == 0
                    and len(self.deposits) == 0):
                break
        else:
            raise RuntimeError("reset: pipeline never quiesced")
        await self._idle_cycles(4)
        self._score("reset: WB buffer drained", len(self.wb_expect), 0)
        await self._drive_pt()
        d.rst_n.value = 0
        await self._idle_cycles(3)
        d.rst_n.value = 1
        self.entries = []
        self.deposits = {}
        self._bypass_rel = set()
        self.next_tag = 0
        self.rel_tag = 0
        self.lru = LruModel(self.SETS, self.WAYS)
        self._fills_started = []
        self._fill_ar_q = deque()
        self._fill_serve_q = deque()
        self.fill_ar_hold = set()
        self.fill_burst_hold = False
        await self._await_init(stray_check=False)

    # ------------------------------------------------------------------
    # scenarios
    # ------------------------------------------------------------------
    async def _scen_hit_read(self):
        """hit_read (J2): a resident line serves a read hit while a miss
        is outstanding; the hit's deposit lands immediately, its release
        waits behind the miss's tag (J4), and both release in order after
        the commit."""
        r0 = self.release_count
        line_x = (0x10 << self.SET_BITS) | 3
        await self._install_line(line_x, 'S')
        # plain read hit first (nothing outstanding)
        rec = await self._req(self._compose_addr(0x10, 3), 0, 0xFF, 0,
                              label='hit_read:warm')
        self._score("hit_read: warm no stall", rec['stalls'], 0)
        self._score("hit_read: warm class", rec['cls']['hit'], 1)
        await self._wait_releases(r0, 1)
        # miss outstanding, then a read hit to X
        miss = await self._req(self._compose_addr(0x11, 5), 0, 0xFF, 0,
                               label='hit_read:miss')
        self._score("hit_read: miss class", miss['cls']['alloc'], 1)
        hit = await self._req(self._compose_addr(0x10, 3, 3), 0, 0xFF, 0,
                              label='hit_read:under_miss')
        self._score("hit_read: under-miss accepted at once",
                    hit['stalls'] + hit['yields'], 0)
        self._score("hit_read: under-miss class", hit['cls']['hit'], 1)
        self._score("hit_read: hit tag after miss tag",
                    (hit['tag'] - miss['tag']) % self.RSP_DEPTH, 1)
        # the hit deposited but cannot release behind the miss's tag
        await self._idle_cycles(4)
        self._score("hit_read: hit release blocked by J4 order",
                    int(self.dut.rsp_valid_o.value), 0)
        await self._await_commit(self.entries[-1], label='hit_read:commit')
        await self._wait_releases(r0, 3)   # warm hit, miss, under-miss hit
        self.scenarios['hit_read'] = True

    async def _scen_hit_write(self):
        """hit_write (J2): write hits merge through the W port with the
        E->M promotion tag write, and proceed while a miss is
        outstanding."""
        r0 = self.release_count
        line_y = (0x20 << self.SET_BITS) | 7
        await self._install_line(line_y, 'E')
        wdata = 0x1122334455667788
        rec = await self._req(self._compose_addr(0x20, 7), 1, 0x0F, wdata,
                              label='hit_write:promote')
        self._score("hit_write: promote class", rec['cls']['hit'], 1)
        self._score("hit_write: promoted to M",
                    self.slot_state[(7, self._hit_way(7, line_y))], 'M')
        # read back the merged beat
        await self._req(self._compose_addr(0x20, 7), 0, 0xFF, 0,
                        label='hit_write:readback')
        # write hit under an outstanding miss (already M: no promotion)
        miss = await self._req(self._compose_addr(0x21, 9), 0, 0xFF, 0,
                               label='hit_write:miss')
        wdata2 = 0xDEADBEEFCAFEF00D
        hit = await self._req(self._compose_addr(0x20, 7, 2), 1, 0xFF,
                              wdata2, label='hit_write:under_miss')
        self._score("hit_write: under-miss accepted at once",
                    hit['stalls'] + hit['yields'], 0)
        await self._await_commit(self.entries[-1], label='hit_write:commit')
        await self._wait_releases(r0, 4)
        self.scenarios['hit_write'] = True

    async def _scen_miss_alloc(self):
        """miss_alloc: the entry is allocated, the victim way claimed, the
        fill launched, and the request is not held; after the commit the
        line serves hits."""
        r0 = self.release_count
        rec = await self._req(self._compose_addr(0x30, 11), 0, 0xFF, 0,
                              label='miss_alloc:miss')
        self._score("miss_alloc: not held", rec['stalls'] + rec['yields'], 0)
        self._score("miss_alloc: class", rec['cls']['alloc'], 1)
        await self._idle_cycles(1)
        self._score("miss_alloc: occupancy",
                    int(self.dut.mshr_occupancy_o.value), 1)
        entry = self.entries[-1]
        await self._await_commit(entry, label='miss_alloc:commit')
        await self._wait_releases(r0, 1)
        self._score("miss_alloc: fill launched once",
                    self._fills_started.count((entry['line'], CLS_RNSD)), 1)
        hit = await self._req(self._compose_addr(0x30, 11, 5), 0, 0xFF, 0,
                              label='miss_alloc:hit_after')
        self._score("miss_alloc: post-commit hit", hit['cls']['hit'], 1)
        await self._wait_releases(r0, 2)
        self.scenarios['miss_alloc'] = True

    async def _scen_merge_read_onto_ru(self):
        """merge_read_onto_ru (J3): a read miss matching an outstanding
        write fill (RU) joins the entry's merge list -- no new alloc, no
        new fill; both requesters respond in tag order at commit."""
        r0 = self.release_count
        wdata = 0xA5A5A5A55A5A5A5A
        wr = await self._req(self._compose_addr(0x40, 13), 1, 0xFF, wdata,
                             label='merge:wr_miss')
        self._score("merge: write miss allocs", wr['cls']['alloc'], 1)
        rd = await self._req(self._compose_addr(0x40, 13, 2), 0, 0xFF, 0,
                             label='merge:rd_onto_ru')
        self._score("merge: read merges", rd['cls']['merge'], 1)
        await self._idle_cycles(1)
        self._score("merge: occupancy still 1",
                    int(self.dut.mshr_occupancy_o.value), 1)
        entry = self.entries[-1]
        self._score("merge: two requesters", len(entry['requesters']), 2)
        await self._await_commit(entry, label='merge:commit')
        self._score("merge: exactly one fill for the line",
                    sum(1 for ln, _ in self._fills_started
                        if ln == entry['line']), 1)
        await self._wait_releases(r0, 2)   # write's echo, then the read's beat
        self.scenarios['merge_read_onto_ru'] = True

    async def _scen_stall_cross_class(self):
        """stall_cross_class (J3): a write miss behind an outstanding RNSD
        entry waits (cross_class_wait), then proceeds after the commit and
        issues its own upgrade (CLEAN_UNIQUE) against the installed S.  The
        upgrade commits through the CU path: the held write merges into the
        line, the tag installs M, and the write echoes its response."""
        r0 = self.release_count
        rd = await self._req(self._compose_addr(0x50, 15), 0, 0xFF, 0,
                             label='xclass:rd_miss')
        self._score("xclass: read miss allocs RNSD", rd['cls']['alloc'], 1)
        entry = self.entries[-1]
        wdata = 0x13579BDF2468ACE0
        wr_task = cocotb.start_soon(
            self._req(self._compose_addr(0x50, 15), 1, 0xFF, wdata,
                      label='xclass:wr_miss', exp_stall=STALL_XCLASS))
        await self._idle_cycles(8)
        # exactly the read miss's fill exists for the line -- the stalled
        # write launched none of its own
        self._score("xclass: no fill for the stalled write",
                    sum(1 for ln, _ in self._fills_started
                        if ln == entry['line']), 1)
        await self._await_commit(entry, label='xclass:commit')
        rec = await wr_task
        self._score("xclass: stalled before proceeding", rec['stalls'] >= 6,
                    True)
        # the line committed S; the retried write is an upgrade (J3)
        self._score("xclass: proceeds as an upgrade", rec['cls']['upgrade'],
                    1)
        # the upgrade launches CLEAN_UNIQUE and commits through the CU path
        await self._wait_event('fill_start',
                               pred=lambda p: p['cls'] == CLS_CU)
        await self._await_cu_commit(label='xclass:cu_commit')
        await self._wait_releases(r0, 2)
        # the committed write is readable back (the CU merge landed)
        await self._req(self._compose_addr(0x50, 15), 0, 0xFF, 0,
                        label='xclass:readback')
        await self._wait_releases(r0, 3)
        self.scenarios['stall_cross_class'] = True

    async def _scen_stall_mshr_full(self):
        """stall_mshr_full: MSHR_COUNT allocs fill the file; the next miss
        stalls mshr_full until a commit retires an entry.  (Fills are
        slowed so all eight entries stay live until the cap is reached --
        with real commits, the early entries retire as soon as their fills
        complete.)"""
        r0 = self.release_count
        base_set = 20
        saved_latency = self.fill_done_latency
        self.fill_done_latency = 40
        for i in range(self.MSHR_COUNT):
            rec = await self._req(self._compose_addr(0x60 + i, base_set + i),
                                  0, 0xFF, 0, label=f'mshrfull:alloc[{i}]')
            self._score(f"mshrfull: alloc[{i}]", rec['cls']['alloc'], 1)
        await self._idle_cycles(1)
        self._score("mshrfull: occupancy at cap",
                    int(self.dut.mshr_occupancy_o.value), self.MSHR_COUNT)
        task = cocotb.start_soon(
            self._req(self._compose_addr(0x70, base_set + self.MSHR_COUNT),
                      0, 0xFF, 0, label='mshrfull:stalled',
                      exp_stall=STALL_MSHR_FULL))
        await self._idle_cycles(8)
        self._score("mshrfull: still stalled before any commit",
                    int(self.dut.lkup_ready_o.value), 0)
        self.fill_done_latency = saved_latency
        # the fills retire in order; the first commit frees an entry
        rec = await task
        self._score("mshrfull: stalled at the cap", rec['stalls'] >= 6, True)
        self._score("mshrfull: allocs after the retire",
                    rec['cls']['alloc'], 1)
        for e in self.entries:
            await self._await_commit(e, label='mshrfull:commit')
        await self._wait_releases(r0, self.MSHR_COUNT + 1)
        self.scenarios['stall_mshr_full'] = True
        await self._reset_pipeline()

    async def _scen_stall_wb_full_only_dirty(self):
        """stall_wb_full_only_dirty (J6): WB-full stalls ONLY new
        dirty-victim misses; a clean-victim miss allocates freely with the
        WB full, and the dirty-victim miss proceeds once a drain
        completes."""
        d = self.dut
        self.drain_latency = 60   # keep the WB full through the stall window
        # sets A/B hold only dirty (M) lines; C dirty; D clean (S)
        for i, st in ((0, 'M'), (1, 'M'), (2, 'M'), (3, 'S')):
            for w in range(self.WAYS):
                await self._install_line(
                    ((0x80 + 0x10 * i + w) << self.SET_BITS) | (40 + i), st)
        # two dirty-victim misses fill the WB (captures verified at drain)
        ra = await self._req(self._compose_addr(0x800, 40), 0, 0xFF, 0,
                             label='wbfull:miss_a')
        self._score("wbfull: miss A allocs", ra['cls']['alloc'], 1)
        self._score("wbfull: A victim dirty", ra['victim_dirty'], True)
        rb = await self._req(self._compose_addr(0x810, 41), 0, 0xFF, 0,
                             label='wbfull:miss_b')
        self._score("wbfull: miss B allocs", rb['cls']['alloc'], 1)
        self._score("wbfull: B victim dirty", rb['victim_dirty'], True)
        # wait for both captures to complete and the buffer to fill
        for _ in range(self.REQ_TIMEOUT):
            await self._drive_pt()
            await self._settle()
            if int(d.wb_full_o.value) and not int(d.cap_busy_o.value):
                break
        else:
            raise RuntimeError("wbfull: WB never filled")
        # J6: a clean-victim miss allocates freely with the WB full
        rc = await self._req(self._compose_addr(0x830, 43), 0, 0xFF, 0,
                             label='wbfull:clean_victim')
        self._score("wbfull: clean victim allocs with WB full (J6)",
                    rc['cls']['alloc'], 1)
        self._score("wbfull: clean victim not dirty",
                    rc['victim_dirty'], False)
        # a dirty-victim miss stalls wb_full_dirty_victim until a drain
        task = cocotb.start_soon(
            self._req(self._compose_addr(0x820, 42), 0, 0xFF, 0,
                      label='wbfull:dirty_victim', exp_stall=STALL_WB))
        await self._idle_cycles(8)
        self._score("wbfull: still stalled before the drain",
                    int(d.lkup_ready_o.value), 0)
        self.drain_latency = 3   # let the drains run
        rec = await task
        self._score("wbfull: dirty victim stalled on WB full",
                    rec['stalls'] >= 6, True)
        self._score("wbfull: dirty victim allocs after a drain",
                    rec['cls']['alloc'], 1)
        # everything drains (the drain stub checks order + payload)
        for _ in range(self.REQ_TIMEOUT * 4):
            await self._drive_pt()
            await self._settle()
            if len(self.wb_expect) == 0 and int(d.wb_full_o.value) == 0:
                break
        self._score("wbfull: all victims drained", len(self.wb_expect), 0)
        for e in self.entries:
            await self._await_commit(e, label='wbfull:commit')
        self.scenarios['stall_wb_full_only_dirty'] = True
        await self._reset_pipeline()

    async def _scen_stall_wb_drain_race(self):
        """stall_wb_drain_race (Chinnakonda 10.10.1): a miss whose line
        sits in the WB buffer (a dirty victim mid-capture / awaiting
        drain) stalls wb_full_dirty_victim until the drain completes --
        the refetch must not race the outstanding writeback.  The
        refetched line returns the DRAINED (dirty) data."""
        r0 = self.release_count
        set_r = 44
        # fill the set with dirty lines; the LRU victim (way WAYS-1 at
        # reset ranks) is V
        for w in range(self.WAYS):
            await self._install_line(
                ((0x900 + w) << self.SET_BITS) | set_r, 'M')
        vline = ((0x900 + self.WAYS - 1) << self.SET_BITS) | set_r
        vdata = self._line_int(self.array_data[(set_r, self.WAYS - 1)])
        # miss A evicts V (dirty -> capture into the WB buffer)
        ra = await self._req(self._compose_addr(0x910, set_r), 0, 0xFF, 0,
                             label='drace:miss_a')
        self._score("drace: miss A allocs", ra['cls']['alloc'], 1)
        self._score("drace: A victim dirty", ra['victim_dirty'], True)
        # hold the drain; request V's line again: the line is in the WB
        # buffer (or mid-capture) -> the drain-race stall
        self.drain_latency = 60
        task = cocotb.start_soon(
            self._req(vline << self.OFFSET_BITS, 0, 0xFF, 0,
                      label='drace:refetch', exp_stall=STALL_WB))
        await self._idle_cycles(10)
        self._score("drace: refetch stalled on the WB race",
                    int(self.dut.lkup_ready_o.value), 0)
        self.drain_latency = 3   # drain V; the refetch may then allocate
        rec = await task
        self._score("drace: stalled on the race", rec['stalls'] >= 6, True)
        self._score("drace: refetch allocs after the drain",
                    rec['cls']['alloc'], 1)
        # the refetched line's commit deposits the drained (dirty) data --
        # the commit watcher scores the deposit against the memory model,
        # which the drain stub updated at drain_done
        await self._await_commit(self.entries[-1], label='drace:commit_v')
        self._score("drace: drained data reached memory",
                    self._line_int(self._mem_line(vline)), vdata)
        await self._await_commit(self.entries[0], label='drace:commit_a')
        await self._wait_releases(r0, 2)
        self.scenarios['stall_wb_drain_race'] = True
        await self._reset_pipeline()

    async def _scen_stall_set_oversubscribed(self):
        """stall_set_oversubscribed: WAYS outstanding claims in one set
        refuse a further alloc to that set (a different set is unaffected)
        until one of the set's entries retires.  (Fills are slowed so all
        WAYS claims stay live until the stalled request is presented --
        with real commits, entries retire as their fills complete.)"""
        r0 = self.release_count
        set_hot = 60
        saved_latency = self.fill_done_latency
        self.fill_done_latency = 40
        for i in range(self.WAYS):
            rec = await self._req(self._compose_addr(0x90 + i, set_hot),
                                  0, 0xFF, 0, label=f'setover:alloc[{i}]')
            self._score(f"setover: alloc[{i}]", rec['cls']['alloc'], 1)
        # a different set still allocates
        rec = await self._req(self._compose_addr(0x99, set_hot + 1),
                              0, 0xFF, 0, label='setover:other_set')
        self._score("setover: other set unaffected", rec['cls']['alloc'], 1)
        # the (WAYS+1)-th miss to the hot set stalls
        task = cocotb.start_soon(
            self._req(self._compose_addr(0x9A, set_hot), 0, 0xFF, 0,
                      label='setover:stalled', exp_stall=STALL_SET_OVERSUB))
        await self._idle_cycles(8)
        self._score("setover: still stalled before any hot-set commit",
                    int(self.dut.lkup_ready_o.value), 0)
        self.fill_done_latency = saved_latency
        # the fills retire in launch order; the first hot-set commit
        # frees the set claim that releases the stall
        rec = await task
        self._score("setover: stalled at WAYS claims", rec['stalls'] >= 6,
                    True)
        self._score("setover: allocs after the retire", rec['cls']['alloc'],
                    1)
        for e in self.entries:
            await self._await_commit(e, label='setover:commit')
        await self._wait_releases(r0, self.WAYS + 2)
        self.scenarios['stall_set_oversubscribed'] = True
        await self._reset_pipeline()

    async def _scen_fill_beats_win_wport(self):
        """fill_beats_win_wport (J2): a write hit accepts at once (the
        serve pend absorbs the wait, ISSUE-001 v2) and its serve then waits
        out the bounded 8-beat fill stream on the W port; a read hit in
        the same window serves without waiting."""
        r0 = self.release_count
        line_x = (0xA0 << self.SET_BITS) | 70
        await self._install_line(line_x, 'M')
        self.fill_beat_latency = 2
        miss = await self._req(self._compose_addr(0xA1, 72), 0, 0xFF, 0,
                               label='wport:miss')
        self._score("wport: miss allocs", miss['cls']['alloc'], 1)
        # wait for THIS fill's beat stream to start (cursor anchored here:
        # earlier fills already left beat-1 events in the log), then present
        # a read hit mid-stream
        self._ev_pos = len(self.events)
        await self._wait_event('fill_beat',
                               pred=lambda p: p['beat'] == 1)
        rd = await self._req(self._compose_addr(0xA0, 70, 4), 0, 0xFF, 0,
                             label='wport:read_hit')
        self._score("wport: read hit does not yield",
                    rd['stalls'] + rd['yields'], 0)
        self._score("wport: read hit accepted mid-stream",
                    int(self.dut.fill_beat_valid_i.value), 1)
        # the write hit ACCEPTS at once (the serve pend absorbs the W-port
        # wait, ISSUE-001 v2); the pend's fire then waits out the beat
        # stream -- the yield moved from the accept to the serve
        wdata = 0x0BADC0DE0DDC0DE0
        wr = await self._req(self._compose_addr(0xA0, 70, 1), 1, 0xFF,
                             wdata, label='wport:write_hit')
        self._score("wport: write hit accepted without a yield",
                    wr['yields'], 0)
        self._score("wport: serve waited for the W port",
                    wr['srv_wait'] > 0, True)
        self._score("wport: serve wait bounded by the beat stream",
                    wr['srv_wait'] <= self.FILL_BEATS + 2, True)
        self._score("wport: no stall reason for a yield", wr['stalls'], 0)
        self._score("wport: write accepted after the stream",
                    wr['cls']['hit'], 1)
        await self._await_commit(self.entries[-1], label='wport:commit')
        await self._wait_releases(r0, 3)
        self.scenarios['fill_beats_win_wport'] = True

    async def _scen_stall_tag_full(self):
        """stall_tag_full: RSP_DEPTH accepted requests with rsp_ready low
        fill the sequencer; the next request stalls tag_full until a
        release frees a slot -- the freed tag is re-granted and deposited
        in the release's own cycle (the recirculation corner)."""
        d = self.dut
        r0 = self.release_count
        line_x = (0xB0 << self.SET_BITS) | 80
        await self._install_line(line_x, 'M')
        d.rsp_ready_i.value = 0
        for i in range(self.RSP_DEPTH):
            rec = await self._req(self._compose_addr(0xB0, 80, i % 8),
                                  0, 0xFF, 0, label=f'tagfull:hit[{i}]')
            self._score(f"tagfull: hit[{i}] accepted", rec['cls']['hit'], 1)
        task = cocotb.start_soon(
            self._req(self._compose_addr(0xB0, 80, 3), 0, 0xFF, 0,
                      label='tagfull:stalled', exp_stall=STALL_TAG_FULL))
        await self._idle_cycles(6)
        self._score("tagfull: held while the ring is full",
                    int(d.lkup_ready_o.value), 0)
        await self._drive_pt()
        d.rsp_ready_i.value = 1
        rec = await task
        self._score("tagfull: stalled on a full ring", rec['stalls'] >= 2,
                    True)
        self._score("tagfull: hit after a release frees a slot",
                    rec['cls']['hit'], 1)
        await self._wait_releases(r0, self.RSP_DEPTH + 1)
        self.scenarios['stall_tag_full'] = True

    # ------------------------------------------------------------------
    # Task 6: commit pipeline scenarios
    # ------------------------------------------------------------------
    async def _scen_commit_installs_tag(self):
        """commit_installs_tag: the commit installs the tag with the entry's
        install state -- S for an RNSD fill without PassDirty, M when
        PassDirty was received (amber #106), M for a write (RU) fill.  The
        watcher scores the install write itself; a following write's
        classify (upgrade iff S) proves the installed state end-to-end."""
        r0 = self.release_count
        # (a) RNSD read miss, no PassDirty -> installs S
        rd = await self._req(self._compose_addr(0xC0, 90), 0, 0xFF, 0,
                             label='cinstall:rnsd')
        self._score("cinstall: rnsd allocs", rd['cls']['alloc'], 1)
        await self._await_commit(self.entries[-1], label='cinstall:rnsd')
        # a write to the S line is an upgrade (proves S, not M/E)
        wr = await self._req(self._compose_addr(0xC0, 90), 1, 0xFF,
                             0xC0FFEE00C0FFEE00, label='cinstall:rnsd_wr')
        self._score("cinstall: S line upgrades on a write",
                    wr['cls']['upgrade'], 1)
        await self._await_cu_commit(label='cinstall:rnsd_cu')
        # (b) RNSD read miss WITH PassDirty -> installs M (amber #106)
        self.pass_dirty_next = True
        rd2 = await self._req(self._compose_addr(0xC1, 92), 0, 0xFF, 0,
                              label='cinstall:passdirty')
        self._score("cinstall: pd rnsd allocs", rd2['cls']['alloc'], 1)
        await self._await_commit(self.entries[-1], label='cinstall:pd')
        # a write to the M line is a plain write hit (no upgrade)
        wr2 = await self._req(self._compose_addr(0xC1, 92), 1, 0xFF,
                              0xD15EA5ED15EA5E00, label='cinstall:pd_wr')
        self._score("cinstall: PD line is M (plain write hit)",
                    wr2['cls']['hit'], 1)
        # (c) RU write miss -> installs M
        wr3 = await self._req(self._compose_addr(0xC2, 94), 1, 0xFF,
                              0xFEEDFACE12345678, label='cinstall:ru')
        self._score("cinstall: write miss allocs RU", wr3['cls']['alloc'], 1)
        await self._await_commit(self.entries[-1], label='cinstall:ru')
        wr4 = await self._req(self._compose_addr(0xC2, 94, 4), 1, 0xFF,
                              0x0DDC0FFEEBAAC0DE, label='cinstall:ru_wr')
        self._score("cinstall: RU line is M (plain write hit)",
                    wr4['cls']['hit'], 1)
        await self._wait_releases(r0, 6)
        self.scenarios['commit_installs_tag'] = True

    async def _scen_commit_merges_store_data(self):
        """commit_merges_store_data (amber D-4): the committing entry's
        store data merges onto the just-filled beats with byte enables, in
        requester order; a read between two writes to the same beat sees
        the earlier write but NOT the later one (request order pinned by
        the watcher's per-slot golden)."""
        r0 = self.release_count
        tag, set_idx = 0xD0, 100
        w0 = await self._req(self._compose_addr(tag, set_idx, 0), 1, 0x0F,
                             0x1111111111111111, label='d4:wr_alloc')
        self._score("d4: write miss allocs RU", w0['cls']['alloc'], 1)
        w1 = await self._req(self._compose_addr(tag, set_idx, 3), 1, 0xF0,
                             0x2222222222222222, label='d4:wr_merge1')
        self._score("d4: second write merges", w1['cls']['merge'], 1)
        rd = await self._req(self._compose_addr(tag, set_idx, 3), 0, 0xFF,
                             0, label='d4:rd_between')
        self._score("d4: read merges between writes", rd['cls']['merge'], 1)
        w2 = await self._req(self._compose_addr(tag, set_idx, 3), 1, 0x0F,
                             0x3333333333333333, label='d4:wr_merge2')
        self._score("d4: third write merges", w2['cls']['merge'], 1)
        entry = self.entries[-1]
        self._score("d4: four requesters", len(entry['requesters']), 4)
        # a read presented once the fill is done finds the entry committing
        # (the merge list froze at fill_done): it stalls commit_in_progress
        # until the retire, then hits the installed line
        self._ev_pos = len(self.events)
        await self._wait_event('fill_done',
                               pred=lambda p: p['line'] == entry['line'])
        rd2 = await self._req(self._compose_addr(tag, set_idx, 3), 0, 0xFF,
                              0, label='d4:rd_committing',
                              exp_stall=STALL_COMMIT)
        self._score("d4: read stalled on the committing entry",
                    rd2['stalls'] >= 1, True)
        self._score("d4: read hits after the retire", rd2['cls']['hit'], 1)
        await self._await_commit(entry, label='d4:commit')
        await self._wait_releases(r0, 5)
        # the committed line reads back with ALL stores merged
        line = entry['line']
        for b in (0, 3):
            await self._req(self._compose_addr(tag, set_idx, b), 0, 0xFF,
                            0, label=f'd4:readback[{b}]')
        self._score("d4: final line image",
                    bytes(self.array_data[(set_idx, entry['way'])]),
                    bytes(self.arch_data[line]))
        self._score("d4: store bytes landed",
                    self._beat_of(self.array_data[(set_idx, entry['way'])],
                                  3),
                    self._beat_of(self.arch_data[line], 3))
        await self._wait_releases(r0, 7)
        self.scenarios['commit_merges_store_data'] = True

    async def _scen_merge_response_completeness(self):
        """merge_response_completeness (Review Focus 2): allocator + 3
        merged requesters + 1 cross-class waiter -> exactly one response
        per sequence tag, in tag order, at the response port.  The watcher
        pins the deposit stream (order, adjacency, no double deposits); the
        release watcher pins J4 order at the wire."""
        r0 = self.release_count
        tag, set_idx = 0xD4, 102
        recs = []
        for i in range(4):
            rec = await self._req(self._compose_addr(tag, set_idx, i),
                                  0, 0xFF, 0, label=f'mrc:rd[{i}]')
            recs.append(rec)
        self._score("mrc: allocator allocs", recs[0]['cls']['alloc'], 1)
        for i in range(1, 4):
            self._score(f"mrc: rd[{i}] merges", recs[i]['cls']['merge'], 1)
        entry = self.entries[-1]
        exp_tags = [r['tag'] for r in recs]
        self._score("mrc: merge list in tag order",
                    [r['tag'] for r in entry['requesters']], exp_tags)
        # the cross-class waiter: a write behind the RNSD fill
        wdata = 0x5EAF00D5EAF00D00
        wr_task = cocotb.start_soon(
            self._req(self._compose_addr(tag, set_idx), 1, 0xFF, wdata,
                      label='mrc:xclass_wr', exp_stall=STALL_XCLASS))
        await self._idle_cycles(8)
        await self._await_commit(entry, label='mrc:commit')
        rec = await wr_task
        self._score("mrc: waiter proceeds as an upgrade",
                    rec['cls']['upgrade'], 1)
        await self._await_cu_commit(label='mrc:cu_commit')
        # five responses total, released in tag order (watcher-scored)
        await self._wait_releases(r0, 5)
        self.scenarios['merge_response_completeness'] = True

    async def _scen_commit_retires_entry(self):
        """commit_retires_entry: the commit retires the MSHR entry (the
        occupancy gauge returns to 0), frees the victim-way claim (the
        freed entry is the lowest free slot and is reused by the next
        alloc), and the line serves hits afterwards."""
        r0 = self.release_count
        rec = await self._req(self._compose_addr(0xD8, 104), 0, 0xFF, 0,
                              label='retire:miss')
        self._score("retire: allocs", rec['cls']['alloc'], 1)
        idx0 = self.entries[-1]['idx']
        await self._idle_cycles(1)
        self._score("retire: occupancy before commit",
                    int(self.dut.mshr_occupancy_o.value), 1)
        await self._await_commit(self.entries[-1], label='retire:commit')
        await self._idle_cycles(1)
        self._score("retire: occupancy after commit",
                    int(self.dut.mshr_occupancy_o.value), 0)
        # the freed entry is the lowest free slot: the next alloc reuses it
        rec2 = await self._req(self._compose_addr(0xD9, 106), 0, 0xFF, 0,
                               label='retire:realloc')
        self._score("retire: realloc allocs", rec2['cls']['alloc'], 1)
        self._score("retire: freed entry reused",
                    self.entries[-1]['idx'], idx0)
        await self._await_commit(self.entries[-1], label='retire:commit2')
        await self._idle_cycles(1)
        self._score("retire: occupancy back to 0",
                    int(self.dut.mshr_occupancy_o.value), 0)
        # both committed lines serve hits (the claims are gone)
        h1 = await self._req(self._compose_addr(0xD8, 104, 2), 0, 0xFF, 0,
                             label='retire:hit1')
        self._score("retire: line 1 hits", h1['cls']['hit'], 1)
        h2 = await self._req(self._compose_addr(0xD9, 106, 2), 0, 0xFF, 0,
                             label='retire:hit2')
        self._score("retire: line 2 hits", h2['cls']['hit'], 1)
        await self._wait_releases(r0, 4)
        self.scenarios['commit_retires_entry'] = True

    async def _scen_pend_eff_applied_after_install(self):
        """pend_eff_applied_after_install: a snoop hitting an in-flight
        entry records its post-commit effect through the REAL snoop
        service (Task 7) and the commit lands it AFTER the tag install --
        the watcher pins the two-write order; the post-commit classify
        proves the final state.  (With the real path the reference is the
        post-fill state the snoop can resolve: M for an RU fill, S for an
        RNSD fill -- a PassDirty RNSD install is indistinguishable from S
        before fill_done, so the downgrade case uses an RU fill.)"""
        r0 = self.release_count
        saved = self.fill_done_latency
        self.fill_done_latency = 12
        # (a) RU write fill (install M) + mid-fill ReadShared snoop ->
        # DOWNGRADE_S: the commit writes install M, then S.
        wr = await self._req(self._compose_addr(0xE0, 110), 1, 0xFF,
                             0xABCDABCDABCDABCD, label='pend:ru')
        self._score("pend: ru allocs", wr['cls']['alloc'], 1)
        entry = self.entries[-1]
        self._ev_pos = len(self.events)
        await self._wait_event('fill_beat',
                               pred=lambda p: p['line'] == entry['line'])
        await self._snoop(entry['line'], SN_READ_SHARED, 'pend:rs',
                          ref='M', deliver=False)
        self._snoop_eff_model(entry, 'M', SN_READ_SHARED)
        # (b) RNSD read fill (install S) + mid-fill MakeInvalid snoop ->
        # INVALIDATE_I: the commit writes install S, then I.
        rd2 = await self._req(self._compose_addr(0xE1, 112), 0, 0xFF, 0,
                              label='pend:rnsd')
        self._score("pend: rnsd allocs", rd2['cls']['alloc'], 1)
        entry2 = self.entries[-1]
        self._ev_pos = len(self.events)
        await self._wait_event('fill_beat',
                               pred=lambda p: p['line'] == entry2['line'])
        await self._snoop(entry2['line'], SN_MAKE_INVALID, 'pend:mi',
                          ref='S', deliver=False)
        self._snoop_eff_model(entry2, 'S', SN_MAKE_INVALID)
        self.fill_done_latency = saved
        await self._await_commit(entry, label='pend:commit_a')
        # final state S: a write upgrades (the classify proves it)
        wr2 = await self._req(self._compose_addr(0xE0, 110), 1, 0xFF,
                              0xDCBADCBA0DDC0DDC, label='pend:wr_after_s')
        self._score("pend: downgraded line is S (upgrade)",
                    wr2['cls']['upgrade'], 1)
        await self._await_cu_commit(label='pend:cu')
        await self._await_commit(entry2, label='pend:commit_b')
        # final state I: the same line misses again (new alloc)
        rd3 = await self._req(self._compose_addr(0xE1, 112), 0, 0xFF, 0,
                              label='pend:after_i')
        self._score("pend: invalidated line misses again",
                    rd3['cls']['alloc'], 1)
        await self._await_commit(self.entries[-1], label='pend:commit_c')
        await self._wait_releases(r0, 4)
        self.scenarios['pend_eff_applied_after_install'] = True

    # ------------------------------------------------------------------
    # Task 7: snoop path under concurrency
    # ------------------------------------------------------------------
    async def _scen_snoop_hit_pending_entry(self):
        """snoop_hit_pending_entry: a snoop matching an in-flight MSHR
        entry is answered at the entry's post-fill install state (never
        the Invalid row), with CD from the array once every fill beat has
        landed; the effect is recorded in pend_eff.  Also pins the carried
        I-sticks review item: an armed invalidate is NOT overwritten by a
        later downgrade (the commit's pend write must be I)."""
        r0 = self.release_count
        saved = self.fill_done_latency
        self.fill_done_latency = 12   # wide post-beats window for snoop 2
        wdata = 0x6666777788889999
        wr = await self._req(self._compose_addr(0x100, 8), 1, 0xFF, wdata,
                             label='snpe:wr_miss')
        self._score("snpe: write miss allocs RU", wr['cls']['alloc'], 1)
        entry = self.entries[-1]
        line = entry['line']
        # (1) mid-fill: MakeInvalid -- answered at the post-fill M row
        # (the M-row MakeInvalid decode carries no DT); effect INVALIDATE.
        self._ev_pos = len(self.events)
        await self._wait_event('fill_beat', pred=lambda p: p['line'] == line)
        # (0) first, in the same mid-fill window: DVM -- CRRESP 0 and NO
        # effect on the entry (common-ip BUG-003: the reserved-code default
        # would have armed an invalidate; the commit watcher's install-M-
        # then-pend-I order below would also see a stray pend write).
        res = await self._snoop(line, SN_DVM, 'snpe:dvm',
                                ref='M', deliver=False)
        self._score("snpe: dvm crresp 0", res['crresp'], 0)
        self._snoop_eff_model(entry, 'M', SN_DVM)
        self._score("snpe: dvm armed nothing", entry['pend'], None)
        res = await self._snoop(line, SN_MAKE_INVALID, 'snpe:mi',
                                ref='M', deliver=False)
        self._snoop_eff_model(entry, 'M', SN_MAKE_INVALID)
        # NOTE: the two entry['pend'] checks below exercise the TB's mirror
        # model only; the DUT-side I-sticks pin is the commit watcher's
        # tag-write order check (install M, then pend I -- never pend S)
        # scored from the harness taps at the commit below.
        self._score("snpe: mi armed the invalidate", entry['pend'], 'I')
        # (2) all beats landed, fill not done: ReadShared answers at the
        # post-fill M row WITH the fill data (PF_GUARD open); the downgrade
        # effect must NOT overwrite the armed invalidate (I-sticks).
        await self._wait_event('fill_beat',
                               pred=lambda p: p['line'] == line
                               and p['beat'] == self.FILL_BEATS - 1)
        exp_cd = [self._beat_of(entry['fill_line_data'], b)
                  for b in range(self.FILL_BEATS)]
        res = await self._snoop(line, SN_READ_SHARED, 'snpe:rs',
                                ref='M', deliver=True, exp_cd=exp_cd)
        self._snoop_eff_model(entry, 'M', SN_READ_SHARED)
        self._score("snpe: I-sticks (invalidate survives the downgrade)",
                    entry['pend'], 'I')
        self.fill_done_latency = saved
        # the commit watcher scores install M then pend I on the tag port
        await self._await_commit(entry, label='snpe:commit')
        # the invalidated line misses again
        rd = await self._req(self._compose_addr(0x100, 8, 2), 0, 0xFF, 0,
                             label='snpe:after_i')
        self._score("snpe: invalidated line misses again",
                    rd['cls']['alloc'], 1)
        await self._await_commit(self.entries[-1], label='snpe:commit2')
        await self._wait_releases(r0, 2)
        self.scenarios['snoop_hit_pending_entry'] = True

    async def _scen_snoop_pf_guard(self):
        """snoop_pf_guard (Review Focus 4): a snoop matching a pending
        entry presents CD ONLY for beats the fill has landed -- with beats
        outstanding, DataTransfer and PassDirty are suppressed and no beat
        is ever presented; with no beat landed it answers the Invalid row."""
        r0 = self.release_count
        saved = self.fill_done_latency
        self.fill_done_latency = 14
        # (a) RU fill, two beats landed: CleanInvalid -> guarded answer
        # (DT/PD cleared), zero CD beats, the M row's IsShared/WasUnique
        # kept (WasUnique for CleanInvalid since ISSUE-002; never the
        # Invalid row).
        wdata = 0x1212343456567878
        wr = await self._req(self._compose_addr(0x110, 12), 1, 0xFF, wdata,
                             label='pfg:wr_miss')
        self._score("pfg: write miss allocs RU", wr['cls']['alloc'], 1)
        entry = self.entries[-1]
        line = entry['line']
        self._ev_pos = len(self.events)
        await self._wait_event('fill_beat', pred=lambda p: p['line'] == line
                               and p['beat'] == 1)
        res = await self._snoop(line, SN_CLEAN_INVALID, 'pfg:ci',
                                ref='M', deliver=False)
        self._score("pfg: guarded answer carries the post-fill row (IS/WU)",
                    res['crresp'] & (_CRRESP_IS | _CRRESP_WU),
                    _CRRESP_TABLE['M'][SN_CLEAN_INVALID] & (_CRRESP_IS | _CRRESP_WU))
        self._score("pfg: guarded answer drops DT/PD",
                    res['crresp'] & 0b00101, 0)
        self._score("pfg: no CD beat presented", len(res['beats']), 0)
        self._snoop_eff_model(entry, 'M', SN_CLEAN_INVALID)
        # (b) every beat landed: ReadUnique -> the full M-row decode and
        # the fill data beat by beat.
        await self._wait_event('fill_beat',
                               pred=lambda p: p['line'] == line
                               and p['beat'] == self.FILL_BEATS - 1)
        exp_cd = [self._beat_of(entry['fill_line_data'], b)
                  for b in range(self.FILL_BEATS)]
        res = await self._snoop(line, SN_READ_UNIQUE, 'pfg:ru',
                                ref='M', deliver=True, exp_cd=exp_cd)
        self._snoop_eff_model(entry, 'M', SN_READ_UNIQUE)
        self.fill_done_latency = saved
        await self._await_commit(entry, label='pfg:commit')
        # (c) RNSD fill launched with ZERO beats landed: ReadShared
        # answers the Invalid row with no effect -- no beat has landed,
        # so the snoop is ordered before the fill (IHI0022 C6; jet
        # BUG-010 / amber BUG-009), exactly as the pre-AR case.  The wait for the fill's
        # AR handshake makes the case post-AR (the Task-9 pre-AR rule
        # answers a fill whose AR has not been accepted at the Invalid row
        # -- pinned by snoop_pre_ar_entry / snoop_pre_ar_per_entry); the
        # zero-beat post-fill row is this pin.
        rd = await self._req(self._compose_addr(0x111, 14), 0, 0xFF, 0,
                             label='pfg:rd_miss')
        self._score("pfg: read miss allocs RNSD", rd['cls']['alloc'], 1)
        entry2 = self.entries[-1]
        for _ in range(self.REQ_TIMEOUT * 4):
            await self._drive_pt()
            await self._settle()
            if entry2['ar_issued']:
                break
        else:
            raise RuntimeError("pfg: the fill's AR never issued")
        res = await self._snoop(entry2['line'], SN_READ_SHARED, 'pfg:rs0',
                                ref='I', deliver=False)
        self._score("pfg: zero-beat answer is the Invalid row",
                    res['crresp'], _sn_crresp('I', SN_READ_SHARED))
        self._score("pfg: fixed point records no effect",
                    entry2['pend'], None)
        await self._await_commit(entry2, label='pfg:commit2')
        await self._wait_releases(r0, 2)
        self.scenarios['snoop_pf_guard'] = True

    async def _scen_snoop_pre_ar_entry(self):
        """snoop_pre_ar_entry (Task 9, the amber BUG-002 analog): a snoop
        matching an entry whose fill has not been accepted yet (the launch
        held by the stub) is answered at the INVALID row -- no data, and
        NO pend_eff record.  jet has no replay path: on the pair rig the
        fabric holds such a fill's AR until the snooping transaction
        completes, so the fill's data necessarily post-dates the snoop,
        and a recorded invalidate would silently drop a write fill's
        merge at the commit.  The fill then proceeds normally: the commit
        installs M with the write merged."""
        r0 = self.release_count
        saved_accept = self.fill_accept_latency
        self.fill_accept_latency = 12   # hold the launch (pre-AR window)
        wdata = 0x0DDC_0FFE_E010_0000
        wr = await self._req(self._compose_addr(0x120, 18), 1, 0xFF,
                             wdata, label='prear:wr_miss')
        self._score("prear: write miss allocs RU", wr['cls']['alloc'], 1)
        entry = self.entries[-1]
        line = entry['line']
        self._score("prear: fill not yet accepted",
                    entry['fill_accepted'], False)
        # the snoop grant lands while the launch is held: the Invalid row,
        # no data, no effect
        res = await self._snoop(line, SN_READ_UNIQUE, 'prear:ru',
                                ref='I', deliver=False)
        self._score("prear: answered at the Invalid row",
                    res['crresp'], _sn_crresp('I', SN_READ_UNIQUE))
        self._score("prear: no pend_eff recorded", entry['pend'], None)
        # release the launch; the fill completes and installs M with the
        # write merged (a recorded invalidate would have dropped it)
        self.fill_accept_latency = saved_accept
        await self._await_commit(entry, label='prear:commit')
        rd = await self._req(self._compose_addr(0x120, 18), 0, 0xFF, 0,
                             label='prear:rd_back')
        self._score("prear: line hit after the commit (installed, not "
                    "invalidated)", rd['cls']['hit'], 1)
        await self._wait_releases(r0, 2)
        self.scenarios['snoop_pre_ar_entry'] = True

    async def _scen_fill_concurrent_ooo(self):
        """fill_concurrent_ooo (TASK-001 step 2): several fills are in
        flight at once and complete in any order.  Four read misses to
        distinct sets launch back to back -- each accepted the cycle it is
        presented, none held behind an earlier fill's done (the one-deep
        launch register frees at the accept) -- and the burst server, held
        until all four are issued, then serves them in REVERSE order.  The
        DUT must commit them in that completion order (done queue), each
        commit landing its own entry's beats, tag and deposit, and the CPU
        releases still leave in request order (J4)."""
        r0 = self.release_count
        d = self.dut
        K = 4
        saved = (self.fill_accept_latency, self.fill_order,
                 self.fill_burst_hold)
        self.fill_accept_latency = 0
        self.fill_burst_hold = True
        self.fill_order = 'reverse'
        recs = []
        for i in range(K):
            rec = await self._req(self._compose_addr(0x140 + i, 40 + i),
                                  0, 0xFF, 0, label=f'ooo:miss{i}')
            self._score(f"ooo: miss{i} allocs", rec['cls']['alloc'], 1)
            self._score(f"ooo: miss{i} not held behind an earlier fill",
                        rec['stalls'] + rec['yields'], 0)
            recs.append(rec)
        ents = self.entries[-K:]
        # every launch accepted and AR-issued with nothing done
        for _ in range(self.REQ_TIMEOUT):
            await self._drive_pt()
            await self._settle()
            if all(e['ar_issued'] for e in ents):
                break
        else:
            raise RuntimeError("ooo: the fills were never all issued")
        self._score("ooo: all fills in flight together",
                    self._fills_in_flight, K)
        self._score("ooo: nothing done yet",
                    sum(1 for e in ents if e['fill_done']), 0)
        self._score("ooo: occupancy", int(d.mshr_occupancy_o.value), K)
        # release the server: bursts complete last-launched first
        self.fill_burst_hold = False
        for e in ents:
            await self._await_commit(e, label='ooo:commit')
        order = sorted(range(K), key=lambda i: ents[i]['commit_cyc'])
        self._score("ooo: commits follow the completion order (reverse "
                    "of launch)", order, list(reversed(range(K))))
        await self._wait_releases(r0, K)
        for i in range(K):
            hit = await self._req(self._compose_addr(0x140 + i, 40 + i, 3),
                                  0, 0xFF, 0, label=f'ooo:hit{i}')
            self._score(f"ooo: line {i} resident after its commit",
                        hit['cls']['hit'], 1)
        await self._wait_releases(r0, 2 * K)
        (self.fill_accept_latency, self.fill_order,
         self.fill_burst_hold) = saved
        self.scenarios['fill_concurrent_ooo'] = True

    async def _scen_snoop_pre_ar_per_entry(self):
        """snoop_pre_ar_per_entry (TASK-001 step 2): the pre-AR rule is
        per entry.  Two read misses launch; entry A's AR issues, entry B's
        is held in the transport.  A snoop to B's line is answered at the
        Invalid row with no effect (pre-AR).  A's AR has issued but no beat
        has landed (the bursts are held), so a snoop to A's line is also
        answered at the Invalid row with no effect (IHI0022 C6; jet
        BUG-010 / amber BUG-009).  Releasing B's AR lets both fills
        complete and install."""
        r0 = self.release_count
        saved = (self.fill_burst_hold,)
        self.fill_burst_hold = True   # no beats land during the window
        ra = await self._req(self._compose_addr(0x150, 44), 0, 0xFF, 0,
                             label='prear2:missA')
        self._score("prear2: miss A allocs", ra['cls']['alloc'], 1)
        ea = self.entries[-1]
        self.fill_ar_hold.add(self._line_of(self._compose_addr(0x151, 45)))
        rb = await self._req(self._compose_addr(0x151, 45), 0, 0xFF, 0,
                             label='prear2:missB')
        self._score("prear2: miss B allocs", rb['cls']['alloc'], 1)
        eb = self.entries[-1]
        for _ in range(self.REQ_TIMEOUT):
            await self._drive_pt()
            await self._settle()
            if ea['ar_issued'] and eb['fill_accepted']:
                break
        else:
            raise RuntimeError("prear2: A's AR never issued")
        self._score("prear2: B accepted but pre-AR", eb['ar_issued'], False)
        # B: pre-AR -> the Invalid row, no effect
        res = await self._snoop(eb['line'], SN_READ_UNIQUE, 'prear2:ru_B',
                                ref='I', deliver=False)
        self._score("prear2: B answered at the Invalid row",
                    res['crresp'], _sn_crresp('I', SN_READ_UNIQUE))
        self._score("prear2: B records no effect", eb['pend'], None)
        # A: post-AR but no beat landed -> also the Invalid row, no
        # effect (IHI0022 C6; jet BUG-010 / amber BUG-009)
        res = await self._snoop(ea['line'], SN_READ_SHARED, 'prear2:rs_A',
                                ref='I', deliver=False)
        self._score("prear2: A (no beat landed) answered at the Invalid row",
                    res['crresp'], _sn_crresp('I', SN_READ_SHARED))
        self._score("prear2: A records no effect", ea['pend'], None)
        # release B's AR and the bursts; both commit and install
        self.fill_ar_hold.discard(eb['line'])
        self.fill_burst_hold = False
        await self._await_commit(ea, label='prear2:commitA')
        await self._await_commit(eb, label='prear2:commitB')
        await self._wait_releases(r0, 2)
        hb = await self._req(self._compose_addr(0x151, 45, 2), 0, 0xFF, 0,
                             label='prear2:hitB')
        self._score("prear2: B installed (not invalidated)",
                    hb['cls']['hit'], 1)
        await self._wait_releases(r0, 3)
        (self.fill_burst_hold,) = saved
        self.scenarios['snoop_pre_ar_per_entry'] = True

    async def _scen_snoop_snarf_bresp_race(self):
        """snoop_snarf_bresp_race (Review Focus 3): a snoop matching a WB
        entry is answered from the buffer (SINK_WB_ACK semantics) -- even
        in the entry's BRESP cycle: the grant snapshots the line, the CD
        stream serves the snapshot after the entry has retired, and the
        drain still completes the memory update."""
        r0 = self.release_count
        d = self.dut
        set_r = 16
        saved_drain = self.drain_latency
        self.drain_latency = 40   # sampled by the stub at drain_start
        for w in range(self.WAYS):
            await self._install_line(((0x200 + w) << self.SET_BITS) | set_r,
                                     'M')
        vline = ((0x200 + self.WAYS - 1) << self.SET_BITS) | set_r
        vdata = bytes(self.array_data[(set_r, self.WAYS - 1)])
        ra = await self._req(self._compose_addr(0x210, set_r), 0, 0xFF, 0,
                             label='snarf:miss')
        self._score("snarf: miss allocs", ra['cls']['alloc'], 1)
        self._score("snarf: victim dirty (captured)", ra['victim_dirty'],
                    True)
        # wait for the capture to complete (the WB entry validates)
        for _ in range(self.REQ_TIMEOUT * 4):
            await self._drive_pt()
            await self._settle()
            if not int(d.cap_busy_o.value):
                break
        else:
            raise RuntimeError("snarf: capture never completed")
        # the race: present the snoop so its grant cycle IS the entry's
        # BRESP cycle (the drain stub exposes its countdown; the drive
        # point after a settle that observed it at 0 is the BRESP cycle).
        # (An earlier snoop mid-drain would have passed the entry on, and
        # a passed entry answers no further snoop -- jet-prime BUG-002;
        # that case is wbwait (b2).)
        exp_cd = [self._beat_of(vdata, b) for b in range(self.FILL_BEATS)]
        res = await self._snoop(vline, SN_CLEAN_SHARED, 'snarf:bresp',
                                ref='M', deliver=True, exp_cd=exp_cd,
                                sync_drain_cd=True)
        self._score("snarf: grant landed in the BRESP cycle",
                    res['bresp'], 1)
        # the effect is still PRESENTED at the effect slot (a downgrade
        # here) even though the entry retired at the grant's posedge --
        # jet_prime_wb_buffer records only on a current CAM match, so it drops
        # the effect (semantically moot: the drain completed, the fabric
        # took the data; and no other slot can hold this line, so a
        # misapplication is impossible by construction).
        self._score("snarf: bresp-race effect presented (dropped with "
                    "the retired entry)", res['wb_eff'], PEND_DOWNGRADE_S)
        # the drain retired the victim to memory with the original data
        self._score("snarf: the drain completed the memory update",
                    self._line_int(self._mem_line(vline)),
                    self._line_int(vdata))
        await self._await_commit(self.entries[-1], label='snarf:commit')
        await self._wait_releases(r0, 1)
        self.drain_latency = saved_drain
        self.scenarios['snoop_snarf_bresp_race'] = True
        await self._reset_pipeline()

    async def _scen_drain_not_held_off_head(self):
        """drain_not_held_off_head (jet-prime BUG-002, the liveness find):
        two dirty victims, A at the head and B behind it.  A snoop to A is
        granted in A's BRESP cycle, so A retires at the grant and B becomes
        the head while the snoop's CD stream is still running.  The snoop
        is on A's line, not B's: B's drain must start at once, before the
        service ends.  The first fix held it to the end of the service."""
        r0 = self.release_count
        d = self.dut
        saved_drain = self.drain_latency
        self.drain_latency = 40
        victims = []
        for s, tbase in ((20, 0x600), (21, 0x620)):
            for w in range(self.WAYS):
                await self._install_line(((tbase + w) << self.SET_BITS) | s,
                                         'M')
            victims.append(((tbase + self.WAYS - 1) << self.SET_BITS) | s)
        va = victims[0]
        va_data = bytes(self.array_data[(20, self.WAYS - 1)])
        for s, tag in ((20, 0x610), (21, 0x630)):
            r = await self._req(self._compose_addr(tag, s), 0, 0xFF, 0,
                                label=f'offhead:miss{s}')
            self._score(f"offhead: victim dirty (set {s})",
                        r['victim_dirty'], True)
        # both captures complete; A drains (latency 40), B waits behind it
        for _ in range(self.REQ_TIMEOUT * 4):
            await self._drive_pt()
            await self._settle()
            if (not int(d.cap_busy_o.value) and len(self.wb_expect) == 2
                    and int(d.wb_full_o.value)):
                break
        else:
            raise RuntimeError("offhead: both captures never completed")
        self._score("offhead: A is the head", self.wb_expect[0][0], va)
        n_start0 = sum(1 for e in self.events if e[1] == 'drain_start')
        exp_cd = [self._beat_of(va_data, b) for b in range(self.FILL_BEATS)]
        res = await self._snoop(va, SN_CLEAN_SHARED, 'offhead:snarf_a',
                                ref='M', deliver=True, exp_cd=exp_cd,
                                sync_drain_cd=True)
        self._score("offhead: grant landed in A's BRESP cycle",
                    res['bresp'], 1)
        n_start = sum(1 for e in self.events if e[1] == 'drain_start')
        self._score("offhead: B's drain started during the snoop on A",
                    n_start - n_start0, 1)
        for e in self.entries[-2:]:
            await self._await_commit(e, label='offhead:commit')
        for _ in range(self.REQ_TIMEOUT * 4):
            await self._drive_pt()
            await self._settle()
            if len(self.wb_expect) == 0 and not int(d.wb_full_o.value):
                break
        self._score("offhead: both victims drained", len(self.wb_expect), 0)
        await self._wait_releases(r0, 2)
        self.drain_latency = saved_drain
        self.scenarios['drain_not_held_off_head'] = True
        await self._reset_pipeline()

    async def _scen_snoop_priority(self):
        """snoop_priority (J6): a snoop presented with a CPU request
        pending is served first -- the lookup stage holds the CPU request
        (no accept, no stall reason) through the grant, the CD stream, and
        the effect cycle, then accepts it."""
        r0 = self.release_count
        d = self.dut
        line_a = (0x300 << self.SET_BITS) | 24
        line_c = (0x301 << self.SET_BITS) | 26
        await self._install_line(line_a, 'M')
        await self._install_line(line_c, 'M')
        set_c = self._set_of_line(line_c)
        way_c = self._hit_way(set_c, line_c)
        cdata = bytes(self.array_data[(set_c, way_c)])
        # baseline: a lone read hit accepts the presenting cycle
        rec = await self._req(self._compose_addr(0x300, 24, 1), 0, 0xFF, 0,
                              label='prio:baseline')
        self._score("prio: baseline no hold", rec['stalls'] + rec['yields'],
                    0)
        # coincidence: a CPU read hit to A and a ReadShared snoop to C in
        # the same cycle
        await self._drive_pt()
        d.lkup_valid_i.value = 1
        d.lkup_addr_i.value = self._compose_addr(0x300, 24, 2)
        d.lkup_we_i.value = 0
        d.lkup_be_i.value = 0xFF
        d.lkup_wdata_i.value = 0
        self._score("prio: safe for the snoop", int(d.sn_safe_o.value), 1)
        d.sn_want_i.value = 1
        d.sn_req_i.value = 1
        d.sn_addr_i.value = (line_c & self.LINE_MASK) << self.OFFSET_BITS
        d.sn_type_i.value = SN_READ_SHARED
        await self._settle()
        self._score("prio: CPU held at the grant",
                    int(d.lkup_ready_o.value), 0)
        self._score("prio: snoop granted", int(d.sn_ready_o.value), 1)
        self._score("prio: grant-cycle CRRESP (M row, ReadShared)",
                    int(d.sn_crresp_o.value),
                    _sn_crresp('M', SN_READ_SHARED))
        # through the CD stream the CPU request stays held (no accept, no
        # stall reason), beats come from the array on port B
        beats = 0
        for _ in range(64):
            await self._drive_pt()
            d.sn_req_i.value = 0
            d.sn_want_i.value = 0
            d.sn_cdready_i.value = 1
            await self._settle()
            self._score("prio: CPU held during the service",
                        int(d.lkup_ready_o.value), 0)
            self._score("prio: no stall reason during a snoop hold",
                        int(d.lkup_stall_o.value), 0)
            if int(d.sn_cdvalid_o.value):
                self._score(f"prio: cd[{beats}]",
                            int(d.sn_cddata_o.value),
                            self._beat_of(cdata, beats))
                beats += 1
                if int(d.sn_cdlast_o.value):
                    break
        else:
            raise RuntimeError("prio: CD stream never completed")
        self._score("prio: full line served", beats, self.FILL_BEATS)
        # the effect cycle (M -> S tag write) still holds the CPU
        await self._drive_pt()
        d.sn_cdready_i.value = 0
        await self._settle()
        self._score("prio: CPU held through the effect cycle",
                    int(d.lkup_ready_o.value), 0)
        # then the CPU hit is captured (v3: the classify fires a cycle
        # later, the deposit a cycle after that)
        await self._drive_pt()
        await self._settle()
        self._score("prio: CPU accepted after the service",
                    int(d.lkup_ready_o.value), 1)
        # the _accept bookkeeping inline (the snoop touched no CPU state)
        tag = self.next_tag
        self.next_tag = (self.next_tag + 1) % self.RSP_DEPTH
        way_a = self._hit_way(24, line_a)
        exp_data = self._beat_of(self.array_data[(24, way_a)], 2)
        await RisingEdge(d.clk)
        d.lkup_valid_i.value = 0
        # classify cycle
        await self._drive_pt()
        await self._settle()
        self._score("prio: accepted class hit", int(d.lkup_hit_o.value), 1)
        # serve cycle (the v2 pend deposits here)
        await self._drive_pt()
        await self._settle()
        self._score("prio: hit deposit tag", int(d.cpl_tag_o.value), tag)
        self._score("prio: hit deposit data", int(d.cpl_data_o.value),
                    exp_data)
        self._score("prio: no double deposit", tag in self.deposits, False)
        self._record_deposit(tag, exp_data)
        self.lru.update(24, way_a)
        # model: the snoop downgraded C to S
        self.slot_state[(set_c, way_c)] = 'S'
        # and C's downgrade is visible: a write to C now upgrades
        wr = await self._req(self._compose_addr(0x301, 26, 0), 1, 0xFF,
                             0x5A6B7C8D9EAF0011, label='prio:wr_c')
        self._score("prio: downgraded line is S (upgrade)",
                    wr['cls']['upgrade'], 1)
        await self._await_cu_commit(label='prio:cu')
        await self._wait_releases(r0, 3)
        self.scenarios['snoop_priority'] = True

    async def _scen_anti_livelock_window(self):
        """anti_livelock_window (J4/Chinnakonda 10.9): after a CLEAN_UNIQUE
        grant for line L, snoop service is held off EXACTLY until the
        granted write's commit lands (a fixed, small cycle bound -- the
        commit needs the W port for one beat and the tag port for one
        write), then served: the answer is the committed M line with the
        held write merged."""
        r0 = self.release_count
        d = self.dut
        tag, set_idx = 0x400, 32
        line_l = (tag << self.SET_BITS) | set_idx
        # bring L in S (a read miss commit), then a write hit upgrades
        rd = await self._req(self._compose_addr(tag, set_idx), 0, 0xFF, 0,
                             label='alw:rd_miss')
        self._score("alw: read miss allocs", rd['cls']['alloc'], 1)
        await self._await_commit(self.entries[-1], label='alw:rd_commit')
        wdata = 0x0BADF00D12345678
        beat = 5
        wr = await self._req(self._compose_addr(tag, set_idx, beat), 1,
                             0xFF, wdata, label='alw:upgrade')
        self._score("alw: S write upgrades", wr['cls']['upgrade'], 1)
        # sample sn_safe every cycle from here; find the CU grant
        # (fill_done) and measure the hold-off to the commit's landing.
        # self.cyc is a shared drive-point counter (every coroutine
        # increments it), so measure in scenario-loop iterations -- one per
        # cycle -- instead.
        self._ev_pos = len(self.events)
        start = self.cyc
        iters = 0
        cu_done_iter = None
        safe_log = {}
        while True:
            await self._drive_pt()
            await self._settle()
            safe_log[iters] = int(d.sn_safe_o.value)
            while self._ev_pos < len(self.events):
                cyc, kind, p = self.events[self._ev_pos]
                self._ev_pos += 1
                if kind == 'fill_done' and p['cls'] == CLS_CU:
                    cu_done_iter = iters
            if cu_done_iter is not None and int(d.sn_safe_o.value):
                break
            iters += 1
            if self.cyc - start > 1400:
                raise RuntimeError("alw: sn_safe never returned")
        # the hold-off covers the grant cycle and ends with the commit
        self._score("alw: hold-off covers the CU grant cycle",
                    safe_log.get(cu_done_iter), 0)
        holdoff = iters - cu_done_iter
        self._score("alw: hold-off bounded by the commit (<= 6 cycles)",
                    holdoff <= 6, True)
        self._score("alw: hold-off real (the grant is covered)",
                    holdoff >= 2, True)
        await self._await_cu_commit(label='alw:cu_commit')
        # served after the window: the answer is the committed M line with
        # the held write merged (the CU commit's D-4 merge)
        exp_cd = [self._beat_of(self.arch_data[line_l], b)
                  for b in range(self.FILL_BEATS)]
        res = await self._snoop(line_l, SN_READ_UNIQUE, 'alw:ru',
                                ref='M', deliver=True, exp_cd=exp_cd)
        # the invalidate landed: L misses afterwards
        rd2 = await self._req(self._compose_addr(tag, set_idx, 1), 0, 0xFF,
                              0, label='alw:after')
        self._score("alw: invalidated line misses again",
                    rd2['cls']['alloc'], 1)
        await self._await_commit(self.entries[-1], label='alw:commit2')
        await self._wait_releases(r0, 3)
        self.scenarios['anti_livelock_window'] = True

    async def _scen_snoop_never_waits_on_wb_full(self):
        """snoop_never_waits_on_wb_full: snoop acceptance and service never
        gate on WB occupancy or drain state -- with the WB full and the
        drains held, snoops to a resident line (array), to a WB-buffered
        line (snarf), and to an absent line are all granted immediately
        and answered correctly."""
        r0 = self.release_count
        d = self.dut
        saved_drain = self.drain_latency
        self.drain_latency = 100   # drains held through the snoop phase
        # a resident unrelated line (set 52); dirty victims in sets 48/49
        line_u = (0x500 << self.SET_BITS) | 52
        await self._install_line(line_u, 'M')
        for s, tbase in ((48, 0x510), (49, 0x520)):
            for w in range(self.WAYS):
                await self._install_line(
                    ((tbase + w) << self.SET_BITS) | s, 'M')
        va = ((0x510 + self.WAYS - 1) << self.SET_BITS) | 48
        va_data = bytes(self.array_data[(48, self.WAYS - 1)])
        ra = await self._req(self._compose_addr(0x530, 48), 0, 0xFF, 0,
                             label='wbwait:miss_a')
        rb = await self._req(self._compose_addr(0x540, 49), 0, 0xFF, 0,
                             label='wbwait:miss_b')
        self._score("wbwait: both victims dirty",
                    bool(ra['victim_dirty']) and bool(rb['victim_dirty']),
                    True)
        # both captures complete, both fills commit; the drains are held,
        # so the WB fills and stays full
        for e in self.entries[-2:]:
            await self._await_commit(e, label='wbwait:commit')
        for _ in range(self.REQ_TIMEOUT * 4):
            await self._drive_pt()
            await self._settle()
            if int(d.wb_full_o.value) and not int(d.cap_busy_o.value):
                break
        else:
            raise RuntimeError("wbwait: WB never filled")
        # (a) the resident line: granted at once with the WB full
        await self._drive_pt()
        self._score("wbwait: safe with the WB full",
                    int(d.sn_safe_o.value), 1)
        way_u = self._hit_way(52, line_u)
        exp_cd_u = [self._beat_of(self.array_data[(52, way_u)], b)
                    for b in range(self.FILL_BEATS)]
        res = await self._snoop(line_u, SN_READ_SHARED, 'wbwait:resident',
                                ref='M', deliver=True, exp_cd=exp_cd_u)
        self._score("wbwait: still full after the resident snoop",
                    int(d.wb_full_o.value), 1)
        self.slot_state[(52, way_u)] = 'S'   # model: M -> S downgrade
        # (b) the WB head's line: snarfed with the WB full
        exp_cd_a = [self._beat_of(va_data, b) for b in range(self.FILL_BEATS)]
        res = await self._snoop(va, SN_READ_ONCE, 'wbwait:snarf',
                                ref='M', deliver=True, exp_cd=exp_cd_a)
        self._score("wbwait: snarf presented the effect",
                    res['wb_eff'], PEND_INVALIDATE_I)
        # (b2) the same line again: the head's drain had started, so the
        # first snoop passed the entry on -- it still drains, but answers
        # no further snoop (the Invalid row, no data; jet-prime BUG-002)
        res = await self._snoop(va, SN_READ_ONCE, 'wbwait:passed',
                                ref='I', deliver=False)
        self._score("wbwait: a passed entry presents no effect",
                    res['wb_eff'], 0)
        # (c) an absent line: the Invalid row, no CD
        res = await self._snoop((0x5F0 << self.SET_BITS) | 60,
                                SN_READ_UNIQUE, 'wbwait:absent',
                                ref='I', deliver=False)
        self._score("wbwait: WB still full (the snoops never waited)",
                    int(d.wb_full_o.value), 1)
        # release the drains; the stub checks order + payload
        self.drain_latency = 3
        for _ in range(self.REQ_TIMEOUT * 4):
            await self._drive_pt()
            await self._settle()
            if len(self.wb_expect) == 0 and not int(d.wb_full_o.value):
                break
        self._score("wbwait: both victims drained", len(self.wb_expect), 0)
        await self._wait_releases(r0, 2)
        self.drain_latency = saved_drain
        self.scenarios['snoop_never_waits_on_wb_full'] = True
        await self._reset_pipeline()


    async def _scen_snoop_starvation_bound(self):
        """snoop_starvation_bound (J6 fairness -- the formal Task-11 L3
        counterexample made reproducible in sim): under sustained max-rate
        CPU miss traffic the fills complete as fast as the commits retire,
        so the completion queue never empties and sn_safe_o's w_any_done
        term would hold a pending snoop out UNBOUNDEDLY.  The rule under
        test: a WAITING snoop (sn_want_i) throttles new CPU accepts, the
        outstanding fills (<= MSHR_COUNT) drain, and the safe window opens
        -- the wait is bounded by the pipe drain, never by the workload.

        Bound arithmetic (this scenario pins the partner knobs: fill accept
        0, beats 1/cycle, done 0; clean victims, so no capture/CU terms):
          fill_done interval  = 1 (burst AR) + FILL_BEATS (8) + 1 (done)
                                = 10 cycles
          commit length       = 1 (snapshot) + 4 (merge walk: 1 write +
                                3 reads) + 1 (install) + 4 (deposits)
                                + 1 (retire) = 11 cycles
          once the throttle closes, <= MSHR_COUNT (8) fills are
          outstanding: the last fill_done lands <= 8 x 10 = 80 cycles
          out, and the serial commit drain of the remaining queue takes
          <= 8 x 11 = 88 more; the grant follows immediately.
          BOUND = 80 + 88 + 16 (slack) = 184 cycles from want to grant.
        Pre-fix the grant comes only after the traffic stops (~30 fills
        x >= 11 cycles past the priming point), so the scenario fails the
        bound; post-fix the measured wait is ~95-115 cycles.
        """
        r0 = self.release_count
        e0 = len(self.entries)
        d = self.dut
        BOUND = 184
        N_LINES = 32
        base_set, base_tag = 70, 0x600
        saved = (self.fill_accept_latency, self.fill_beat_latency,
                 self.fill_done_latency)
        self.fill_accept_latency = 0
        self.fill_beat_latency = 0
        self.fill_done_latency = 0
        self.deposit_overlap_ok = True

        async def traffic():
            # max-rate miss stream: one write miss (RU alloc) + three read
            # merges per line, every line a fresh set (clean victims)
            for i in range(N_LINES):
                await self._req(self._compose_addr(base_tag + i,
                                                   base_set + i, 0),
                                1, 0xFF, 0xD00D0000 + i,
                                label=f'starv:alloc{i}')
                for b in (1, 2, 3):
                    await self._req(self._compose_addr(base_tag + i,
                                                       base_set + i, b),
                                    0, 0xFF, 0, label=f'starv:merge{i}.{b}')

        tsk = cocotb.start_soon(traffic())
        # prime: raise want only once the completion queue has a permanent
        # backlog -- the second fill_done lands while the first commit is
        # still walking (commit 11 cy > fill interval 10 cy from here on)
        self._ev_pos = len(self.events)
        dones = 0
        while dones < 2:
            await self._drive_pt()
            await self._settle()
            while self._ev_pos < len(self.events):
                _, kind, _p = self.events[self._ev_pos]
                self._ev_pos += 1
                if kind == 'fill_done':
                    dones += 1
        # a pending snoop to an absent line: want held (the ACVALID rule),
        # the transport presents req only in a safe cycle.  Raise want at
        # a DRIVE point (the priming loop exits at a settle): a request
        # coroutine sampling lkup_ready in the raise cycle must already
        # see the throttle, or its accept lands on a posedge the throttle
        # owns and the TB/DUT requester models diverge.
        await self._drive_pt()
        d.sn_want_i.value = 1
        d.sn_addr_i.value = self._compose_addr(0x7E0, 100)
        d.sn_type_i.value = SN_READ_ONCE
        wait = 0
        allocs = 0
        granted = False
        for _ in range(3000):
            d.sn_req_i.value = int(d.sn_safe_o.value)
            await self._settle()
            allocs += int(d.lkup_miss_alloc_o.value)
            if int(d.sn_safe_o.value) and int(d.sn_ready_o.value):
                granted = True
                break
            wait += 1
            await self._drive_pt()
        if not granted:
            raise RuntimeError("starv: snoop never granted (3000 cycles)")
        self.log.info(f"starv: snoop granted after {wait} cycles "
                      f"(bound {BOUND})")
        self._score("starv: grant within the pipe-drain bound",
                    wait <= BOUND, True)
        self._score("starv: no new miss allocs while the snoop pends",
                    allocs, 0)
        # grant-cycle answer: the Invalid row, no data, no CD
        self._score("starv: crresp (absent line, ReadOnce)",
                    int(d.sn_crresp_o.value), 0)
        await self._drive_pt()
        d.sn_req_i.value = 0
        d.sn_want_i.value = 0
        await self._settle()
        await tsk.join()
        for e in self.entries[e0:]:
            await self._await_commit(e, label='starv:commit')
        await self._wait_releases(r0, N_LINES * 4)
        (self.fill_accept_latency, self.fill_beat_latency,
         self.fill_done_latency) = saved
        self.deposit_overlap_ok = False
        self.scenarios['snoop_starvation_bound'] = True
        await self._reset_pipeline()

    # ------------------------------------------------------------------
    # test
    # ------------------------------------------------------------------
    async def _run_all(self):
        await self._scen_hit_read()
        await self._scen_hit_write()
        await self._scen_miss_alloc()
        await self._scen_merge_read_onto_ru()
        await self._scen_stall_cross_class()
        await self._scen_stall_mshr_full()
        await self._scen_stall_wb_full_only_dirty()
        await self._scen_stall_wb_drain_race()
        await self._scen_stall_set_oversubscribed()
        await self._scen_fill_beats_win_wport()
        await self._scen_stall_tag_full()
        await self._scen_commit_installs_tag()
        await self._scen_commit_merges_store_data()
        await self._scen_merge_response_completeness()
        await self._scen_commit_retires_entry()
        await self._scen_pend_eff_applied_after_install()
        await self._scen_snoop_hit_pending_entry()
        await self._scen_snoop_pf_guard()
        await self._scen_snoop_pre_ar_entry()
        await self._scen_snoop_pre_ar_per_entry()
        await self._scen_fill_concurrent_ooo()
        await self._scen_snoop_snarf_bresp_race()
        await self._scen_drain_not_held_off_head()
        await self._scen_snoop_priority()
        await self._scen_anti_livelock_window()
        await self._scen_snoop_never_waits_on_wb_full()
        await self._scen_snoop_starvation_bound()

    async def run(self) -> bool:
        await self._run_all()
        if self.TEST_LEVEL in ('func', 'full'):
            # second pass with perturbed partner-stub latencies (timing
            # robustness: the fill launch hold, the stall release paths,
            # the commit/lookup port arbitration, and the snoop service
            # see different alignments) plus CD backpressure mid-stream
            self.log.info("jet_prime_control: FUNC second pass, perturbed "
                          "fill/drain latencies + CD gap")
            self.fill_accept_latency = 2
            self.fill_beat_latency = 5
            self.fill_done_latency = 6
            self.drain_latency = 8
            self.sn_cd_gap = True
            self.scenarios = {}
            await self._reset_pipeline()
            await self._run_all()
            # third pass: the engine's own alignment (done with the last
            # beat), the memory side completing fills in random order
            # (one read ID per entry, TASK-001 step 2), launches accepted
            # at once -- every scenario under concurrent, out-of-order
            # fills
            self.log.info("jet_prime_control: FUNC third pass, random "
                          "fill completion order + done with the last beat")
            self.fill_accept_latency = 0
            self.fill_beat_latency = 1
            self.fill_done_latency = 0
            self.fill_done_with_last = True
            self.fill_order = 'random'
            self.drain_latency = 6
            self.sn_cd_gap = False
            self.scenarios = {}
            await self._reset_pipeline()
            await self._run_all()
        missing = [k for k, v in self.scenarios.items() if not v]
        self._score("all scenarios ran", len(missing), 0)
        # quiescence: no response record leaks, no WB capture leaks, no
        # uncommitted entries
        self._score("final: no outstanding deposits",
                    len(self.deposits), 0)
        self._score("final: WB empty", len(self.wb_expect), 0)
        self.log.info(f"drain progress: longest off-line wait "
                      f"{self._drain_lag_max} cycles (max "
                      f"{self.DRAIN_LAG_MAX})")
        self._score("final: no uncommitted entries",
                    sum(1 for e in self.entries if not e['committed']), 0)
        return self.mismatches == 0

    def get_test_report(self):
        return {'checks': self.checks, 'mismatches': self.mismatches,
                'direct_serves': self.direct_serves,
                'record_serves': self.record_serves,
                'scenarios': sorted(self.scenarios)}
