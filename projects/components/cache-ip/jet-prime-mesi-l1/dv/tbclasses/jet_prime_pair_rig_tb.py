"""
jet pair rig testbench (Task 9)

Two jet_prime_top caches + the jet_prime_pair_fabric snoopy manager + the house
sdpram_slave_axi4_axi4 shared memory, coherent end-to-end -- the amber
pair rig (amber_pair_rig_tb) re-run with two jets.  The DUT is the rig
harness (dv/tb/jet_prime_pair_rig_tb.sv).  The TB drives BOTH CPU GAXI ports
concurrently and scores coherence against a 2-cache Python lockstep
model.

Model design (the JetCoreTB event-stream machinery, per cache, plus the
fabric layer ported from AmberPairRigTB):
  * Per cache (Side): tags/slot_state/pw (accepted-write overlay),
    MSHR entries (alloc -> launch -> AR -> beats -> done -> commit),
    the WB capture snapshots, the upgrade tracker, the LruModel, and the
    issue-order response queue.  Everything is observation-driven at the
    same events the core TB uses (lookup accept, alloc, snoop grant,
    fill beat, fill_done, launch, tag write, drain, retire, response).
  * jet has no replay path, so the amber killed-pass machinery is
    replaced by the pre-AR rule (jet_prime_control, Task 9): a snoop matching
    an MSHR entry whose fill AR has not been accepted yet answers at the
    Invalid row with no effect and no data.  The pipelined fabric (step 3)
    keeps a same-line loser pre-AR by holding its AR until the winner's
    transaction has RETIRED, so the pre-AR answer is exactly what the
    loser gives; the fabric no longer converts snoops to MakeInvalid.
  * Fabric layer (step 3, the pipelined jet_prime_pair_fabric): coh_req
    pulses enter per-direction request queues; a grant (dbg_grant taps)
    moves the queue head into the live transaction set, keyed by
    (direction, line) -- the fabric's per-line serialization makes that
    key unique.  AC handshakes at a cache are matched to the live
    transaction of the other direction on that line and scored
    (snoop type, address); the snoop resolution is recorded at the peer's
    observed grant (oracle_step on the peer's CURRENT model state) and
    bound to the requester's fill as its data source; CR/CD are scored
    per peer in AC order.  The memory read issued alongside the snoop is
    tracked by slot (its read ID): a DataTransfer resolution must see it
    dropped (or suppressed), never forwarded.  PassDirty resolutions
    absorb the forwarded line into the memory model (the fabric keeps the
    sdpram the point of coherence); WRITE_BACK pulses update the memory
    model from the WB capture snapshot.  The transaction leaves the live
    set at the requester's retire (the coh_done sideband the fabric
    releases its lock on).
  * Memory model: line content initialized identically to the sdpram
    backdoor; audited against the sdpram r_mem at quiescence and per
    drain.

What this suite pins (the pair-rig contract on jets):
  (a) M->remote-fill PassDirty forwarding -- fill data from the peer,
      not the (poisoned) memory; the memory AR is suppressed.
  (b) S->M upgrade invalidates the peer; the peer's later read misses
      and the fabric forwards.
  (c) Dirty eviction WriteBack (WB buffer + l1_drain) visible to the
      memory AND to the peer.
  (d) E->S downgrade on ReadShared (tag-word promotion backdoor).
  (e) Simultaneous same-line misses serialize fairly, both correct --
      with jet's pre-AR answer instead of amber's kill+replay.
  (f) pair_ships_in_the_night -- a pre-BRESP WriteBack meets the peer's
      same-line request: the snoop is answered from the WB buffer
      snapshot (DT+PD), the peer fills from it, the absorption lands.
  (g) Randomized dual-CPU lockstep soak (func/full).
  (h) MonBus present-vs-absent equivalence (USE_MONITOR=0 gate cell).
  (i) Deep pipelined miss streams on BOTH CPUs (eight back-to-back true
      misses each, shared lines then disjoint lines) -- liveness under
      sustained depth at both caches (jet BUG-004's posture; on the
      pipelined fabric also the concurrent-fills path: several memory
      reads outstanding, same-line conflicts serialized per line).

Levels (TEST_LEVEL):
  gate  -- InitWalk + directed (a)-(f) + (i)
  func  -- + RandomDualCpuLockstep (g)
  full  -- + dual-CPU soak

Author: RTL Design Sherpa
Created: 2026-10-29
"""

import os
import random
from collections import deque

import cocotb
from cocotb.triggers import FallingEdge, Timer

from TBClasses.shared.tbbase import TBBase

from CocoTBFramework.components.shared.flex_randomizer import FlexRandomizer
from CocoTBFramework.components.shared.field_config import FieldConfig
from CocoTBFramework.components.gaxi.gaxi_master import GAXIMaster
from CocoTBFramework.components.gaxi.gaxi_slave import GAXISlave
from CocoTBFramework.components.ace.ace_compliance_checker import ACEComplianceChecker
from CocoTBFramework.components.ace.ace_transaction import (
    CRRESP,
    SnoopType,
)

from projects.components.cache_ip.common_ip.dv.golden.l1_fsm_oracle import (
    SNOOP_CODES,
    step as oracle_step,
)
from projects.components.cache_ip.jet_prime_mesi_l1.dv.tbclasses.jet_prime_repl_models import (
    REPL_LRU,
    REPL_NAMES,
    make_repl_model,
)

# jet_prime_fill_class_t (jet_prime_pkg)
JET_CLS_RNSD, JET_CLS_RU, JET_CLS_CU = 0, 1, 2

# jet_prime_control commit FSM states (rtl/fub/jet_prime_control.sv localparams)
C_IDLE, C_MERGE, C_INSTALL, C_PEND, C_DEPOSIT, C_RETIRE = range(6)
C_CU_MERGE, C_CU_INSTALL, C_CU_DEPOSIT = 6, 7, 8
# snoop service FSM
SN_IDLE, SN_DATA, SN_EFFECT = 0, 1, 2
# l1_pkg
AMBER_STATE_I, AMBER_STATE_S, AMBER_STATE_E, AMBER_STATE_M = 0, 1, 2, 3
AMBER_CTRL_ERROR = 0xB
AMBER_CTRL_MISS_VICTIM = 0x5
AMBER_CTRL_MISS_FILL = 0x7    # l1_pkg amber_ctrl_state_t
# jet_prime_control stall reasons
STALL_SET_OVERSUB = 3
STATE_CODE = {'I': 0, 'S': 1, 'E': 2, 'M': 3}
CRRESP_DT = 0
CRRESP_PD = 2
CRRESP_NO_DT_MASK = 0b11000   # PF_GUARD: keep IS|WU, drop DT/PD/Err

# amber_ace_req_t encodings (l1_pkg) -- the coh_req sideband classes
ACE_READ_SHARED, ACE_READ_UNIQUE, ACE_CLEAN_UNIQUE = 0, 1, 2
ACE_MAKE_UNIQUE = 3
ACE_WRITE_BACK = 4
ACE_READ_NOT_SHARED_DIRTY = 6

# fabric ACSNOOP encodings (IHI0022 4-bit, framework SnoopType)
FAB_SNOOP_RS = 0x1   # SnoopType.READ_SHARED
FAB_SNOOP_RU = 0x7   # SnoopType.READ_UNIQUE
FAB_SNOOP_CI = 0x9   # SnoopType.CLEAN_INVALID
FAB_SNOOP_MI = 0xD   # SnoopType.MAKE_INVALID (IHI0022 0b1101; 0xC before BUG-003)
SNOOP_NAME_BY_FAB = {FAB_SNOOP_RS: 'SNOOP_READ_SHARED',
                     FAB_SNOOP_RU: 'SNOOP_READ_UNIQUE',
                     FAB_SNOOP_CI: 'SNOOP_CLEAN_INVALID',
                     FAB_SNOOP_MI: 'SNOOP_MAKE_INVALID'}
# a CleanUnique is snooped CleanInvalid (IHI0022's mapping): a killed
# upgrade granted after the peer took the line Modified makes the peer pass
# it dirty, where MakeInvalid dropped the peer's stores (jet-prime BUG-004)
FAB_SNOOP_BY_TYPE = {ACE_READ_SHARED: FAB_SNOOP_RS,
                     ACE_READ_UNIQUE: FAB_SNOOP_RU,
                     ACE_CLEAN_UNIQUE: FAB_SNOOP_CI,
                     ACE_MAKE_UNIQUE: FAB_SNOOP_MI,
                     ACE_READ_NOT_SHARED_DIRTY: FAB_SNOOP_RS}


# ACE framework mapping for the compliance checker
FRAMEWORK_SNOOPS = {
    'SNOOP_READ_SHARED': SnoopType.READ_SHARED,
    'SNOOP_READ_UNIQUE': SnoopType.READ_UNIQUE,
    'SNOOP_CLEAN_INVALID': SnoopType.CLEAN_INVALID,
    'SNOOP_MAKE_INVALID': SnoopType.MAKE_INVALID,
    'SNOOP_DVM':          SnoopType.DVM_MESSAGE,   # BUG-003: no-op answer
}

NAME_BY_CODE = {code: name for name, code in SNOOP_CODES.items()}


class Side:
    """Golden model of ONE jet cache in the pair (no DUT references).

    Ported from the Task-8 JetCoreTB per-cache machinery: the model is
    observation-driven -- coherence effects land at the same observable
    events the RTL applies them at, so a peer transaction granted at any
    cycle is scored against exactly the resolution the RTL used.
    """

    def __init__(self, idx, tb):
        self.idx = idx
        self.tb = tb
        self.tags = {}           # (set, way) -> line (installed view)
        self.slot_state = {}     # (set, way) -> 'I'/'S'/'E'/'M'
        self.cache_data = {}     # (set, way) -> bytearray (resident
                                 # content: fill source + merges; per-way
                                 # so a stale duplicate tag on a claimed
                                 # victim way cannot be poisoned)
        self.entries = {}        # line -> entry dict (pending fills)
        self.entry_by_idx = {}   # mshr idx -> line
        self.unlaunched = deque()   # alloc order (launch order == alloc)
        self.launch_q = deque()  # fills in flight, launch order ('entry'/'cu')
        self.done_q = deque()    # completed fills, done order (the DUT's done queue)
        self.upgr = {'valid': False, 'line': None, 'set': 0, 'way': 0,
                     'killed': False}
        self.wb = {}             # line -> capture-time content snapshot
        self.wb_order = deque()  # WB drain order (oldest first)
        self.draining = None
        # WB entries that passed their line on with the drain already
        # started (jet-prime BUG-002): they drain, keep the own-lookup
        # stall, and answer no further snoop.  An entry snooped before its
        # drain started is simply gone (no drain).
        self.wb_passed = set()
        self.passed_drains = 0
        self.ended = 0
        self.committing = None
        self.promo = None        # pending E->M promotion tag write
        # victim-way parity model per policy (update-at-alloc for all;
        # hits move the policy state only under LRU -- l1_repl's
        # FIFO/RANDOM branches ignore repl_hit, and the models mirror
        # that)
        self.lru = make_repl_model(tb.REPL_POLICY, tb.SETS, tb.WAYS)
        self.exp_sn_tagwr = deque()
        self.rspq = deque()      # issue-order expected responses
        self.cap_q = deque()     # v3: raw request captured at the interface;
                                 # popped on the classify pulse (r_lk_addr may
                                 # already hold the NEXT request)
        self.pending_slot = None  # the alloc-causing request's slot
        # stats
        self.txns = 0
        self.snoops = 0
        self.launch_waits = []
        self.launch_count = 0
        self.cu_launches = 0
        self.wb_grants = 0
        self.pre_ar_answers = 0
        self.pf_grants = 0
        self.kill_count = 0
        self.pend_installs = 0


class JetPairRigTB(TBBase):
    """Scores the jet pair rig against the 2-cache lockstep model."""

    FULL_TXN = {'gate': 0, 'func': 250, 'full': 2000}
    RSP_TIMEOUT_CYCLES = 8000

    def __init__(self, dut, **kwargs):
        super().__init__(dut)
        self.SEED = self.convert_to_int(os.environ.get('SEED', '12345'))
        _dl = os.environ.get('DBG_LINE')
        self.DBG_LINE = int(_dl, 0) if _dl else None
        self.TEST_LEVEL = os.environ.get('TEST_LEVEL', 'gate').lower()
        random.seed(self.SEED)

        self.SETS = int(os.environ.get('SETS', '128'))
        self.WAYS = int(os.environ.get('WAYS', '4'))
        self.ADDR_WIDTH = 32
        self.LINE_BYTES = int(os.environ.get('LINE_BYTES', '64'))
        self.BUS_WIDTH = int(os.environ.get('BUS_WIDTH', '64'))
        self.REPL_POLICY = int(os.environ.get('REPL_POLICY', '0'))
        self.USE_MONITOR = int(os.environ.get('USE_MONITOR', '1'))
        self.MSHR_COUNT = int(os.environ.get('MSHR_COUNT', '8'))
        self.VICTIM_DEPTH = int(os.environ.get('VICTIM_DEPTH', '2'))
        self.SNOOP_INFLIGHT = int(os.environ.get('SNOOP_INFLIGHT', '2'))
        # hits move the policy state only under LRU (l1_repl's FIFO and
        # RANDOM branches ignore repl_hit; jet fires repl_update at the
        # alloc for every policy)
        self._hit_updates_repl = (self.REPL_POLICY == REPL_LRU)
        self.STRB_W = self.BUS_WIDTH // 8
        self.FILL_BEATS = self.LINE_BYTES // self.STRB_W
        self.SET_BITS = (self.SETS - 1).bit_length()
        self.OFFSET_BITS = (self.LINE_BYTES - 1).bit_length()
        self.SET_MASK = self.SETS - 1
        self.LINE_MASK = (1 << (self.ADDR_WIDTH - self.OFFSET_BITS)) - 1
        self.CPU_REQ_W = self.ADDR_WIDTH + 1 + self.STRB_W + self.BUS_WIDTH

        self.SPAN = min(max(self.SETS * 16, 32 << self.SET_BITS, 64), 4096)
        assert self.SPAN >= (self.WAYS + 10) * self.SETS
        self.MAX_TAG = (self.SPAN >> self.SET_BITS) - 1
        assert self.MAX_TAG >= self.WAYS + 13, "directed tag budget"

        # golden models
        self.sides = [Side(i, self) for i in range(2)]
        self.mem = {}            # memory model: line -> bytearray
        # fabric model: per-direction request queues (the sideband pulses
        # not yet granted), the live transactions keyed by (dir, line),
        # the per-peer snoops accepted and not yet answered (AC order),
        # and the slot -> transaction map for the memory read IDs
        self.ft_queue = [[], []]
        self.ft_live = {}
        self.ft_snq = [[], []]
        self.slot_ft = {}
        self._prev_slot_vld = 0
        self._aw_since = [0, 0]   # cycles each cache's AW has been presented
        self._prev_mar = None
        self.stats = {
            'grants': [0, 0], 'dt_forwards': 0, 'pass_throughs': 0,
            'absorbs': 0, 'mem_ar': 0, 'r_dropped': 0, 'ar_suppressed': 0,
            'wb_bursts': 0, 'upgrades': 0, 'first_grant': [],
            'wb_same_line': 0,
            'max_live': 0,
            # jet BUG-013: stalls of the classify occupant held behind a
            # pending replay
            'replay_win_stalls': 0,
            # jet BUG-014: the observer's MISS (alloc) and FILL_START
            # (launch) views, per event and as shown
            'mon_allocs': 0, 'mon_miss_shown': 0, 'mon_miss_drops': 0,
            'mon_fills': 0, 'mon_fill_shown': 0, 'mon_fill_drops': 0,
        }
        # jet BUG-014 reference model of the coh_core view queues: events
        # in arrival order, popped when shown; the shown view's payload is
        # checked on the following cycle (it reaches its register then)
        self._mon_q = [{'alloc': deque(), 'fill': deque(),
                        'set_chk': None, 'addr_chk': None, 'drops': 0,
                        'prev_state': None}
                       for _ in range(2)]

        # observation
        self.cyc = 0
        self.events = []
        self.rsp_log = [[], []]
        self.send_count = [0, 0]
        self.checks = 0
        self.mismatches = 0
        self.scenarios = {}
        # CleanUnique snoops answered with data: the killed-upgrade corner
        # (jet-prime BUG-004) -- CleanInvalid makes a Modified peer pass the
        # line dirty where MakeInvalid dropped its stores
        self.cu_dt_count = 0
        self._ace_seq = [0, 0]
        self._cd_seq = [0, 0]
        self._cd_started = [False, False]
        self._cd_beats = [0, 0]
        self.ace_checkers = [ACEComplianceChecker(log=self.log),
                             ACEComplianceChecker(log=self.log)]
        self._mon_pkts = [0, 0]

        # directed-scenario tag allocator (tags map inside the pre-filled span)
        self._tag_next = 0

        self.log.info(f"JetPairRigTB sets={self.SETS} ways={self.WAYS} "
                      f"line={self.LINE_BYTES} bus={self.BUS_WIDTH} "
                      f"mshr={self.MSHR_COUNT} victim={self.VICTIM_DEPTH} "
                      f"repl={REPL_NAMES[self.REPL_POLICY]} "
                      f"monitor={self.USE_MONITOR} "
                      f"level={self.TEST_LEVEL} seed={self.SEED}")

    # ------------------------------------------------------------------
    # helpers
    # ------------------------------------------------------------------
    def _dbg(self, line, msg):
        if self.DBG_LINE is not None and line == self.DBG_LINE:
            self.log.info(f"DBG cyc={self.cyc} line={line:#x}: {msg}")

    def _score(self, what, got, exp):
        self.checks += 1
        if got != exp:
            self.mismatches += 1
            if self.mismatches <= 40:
                self.log.error(f"CHECK FAIL: {what}: got {got!r} "
                               f"expected {exp!r}")

    def _scenario(self, name):
        self.scenarios[name] = {'checks': self.checks,
                                'mismatches': self.mismatches}

    def _line_of(self, addr):
        return (addr >> self.OFFSET_BITS) & self.LINE_MASK

    def _base_of(self, line):
        return (line & self.LINE_MASK) << self.OFFSET_BITS

    def _set_of_line(self, line):
        return line & self.SET_MASK

    def _compose_addr(self, tag, set_idx, beat=0):
        line = (tag << (self.SET_BITS + self.OFFSET_BITS)) \
            | ((set_idx & self.SET_MASK) << self.OFFSET_BITS)
        return line \
            | ((beat & (self.FILL_BEATS - 1)) << (self.STRB_W.bit_length() - 1))

    def _dtag(self):
        self._tag_next += 1
        if self._tag_next > self.MAX_TAG:
            raise RuntimeError("directed scenario tag budget exhausted")
        return self._tag_next

    def _default_line(self, line):
        return bytearray(((line + 0x11 * i) & 0xFF)
                         for i in range(self.LINE_BYTES))

    def _mem_line(self, line):
        return bytes(self.mem[line])

    # ------------------------------------------------------------------
    # the memory below the fabric, behind the bus: one line at a time.
    # The sdpram is the point of coherence here; a rig that puts a cache
    # below the fabric (basalt) overrides these two so every backdoor read
    # and write sees memory as the bus would.
    # ------------------------------------------------------------------
    def _mem_peek_line(self, line):
        mem_words = self.dut.u_mem.u_core.r_mem
        base_word = (self._base_of(line) >> (self.STRB_W.bit_length() - 1))
        got = bytearray()
        for b in range(self.FILL_BEATS):
            got += int(mem_words[base_word + b].value).to_bytes(
                self.STRB_W, 'little')
        return bytes(got)

    def _mem_poke_line(self, line, data):
        mem_words = self.dut.u_mem.u_core.r_mem
        base_word = (self._base_of(line) >> (self.STRB_W.bit_length() - 1))
        for b in range(self.FILL_BEATS):
            mem_words[base_word + b].value = self._beat_of_line(data, b)

    def _beat_of_line(self, line_data, beat):
        lo = beat * self.STRB_W
        return int.from_bytes(bytes(line_data[lo:lo + self.STRB_W]), 'little')

    def _hit_way(self, side, set_idx, line):
        # skip ways claimed by a live MSHR entry: the RTL suppresses those
        # hits via w_hit_claimed (the doomed victim's stale tag), and the
        # model must mirror that suppression or it sees a resident copy that
        # the RTL does not serve.
        for w in range(self.WAYS):
            if (side.tags.get((set_idx, w)) == line
                    and side.slot_state.get((set_idx, w), 'I') != 'I'
                    and not self._claimed(side, set_idx, w)):
                return w
        return None

    def _installed_state(self, side, line):
        s = self._set_of_line(line)
        for w in range(self.WAYS):
            if (side.tags.get((s, w)) == line
                    and side.slot_state.get((s, w), 'I') != 'I'
                    and not self._claimed(side, s, w)):
                return side.slot_state[(s, w)]
        return 'I'

    def _tag_snapshot_from_rtl(self, uc, set_idx):
        """Read the RTL's captured tag snapshot (r_lk_tagstate) at the
        classify cycle.  v3: this is exactly the view the RTL used for the
        classify, so it is immune to the model's manual tag-tracking drift."""
        tags = {}
        state = {}
        raw = int(uc.r_lk_tagstate.value)
        tsw = self.ADDR_WIDTH - self.SET_BITS - self.OFFSET_BITS + 3
        for w in range(self.WAYS):
            tw = (raw >> (w * tsw)) & ((1 << tsw) - 1)
            tag = tw >> 3
            st = tw & 0x7
            line = (tag << self.SET_BITS) | set_idx
            tags[w] = line if st in (AMBER_STATE_S, AMBER_STATE_E,
                                     AMBER_STATE_M) else None
            state[w] = {AMBER_STATE_I: 'I', AMBER_STATE_S: 'S',
                        AMBER_STATE_E: 'E', AMBER_STATE_M: 'M'}.get(st, 'I')
        return {'tags': tags, 'state': state}

    def _hit_way_from_snapshot(self, side, set_idx, line, snap):
        # Combine the captured tag snapshot with the CURRENT claim state:
        # the RTL's w_hit_claimed is evaluated at classify time from the
        # live claim scoreboard, not from the snapshot.
        for w in range(self.WAYS):
            if (snap['tags'].get(w) == line
                    and snap['state'].get(w, 'I') != 'I'
                    and not self._claimed(side, set_idx, w)):
                return w
        return None

    def _way_content(self, side, set_idx, way, line=None):
        """Content of one physical way.  Tracked independently of the memory
        model so that a stale duplicate tag on a claimed victim way cannot
        be poisoned by writes that hit the live copy."""
        if line is None:
            line = side.tags.get((set_idx, way))
        if (set_idx, way) in side.cache_data:
            return bytes(side.cache_data[(set_idx, way)])
        if line is not None:
            return self._mem_line(line)
        return bytes(self.LINE_BYTES)

    def _content_line(self, side, line):
        """Content of the (unclaimed) resident way holding `line`."""
        set_idx = self._set_of_line(line)
        way = self._hit_way(side, set_idx, line)
        if way is None:
            return self._mem_line(line)
        return self._way_content(side, set_idx, way, line)

    def _content(self, side, line):
        """Legacy line-keyed content accessor (directed scenarios).
        Delegates to the claim-aware per-way lookup."""
        return self._content_line(side, line)

    def _merge_into_way(self, side, set_idx, way, beat, be, wdata):
        """Merge a CPU write into the content of a specific physical way,
        seeding from the memory model on first touch."""
        if (set_idx, way) not in side.cache_data:
            line = side.tags.get((set_idx, way))
            side.cache_data[(set_idx, way)] = bytearray(
                self._mem_line(line) if line is not None
                else self.LINE_BYTES)
        self._merge_into(side.cache_data[(set_idx, way)], beat, be, wdata)

    def _merge_into(self, data, beat, be, wdata):
        lo = beat * self.STRB_W
        for i in range(self.STRB_W):
            if be & (1 << i):
                data[lo + i] = (wdata >> (8 * i)) & 0xFF

    def _claimed(self, side, set_idx, way):
        """A live MSHR entry claims (set, way): a tag hit there is the
        doomed victim's stale tag (the Invalid row, amber's rule).  The
        claim stays live from the alloc until the commit's retire clears
        the tag; a fill_done entry has not yet installed its tag."""
        for e in side.entries.values():
            if e['set'] == set_idx and e['way'] == way:
                return True
        return False

    def _jet(self, c):
        return getattr(self.dut, f'u_jet{c}')

    async def _negedge_settled(self):
        await FallingEdge(self.dut.clk)
        await Timer(100, units='ps')

    # ------------------------------------------------------------------
    # setup: clocks, BFMs, memory backdoor, reset
    # ------------------------------------------------------------------
    async def setup_clocks_and_reset(self, period_ns=10):
        await self.start_clock('clk', freq=period_ns, units='ns')
        d = self.dut

        req_fields = FieldConfig.from_dict(
            field_dict={'data': {'bits': self.CPU_REQ_W, 'default': 0}},
            lsb_first=True)
        rsp_fields = FieldConfig.from_dict(
            field_dict={'data': {'bits': self.BUS_WIDTH, 'default': 0}},
            lsb_first=True)

        zero_delay = FlexRandomizer({'valid_delay': ([(0, 0)], [1])})
        soak_delay = FlexRandomizer(
            {'valid_delay': ([(0, 0), (1, 3), (4, 10)], [6, 3, 1])})

        self.masters = []
        self.slaves = []
        for c in range(2):
            m = GAXIMaster(
                dut=d, title=f'cpu{c}_req', prefix='',
                clock=d.clk, field_config=req_fields,
                timeout_cycles=self.RSP_TIMEOUT_CYCLES,
                mode='skid', bus_name=f'cpu{c}_req_wr', pkt_prefix='',
                multi_sig=False,
                randomizer=soak_delay if self.TEST_LEVEL == 'full'
                else zero_delay,
                log=self.log)
            s = GAXISlave(
                dut=d, title=f'cpu{c}_rsp', prefix='',
                clock=d.clk, field_config=rsp_fields,
                timeout_cycles=self.RSP_TIMEOUT_CYCLES,
                mode='skid', bus_name=f'cpu{c}_rsp_rd', pkt_prefix='',
                multi_sig=False,
                randomizer=FlexRandomizer({'ready_delay': ([(0, 0)], [1])}),
                log=self.log)
            s.add_callback(self._on_rsp_factory(c))
            s.set_ready_policy('always')
            self.masters.append(m)
            self.slaves.append(s)

        # memory model + sdpram backdoor share the same initial content
        for line in range(self.SPAN):
            self.mem[line] = self._default_line(line)
        for line in range(self.SPAN):
            self._mem_poke_line(line, self.mem[line])

        d.mon0_ready.value = 1
        d.mon1_ready.value = 1

        await self.assert_reset()
        cocotb.start_soon(self._monitor())
        await self.wait_clocks('clk', 3)
        await self.deassert_reset()

    def _on_rsp_factory(self, c):
        def _on_rsp(packet):
            data = int(getattr(packet, 'fields', {}).get('data', 0))
            self.rsp_log[c].append((self.cyc, data))
        return _on_rsp

    async def assert_reset(self):
        self.dut.rst_n.value = 0

    async def deassert_reset(self):
        self.dut.rst_n.value = 1

    # ------------------------------------------------------------------
    # monitor: per-cycle observation of both caches + the fabric.
    # Per-cache event order mirrors JetCoreTB (allocs are visible to a
    # same-cycle snoop grant -- the alloc-first rule; the snoop resolution
    # sees the AR state BEFORE this cycle's handshake -- the pre-AR rule).
    # ------------------------------------------------------------------
    def _check_wb_order(self):
        """Two write-backs to one line are taken in presentation order
        (jet-prime BUG-002: a drain whose snoop passed the line on after
        its AW went out must land before the new owner's write-back).
        Scored at the cache ports, independent of the fabric."""
        d = self.dut
        v = [int(d.m0_awvalid.value), int(d.m1_awvalid.value)]
        r = [int(d.m0_awready.value), int(d.m1_awready.value)]
        same = (v[0] and v[1]
                and self._line_of(int(d.m0_awaddr.value))
                == self._line_of(int(d.m1_awaddr.value)))
        if same and self._aw_since[0] == 0 or same and self._aw_since[1] == 0:
            self.stats['wb_same_line'] += 1
        for c in range(2):
            if v[c] and r[c] and same:
                self._score(f"write-back order: cache{c}'s AW to line "
                            f"{self._line_of(int(getattr(d, f'm{c}_awaddr').value)):#x} "
                            f"taken while cache{1 - c}'s, presented earlier, "
                            f"waits", self._aw_since[1 - c] > self._aw_since[c],
                            False)
        for c in range(2):
            self._aw_since[c] = self._aw_since[c] + 1 if (v[c] and not r[c]) \
                else 0

    async def _monitor(self):
        d = self.dut
        while True:
            await FallingEdge(d.clk)
            await Timer(100, units='ps')
            self.cyc += 1
            self._check_wb_order()

            for c in range(2):
                a = self._jet(c)
                uc = a.u_coh.u_control
                side = self.sides[c]

                # 0. coh sideband (the fabric request/WB pulse)
                if int(a.coh_req_valid.value):
                    self._on_coh_req(c, int(a.coh_req_addr.value),
                                     int(a.coh_req_type.value))

                # 1. lookup-stage classify (v3: the class pulses fire one
                #    cycle after the interface capture; the request fields
                #    come from the cap_q populated at the prior accept).
                if int(uc.lkup_hit_o.value) or int(uc.lkup_merge_o.value) \
                        or int(uc.lkup_miss_alloc_o.value) \
                        or int(uc.lkup_upgrade_o.value):
                    self._mon_accept(c, uc)

                # 2. MSHR alloc (before the snoop resolution: alloc-first)
                if int(uc.mshr_alloc_o.value) and int(uc.mshr_alloc_gnt_i.value):
                    self._mon_alloc(c, uc)

                # 2b. jet BUG-013: the monitor's view of the killed-upgrade
                #     replay, and the stall reason while one is pending
                self._mon_replay_obs(c, a, uc)

                # 1b. capture the raw request at the interface accept; push
                #     AFTER the classify so a same-cycle capture does not
                #     overtake the already-queued request being classified.
                if int(uc.lkup_valid_i.value) and int(uc.lkup_ready_o.value):
                    side.cap_q.append({
                        'addr': int(uc.lkup_addr_i.value),
                        'we': int(uc.lkup_we_i.value),
                        'be': int(uc.lkup_be_i.value),
                        'wdata': int(uc.lkup_wdata_i.value),
                    })

                # 3. snoop grant: oracle resolution in the RTL's match order
                if int(a.u_fab.u_snoop.ctrl_snoop_req.value) \
                        and int(uc.sn_ready_o.value):
                    self._mon_snoop_grant(c, a, uc)

                # 4. fill beats (register at the cycle's end -- a grant
                #    sees only prior beats, PF_GUARD)
                if int(uc.fill_beat_valid_i.value):
                    self._mon_fill_beat(c, a, uc)

                # 5. fill_done: the named entry (or the CU) completes
                if int(uc.fill_done_i.value):
                    self._mon_fill_done(c, uc)

                # 6. fill launch accept: the windowed property + the
                #    engine's outstanding-AR identity
                if int(uc.fill_start_o.value) and int(uc.fill_accept_i.value):
                    self._mon_launch(c, uc)

                # 7. tag writes: attribution by the commit/snoop FSM taps
                if int(uc.tag_a_wr_en_o.value):
                    self._mon_tag_wr(c, uc, int(a.init_busy.value))

                # 8. drains: the mem model update at the start pulse, the
                #    payload audit at done
                if int(uc.drain_start_o.value):
                    self._mon_drain_start(c, a)
                if int(uc.drain_done_i.value):
                    self._mon_drain_done(c)

                # 9. entry retire
                if int(uc.mshr_retire_o.value):
                    self._mon_retire(c, uc)

                # 10. AR handshake observation (AFTER the snoop grant: a
                #     grant in the AR-handshake cycle still sees pre-AR)
                if int(getattr(d, f'm{c}_arvalid').value) \
                        and int(getattr(d, f'm{c}_arready').value):
                    self._mon_ar_accept(c, int(getattr(d, f'm{c}_arid').value))

                # 11. ACE channel observation (compliance + fabric scoring)
                self._on_ace_channels(c)

                # 12. response release: pop the issue-order head (J4)
                if int(getattr(d, f'cpu{c}_rsp_rd_valid').value) \
                        and int(getattr(d, f'cpu{c}_rsp_rd_ready').value):
                    self._mon_response(c)

                # 13. MonBus packet counting (present-vs-absent only)
                if int(getattr(d, f'mon{c}_valid').value) \
                        and int(getattr(d, f'mon{c}_ready').value):
                    self._mon_pkts[c] += 1

            # slot release: the fabric is done with the transaction (before
            # the grant: the freed slot may be re-allocated this very cycle)
            slot_vld = int(d.u_fabric.dbg_slot_vld.value)
            freed = self._prev_slot_vld & ~slot_vld
            for sl in list(self.slot_ft):
                if (freed >> sl) & 1:
                    self._on_slot_free(sl)
            self._prev_slot_vld = slot_vld

            # fabric grant: the direction's queue head becomes a live
            # transaction (after the caches: a live pulse may be granted
            # the cycle it arrives, and its coh_req handler must run first)
            if int(d.u_fabric.dbg_grant.value):
                self._on_fab_grant(int(d.u_fabric.dbg_grant_dir.value),
                                   int(d.u_fabric.dbg_grant_addr.value),
                                   int(d.u_fabric.dbg_grant_slot.value))

            # memory-side AR / R observation: the read ID is the slot.
            # A presented AR is an AXI obligation: it holds, unchanged,
            # until the memory takes it (the fabric formal's ap_mar_stable;
            # the first fabric re-pointed a stalled AR at a lower slot whose
            # AC had just been accepted) -- and the cycle it was first
            # presented decides whether a DataTransfer verdict may still
            # suppress it
            mar_vld = int(d.u_fabric.mem_arvalid.value)
            mar_rdy = int(d.u_fabric.mem_arready.value)
            mar_id = int(d.u_fabric.mem_arid.value)
            mar_addr = int(d.u_fabric.mem_araddr.value)
            if self._prev_mar is not None and self._prev_mar[0] \
                    and not self._prev_mar[1]:
                self._score("fabric: a stalled memory AR holds (valid, id, "
                            "addr)", (mar_vld, mar_id, mar_addr),
                            (1, self._prev_mar[2], self._prev_mar[3]))
            self._prev_mar = (mar_vld, mar_rdy, mar_id, mar_addr)
            if mar_vld:
                ft = self.slot_ft.get(mar_id)
                if ft is not None and 'mar_pres' not in ft:
                    ft['mar_pres'] = self.cyc
            if mar_vld and mar_rdy:
                self.stats['mem_ar'] += 1
                self.events.append((self.cyc, 'mem_ar',
                                    int(d.u_fabric.mem_araddr.value)))
                self._on_mem_ar(int(d.u_fabric.mem_arid.value),
                                int(d.u_fabric.mem_araddr.value))
            if int(d.u_fabric.mem_rvalid.value) \
                    and int(d.u_fabric.mem_rready.value):
                self._on_mem_r(int(d.u_fabric.mem_rid.value),
                               int(d.u_fabric.mem_rlast.value))

    # ------------------------------------------------------------------
    # per-cache monitor handlers
    # ------------------------------------------------------------------
    def _mon_accept(self, c, uc):
        """Classify-cycle accept handling (v3: pops the request captured at
        the interface accept, because r_lk_addr may already hold the NEXT
        request when the classify pulse fires)."""
        side = self.sides[c]
        if not side.cap_q:
            self._score(f"accept{c}: classify pulse with empty cap_q", 1, 0)
            rq = {'addr': 0, 'we': 0, 'be': 0, 'wdata': 0}
        else:
            rq = side.cap_q.popleft()
        addr = rq['addr']
        we = rq['we']
        be = rq['be']
        wdata = rq['wdata']
        line = self._line_of(addr)
        beat = (addr >> (self.STRB_W.bit_length() - 1)) & (self.FILL_BEATS - 1)
        set_idx = self._set_of_line(line)
        # v3: use the RTL's own captured tag snapshot; the model's manual
        # tag tracking can run one cycle ahead of the array.
        snap = self._tag_snapshot_from_rtl(uc, set_idx)
        rsp = {'line': line, 'we': we, 'exp': None, 'ready': False}
        self._dbg(line, f"accept c{c} we={we} beat={beat} be={be:#x} "
                  f"wdata={wdata:#x} hit={int(uc.lkup_hit_o.value)} "
                  f"upg={int(uc.lkup_upgrade_o.value)} "
                  f"merge={int(uc.lkup_merge_o.value)} "
                  f"alloc={int(uc.lkup_miss_alloc_o.value)}")
        side.rspq.append(rsp)
        side.txns += 1

        if int(uc.lkup_hit_o.value):
            # hit: the data is captured at the accept
            way = self._hit_way_from_snapshot(side, set_idx, line, snap)
            if we:
                rsp['exp'] = wdata
                rsp['ready'] = True
                if self._hit_updates_repl and int(uc.repl_hit_o.value):
                    side.lru.update(set_idx, int(uc.repl_hit_way_o.value))
                st = snap['state'].get(way, 'I') \
                    if way is not None else 'I'
                if st == 'E':
                    # the E->M promotion tag write lands this cycle
                    side.promo = (line, set_idx, way)
                # the write merges into the specific way that served the hit
                self._merge_into_way(side, set_idx, way, beat, be, wdata)
            else:
                rsp['exp'] = self._beat_of_line(
                    self._way_content(side, set_idx, way, line), beat)
                rsp['ready'] = True
                if self._hit_updates_repl and int(uc.repl_hit_o.value):
                    side.lru.update(set_idx, int(uc.repl_hit_way_o.value))
        elif int(uc.lkup_upgrade_o.value):
            # S->M upgrade: the write is held in the tracker (it merges
            # only at the CU commit); the response echoes
            upgr_way = self._hit_way_from_snapshot(side, set_idx, line, snap)
            side.upgr = {'valid': True, 'line': line, 'set': set_idx,
                         'way': upgr_way,
                         'beat': beat, 'be': be, 'wdata': wdata,
                         'killed': False, 'replay': False, 'rsp': rsp}
            rsp['exp'] = wdata
            rsp['ready'] = True
            if self._hit_updates_repl and int(uc.repl_hit_o.value):
                side.lru.update(set_idx, int(uc.repl_hit_way_o.value))
        elif int(uc.lkup_merge_o.value):
            # a join onto an in-flight fill: the slot rides to the commit
            e = side.entries[line]
            slot = {'we': we, 'beat': beat, 'be': be, 'wdata': wdata,
                    'rsp': rsp}
            e['slots'].append(slot)
            if we:
                rsp['exp'] = wdata
                rsp['ready'] = True
        elif int(uc.lkup_miss_alloc_o.value):
            # the alloc handler (next step, same cycle) creates the entry;
            # a write's response echoes its data (released at the commit
            # deposit, known now)
            if we:
                rsp['exp'] = wdata
                rsp['ready'] = True
            side.pending_slot = {'we': we, 'beat': beat, 'be': be,
                                 'wdata': wdata, 'rsp': rsp}
        else:
            self._score(f"accept{c}: unclassified accept "
                        f"(line={line:#x})", 1, 0)

    def _mon_views(self, c, co):
        """jet BUG-014: every alloc (lookup miss or killed-upgrade replay)
        is shown as a MISS_VICTIM entry and every fill launch as a
        MISS_FILL entry, in arrival order, with the MISS packet's set and
        the FILL_START address of the event shown.  A new event arriving
        while the RTL's view queue is full and nothing is shown is a drop."""
        q = self._mon_q[c]
        if q['set_chk'] is not None:
            self._score(f"mon{c}: MISS set of the shown alloc",
                        int(co.r_mon_miss_set.value), q['set_chk'])
            q['set_chk'] = None
        if q['addr_chk'] is not None:
            self._score(f"mon{c}: FILL_START addr of the shown launch",
                        int(co.r_mt_fill_addr.value), q['addr_chk'])
            q['addr_chk'] = None
        for kind, name, ev, cnt, full, show, val in (
                ('alloc', 'miss', co.w_mon_alloc, co.r_mon_aq_cnt,
                 co.w_mon_aq_full, co.w_show_alloc, co.ctrl_mshr_alloc_set),
                ('fill', 'fill', co.w_fill_accept, co.r_mon_fq_cnt,
                 co.w_mon_fq_full, co.w_show_fill, co.ctrl_fill_addr)):
            # the RTL queue holds exactly the model's unshown events
            self._score(f"mon{c}: {kind} views queued",
                        int(cnt.value), len(q[kind]))
            shown = int(show.value)
            if int(ev.value):
                self.stats[f'mon_{kind}s'] += 1
                if int(full.value) and not shown:
                    self.stats[f'mon_{name}_drops'] += 1
                    q['drops'] += 1
                else:
                    q[kind].append(int(val.value))
            if shown:
                self._score(f"mon{c}: {kind} view shown with one pending",
                            len(q[kind]) > 0, True)
                # a shown view is a state ENTRY (l1_monlite emits only on
                # entry): this cycle shows it, the previous cycle did not
                st = AMBER_CTRL_MISS_VICTIM if kind == 'alloc' \
                    else AMBER_CTRL_MISS_FILL
                self._score(f"mon{c}: {kind} view is a state entry",
                            (int(co.mon_state.value) == st,
                             q['prev_state'] != st), (True, True))
                if q[kind]:
                    self.stats[f'mon_{name}_shown'] += 1
                    q['set_chk' if kind == 'alloc' else 'addr_chk'] = \
                        q[kind].popleft()
            peak = f'mon_{name}_q_peak'
            self.stats[peak] = max(self.stats.get(peak, 0), len(q[kind]))
        q['prev_state'] = int(co.mon_state.value)

    def _mon_replay_obs(self, c, a, uc):
        self._mon_views(c, a.u_coh)
        # L1: while a replay is pending the MSHR's set probe carries the
        # tracker's set.  The occupant may report SET_OVERSUB only for its
        # own set: its victim way blocked/claimed, or the same set as the
        # tracker (then the probe IS its own).
        if not (int(uc.r_upgr_replay.value) and int(uc.r_lk_valid.value)
                and int(uc.r_sn_state.value) == 0
                and int(uc.lkup_stall_o.value)):
            return
        self.stats['replay_win_stalls'] += 1
        if int(uc.lkup_stall_reason_o.value) != STALL_SET_OVERSUB:
            return
        occ_set = self._set_of_line(self._line_of(int(uc.r_lk_addr.value)))
        own = (int(uc.w_upgr_victim_block.value)
               or int(uc.w_victim_claimed.value)
               or (occ_set == int(uc.r_upgr_set.value)
                   and int(uc.mshr_set_full_i.value)))
        self._score(f"replay-window stall{c}: SET_OVERSUB is the occupant's "
                    f"own set (occ set {occ_set}, tracker set "
                    f"{int(uc.r_upgr_set.value)})", bool(own), True)

    def _mon_alloc(self, c, uc):
        side = self.sides[c]
        line = int(uc.mshr_alloc_line_o.value) & self.LINE_MASK
        set_idx = int(uc.mshr_alloc_set_o.value)
        cls = int(uc.mshr_alloc_cls_o.value)
        way = int(uc.mshr_alloc_victim_way_o.value)
        wb_valid = int(uc.mshr_alloc_wb_valid_o.value)
        idx = int(uc.mshr_alloc_idx_i.value)

        u = side.upgr
        if u.get('replay') and u['line'] == line:
            # BUG-007 killed-upgrade replay: a ReadUnique allocated from
            # the tracker into the upgrade's own (Invalid) way -- no
            # victim, no repl update; the held store is slot 0
            self._score(f"replay alloc{c} way line={line:#x}", way, u['way'])
            slot = {'we': 1, 'beat': u['beat'], 'be': u['be'],
                    'wdata': u['wdata'], 'rsp': u['rsp']}
            side.upgr = {'valid': False, 'line': None, 'set': 0, 'way': 0,
                         'killed': False}
            e = {'line': line, 'set': set_idx, 'cls': cls, 'way': way,
                 'idx': idx, 'pend': None, 'beats': set(), 'done': False,
                 'ar': False, 'src': None, 'slots': [slot],
                 'alloc_cyc': self.cyc, 'launch_cyc': None}
            side.entries[line] = e
            side.entry_by_idx[idx] = line
            side.unlaunched.append(e)
            return

        # victim-way parity with the repl engine, then the update-at-alloc
        self._score(f"alloc{c} victim way line={line:#x}", way,
                    side.lru.victim(set_idx))
        side.lru.update(set_idx, way)

        # the victim leaves the cache domain now (dirty: into the WB
        # buffer with a content snapshot; clean: silently).  The
        # BUG-001/002 pre-install-valid guard: only a VALID slot's line is
        # genuinely evicted.
        vline = side.tags.get((set_idx, way))
        vstate = side.slot_state.get((set_idx, way), 'I')
        if vline is not None and vstate != 'I' and vline != line:
            self._score(f"alloc{c} wb_valid line={line:#x}", wb_valid,
                        1 if vstate == 'M' else 0)
            self._dbg(vline, f"evict c{c} state={vstate} (alloc of "
                      f"{line:#x})")
            if vstate == 'M':
                side.wb[vline] = self._way_content(side, set_idx, way, vline)
                self._dbg(vline, f"wb capture c{c} "
                          f"{bytes(side.wb[vline]).hex()}")
                side.wb_order.append(vline)
            side.cache_data.pop((set_idx, way), None)

        slot = side.pending_slot
        side.pending_slot = None
        if slot is None:
            self._score(f"alloc{c}: no pending requester slot", 1, 0)
            slot = {'we': 0, 'beat': 0, 'be': 0, 'wdata': 0, 'rsp': None}
        e = {'line': line, 'set': set_idx, 'cls': cls, 'way': way,
             'idx': idx, 'pend': None, 'beats': set(), 'done': False,
             'ar': False, 'src': None, 'slots': [slot],
             'alloc_cyc': self.cyc, 'launch_cyc': None}
        side.entries[line] = e
        side.entry_by_idx[idx] = line
        side.unlaunched.append(e)

    def _mon_snoop_grant(self, c, a, uc):
        """A fabric snoop is granted inside cache c: resolve it against the
        model in the RTL's match order (WB snarf > MSHR pending fill --
        with the Task-9 pre-AR rule -- > in-flight upgrade > array), score
        the grant-cycle CRRESP, and record the resolution on the live
        fabric transaction of the OTHER direction on this line (the
        fabric's per-line serialization makes it unique)."""
        side = self.sides[c]
        addr = int(uc.sn_addr_i.value)
        line = self._line_of(addr)
        name = NAME_BY_CODE[int(uc.sn_type_i.value)]
        got_crresp = int(uc.sn_crresp_o.value)
        side.snoops += 1

        cd = None
        pre_ar = False
        if line in side.wb and line not in side.wb_passed:
            # WB snarf: answered at M from the capture snapshot.  Every
            # snoop changes a Modified line, so the entry passes the line
            # on (DT + PassDirty, or MakeInvalid): it ends here -- unless
            # its drain has started, when it drains (the AW cannot be
            # withdrawn) and answers no further snoop (jet-prime BUG-002)
            res = oracle_step('M', name)
            side.wb_grants += 1
            if (res.crresp >> CRRESP_DT) & 1:
                cd = side.wb[line]
            if side.draining == line:
                side.wb_passed.add(line)
            else:
                del side.wb[line]
                side.wb_order.remove(line)
                side.ended += 1
                self._dbg(line, f"wb entry ended c{c} (no drain)")
        elif line in side.entries:
            e = side.entries[line]
            if not e['ar'] or not e['beats']:
                # (no beat landed is the same case: ordered first by
                # IHI0022 C6 -- jet ISSUE-004 / jet-prime BUG-007)
                # the Task-9 pre-AR rule: the fill's AR has not been
                # accepted (it is unlaunched, or the fabric itself holds
                # it) -- the fill's data necessarily post-dates this
                # snoop, so the answer is the Invalid row with no effect
                # and no data.  jet needs no replay: the entry's own
                # fabric transaction re-resolves at its grant.
                res = oracle_step('I', name)
                pre_ar = True
                side.pre_ar_answers += 1
            else:
                # post-AR pending fill (unreachable on the serial pair
                # fabric -- the fill's beats only flow during its own
                # transaction -- but modeled for lockstep completeness)
                side.pf_grants += 1
                if e['cls'] == JET_CLS_RU:
                    res = oracle_step('IM', name, pending=e['pend'])
                else:
                    st = 'IS_I' if e['pend'] == 'I' else 'IS'
                    res = oracle_step(st, name, fill='S',
                                      pending=None if e['pend'] == 'I'
                                      else e['pend'])
                crresp = res.crresp
                if len(e['beats']) < self.FILL_BEATS:
                    crresp &= CRRESP_NO_DT_MASK
                if e['pend'] != 'I':
                    if res.next_state == 'IS_I':
                        e['pend'] = 'I'
                    else:
                        e['pend'] = res.pending
                res = res._replace(crresp=crresp)
                if (crresp >> CRRESP_DT) & 1:
                    cd = e['src']
        elif (side.upgr['valid'] and line == side.upgr['line']
              and not side.upgr['killed']):
            # (a killed upgrade's line was invalidated by the snoop
            # that killed it: a later snoop resolves on the array, I)
            # the in-flight upgrade's line: legitimately resident S until
            # the CU commit lands; the effect writes the tag (array hit)
            res = oracle_step('S', name)
            if res.next_state != 'S':
                side.exp_sn_tagwr.append({
                    'line': line, 'set': side.upgr['set'],
                    'way': side.upgr['way'], 'next': res.next_state})
                if res.next_state == 'I':
                    side.upgr['killed'] = True
                    side.kill_count += 1
        else:
            set_idx = self._set_of_line(line)
            way = self._hit_way(side, set_idx, line)
            ref = 'I'
            if way is not None and not self._claimed(side, set_idx, way):
                ref = side.slot_state.get((set_idx, way), 'I')
            res = oracle_step(ref, name)
            if (res.crresp >> CRRESP_DT) & 1:
                cd = self._way_content(side, set_idx, way, line) \
                    if way is not None else self._mem_line(line)
            if ref != 'I' and res.next_state != ref:
                side.exp_sn_tagwr.append({
                    'line': line, 'set': set_idx, 'way': way,
                    'next': res.next_state})

        self._dbg(line, f"snoop grant c{c} {name} wb={line in side.wb} "
                  f"crresp got={got_crresp:#x} exp={res.crresp:#x} "
                  f"cd={bytes(cd).hex() if cd is not None else None}")
        self._score(f"snoop{c} {name} line={line:#x} crresp (grant)",
                    got_crresp, res.crresp)

        # the fabric transaction's actual resolution: the live transaction
        # of the other direction on this line (the granting cache IS its
        # peer)
        ft = self.ft_live.get((1 - c, line))
        if ft is None:
            self._score(f"snoop{c} line={line:#x}: no live fabric "
                        f"transaction of the peer on this line", 1, 0)
            return
        if ft['resolution'] is not None:
            self._score(f"ft{ft['cyc']}: snooped twice", 1, 0)
        ft['resolution'] = res.crresp
        if ft['type'] == ACE_CLEAN_UNIQUE and (res.crresp >> CRRESP_DT) & 1:
            self.cu_dt_count += 1
        if (res.crresp >> CRRESP_DT) & 1:
            ft['data_actual'] = cd
            if (res.crresp >> CRRESP_PD) & 1:
                # PassDirty: the fabric absorbs the forwarded line into
                # the shared memory (the point of coherence); the line
                # stays resident (downgrade) or leaves (invalidate) --
                # its content is now in memory either way
                self.mem[line] = bytearray(cd)
                self.stats['absorbs'] += 1
        else:
            ft['data_actual'] = self._mem_line(line)
        # bind the data source to the requester's entry (the fill beats
        # are scored against it; with the AR alongside the snoop the
        # memory beats may already be in flight -- the fabric holds them
        # until this verdict, so none reaches the requester before it)
        req_side = self.sides[ft['dir']]
        e = req_side.entries.get(ft['line'])
        if e is not None:
            e['src'] = ft['data_actual']

    def _mon_fill_beat(self, c, a, uc):
        side = self.sides[c]
        idx = int(uc.fill_beat_idx_i.value)
        num = int(uc.fill_beat_num_i.value)
        line = side.entry_by_idx.get(idx)
        if line is None:
            self._score(f"fill beat{c} on an unknown entry", idx, None)
            return
        e = side.entries[line]
        e['beats'].add(num)
        got = int(a.u_coh.u_fill.fill_beat_data_o.value)
        self._score(f"fill beat{c} set line={line:#x} b{num}",
                    int(a.u_coh.u_fill.fill_beat_set_o.value), e['set'])
        self._score(f"fill beat{c} way line={line:#x} b{num}",
                    int(a.u_coh.u_fill.fill_beat_way_o.value), e['way'])
        if e['src'] is None:
            self._score(f"fill beat{c} line={line:#x} b{num}: no data "
                        f"source bound (fabric resolution missing)", 1, 0)
        else:
            self._score(f"fill beat{c} data line={line:#x} b{num}",
                        got, self._beat_of_line(e['src'], num))

    def _launch_item(self, side, idx):
        """The in-flight launch of MSHR entry idx on this side (None for
        the CU slot or an entry with no launch outstanding)."""
        for item in side.launch_q:
            if item['kind'] == 'entry' and item['e']['idx'] == idx:
                return item
        return None

    def _mon_fill_done(self, c, uc):
        side = self.sides[c]
        idx = int(uc.fill_done_idx_i.value)
        cls = int(uc.fill_done_cls_i.value)
        # the named launch completes (one read ID per entry: any order)
        # and joins the done queue the commit pipeline consumes in order
        if cls == JET_CLS_CU:
            for item in side.launch_q:
                if item['kind'] == 'cu':
                    side.launch_q.remove(item)
                    item['done'] = True
                    side.done_q.append(item)
                    return
            self._score(f"CU fill_done{c} with no CU launch in flight", 1, 0)
            return
        item = self._launch_item(side, idx)
        if item is None:
            self._score(f"fill_done{c} for an entry with no launch in "
                        f"flight", idx, None)
            return
        self._dbg(item['e'].get('line', -1), f"fill done c{c} idx={idx} "
                  f"cls={cls} src={bytes(item['e']['src']).hex() if item['e'].get('src') is not None else None}")
        self._score(f"fill_done{c} entry {idx} class", cls, item['e']['cls'])
        self._score(f"fill_done{c} entry {idx} after every beat",
                    len(item['e']['beats']), self.FILL_BEATS)
        side.launch_q.remove(item)
        item['done'] = True
        item['e']['done'] = True
        side.done_q.append(item)

    def _mon_launch(self, c, uc):
        side = self.sides[c]
        cls = int(uc.fill_cls_o.value)
        if cls != JET_CLS_CU:
            if not side.unlaunched:
                self._score(f"fill launch{c} with no pending alloc",
                            cls, None)
                return
            e = side.unlaunched.popleft()
            e['launch_cyc'] = self.cyc
            side.launch_waits.append(self.cyc - e['alloc_cyc'])
            side.launch_count += 1
            side.launch_q.append({'kind': 'entry', 'e': e, 'done': False})
        else:
            side.cu_launches += 1
            side.launch_q.append({'kind': 'cu', 'done': False})

    def _mon_tag_wr(self, c, uc, init):
        side = self.sides[c]
        way_oh = int(uc.tag_a_wr_way_onehot_o.value)
        way = way_oh.bit_length() - 1
        set_idx = int(uc.tag_a_wr_set_o.value)
        ts = int(uc.tag_a_wr_tag_state_o.value)
        tag, state = ts >> 3, ts & 0x7
        line = ((tag << self.SET_BITS) | set_idx) & self.LINE_MASK
        cmt = int(uc.r_cmt_state.value)
        sn = int(uc.r_sn_state.value)

        if init:
            return   # the D-3 walk: every slot to I (model starts there)
        if cmt == C_INSTALL:
            # the fill commit's install write
            head = side.done_q[0] if side.done_q else None
            if head is None or head['kind'] != 'entry':
                self._score(f"C_INSTALL{c} with no entry at the commit "
                            f"head", 1, 0)
                return
            self._score(f"commit{c} head is done", head['done'], True)
            e = head['e']
            # no PassDirty reaches a jet fill on this fabric (the cache-
            # side RRESP is plain AXI4 2'b00): RNSD installs S, RU M
            exp_state = (AMBER_STATE_S if e['cls'] == JET_CLS_RNSD
                         else AMBER_STATE_M)
            self._score(f"install{c} tag line={e['line']:#x}", line,
                        e['line'])
            self._score(f"install{c} set line={e['line']:#x}", set_idx,
                        e['set'])
            self._score(f"install{c} way line={e['line']:#x}", way,
                        e['way'])
            self._score(f"install{c} state line={e['line']:#x}", state,
                        exp_state)
            # the eviction accounting happened at the ALLOC (the victim
            # leaves the cache domain then; cache_data popped there).
            # The slot's tag/state cannot change between the alloc and
            # this install (a snoop hit on the claimed way is the
            # stale-tag Invalid row, no effect) -- nothing to account
            # here, and re-popping by the slot's stale tag would clobber
            # the resident content of a line RE-INCARNATED (re-filled)
            # in the alloc->commit window (the Task-12 drain-payload
            # find in the core TB).
            side.tags[(e['set'], e['way'])] = e['line']
            side.slot_state[(e['set'], e['way'])] = (
                'S' if exp_state == AMBER_STATE_S else 'M')
            # the fill's requester responses: read slots capture their
            # beat at their own position (a read observes exactly the
            # merges that precede it); write slots echo
            if e['src'] is None:
                self._score(f"commit{c} line={e['line']:#x}: no data "
                            f"source bound (fabric resolution missing)",
                            1, 0)
                e['src'] = self._mem_line(e['line'])
            data = bytearray(e['src'])
            for slot in e['slots']:
                if slot['we']:
                    self._merge_into(data, slot['beat'], slot['be'],
                                     slot['wdata'])
                else:
                    rsp = slot['rsp']
                    rsp['exp'] = self._beat_of_line(data, slot['beat'])
                    rsp['ready'] = True
            # the merged content is now the resident content of the
            # install way
            side.cache_data[(e['set'], e['way'])] = data
            # consume the fabric transaction this fill rode on
            self._take_ft(c, e['line'])
            side.committing = e
        elif cmt == C_PEND:
            # the deferred snoop effect after the install.  On this
            # fabric a pending fill is only ever snooped pre-AR (no
            # effect), so C_PEND should not fire -- if it does, model it
            # (lockstep) and count it.
            side.pend_installs += 1
            e = side.committing
            if e is None:
                self._score(f"C_PEND{c} with no committing entry", 1, 0)
                return
            exp = 'I' if e['pend'] == 'I' else 'S'
            self._score(f"pend effect{c} line={e['line']:#x}", state,
                        STATE_CODE[exp])
            side.slot_state[(e['set'], e['way'])] = exp
            if exp == 'I':
                # the killed fill: merged write data never lands
                side.cache_data.pop((e['set'], e['way']), None)
        elif cmt == C_CU_INSTALL:
            u = side.upgr
            if not u['valid']:
                self._score(f"CU install{c} with no in-flight upgrade",
                            1, 0)
                return
            exp = AMBER_STATE_I if u['killed'] else AMBER_STATE_M
            self._score(f"CU install{c} tag line={u['line']:#x}", line,
                        u['line'])
            self._score(f"CU install{c} way line={u['line']:#x}", way,
                        u['way'])
            # the Task-8 killed-upgrade pin: demote to I, never
            # resurrect M
            self._score(f"CU install{c} state line={u['line']:#x} "
                        f"(killed={u['killed']})", state, exp)
            # jet BUG-013 L2: the TRANSITION payload's old state is the
            # line's state before this write -- I once a snoop killed it
            mon_old = int(self._jet(c).u_coh.mon_state_old.value)
            self._score(f"CU install{c} monitor old state line="
                        f"{u['line']:#x} (killed={u['killed']})", mon_old,
                        AMBER_STATE_I if u['killed'] else AMBER_STATE_S)
            side.slot_state[(u['set'], way)] = 'I' if u['killed'] else 'M'
            if u['killed']:
                # BUG-007: the killed CU acknowledges nothing; the held
                # store is reissued as a ReadUnique allocated from the
                # tracker into its own way (_mon_alloc picks it up)
                side.cache_data.pop((u['set'], way), None)
            else:
                # the held write merged at the CU commit
                if (u['set'], way) not in side.cache_data:
                    side.cache_data[(u['set'], way)] = bytearray(
                        self._mem_line(u['line']))
                self._merge_into(side.cache_data[(u['set'], way)],
                                 u['beat'], u['be'], u['wdata'])
            if u['killed']:
                side.upgr = dict(u, replay=True)
            else:
                side.upgr = {'valid': False, 'line': None, 'set': 0,
                             'way': 0, 'killed': False}
            if side.done_q and side.done_q[0]['kind'] == 'cu':
                side.done_q.popleft()
            else:
                self._score(f"CU install{c} but the commit head is not "
                            f"CU", 1, 0)
            # the upgrade completes at the deposit that follows this
            # install: the fabric's lock on the line drops there
            self._on_ft_retire(c, u['line'])
        elif sn == SN_EFFECT:
            # the deferred snoop effect on an array hit
            if not side.exp_sn_tagwr:
                self._score(f"unanticipated snoop-effect tag write{c}",
                            1, 0)
                return
            exp = side.exp_sn_tagwr.popleft()
            self._score(f"snoop effect{c} line={exp['line']:#x}", line,
                        exp['line'])
            self._score(f"snoop effect{c} way line={exp['line']:#x}",
                        way, exp['way'])
            self._score(f"snoop effect{c} state line={exp['line']:#x}",
                        state, STATE_CODE[exp['next']])
            side.slot_state[(exp['set'], way)] = exp['next']
            if exp['next'] == 'I':
                # an invalidation without a forward (e.g. MakeInvalid on
                # S, or CleanInvalid on a clean line) drops the
                # resident content; a forwarded line's content moved to
                # the memory model at the resolution
                side.cache_data.pop((exp['set'], way), None)
        elif side.promo is not None:
            # the E->M promotion at a write hit
            pline, pset, pway = side.promo
            side.promo = None
            self._score(f"promotion{c} line={pline:#x}", line, pline)
            self._score(f"promotion{c} way", way, pway)
            self._score(f"promotion{c} state", state, AMBER_STATE_M)
            side.slot_state[(pset, pway)] = 'M'
        else:
            self._score(f"unattributed tag write{c} "
                        f"(line={line:#x} state={state})", 1, 0)

    def _mon_drain_start(self, c, a):
        side = self.sides[c]
        if not side.wb_order:
            self._score(f"drain_start{c} with empty WB model", 1, 0)
            return
        side.draining = side.wb_order[0]
        line = side.draining
        # an entry that passed its line on before its drain started never
        # drains (the model removed it at the snoop)
        self._score(f"drain{c} addr is the oldest WB line",
                    int(a.u_coh.u_wb.drain_addr_o.value), self._base_of(line))
        # the write-back carries the capture-time snapshot to the shared
        # memory (the model's launch-time view; the DUT's W beats land
        # before the BRESP, and no pass-through read of the line can
        # interpose -- the RAW guard and the WB snarf cover both sides)
        self.mem[line] = bytearray(side.wb[line])
        self._dbg(line, f"drain start c{c} {bytes(side.wb[line]).hex()}")
        self.stats['wb_bursts'] += 1
        self.events.append((self.cyc, 'wb', c, line))

    def _mon_drain_done(self, c):
        side = self.sides[c]
        if side.draining is None:
            self._score(f"drain_done{c} with no drain in flight", 1, 0)
            return
        line = side.draining
        # the W beats landed in the sdpram before the BRESP that produced
        # this drain_done: the writeback payload round-trips through the
        # real write path
        got = self._mem_peek_line(line)
        self._dbg(line, f"drain done c{c} mem={bytes(got).hex()}")
        self._score(f"drain{c} payload line={line:#x}", bytes(got),
                    bytes(side.wb[line]))
        if line in side.wb_passed:
            side.passed_drains += 1
            side.wb_passed.discard(line)
        del side.wb[line]
        side.wb_order.popleft()
        side.draining = None

    def _mon_retire(self, c, uc):
        side = self.sides[c]
        idx = int(uc.mshr_retire_idx_o.value)
        line = side.entry_by_idx.pop(idx, None)
        if line is None:
            self._score(f"retire{c} of an unknown entry", idx, None)
        else:
            side.entries.pop(line, None)
        if not side.done_q or side.done_q[0]['kind'] != 'entry':
            self._score(f"retire{c} while the commit head is not an "
                        f"entry", 1, 0)
        else:
            e = side.done_q.popleft()['e']
            self._score(f"retire{c} matches the commit head", line,
                        e['line'])
        side.committing = None
        # the fabric's per-line lock drops on this retire (coh_done)
        if line is not None:
            self._on_ft_retire(c, line)

    def _mon_ar_accept(self, c, arid):
        """An AR was accepted (by the fabric): ARID names the entry, which
        is no longer pre-AR.  The CU slot (MSHR_COUNT) names no entry."""
        side = self.sides[c]
        if arid >= self.MSHR_COUNT:
            return
        item = self._launch_item(side, arid)
        if item is None:
            self._score(f"AR{c} for an entry with no launch in flight",
                        arid, None)
            return
        self._score(f"AR{c} for entry {arid} already accepted",
                    item['e']['ar'], False)
        item['e']['ar'] = True

    def _mon_response(self, c):
        side = self.sides[c]
        got = int(getattr(self.dut, f'cpu{c}_rsp_rd_data').value)
        if not side.rspq:
            self._score(f"unsolicited response{c}", got, None)
            return
        req = side.rspq.popleft()
        if not req['ready']:
            self._score(f"response{c} line={req['line']:#x} released "
                        f"before its commit assigned the expectation",
                        1, 0)
            return
        self._score(f"rsp{c} data line={req['line']:#x} we={req['we']}",
                    got, req['exp'])

    # ------------------------------------------------------------------
    # fabric model: coh_req pulse -> queue; grant -> transaction
    # ------------------------------------------------------------------
    def _on_coh_req(self, c, addr, req_type):
        line = self._line_of(addr)
        if req_type == ACE_WRITE_BACK:
            return   # the drain handler updates the memory model
        ctx = {'cyc': self.cyc, 'dir': c, 'line': line, 'type': req_type,
               'resolution': None, 'data_actual': None}
        self.ft_queue[c].append(ctx)
        self.events.append((self.cyc, 'coh_req', c, ctx))
        if req_type == ACE_CLEAN_UNIQUE:
            self.stats['upgrades'] += 1

    def _on_fab_grant(self, g, addr, slot):
        """The direction's queue head becomes a live transaction in the
        fabric's table slot (a live pulse may be granted the cycle it
        arrives; the per-cache handlers ran first, so it is at the queue
        head either way).  The line must not be live already -- the
        per-line rule -- and the grant is in request order."""
        line = self._line_of(addr)
        if not self.ft_queue[g]:
            self._score("fabric grant without a pending coh_req", g, None)
            return
        ft = self.ft_queue[g].pop(0)
        self._score(f"ft{ft['cyc']}: granted in request order (line)",
                    line, ft['line'])
        self._score(f"ft{ft['cyc']}: no live transaction on the line",
                    (g, line) in self.ft_live
                    or (1 - g, line) in self.ft_live, False)
        ft.update({'slot': slot, 'grant_cyc': self.cyc, 'ac_done': False,
                   'cr_done': False, 'mem_ar': False, 'mem_done': False,
                   'rack': False, 'cd_beats': 0})
        self.ft_live[(g, line)] = ft
        self._dbg(line, f"fabric grant dir={g} slot={slot} "
                  f"type={ft.get('type', ft.get('req_type'))}")
        self._score(f"ft{ft['cyc']}: slot {slot} free at the grant",
                    slot in self.slot_ft, False)
        self.slot_ft[slot] = ft
        self.stats['grants'][g] += 1
        self.stats['max_live'] = max(self.stats['max_live'],
                                     len(self.ft_live))
        if len(self.stats['first_grant']) == 0 or \
                self.stats['first_grant'][-1] != g:
            self.stats['first_grant'].append(g)

    def _on_mem_ar(self, arid, addr):
        ft = self.slot_ft.get(arid)
        if ft is None:
            self._score(f"memory AR with an unknown slot id {arid}", 1, 0)
            return
        self._score(f"ft{ft['cyc']}: memory AR line", self._line_of(addr),
                    ft['line'])
        self._score(f"ft{ft['cyc']}: memory AR once", ft['mem_ar'], False)
        self._score(f"ft{ft['cyc']}: no memory read for an upgrade",
                    ft['type'] == ACE_CLEAN_UNIQUE, False)
        self._score(f"ft{ft['cyc']}: memory AR only after the AC was "
                    f"accepted", ft['ac_done'], True)
        # an AR presented at or before the DT verdict's cycle is held and
        # issues (its beats are dropped); one first presented after it
        # would be a suppressed read issued anyway
        if ft['cr_done'] and ft['resolution'] is not None \
                and (ft['resolution'] >> CRRESP_DT) & 1 \
                and ft.get('mar_pres', self.cyc) > ft.get('cr_cyc', -1):
            self._score(f"ft{ft['cyc']}: memory AR first presented after "
                        f"a DataTransfer verdict", 1, 0)
        ft['mem_ar'] = True

    def _on_mem_r(self, rid, last):
        ft = self.slot_ft.get(rid)
        if ft is None:
            self._score(f"memory R beat with an unknown slot id {rid}", 1, 0)
            return
        # a beat is consumed only once the verdict is in
        self._score(f"ft{ft['cyc']}: memory beat consumed after the "
                    f"verdict", ft['cr_done'], True)
        if last:
            ft['mem_done'] = True
            if ft['resolution'] is not None \
                    and (ft['resolution'] >> CRRESP_DT) & 1:
                self.stats['r_dropped'] += 1

    def _on_slot_free(self, slot):
        ft = self.slot_ft.pop(slot)
        if ft['resolution'] is None:
            self._score(f"ft{ft['cyc']}: slot freed without a snoop "
                        f"verdict", 1, 0)
            return
        dt = (ft['resolution'] >> CRRESP_DT) & 1
        self._score(f"ft{ft['cyc']}: slot freed after the retire",
                    ft['rack'], True)
        if ft['type'] != ACE_CLEAN_UNIQUE:
            if dt:
                self._score(f"ft{ft['cyc']}: DataTransfer fill's memory "
                            f"read dropped or suppressed",
                            ft['mem_ar'] == ft['mem_done'], True)
                if not ft['mem_ar']:
                    self.stats['ar_suppressed'] += 1
                self.stats['dt_forwards'] += 1
            else:
                self._score(f"ft{ft['cyc']}: pass-through read completed",
                            (ft['mem_ar'], ft['mem_done']), (True, True))
                self.stats['pass_throughs'] += 1

    def _on_ft_retire(self, c, line):
        ft = self.ft_live.pop((c, line), None)
        if ft is None:
            self._score(f"retire{c} line={line:#x}: no live fabric "
                        f"transaction", 1, 0)
            return
        ft['rack'] = True
        self._score(f"ft{ft['cyc']}: retired after the snoop verdict",
                    ft['resolution'] is not None, True)

    def _take_ft(self, c, line):
        """jet has no killed passes, so a commit discards nothing of the
        fabric's; the transaction leaves the live set at the retire."""
        return None

    def _on_ace_channels(self, c):
        """Observe the fabric<->cache c ACE responder channels: AC
        handshakes (score the fabric's kill decision + snoop type against
        the queue model), CD beats, CR handshakes (score CRRESP + beat
        count against the recorded resolution), and feed the per-cache
        compliance checker (the onyx D7 subset: CR only after CDLAST,
        check_cr_order per transaction)."""
        d = self.dut
        acvalid = int(getattr(d, f's{c}_acvalid').value)
        acready = int(getattr(d, f's{c}_acready').value)
        cdvalid = int(getattr(d, f's{c}_cdvalid').value)
        cdready = int(getattr(d, f's{c}_cdready').value)
        crvalid = int(getattr(d, f's{c}_crvalid').value)
        crready = int(getattr(d, f's{c}_crready').value)

        # AC handshake: the fabric launches a snoop on this cache for the
        # live transaction of the other direction on that line
        if acvalid and acready:
            snoop = int(getattr(d, f's{c}_acsnoop').value)
            acaddr = int(getattr(d, f's{c}_acaddr').value)
            line = self._line_of(acaddr)
            ft = self.ft_live.get((1 - c, line))
            if ft is None:
                self._score(f"AC at cache{c} line={line:#x}: no live "
                            f"fabric transaction of the peer", 1, 0)
            else:
                self._score(f"ft{ft['cyc']}: snooped once", ft['ac_done'],
                            False)
                ft['ac_done'] = True
                ft['snoop_type'] = FRAMEWORK_SNOOPS.get(
                    SNOOP_NAME_BY_FAB.get(snoop))
                self._score(f"ft{ft['cyc']}: acsnoop", snoop,
                            FAB_SNOOP_BY_TYPE[ft['type']])
                self._score(f"ft{ft['cyc']}: acaddr line-aligned",
                            acaddr & (self.LINE_BYTES - 1), 0)
                self.ft_snq[c].append(ft)
                self._score(f"ft{ft['cyc']}: snoops outstanding at "
                            f"cache{c} within SNOOP_INFLIGHT",
                            len(self.ft_snq[c]) <= self.SNOOP_INFLIGHT, True)
        head = self.ft_snq[c][0] if self.ft_snq[c] else None
        head_base = self._base_of(head['line']) if head is not None else 0
        head_type = head.get('snoop_type') if head is not None else None
        # CD beats (count; content is scored via the requester's fill)
        if cdvalid and cdready:
            self._cd_beats[c] += 1
            if not self._cd_started[c]:
                self._cd_started[c] = True
                res = head.get('resolution') if head is not None else None
                if res is not None and (res >> CRRESP_DT) & 1:
                    self.ace_checkers[c].set_expected_cd_beats(
                        self.FILL_BEATS)
            last = int(getattr(d, f's{c}_cdlast').value)
            self.ace_checkers[c].check_cd_order(
                self._cd_seq[c], last, head_base, head_type)
            if last:
                self._cd_seq[c] += 1
                self._cd_started[c] = False
        # CR handshake: the oldest outstanding snoop at this cache (the
        # responder serves in AC order); score against the recorded
        # resolution
        if crvalid and crready:
            crresp = int(getattr(d, f's{c}_crresp').value)
            if head is None:
                self._score(f"CR at cache{c} with no snoop outstanding",
                            1, 0)
            else:
                self.ft_snq[c].pop(0)
                res = head.get('resolution')
                self._score(f"ft{head['cyc']}: crresp", crresp, res)
                exp_beats = self.FILL_BEATS \
                    if res is not None and (res >> CRRESP_DT) & 1 else 0
                self._score(f"ft{head['cyc']}: cd beats",
                            self._cd_beats[c], exp_beats)
                head['cr_done'] = True
                head['cr_cyc'] = self.cyc
            self.ace_checkers[c].check_cr_order(
                self._ace_seq[c], head_base, head_type)
            if head_type is not None:
                self.ace_checkers[c].check_crresp_validity(
                    CRRESP(crresp), head_type, head_base)
            self._ace_seq[c] += 1
            self._cd_beats[c] = 0

    # ------------------------------------------------------------------
    # transaction drivers
    # ------------------------------------------------------------------
    def _pack_req(self, addr, we, be, wdata):
        return ((addr & ((1 << self.ADDR_WIDTH) - 1))
                << (1 + self.STRB_W + self.BUS_WIDTH)) \
            | ((we & 1) << (self.STRB_W + self.BUS_WIDTH)) \
            | ((be & ((1 << self.STRB_W) - 1)) << self.BUS_WIDTH) \
            | (wdata & ((1 << self.BUS_WIDTH) - 1))

    async def _send(self, c, addr, we, be=None, wdata=None, label=''):
        """Issue one request on cache c's CPU port; returns its response
        ordinal (send order == accept order == release order, J4)."""
        if be is None:
            be = random.randrange(1, 1 << self.STRB_W) if we \
                else (1 << self.STRB_W) - 1
        if wdata is None:
            wdata = random.getrandbits(self.BUS_WIDTH) if we else 0
        n = self.send_count[c]
        pkt = self.masters[c].create_packet(data=self._pack_req(
            addr, we, be, wdata))
        await self.masters[c].send(pkt)
        self.send_count[c] += 1
        return n

    async def _await_rsp(self, c, n, label=''):
        for _ in range(self.RSP_TIMEOUT_CYCLES):
            if len(self.rsp_log[c]) > n:
                return self.rsp_log[c][n]
            await self._negedge_settled()
        # hang trace before raising: the fabric + both caches' key state
        d = self.dut
        f = d.u_fabric
        for _ in range(10):
            await self._negedge_settled()
            self.log.info(
                f"HANG c{self.cyc} fbusy {int(f.dbg_busy.value)} "
                f"slots {int(f.dbg_slot_vld.value):#x} "
                f"pend {int(f.dbg_pend_vld.value):02b} "
                f"absp {int(f.dbg_abs_pend.value)} "
                f"c0st {int(self._jet(0).ctrl_state.value):x} "
                f"c1st {int(self._jet(1).ctrl_state.value):x} "
                f"c0ar {int(d.m0_arvalid.value)}{int(d.m0_arready.value)} "
                f"c1ar {int(d.m1_arvalid.value)}{int(d.m1_arready.value)} "
                f"c0aw {int(d.m0_awvalid.value)}{int(d.m0_awready.value)} "
                f"c1aw {int(d.m1_awvalid.value)}{int(d.m1_awready.value)} "
                f"s0ac {int(d.s0_acvalid.value)}{int(d.s0_acready.value)} "
                f"s1ac {int(d.s1_acvalid.value)}{int(d.s1_acready.value)} "
                f"c0rspq {len(self.sides[0].rspq)} "
                f"c1rspq {len(self.sides[1].rspq)} "
                f"c0entries {list(self.sides[0].entries.keys())} "
                f"c1entries {list(self.sides[1].entries.keys())} "
                f"c0wb {list(self.sides[0].wb.keys())} "
                f"c1wb {list(self.sides[1].wb.keys())}")
            # the snoop-safe terms of both cores + the fabric's grant
            for c in (0, 1):
                uc = self._jet(c).u_coh.u_control
                self.log.info(
                    f"HANG core{c}: lk_valid {int(uc.r_lk_valid.value)} "
                    f"stall {int(uc.lkup_stall_o.value)} "
                    f"reason {int(uc.lkup_stall_reason_o.value)} "
                    f"sn_state {int(uc.r_sn_state.value)} "
                    f"sn_req {int(uc.sn_req_i.value)} "
                    f"sn_want {int(uc.sn_want_i.value)} "
                    f"sn_safe {int(uc.sn_safe_o.value)} "
                    f"any_done {int(uc.w_any_done.value)} "
                    f"cap_active {int(uc.w_cap_active.value)} "
                    f"srv_vld {int(uc.r_srv_vld.value)} "
                    f"srv_we {int(uc.r_srv_we.value)} "
                    f"cmt_state {int(uc.r_cmt_state.value)} "
                    f"fq_cnt {int(uc.r_fq_cnt.value)} "
                    f"fill_pend {int(uc.r_fill_pend.value)} "
                    f"fill_start {int(uc.fill_start_o.value)} "
                    f"fill_accept {int(uc.fill_accept_i.value)} "
                    f"eng_busy {int(self._jet(c).u_coh.eng_fill_busy.value)} "
                    f"eng_inflight {int(self._jet(c).u_coh.u_fill.r_inflight.value)} "
                    f"ar_done {int(uc.r_ar_done.value):#x}")
            self.log.info(
                f"HANG fabric: pend_cnt {int(f.r_pend_cnt[0].value)}/"
                f"{int(f.r_pend_cnt[1].value)} "
                f"arw {int(f.r_arw_vld.value):02b} "
                f"snq {int(f.r_snq_cnt[0].value)}/{int(f.r_snq_cnt[1].value)} "
                f"sni {int(f.r_sni_cnt[0].value)}/{int(f.r_sni_cnt[1].value)} "
                f"rpl {int(f.r_rpl_vld.value):02b} "
                f"wstate {int(f.r_wstate.value)} "
                f"mem_ar {int(d.u_fabric.mem_arvalid.value)}{int(d.u_fabric.mem_arready.value)} "
                f"mem_r {int(d.u_fabric.mem_rvalid.value)}{int(d.u_fabric.mem_rready.value)} "
                f"s0cr {int(d.s0_crvalid.value)} s1cr {int(d.s1_crvalid.value)} "
                f"live {[(k[0], hex(k[1])) for k in self.ft_live]}")
        raise RuntimeError(
            f"{label}: response {n} on cache{c} timeout; "
            f"ctrl_state={int(self._jet(c).ctrl_state.value):#x} "
            f"fab_slots={int(self.dut.u_fabric.dbg_slot_vld.value):#x}")

    async def _txn(self, c, addr, we, be=None, wdata=None, label=''):
        n = await self._send(c, addr, we, be, wdata, label)
        return await self._await_rsp(c, n, label)

    # ------------------------------------------------------------------
    # directed scenarios
    # ------------------------------------------------------------------
    async def _s_init_walk(self):
        d = self.dut

        async def _walk_wait(c):
            cycles = 0
            saw_busy = False
            # a REAL request presented mid-walk: jet's GAXI boundary admits
            # it into the D-6 request skid (ready stays high), but the
            # lookup stage must never accept it before the walk completes
            # (MAS ch03 option 1 -- the jet_prime_core InitWalk contract)
            addr = self._compose_addr(0, 0)
            send_task = cocotb.start_soon(self._send(
                c, addr, 0, be=(1 << self.STRB_W) - 1, wdata=0,
                label=f'init{c}'))
            while True:
                await self._negedge_settled()
                cycles += 1
                if cycles > self.SETS * 4 + 400:
                    raise RuntimeError(f"init walk never completed "
                                       f"(cache{c})")
                busy = int(self._jet(c).init_busy.value)
                if busy:
                    saw_busy = True
                    uc = self._jet(c).u_coh.u_control
                    self._score(
                        f"init{c}: no lookup-stage accept during the walk",
                        int(uc.lkup_valid_i.value)
                        & int(uc.lkup_ready_o.value), 0)
                else:
                    break
            await send_task
            self._score(f"init{c}: walk observed", saw_busy, True)
            await self._await_rsp(c, 0, f'init{c}')

        # both caches walk concurrently after the shared reset release
        waits = [cocotb.start_soon(_walk_wait(c)) for c in range(2)]
        for w in waits:
            await w
        self._scenario('InitWalk')

    async def _s_pass_dirty_forwarding(self):
        """(a) M -> remote-fill PassDirty forwarding; stale memory behind."""
        sset = 1 % self.SETS
        t0 = self._dtag()
        addr = self._compose_addr(t0, sset)
        line = self._line_of(addr)
        # cache1 write miss -> fill from memory, merge, M
        wdata = 0x5A5A_5A5A_5A5A_5A5A & ((1 << self.BUS_WIDTH) - 1)
        await self._txn(1, addr, 1, be=(1 << self.STRB_W) - 1,
                        wdata=wdata, label='a_wr')
        s1 = self.sides[1]
        self._score("a: cache1 line M",
                    self._installed_state(s1, line), 'M')
        # poison the shared memory for this line (byte-distinct stale data)
        stale = bytearray(((0xC3 + i) & 0xFF) for i in range(self.LINE_BYTES))
        self.mem[line] = bytearray(stale)
        self._mem_poke_line(line, stale)

        # cache0 read miss: fill MUST come from cache1's CD, not memory
        # (the memory read issued alongside the snoop is dropped, or never
        # issued if the verdict got there first)
        dt0 = self.stats['dt_forwards']
        drop0 = self.stats['r_dropped'] + self.stats['ar_suppressed']
        await self._txn(0, addr, 0, label='a_rd')
        s0 = self.sides[0]
        exp = self._beat_of_line(self._content(s1, line), 0)
        got = self.rsp_log[0][-1][1]
        self._score("a: cache0 got peer bytes, not stale memory",
                    got, exp)
        for _ in range(12):
            await self._negedge_settled()
        self._score("a: one DataTransfer forward",
                    self.stats['dt_forwards'], dt0 + 1)
        self._score("a: its memory read dropped or suppressed",
                    self.stats['r_dropped'] + self.stats['ar_suppressed'],
                    drop0 + 1)
        self._score("a: cache0 installed S",
                    self._installed_state(s0, line), 'S')
        self._score("a: cache1 downgraded S",
                    self._installed_state(s1, line), 'S')
        # both copies agree
        self._score("a: cache0 content == cache1 content",
                    self._content(s0, line), self._content(s1, line))
        # absorption: the memory model now shows cache1's bytes
        self._score("a: memory absorbed the dirty line",
                    bytes(self.mem[line]), self._content(s1, line))
        # cache1 still hits with the merged content
        await self._txn(1, addr, 0, label='a_rb1')
        got = self.rsp_log[1][-1][1]
        self._score("a: cache1 hit data kept", got, exp)
        self._scenario('PassDirtyForwarding')

    async def _s_upgrade_invalidates_peer(self):
        """(b) S->M upgrade invalidates the peer; peer re-read forwards."""
        sset = 2 % self.SETS
        t0 = self._dtag()
        addr = self._compose_addr(t0, sset)
        line = self._line_of(addr)
        await self._txn(0, addr, 0, label='b_r0')   # cache0 S
        await self._txn(1, addr, 0, label='b_r1')   # cache1 S (pass-through)
        self._score("b: both S", (self._installed_state(self.sides[0], line),
                                  self._installed_state(self.sides[1], line)),
                    ('S', 'S'))
        # cache0 upgrades (CLEAN_UNIQUE): fabric MakeInvalids cache1
        await self._txn(0, addr, 1, be=0xF,
                        wdata=0x00C0_FF00_0000_0000
                        & ((1 << self.BUS_WIDTH) - 1), label='b_up')
        self._score("b: cache0 M",
                    self._installed_state(self.sides[0], line), 'M')
        self._score("b: peer invalidated",
                    self._installed_state(self.sides[1], line), 'I')
        # peer read now misses and the fabric forwards cache0's merge
        await self._txn(1, addr, 0, label='b_rdp')
        exp = self._beat_of_line(self._content(self.sides[0], line), 0)
        got = self.rsp_log[1][-1][1]
        self._score("b: peer read got cache0's merge", got, exp)
        self._score("b: peer installed S",
                    self._installed_state(self.sides[1], line), 'S')
        self._score("b: cache0 downgraded after forward",
                    self._installed_state(self.sides[0], line), 'S')
        self._score("b: memory absorbed",
                    bytes(self.mem[line]),
                    self._content(self.sides[0], line))
        self._scenario('UpgradeInvalidatesPeer')

    async def _s_dirty_eviction_writeback(self):
        """(c) dirty eviction WriteBack visible to memory AND peers."""
        sset = 3 % self.SETS
        t0 = self._dtag()
        addr = self._compose_addr(t0, sset)
        line = self._line_of(addr)
        wdata = 0xDEAD_0000_0000_BEEF & ((1 << self.BUS_WIDTH) - 1)
        await self._txn(0, addr, 1, be=(1 << self.STRB_W) - 1,
                        wdata=wdata, label='c_wr')
        s0 = self.sides[0]
        self._score("c: cache0 M", self._installed_state(s0, line), 'M')
        # fill the whole set to evict the dirty line
        vtags = [self._dtag() for _ in range(self.WAYS)]
        for w, tag in enumerate(vtags):
            a = self._compose_addr(tag, sset)
            await self._txn(0, a, 0, label=f'c_f{w}')
        self._score("c: line evicted",
                    self._installed_state(s0, line), 'I')
        # memory model carries the write-back; the actual sdpram must too
        exp_line = bytes(self.mem[line])
        # peer reads the line: miss, peer Invalid -> memory read of the WB
        await self._txn(1, addr, 0, label='c_peer')
        got = self.rsp_log[1][-1][1]
        self._score("c: peer sees the write-back", got,
                    self._beat_of_line(exp_line, 0))
        self._scenario('DirtyEvictionWriteback')

    async def _s_e_downgrade_read_shared(self):
        """(d) E->S downgrade on ReadShared (tag promotion backdoor)."""
        sset = 4 % self.SETS
        t0 = self._dtag()
        addr = self._compose_addr(t0, sset)
        line = self._line_of(addr)
        await self._txn(0, addr, 0, label='d_r0')
        s0 = self.sides[0]
        self._score("d: cache0 S", self._installed_state(s0, line), 'S')
        # promote cache0's tag word S -> E (quiescent deposit; the CPU
        # path never installs E -- the documented reachability gap)
        set_idx = self._set_of_line(line)
        way = self._hit_way(s0, set_idx, line)
        tag_word = self.dut.u_jet0.u_coh.u_tag.g_way[way].mem[set_idx]
        tag_word.value = ((line >> self.SET_BITS) << 3) | 2   # 2 = E
        s0.slot_state[(set_idx, way)] = 'E'
        # cache1 misses the line: fabric READ_SHARED snoop hits E
        await self._txn(1, addr, 0, label='d_r1')
        exp = self._beat_of_line(self._content(s0, line), 0)
        got = self.rsp_log[1][-1][1]
        self._score("d: cache1 got E line data", got, exp)
        # E x READ_SHARED: DT+IS+WU; the peer downgrades to S
        rd_ts = int(tag_word.value)
        self._score("d: cache0 downgraded E->S", rd_ts & 7,
                    STATE_CODE['S'])
        s0.slot_state[(set_idx, way)] = 'S'
        self._score("d: cache1 installed S",
                    self._installed_state(self.sides[1], line), 'S')
        self._scenario('EDowngradeReadShared')

    async def _s_simultaneous_misses(self):
        """(e) simultaneous same-line misses serialize fairly, both
        correct.  With jet the loser's pre-AR fill answers the snoop at
        the Invalid row (no kill, no replay): its own grant then
        re-resolves against the winner's committed line.  Writes go to
        distinct beats so the final line provably carries BOTH stores."""
        sset = 5 % self.SETS
        n_start = len(self.stats['first_grant'])
        mixes = [(0, 0), (1, 1), (0, 1), (1, 0), (0, 0), (1, 1), (0, 1),
                 (1, 0)]
        full_be = (1 << self.STRB_W) - 1
        for it, (w0, w1) in enumerate(mixes):
            t0 = self._dtag()
            line_base = (t0 << (self.SET_BITS + self.OFFSET_BITS)) \
                | ((sset & self.SET_MASK) << self.OFFSET_BITS)
            line = self._line_of(line_base)
            # per-CPU beat + data (distinct beats for write/write)
            a0 = line_base + (0 % self.FILL_BEATS) * self.STRB_W
            a1 = line_base + (1 % self.FILL_BEATS) * self.STRB_W
            d0 = 0xAAAA_0000_0000_0000 | (it + 1)
            d1 = 0xBBBB_0000_0000_0000 | (it + 1)
            tasks = []
            for c, we, a, wd in ((0, w0, a0, d0), (1, w1, a1, d1)):
                tasks.append(cocotb.start_soon(self._txn(
                    c, a, we, be=full_be, wdata=wd,
                    label=f'e{it}_c{c}')))
            for t in tasks:
                await t
            # quiesce the fabric between iterations
            for _ in range(4):
                await self._negedge_settled()
            st0 = self._installed_state(self.sides[0], line)
            st1 = self._installed_state(self.sides[1], line)
            if w0 and w1:
                # exactly one owner (M) holding BOTH stores
                owners = [c for c, s in enumerate((st0, st1)) if s == 'M']
                self._score(f"e{it}: write/write exactly one owner",
                            len(owners), 1)
                if owners:
                    oc = self.sides[owners[0]]
                    content = self._content(oc, line)
                    self._score(f"e{it}: owner holds c0's store",
                                self._beat_of_line(
                                    content, 0 % self.FILL_BEATS), d0)
                    self._score(f"e{it}: owner holds c1's store",
                                self._beat_of_line(
                                    content, 1 % self.FILL_BEATS), d1)
            elif w0 or w1:
                # write granted first: both end S (the read forwarded
                # with PD); read granted first: writer M, reader I
                wc = 0 if w0 else 1
                rc = 1 - wc
                wst, rst = (st0, st1)[wc], (st0, st1)[rc]
                ok = ((wst == 'M' and rst == 'I')
                      or (wst == 'S' and rst == 'S'))
                self._score(f"e{it}: mixed outcome coherent "
                            f"(w={wst} r={rst})", ok, True)
            else:
                self._score(f"e{it}: read/read both S", (st0, st1),
                            ('S', 'S'))
        # Fairness audit: the fabric round-robin must serve both caches
        # first across the window.
        win = self.stats['first_grant'][n_start:]
        fair = (len(win) >= 2 and set(win) == {0, 1})
        self._score("e: fabric grants cover both caches", fair, True)
        self._score("e: grants happened",
                    sum(self.stats['grants']) >= 2, True)
        self._scenario('SimultaneousSameLineMisses')

    async def _s_simultaneous_upgrades(self):
        """(e2) both caches hold a line S and store to distinct beats at
        nearly the same time (jet ISSUE-004; jet-prime BUG-007).  Each store is an S->M
        upgrade (CLEAN_UNIQUE).  Whatever the fabric's order, the line
        must end up carrying BOTH stores: every later read, from either
        cache, returns each store's data.  Read back through the caches,
        so the check is independent of the scoreboard's own model."""
        sset = 6 % self.SETS
        full_be = (1 << self.STRB_W) - 1
        # one line for every iteration (the directed tag budget is shared
        # with later scenarios); each iteration rewrites both beats
        t0 = self._dtag()
        line_base = (t0 << (self.SET_BITS + self.OFFSET_BITS)) \
            | ((sset & self.SET_MASK) << self.OFFSET_BITS)
        line = self._line_of(line_base)
        for it, skew in enumerate((0, 0, 1, 1, 2, 3, 4, 6, 300, 300)):
            a0 = line_base + (0 % self.FILL_BEATS) * self.STRB_W
            a1 = line_base + (1 % self.FILL_BEATS) * self.STRB_W
            d0 = (0xC0C0_0000_0000_0000 | (it + 1)) \
                & ((1 << self.BUS_WIDTH) - 1)
            d1 = (0xD1D1_0000_0000_0000 | (it + 1)) \
                & ((1 << self.BUS_WIDTH) - 1)
            await self._txn(0, a0, 0, label=f'e2{it}_r0')
            await self._txn(1, a0, 0, label=f'e2{it}_r1')
            self._score(f"e2{it}: both S",
                        (self._installed_state(self.sides[0], line),
                         self._installed_state(self.sides[1], line)),
                        ('S', 'S'))
            first, second = (0, 1) if it % 2 == 0 else (1, 0)
            addr = {0: a0, 1: a1}
            data = {0: d0, 1: d1}

            async def _late(c, n):
                for _ in range(n):
                    await self._negedge_settled()
                await self._txn(c, addr[c], 1, be=full_be, wdata=data[c],
                                label=f'e2{it}_w{c}')
            tasks = [cocotb.start_soon(_late(first, 0)),
                     cocotb.start_soon(_late(second, skew))]
            for t in tasks:
                await t
            for _ in range(4):
                await self._negedge_settled()
            for c in (0, 1):
                for wc, a in ((0, a0), (1, a1)):
                    await self._txn(c, a, 0, label=f'e2{it}_rb{c}{wc}')
                    got = self.rsp_log[c][-1][1]
                    self._score(f"e2{it} skew={skew}: cache{c} reads "
                                f"cache{wc}'s store", got, data[wc])
        self._scenario('SimultaneousUpgrades')

    async def _s_ships_in_the_night(self):
        """(f) jet0's pre-BRESP WriteBack + jet1's same-line read: the
        snoop must be answered from the WB buffer snapshot (the entry may
        retire mid-stream in its BRESP cycle), never "not present".

        Construction: fill all but one way, then drive the evicting fill
        and jet1's read back-to-back (read fired 2 cycles later).  The
        evicting fill's launch is held by the victim capture (the
        launch-level cap_busy contract), so its coh pulse reaches the
        fabric AFTER jet1's -- the fabric grants jet1 first, and jet1's
        AC waits out the capture at jet0's responder (sn_safe), granting
        with the WB entry valid and pre-BRESP.  The margin is the full
        drain length; the bounded retry covers the FULL-level
        randomizer's worst-case send skew (a miss is still coherent --
        the memory path answers -- it just isn't the WB-source pin)."""
        sset = 6 % self.SETS
        full_be = (1 << self.STRB_W) - 1
        hit = False
        for attempt in range(3):
            t0 = self._dtag()
            addr = self._compose_addr(t0, sset)
            line = self._line_of(addr)
            # jet0: write miss -> M with a recognizable pattern
            wdata = (0x5A17_0000_0000_0000 + attempt) \
                & ((1 << self.BUS_WIDTH) - 1)
            await self._txn(0, addr, 1, be=full_be, wdata=wdata,
                            label=f'f{attempt}_wr')
            s0 = self.sides[0]
            self._score(f"f{attempt}: jet0 M",
                        self._installed_state(s0, line), 'M')
            exp_line = self._content(s0, line)

            vtags = [self._dtag() for _ in range(self.WAYS)]
            wb_grants0 = s0.wb_grants
            for w, tag in enumerate(vtags[:-1]):
                await self._txn(0, self._compose_addr(tag, sset), 0,
                                label=f'f{attempt}_ev{w}')
            # the evicting fill (its alloc opens the dirty capture) ...
            ev_n = await self._send(0, self._compose_addr(vtags[-1], sset),
                                    0, be=full_be, wdata=0,
                                    label=f'f{attempt}_evL')
            # ... and jet1's read two cycles behind it
            for _ in range(2):
                await self._negedge_settled()
            rd_n = await self._send(1, addr, 0, label=f'f{attempt}_rd')
            await self._await_rsp(1, rd_n, f'f{attempt}_rd')
            await self._await_rsp(0, ev_n, f'f{attempt}_evL')

            got = self.rsp_log[1][rd_n][1]
            self._score(f"f{attempt}: jet1 got the dirty line's data",
                        got, self._beat_of_line(exp_line, 0))
            self._score(f"f{attempt}: jet1 installed S",
                        self._installed_state(self.sides[1], line), 'S')
            self._score(f"f{attempt}: jet0 line evicted",
                        self._installed_state(s0, line), 'I')
            # quiesce, then the memory must hold the dirty bytes (the
            # drain AND, on a snarf hit, the absorption carry the same
            # snapshot)
            for _ in range(60):
                await self._negedge_settled()
            self._score(f"f{attempt}: memory has the dirty line",
                        bytes(self.mem[line]), bytes(exp_line))
            if s0.wb_grants > wb_grants0:
                hit = True
                break
            self.log.info(f"ships_in_the_night: attempt {attempt} missed "
                          f"the pre-BRESP window (coherent via memory); "
                          f"retrying")
        self._score("f: snoop answered from the WB buffer "
                    "(within 3 attempts)", hit, True)
        self._scenario('PairShipsInTheNight')

    async def _s_deep_pipelined_misses(self):
        """(i) Deep pipelined miss streams on BOTH CPUs (jet BUG-004).

        Each CPU issues DEPTH back-to-back true misses before awaiting any
        response, so every cache ends up with its fill AR held by the
        fabric, a second launch parked in the fill-launch register and a
        third miss held at the lookup (lkup_live stays high).  Round 0
        shares the lines (c0 writes beat 0, c1 reads beat 1: every grant
        snoops a peer in exactly that posture); round 1 uses disjoint lines
        (the snoops all miss, the posture is the same).  The pre-fix fabric
        waited for the peer's lookup to go idle before presenting the AC
        while the peer's lookup was waiting on the fabric's grant: a
        circular wait that the blocking injectors and the 1..3-deep random
        bursts of (g) never produced.

        The contract is liveness (every response arrives; _await_rsp hang
        trace otherwise) plus a legal MESI pair per line and the writer's
        store visible in every valid copy.  Lines are (tag, set) pairs
        fresh to this run: tag k+1 (already allocated by (a)-(f), whose
        scenarios only ever touch sets 1..6) at set 7+k / 8+k / 9+k for
        the shared / c0-disjoint / c1-disjoint lines, one line per set per
        cache per round so the scenario never evicts its own lines (a
        2-way set cannot hold eight), and no fresh tag is drawn (the tag
        budget is exhausted at WAYS=4)."""
        depth = 8
        full_be = (1 << self.STRB_W) - 1
        assert self.SETS >= 16, "scenario (i) needs sets 7..16 (mod SETS) clear of (a)-(f)"

        def _base(tag, sset):
            return (tag << (self.SET_BITS + self.OFFSET_BITS)) \
                | ((sset & self.SET_MASK) << self.OFFSET_BITS)

        async def _stream(c, addrs, we, datas):
            ns = []
            for a, wd in zip(addrs, datas):
                ns.append(await self._send(c, a, we, be=full_be,
                                           wdata=wd if we else None))
            return ns

        for rnd, shared in enumerate((True, False)):
            if shared:
                l0 = [_base(k + 1, 7 + k) for k in range(depth)]
                l1 = l0
            else:
                l0 = [_base(k + 1, 8 + k) for k in range(depth)]
                l1 = [_base(k + 1, 9 + k) for k in range(depth)]
            a0 = [b for b in l0]                                   # beat 0
            a1 = [b + (1 % self.FILL_BEATS) * self.STRB_W for b in l1]
            d0 = [0xC0DE_0000_0000_0000 | (rnd << 16) | (k + 1)
                  for k in range(depth)]
            t0 = cocotb.start_soon(_stream(0, a0, 1, d0))
            t1 = cocotb.start_soon(_stream(1, a1, 0, [0] * depth))
            ns0 = await t0
            ns1 = await t1
            for n in ns0:
                await self._await_rsp(0, n, f'i{rnd}_c0')
            for n in ns1:
                await self._await_rsp(1, n, f'i{rnd}_c1')
            self._score(f"i{rnd}: all {2 * depth} pipelined responses arrived",
                        (len(self.rsp_log[0]) > ns0[-1],
                         len(self.rsp_log[1]) > ns1[-1]), (True, True))
            for _ in range(4):
                await self._negedge_settled()
            for k in range(depth):
                line0 = self._line_of(l0[k])
                line1 = self._line_of(l1[k])
                st0 = self._installed_state(self.sides[0], line0)
                st1 = self._installed_state(self.sides[1], line1)
                if shared:
                    owners = [s for s in (st0, st1) if s in ('M', 'E')]
                    legal = (len(owners) == 0) or \
                        ((st0 == 'I') != (st1 == 'I') and len(owners) == 1)
                    self._score(f"i{rnd} line {k}: legal MESI pair "
                                f"(c0={st0} c1={st1})", legal, True)
                    for c, st, line in ((0, st0, line0), (1, st1, line1)):
                        if st != 'I':
                            content = self._content(self.sides[c], line)
                            self._score(f"i{rnd} line {k}: c{c} ({st}) holds "
                                        f"c0's store",
                                        self._beat_of_line(content, 0), d0[k])
                else:
                    self._score(f"i{rnd} line {k}: writer owns its line "
                                f"(c0={st0})", st0, 'M')
                    self._score(f"i{rnd} line {k}: reader holds its line "
                                f"(c1={st1})", st1 in ('E', 'S'), True)
        self._scenario('DeepPipelinedMisses')

    # ------------------------------------------------------------------
    # randomized dual-CPU lockstep
    # ------------------------------------------------------------------
    def _rand_addr(self, rng):
        line = rng.randrange(self.SPAN)
        beat = rng.randrange(self.FILL_BEATS)
        return self._base_of(line) + beat * self.STRB_W

    async def _cpu_loop(self, c, n, rng, addr_fn=None, wr_frac=0.5):
        addr_fn = addr_fn or self._rand_addr
        i = 0
        while i < n:
            # occasionally pipeline a short burst (jet's in-cache
            # concurrency: hit-under-miss, merges) before awaiting
            burst = 1 + (rng.randrange(3) if rng.random() < 0.3 else 0)
            ns = []
            for _ in range(min(burst, n - i)):
                addr = addr_fn(rng)
                we = 1 if rng.random() < wr_frac else 0
                be = rng.randrange(1, 1 << self.STRB_W) if we \
                    else (1 << self.STRB_W) - 1
                wdata = rng.getrandbits(self.BUS_WIDTH) if we else 0
                ns.append(await self._send(c, addr, we, be=be,
                                           wdata=wdata,
                                           label=f'r{c}_{i}'))
                i += 1
            for m in ns:
                await self._await_rsp(c, m, f'r{c}')
            for _ in range(rng.randrange(2)):
                await self._negedge_settled()

    def _hot_lines(self):
        """A few lines of two sets, more tags than ways: every miss there
        evicts, mostly a dirty line.  The tags sit just under the top of
        the span (the directed scenarios allocate from the bottom; the top
        tag row is onyx's IO region)."""
        sets = [3 % self.SETS, 9 % self.SETS]
        tags = list(range(self.MAX_TAG - self.WAYS - 3, self.MAX_TAG))
        return [self._line_of(self._compose_addr(t, st))
                for st in sets for t in tags]

    def _hot_addr_fn(self, lines):
        def hot(rng):
            return (self._base_of(rng.choice(lines))
                    + rng.randrange(self.FILL_BEATS) * self.STRB_W)
        return hot

    async def _hot_set_contention(self, n):
        """Both CPUs on the hot lines, mostly writes: the WB buffers stay
        full and the peer's misses snoop lines sitting in them.  The
        uniform soak (SPAN lines) reaches a WB snarf a handful of times
        per cell; this is the stimulus the WB-ownership rule needs
        (jet-prime BUG-002: a stale drain landing after the new owner's
        write-back)."""
        hot = self._hot_addr_fn(self._hot_lines())
        rng0 = random.Random(((self.SEED << 1) | 0) ^ 0x5EED)
        rng1 = random.Random(((self.SEED << 1) | 1) ^ 0x5EED)
        t0 = cocotb.start_soon(self._cpu_loop(0, n, rng0, hot, 0.7))
        t1 = cocotb.start_soon(self._cpu_loop(1, n, rng1, hot, 0.7))
        await t0
        await t1

    async def _random_lockstep(self, n):
        rng0 = random.Random((self.SEED << 1) | 0)
        rng1 = random.Random((self.SEED << 1) | 1)
        t0 = cocotb.start_soon(self._cpu_loop(0, n, rng0))
        t1 = cocotb.start_soon(self._cpu_loop(1, n, rng1))
        await t0
        await t1

    # ------------------------------------------------------------------
    # audits / cross-checks
    # ------------------------------------------------------------------
    async def _memory_audit(self):
        """Every touched line: memory's content == memory model."""
        for line in range(self.SPAN):
            self._score(f"mem audit line {line:#x}", self._mem_peek_line(line),
                        bytes(self.mem[line]))

    def _check_fabric_stats(self):
        self._score("fabric: no live transaction left",
                    list(self.ft_live.keys()), [])
        self._score("fabric: no request left queued",
                    [len(q) for q in self.ft_queue], [0, 0])
        self._score("fabric: no snoop left outstanding",
                    [len(q) for q in self.ft_snq], [0, 0])
        self._score("fabric: pending queue never overflowed",
                    int(self.dut.u_fabric.r_pend_ovf.value), 0)
        self._score("fabric: at least one coherence grant",
                    sum(self.stats['grants']) > 0, True)
        self._score("fabric: every DataTransfer fill's memory read was "
                    "dropped or suppressed",
                    self.stats['r_dropped'] + self.stats['ar_suppressed'],
                    self.stats['dt_forwards'])
        for c in range(2):
            rep = self.ace_checkers[c].get_compliance_report()
            self._score(f"ACE compliance violations (cache{c})",
                        rep['total_violations'], 0)
        if self.USE_MONITOR == 0:
            for c in range(2):
                self._score(f"nomon{c}: observer silent",
                            self._mon_pkts[c], 0)

    async def _quiescence(self):
        for _ in range(40):
            await self._negedge_settled()
        self._score("quiescent: fabric idle",
                    int(self.dut.u_fabric.dbg_busy.value), 0)
        self._score("quiescent: no pending",
                    int(self.dut.u_fabric.dbg_pend_vld.value), 0)
        for c in range(2):
            side = self.sides[c]
            self._score(f"quiescent: cache{c} not ERROR",
                        int(self._jet(c).ctrl_state.value)
                        == AMBER_CTRL_ERROR, False)
            self._score(f"quiescent: cache{c} responses drained",
                        len(side.rspq), 0)
            self._score(f"quiescent: cache{c} no live MSHR entries",
                        len(side.entries), 0)
            self._score(f"quiescent: cache{c} WB drained",
                        len(side.wb), 0)
            self._score(f"quiescent: cache{c} no in-flight upgrade",
                        side.upgr['valid'], False)
            self._score(f"quiescent: cache{c} no pending snoop effects",
                        len(side.exp_sn_tagwr), 0)
            # jet BUG-014: every miss and launch reached the observer
            q = self._mon_q[c]
            self._score(f"quiescent: cache{c} observer views drained",
                        (len(q['alloc']), len(q['fill'])), (0, 0))
            self._score(f"quiescent: cache{c} observer dropped no view",
                        q['drops'], 0)
            self._score(f"quiescent: cache{c} no launch backlog",
                        len(side.unlaunched), 0)

    # ------------------------------------------------------------------
    # top-level run
    # ------------------------------------------------------------------
    async def run(self):
        await self._s_init_walk()
        await self._s_pass_dirty_forwarding()
        await self._s_upgrade_invalidates_peer()
        await self._s_dirty_eviction_writeback()
        await self._s_e_downgrade_read_shared()
        await self._s_simultaneous_misses()
        await self._s_ships_in_the_night()
        await self._s_deep_pipelined_misses()
        await self._s_simultaneous_upgrades()

        if self.TEST_LEVEL in ('func', 'full'):
            await self._random_lockstep(self.FULL_TXN[self.TEST_LEVEL])
            self._scenario('RandomDualCpuLockstep')
            await self._hot_set_contention(self.FULL_TXN[self.TEST_LEVEL])
            self._scenario('HotSetContention')
            if self.USE_MONITOR == 0:
                self._scenario('MonbusPresentVsAbsent')

        # quiesce first: the fabric's last slot frees (and the absorption
        # lands) some cycles after the last response, and the stat and
        # memory audits count at the slot release
        await self._quiescence()
        self._check_fabric_stats()
        await self._memory_audit()
        return self.mismatches == 0

    def get_test_report(self):
        return {
            'checks': self.checks,
            'mismatches': self.mismatches,
            'txns': [s.txns for s in self.sides],
            'snoops': [s.snoops for s in self.sides],
            'wb_snarfs': [s.wb_grants for s in self.sides],
            'pre_ar_answers': [s.pre_ar_answers for s in self.sides],
            'pend_installs': [s.pend_installs for s in self.sides],
            'kill_count': [s.kill_count for s in self.sides],
            'cu_dt_count': self.cu_dt_count,
            'wb_ended': [s.ended for s in self.sides],
            'wb_passed_drains': [s.passed_drains for s in self.sides],
            'stats': self.stats,
            'scenarios': self.scenarios,
        }
