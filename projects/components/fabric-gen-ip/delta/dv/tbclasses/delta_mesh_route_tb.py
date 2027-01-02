# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
#
# RTL Design Sherpa - Industry-Standard RTL Design and Verification
# https://github.com/sean-galloway/RTLDesignSherpa
#
# Module: delta_mesh_route_tb
# Purpose: Systematic and directed-random unicast routing checks for
#          delta_mesh_cell through dv/tb/delta_mesh_cell_th.sv.
#
# Subsystem: delta (dv)
#
# Author: sean galloway
# Created: 2027-01-02

"""
Routing TB for one delta mesh cell at its power-on table.

The expected output port comes from ``expected_port`` below (X then Y), written
here rather than imported from the generator so that a wrong table and a wrong
oracle cannot agree by construction.

Only traffic that XY routing can put on an input is offered: a packet on
'xneg' is travelling +x, one on 'yneg' has finished X and is travelling +y,
and an input with no neighbour at this position is not driven.

Every payload beat names its packet, input and beat number, so each beat seen
on an output is judged by itself: wrong port, lost, duplicated, interleaved,
out of order, wrong header or wrong TLAST. Every output is also held to the
AXI4-Stream rule that an offered beat (TVALID high, TREADY low) stays, and
stays the same, until it is accepted.
"""

import random
from collections import Counter
from dataclasses import dataclass

import cocotb
from cocotb.triggers import FallingEdge, ReadOnly, RisingEdge
from CocoTBFramework.components.axis4.axis_factories import create_axis_master
from CocoTBFramework.components.axis4.axis_packet import AXISPacket
from CocoTBFramework.components.shared.flex_randomizer import FlexRandomizer
from delta_mesh_tb import DeltaMeshCellTB

GRID = 4
QOS = (0, 1, 2, 3)
VC_MIXES = {'vc0': (0,), 'vc1': (1,), 'mixed': (0, 1)}
BACKPRESSURE = ('none', 'tready', 'credit', 'both')


@dataclass(frozen=True)
class Packet:
    """One offered packet and where it must come out."""

    pid: int
    port_in: str
    port_out: str
    vc: int
    qos: int
    dst: tuple
    header: int
    payload: tuple


def expected_port(dst, pos):
    """XY routing: finish X, then Y, then deliver."""
    if dst[0] != pos[0]:
        return 'xpos' if dst[0] > pos[0] else 'xneg'
    if dst[1] != pos[1]:
        return 'ypos' if dst[1] > pos[1] else 'yneg'
    return 'local'


class DeltaMeshRouteTB(DeltaMeshCellTB):
    """Drive legal unicast traffic and judge every beat that leaves."""

    STALL_LIMIT = 2000  # cycles with no output handshake at all

    def _build_bfms(self):
        # Outputs are driven and sampled here: TREADY is part of the stimulus.
        for name, _ in self.PORTS:
            self.masters[name] = create_axis_master(
                dut=self.dut, clock=self.dut.aclk, prefix=f"{name}_s_axis_",
                data_width=self.DATA_WIDTH, id_width=0, dest_width=0,
                user_width=self.USER_WIDTH, log=self.log,
                optional_fields=('strb',))['interface']

    # ------------------------------------------------------------------
    # Traffic
    # ------------------------------------------------------------------
    def neighbour(self, port):
        """Source coordinate on this input, or None if the link is absent."""
        x, y, z = self.POS
        coord = {'local': (x, y, z), 'xneg': (x - 1, y, z),
                 'xpos': (x + 1, y, z), 'yneg': (x, y - 1, z),
                 'ypos': (x, y + 1, z)}.get(port)
        if coord is None or not all(0 <= c < GRID for c in coord[:2]):
            return None
        return coord

    def inputs(self):
        return [p for p, _ in self.PORTS if self.neighbour(p) is not None]

    def legal_dsts(self, port):
        x, y, z = self.POS
        every = [(i, j, z) for i in range(GRID) for j in range(GRID)]
        return [d for d in every if {
            'local': True,
            'xneg': d[0] >= x,
            'xpos': d[0] <= x,
            'yneg': d[0] == x and d[1] >= y,
            'ypos': d[0] == x and d[1] <= y,
        }[port]]

    def legal(self, port, dst, qos):
        # A local qos-0 head addressed to this cell is a table command.
        return not (port == 'local' and dst == self.POS and qos == 0)

    def make_packet(self, pid, port, dst, vc, qos, beats):
        header = self.build_header(dst=dst, src=self.neighbour(port), qos=qos,
                                   vc=vc, packet_id=pid)
        in_id = dict(self.PORTS)[port]
        payload = tuple(
            (pid << 32) | (in_id << 24) | (i << 16) | self.rng.getrandbits(16)
            for i in range(beats))
        return Packet(pid, port, expected_port(dst, self.POS), vc, qos, dst,
                      header, payload)

    async def _send(self, packet):
        master = self.masters[packet.port_in]
        beats = []
        for i, data in enumerate(packet.payload):
            beat = AXISPacket(field_config=master.field_config)
            beat.data = data
            beat.last = 1 if i == len(packet.payload) - 1 else 0
            beat.user = packet.header if i == 0 else 0
            if 'strb' in master.field_config:
                beat.strb = (1 << master.field_config['strb'].bits) - 1
            beats.append(beat)
        await master.send_burst(beats)

    async def _send_all(self, packets, gaps):
        for packet in packets:
            await self._send(packet)
            await self.wait_clocks('aclk', gaps.next()['gap'])

    # ------------------------------------------------------------------
    # Outputs
    # ------------------------------------------------------------------
    async def _outputs(self, backpressure, seen, state):
        """Drive TREADY and credit, record every output handshake."""
        runs = FlexRandomizer({'run': ([(1, 2), (3, 8), (9, 30)], [6, 3, 1])})
        knobs = []
        for name, _ in self.PORTS:
            if backpressure in ('tready', 'both'):
                knobs.append((getattr(self.dut, f"{name}_m_axis_tready"), None))
            if backpressure in ('credit', 'both'):
                knobs += [(getattr(self.dut, f"{name}_s_credit"), v)
                          for v in range(self.NUM_VC)]
        offered = {}      # output -> beat shown but not accepted
        level = [1] * len(knobs)
        left = [runs.next()['run'] for _ in knobs]
        credit = {}
        while not state['stop']:
            await FallingEdge(self.aclk)
            for i, (sig, vc) in enumerate(knobs):
                left[i] -= 1
                if left[i] <= 0:
                    level[i] ^= 1
                    left[i] = runs.next()['run']
                if vc is None:
                    sig.value = level[i]
                else:
                    bits = credit.get(sig._name, (1 << self.NUM_VC) - 1)
                    bits = (bits & ~(1 << vc)) | (level[i] << vc)
                    credit[sig._name] = bits
                    sig.value = bits
            await ReadOnly()
            state['idle'] += 1
            for name, _ in self.PORTS:
                valid, ready, beat = self._output(name)
                was = offered.pop(name, None)
                if was is not None and (not valid or beat != was):
                    what = 'changed' if valid else 'withdrawn'
                    state.setdefault('axis', []).append(
                        f"axis: '{name}' offered beat 0x{was[0]:x} {what}")
                if valid and not ready:
                    offered[name] = beat
                if valid and ready:
                    seen.append((name, *beat))
                    state['idle'] = 0

    def _output(self, name):
        """(tvalid, tready, (tdata, tuser, tlast)) as they stand now."""
        m = f"{name}_m_axis_"
        valid = int(getattr(self.dut, m + 'tvalid').value)
        ready = int(getattr(self.dut, m + 'tready').value)
        if not valid:
            return 0, ready, None
        return valid, ready, tuple(
            int(getattr(self.dut, m + f).value)
            for f in ('tdata', 'tuser', 'tlast'))

    # ------------------------------------------------------------------
    # Judgement
    # ------------------------------------------------------------------
    def judge(self, packets, seen):
        """Return a list of violations; empty means every beat was right."""
        by_pid = {p.pid: p for p in packets}
        errors = []
        count = Counter()
        open_on = {}      # output -> (pid, next beat)
        last_head = {}    # (input, vc, output) -> pid
        for port, data, user, last in seen:
            pid, idx = data >> 32, (data >> 16) & 0xFF
            pkt = by_pid.get(pid)
            if pkt is None or idx >= len(pkt.payload) or \
                    data != pkt.payload[idx]:
                errors.append(f"'{port}': unknown beat 0x{data:x}")
                continue
            who = (f"pid {pid} beat {idx} ({pkt.port_in} vc{pkt.vc} "
                   f"qos{pkt.qos} dst {pkt.dst[:2]})")
            count[(pid, idx)] += 1
            if port != pkt.port_out:
                errors.append(f"misroute: {who} left on '{port}', "
                              f"expected '{pkt.port_out}'")
            if user != (pkt.header if idx == 0 else 0):
                errors.append(f"header: {who} tuser 0x{user:x}")
            if last != int(idx == len(pkt.payload) - 1):
                errors.append(f"tlast: {who} tlast {last}")
            held = open_on.get(port)
            if (held is None and idx != 0) or \
                    (held is not None and held != (pid, idx)):
                errors.append(f"interleave: {who} on '{port}' while {held} open")
            if last:
                open_on.pop(port, None)
            else:
                open_on[port] = (pid, idx + 1)
            if idx == 0:
                key = (pkt.port_in, pkt.vc, port)
                if pid < last_head.get(key, 0):
                    errors.append(f"order: {who} after pid {last_head[key]}")
                last_head[key] = pid
        for pkt in packets:
            for idx in range(len(pkt.payload)):
                n = count[(pkt.pid, idx)]
                if n != 1:
                    errors.append(
                        f"{'lost' if n == 0 else 'duplicated'}: pid {pkt.pid} "
                        f"beat {idx} ({pkt.port_in} vc{pkt.vc} -> "
                        f"{pkt.port_out}) delivered {n} times")
        return errors

    def _report(self, tag, packets, errors):
        if int(self.dut.err_drop_cnt.value) != 0:
            errors = errors + [
                f"err_drop_cnt {int(self.dut.err_drop_cnt.value)}"]
        if errors:
            kinds = Counter(e.split(':')[0] for e in errors)
            raise AssertionError(
                f"{tag} pos={self.POS[:2]} seed={self.SEED}: {len(errors)} "
                f"violations {dict(kinds)} over {len(packets)} packets; first: "
                + ' | '.join(errors[:4]))
        self.log.info(f"{tag} pos={self.POS[:2]}: {len(packets)} packets, "
                      f"every beat on its expected port")

    # ------------------------------------------------------------------
    # Scenarios
    # ------------------------------------------------------------------
    async def run_sweep(self):
        """Every legal (input, destination, VC, qos), one packet at a time."""
        seen, state = [], {'stop': False, 'idle': 0}
        mon = cocotb.start_soon(self._outputs('none', seen, state))
        packets = []
        cases = [(port, dst, vc, qos)
                 for port in self.inputs() for dst in self.legal_dsts(port)
                 for vc in range(self.NUM_VC) for qos in QOS
                 if self.legal(port, dst, qos)]
        for pid, (port, dst, vc, qos) in enumerate(cases, start=1):
            pkt = self.make_packet(pid, port, dst, vc, qos,
                                   self.rng.randint(1, 3))
            packets.append(pkt)
            before = len(seen)
            await self._send(pkt)
            for _ in range(100):
                if len(seen) >= before + len(pkt.payload):
                    break
                await RisingEdge(self.aclk)
        await self.wait_clocks('aclk', 20)
        state['stop'] = True
        await mon
        self._report('sweep', packets,
                     state.get('axis', []) + self.judge(packets, seen))

    async def run_random(self, vc_mix, backpressure):
        """All inputs at once with random destinations, lengths and gaps."""
        random.seed(self.SEED)  # FlexRandomizer draws from the global stream
        per_input = {'gate': 25, 'func': 80, 'full': 300}[self.TEST_LEVEL]
        pid = 0
        queues = {port: [] for port in self.inputs()}
        for _ in range(per_input):
            for port, queue in queues.items():
                pid += 1
                vc = self.rng.choice(VC_MIXES[vc_mix])
                while True:
                    dst = self.rng.choice(self.legal_dsts(port))
                    qos = self.rng.choice(QOS)
                    if self.legal(port, dst, qos):
                        break
                queue.append(self.make_packet(pid, port, dst, vc, qos,
                                              self.rng.randint(1, 6)))
        packets = [p for q in queues.values() for p in q]
        beats = sum(len(p.payload) for p in packets)

        seen, state = [], {'stop': False, 'idle': 0}
        mon = cocotb.start_soon(self._outputs(backpressure, seen, state))
        gaps = FlexRandomizer({'gap': ([(0, 0), (1, 3), (4, 12)], [6, 3, 1])})
        senders = [cocotb.start_soon(self._send_all(q, gaps))
                   for q in queues.values()]
        while state['idle'] < self.STALL_LIMIT:
            await self.wait_clocks('aclk', 50)
            if len(seen) >= beats and all(s.done() for s in senders):
                await self.wait_clocks('aclk', 50)  # catch extra beats
                break
        state['stop'] = True
        await mon
        for sender in senders:
            if not sender.done():
                sender.cancel()
        self._report(f"random vc={vc_mix} bp={backpressure}", packets,
                     state.get('axis', []) + self.judge(packets, seen))

    # ------------------------------------------------------------------
    # Directed: an offered beat must survive
    # ------------------------------------------------------------------
    def _set(self, name, signal, value):
        getattr(self.dut, f"{name}_{signal}").value = value

    async def _wait_offer(self, name, tag):
        """Return in the low phase of the first cycle 'name' shows TVALID,
        before the edge that could accept the beat."""
        for _ in range(100):
            await FallingEdge(self.aclk)
            if self._output(name)[0]:
                return
        raise AssertionError(f"{tag}: nothing offered on '{name}'")

    async def run_offered_beat(self, event):
        """Stall a VC1 head on 'xpos' with TREADY low, then disturb it.

        event: 'credit'  its VC1 credit is withdrawn
               'same'    a VC0 packet for 'xpos' arrives on the same input
               'other'   a VC0 packet for 'ypos' arrives on the same input
        """
        seen, state = [], {'stop': False, 'idle': 0}
        mon = cocotb.start_soon(self._outputs('none', seen, state))
        await FallingEdge(self.aclk)
        self._set('xpos', 'm_axis_tready', 0)
        packets = [self.make_packet(1, 'xneg', (3, 1, 0), 1, 1, 2)]
        senders = [cocotb.start_soon(self._send(packets[0]))]
        await self._wait_offer('xpos', event)
        await FallingEdge(self.aclk)
        if event == 'credit':
            self._set('xpos', 's_credit', 0b01)
        else:
            dst = (3, 1, 0) if event == 'same' else (1, 3, 0)
            packets.append(self.make_packet(2, 'xneg', dst, 0, 1, 2))
            senders.append(cocotb.start_soon(self._send(packets[1])))
        await self.wait_clocks('aclk', 12)
        await FallingEdge(self.aclk)
        self._set('xpos', 'm_axis_tready', 1)
        await self.wait_clocks('aclk', 6)
        await FallingEdge(self.aclk)
        self._set('xpos', 's_credit', 0b11)
        await self.wait_clocks('aclk', 30)
        state['stop'] = True
        await mon
        for sender in senders:
            await sender
        self._report(f"offered beat, {event}", packets,
                     state.get('axis', []) + self.judge(packets, seen))

    async def run_mcast_offer(self):
        """One multicast copy loses TREADY as the fan-out is presented.

        Every child output must still get the packet exactly once."""
        seen, state = [], {'stop': False, 'idle': 0}
        mon = cocotb.start_soon(self._outputs('none', seen, state))
        src = (1, 0, 0)
        header = self.build_mcast_header(src=src, packet_id=0x71)
        data = 0xCAFE7101
        sender = cocotb.start_soon(self._send_packet('yneg', header, [data]))
        await self._wait_offer('local', 'mcast')
        # The copy is presented this cycle and accepted at the next edge, so
        # take TREADY away before that edge.
        self._set('local', 'm_axis_tready', 0)
        await self.wait_clocks('aclk', 8)
        await FallingEdge(self.aclk)
        self._set('local', 'm_axis_tready', 1)
        await self.wait_clocks('aclk', 20)
        state['stop'] = True
        await mon
        await sender
        ports = Counter(name for name, d, _u, _l in seen if d == data)
        errors = list(state.get('axis', []))
        if ports['local'] != 1 or ports['ypos'] != 1 or \
                any(n != 1 for n in ports.values()):
            errors.append(f"copies: {dict(ports)}, expected one each "
                          f"including 'local' and 'ypos'")
        if errors:
            raise AssertionError('mcast offer: ' + ' | '.join(errors[:4]))
        self.log.info(f"mcast offer: one copy each on {sorted(ports)}")
