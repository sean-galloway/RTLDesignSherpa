# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
"""Cycle-exact model of l1_mon_group_queue (the GROUP_QUEUE=1 output engine
of l1_monlite and jet_prime_monlite), for the observers' unit harnesses.

The harnesses sample one row per cycle between edges: the classes that
fire into the upcoming posedge, the observer's monbus_valid and the
monbus_ready the posedge will see.  The model replays those rows against
the engine's rules and returns the packet stream the consumer must receive
(and the cycle of each handshake), the events lost, and how many rows
predicted a different monbus_valid than the DUT drove:

  * one queue entry per cycle in which any class fires (the whole group);
    a group that arrives while DEPTH entries are queued is lost whole;
  * the head entry is serialized one packet a cycle into a registered
    output (classes in firing order), the entry leaving with its last one;
    the output loads when it is empty or being taken;
  * the drop count (saturating at 0xFF) goes out as one report entry, in a
    cycle with no class firing, nothing lost and the engine drained (queue
    and output empty).
"""

from collections import deque


def replay_group_queue(rows, events, depth):
    """rows: iterable of (cyc, fired_classes, valid, ready); events: list of
    (model_event, fire_cyc) in firing order, one per fired class.

    Returns (expect, dropped, valid_mismatches) where expect is a list of
    (model_event | None, fire_cyc | None, handshake_cyc, report_count |
    None), the order the consumer receives them.
    """
    fifo = deque()          # entries: lists of (event, fire_cyc, report_count)
    out = None              # the registered output
    r_dropped = 0
    dropped = 0
    vmis = 0
    expect = []
    ei = 0
    for cyc, fired, valid, ready in rows:
        if (out is not None) != bool(valid):
            vmis += 1
        group = []
        for _ in fired:
            if ei < len(events):
                group.append(events[ei])
            ei += 1
        full = len(fifo) >= depth
        lost = len(fired) if (fired and full) else 0
        drained = (not fifo) and out is None
        rpt = r_dropped != 0 and lost == 0 and not fired and drained
        if out is not None and ready:
            ev, fcyc, rcnt = out
            expect.append((ev, fcyc, cyc, rcnt))
        if out is None or ready:
            if fifo:
                head = fifo[0]
                out = head.pop(0)
                if not head:
                    fifo.popleft()
            else:
                out = None
        if fired and not full and group:
            fifo.append([(e, f, None) for e, f in group])
        if rpt:
            fifo.append([(None, None, r_dropped)])
        dropped += lost
        r_dropped = 0 if rpt else min(0xFF, r_dropped + lost)
    return expect, dropped, vmis
