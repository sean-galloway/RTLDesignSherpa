# ISSUE-006: monbus_arbiter idles a cycle after a lone client's grant (one packet in two)

**Priority:** P2
**Status:** open
**Owner:** TBD

## What was observed

`monbus_arbiter` instantiates `arbiter_round_robin` with `WAIT_GNT_ACK=1`.
In that mode, when the granted client is acknowledged and no OTHER client
is requesting, the grant drops to zero for a cycle before the next grant
(the `w_other_requests == '0` branch). A client alone on the arbiter
therefore gets at most one packet every two cycles; two or more clients
alternate at one a cycle.

Measured on the Genesys 2 reference rig (a), jet-prime pair, FULL
`r128k_we64` at depth 16, cache 0 (jet-prime delta 07): the arbiter in
`jet_prime_top` sat idle with a request waiting in 13,718 of 125,093
cycles, its observer clients waited 35,426 client-cycles, and it delivered
0.559 packets a cycle against 0.585 offered. The observers' four-deep
queues filled and lost 2,364 events this way (with 3,282 more lost at
their two-write intake).

jet-prime replaced it with its own merge (`jet_prime_mon_merge`), so this
issue no longer touches jet-prime. It still applies wherever a
`monbus_arbiter` client streams alone: every amber and jet top
(`amber_top`, `amber_ace_top`, `jet_top`, `jet_ace_top`), the common-ip
fabric planes (`l1_axi4_plane`, `l1_ace_plane`), and the amber and jet
Genesys 2 pair harnesses. With the masks the rigs run, those streams are
light; it matters when an observer emits a per-transaction class.

## What it resolves into

A decision: a bubble-free mode for `monbus_arbiter` (the arbiter is
shared RTL with many consumers, so behind a parameter whose default is
today's behaviour), or a recorded no-action ("the MonBus is a low-bandwidth
channel": a client that needs more than one packet in two needs its own
path).

## References

- `projects/components/cache-ip/jet-prime-mesi-l1/docs/delta/07_observer_path.md`
- `rtl/common/arbiter_round_robin.sv` (the `gen_ack_optimized` grant update)
- handbook: `vault/handbook/design/monbus-is-a-low-bandwidth-channel.md`
