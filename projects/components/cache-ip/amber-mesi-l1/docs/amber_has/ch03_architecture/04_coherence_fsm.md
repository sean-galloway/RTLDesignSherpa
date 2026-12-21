<!-- RTL Design Sherpa Documentation Header -->
<table>
<tr>
<td width="80">
  <a href="https://github.com/sean-galloway/RTLDesignSherpa">
    <img src="https://raw.githubusercontent.com/sean-galloway/RTLDesignSherpa/main/docs/logos/Logo_200px.png" alt="RTL Design Sherpa" width="70">
  </a>
</td>
<td>
  <strong>RTL Design Sherpa</strong> · <em>Learning Hardware Design Through Practice</em><br>
  <sub>
    <a href="https://github.com/sean-galloway/RTLDesignSherpa">GitHub</a> ·
    <a href="https://github.com/sean-galloway/RTLDesignSherpa/blob/main/docs/DOCUMENTATION_INDEX.md">Documentation Index</a> ·
    <a href="https://github.com/sean-galloway/RTLDesignSherpa/blob/main/LICENSE">MIT License</a>
  </sub>
</td>
</tr>
</table>

---

<!-- End Header -->

# Coherence FSM and the Snoop Responder

## MESI state handling

Each tag entry carries a 3-bit state field. Only M/E/S/I are used in v1.0; the extra bit is reserved for MOESI O-state as a later elaboration upgrade (D6). State transitions follow the gem5 Ruby `MESI_Two_Level` SLICC tables and are cross-checked by the Python reference model and formal oracles (D9).

| Current state | Snoop type | Action | Next state | CRRESP (DT/PD/IS/WU/Err) |
|---|---|---|---|---|
| Modified | ReadShared | Transfer dirty data, pass dirty, downgrade to Shared | Shared | 1 / 1 / 1 / 1 / 0 |
| Modified | ReadOnce | Transfer dirty data, pass dirty, invalidate | Invalid | 1 / 1 / 0 / 1 / 0 |
| Modified | ReadUnique | Transfer dirty data, pass dirty, invalidate | Invalid | 1 / 1 / 0 / 1 / 0 |
| Modified | CleanShared | Transfer dirty data, pass dirty, downgrade to Shared | Shared | 1 / 1 / 1 / 1 / 0 |
| Modified | CleanInvalid | Transfer dirty data, pass dirty, invalidate (no copy kept, so no IsShared) | Invalid | 1 / 1 / 0 / 1 / 0 |
| Modified | MakeInvalid | Invalidate without data transfer (IHI0022 forbids DT here) | Invalid | 0 / 0 / 0 / 0 / 0 |
| Exclusive | ReadShared | Transfer clean data, downgrade to Shared | Shared | 1 / 0 / 1 / 1 / 0 |
| Exclusive | ReadOnce | Transfer clean data, downgrade to Shared | Shared | 1 / 0 / 1 / 1 / 0 |
| Exclusive | ReadUnique | Transfer clean data, invalidate | Invalid | 1 / 0 / 0 / 1 / 0 |
| Exclusive | CleanShared | Already clean; no transfer, no change | Exclusive | 0 / 0 / 1 / 1 / 0 |
| Exclusive | CleanInvalid | No data; invalidate | Invalid | 0 / 0 / 0 / 0 / 0 |
| Exclusive | MakeInvalid | No data; invalidate | Invalid | 0 / 0 / 0 / 0 / 0 |
| Shared | ReadShared | No data; keep Shared | Shared | 0 / 0 / 1 / 0 / 0 |
| Shared | ReadOnce | No data; keep Shared | Shared | 0 / 0 / 1 / 0 / 0 |
| Shared | ReadUnique | No data; invalidate | Invalid | 0 / 0 / 0 / 0 / 0 |
| Shared | CleanShared | No data; keep Shared | Shared | 0 / 0 / 0 / 0 / 0 |
| Shared | CleanInvalid | No data; invalidate | Invalid | 0 / 0 / 0 / 0 / 0 |
| Shared | MakeInvalid | No data; invalidate | Invalid | 0 / 0 / 0 / 0 / 0 |
| Modified, Exclusive, Shared | DVM Complete, DVM Message | No data; no effect (the L1 has no DVM) | unchanged | 0 / 0 / 0 / 0 / 0 |
| Invalid | any | No data; miss | Invalid | 0 / 0 / 0 / 0 / 0 |

: Table 3.0: MESI snoop CRRESP matrix — DT=DataTransfer, PD=PassDirty,
IS=IsShared, WU=WasUnique. Snoop rows are the six IHI0022 AC types amber
distinguishes plus DVM; ReadClean (`0x2`) and ReadNotSharedDirty (`0x3`)
answer as ReadShared, and DVM Complete (`0xE`) / DVM Message (`0xF`) answer
CRRESP 0 with the line untouched (common-ip BUG-003). Any other ACSNOOP
code is reserved and takes the safe default (no data, Invalid). CleanUnique
and MakeUnique are *transactions a master issues* (the onyx D2 subset), not
snoop encodings, so they do not appear here.

A DVM answer of 0 means "performed": IHI0022H.c D13.2.5 does not allow the
"not supported" response to DVM Sync or DVM Complete, and a component that
receives a DVM Sync must later issue a DVM Complete, which amber never
does. An amber port must therefore not be placed in a DVM domain; the
no-op answer only keeps a stray DVM snoop from disturbing the cache.

This matrix is the amber MESI interpretation of the cocotb-framework 1.2.0
ACE BFM default handler, bit for bit — including the release-corrected
`MakeInvalid` behavior on Modified/Owned lines (invalidate, no data
transfer, IHI0022 forbids DataTransfer there). Where a textbook MESI
next-state could be argued either way (e.g. `Exclusive` + CleanShared:
already clean, so the line stays `Exclusive` while the response carries
`IsShared` per the family matrix), amber follows the BFM response bits and
the gem5 `MESI_Two_Level` transient-state tables for the transitions. The DV
scoreboard checks every CRRESP against this table, and
`CRRESP.validate_for_snoop` is the in-BFM guard for the same rules.

The Modified rows were corrected on 2026-12-19 (common-ip ISSUE-002, the
Micro Architect's ruling): every answering Modified row now sets
`WasUnique`, since the line was held unique, and Modified + CleanInvalid no
longer sets `IsShared`. IHI0022 C5 defines `IsShared` as the snooped master
keeping a copy, and CleanInvalid leaves the line Invalid. The BFM default
handler changed with it.

## Snoop flow

Figure 3.2 shows the probe path. The ACE adapter decouples ACE signaling from the cache core: inside `l1_core` the snoop is a bus-agnostic `{address, type, response, data}` transaction; only `l1_snoop_resp` speaks ACE.

```mermaid
sequenceDiagram
    participant PEER as peer cache / onyx
    participant ADAPTER as l1_snoop_resp
    participant CTRL as l1_control
    participant TAG as l1_tag_array
    participant BYPASS as pending-fill bypass reg
    participant DATA as l1_data_array

    PEER->>ADAPTER: ACVALID / ACADDR / ACSNOOP
    ADAPTER->>CTRL: snoop address + type
    CTRL->>TAG: tag lookup (port B)
    alt address matches pending fill
        CTRL->>BYPASS: read post-fill state
        BYPASS-->>CTRL: state + data-availability
    else tag hit
        TAG-->>CTRL: line state
        CTRL->>DATA: read line data (port B)
    else tag miss
        TAG-->>CTRL: invalid
    end
    CTRL-->>ADAPTER: CRRESP
    ADAPTER->>PEER: CRVALID / CRRESP
    alt CRRESP requires data transfer
        CTRL-->>ADAPTER: CD beats
        ADAPTER->>PEER: CDVALID / CDLAST
    end
```

**Source:** [03_snoop_flow.mmd](../assets/mermaid/03_snoop_flow.mmd) — the fence above mirrors it.

## Ordering convention

amber's adapter completes a transaction's CD beats before asserting its CR.
That is not amber being stricter than the protocol — IHI0022 requires the
snoop response only after the final CD beat, and the cocotb-framework 1.2.0
compliance checker (`check_cr_order` / `check_cd_order`) enforces exactly
this on every gather. The convention matches the family decision recorded
with onyx D4 and keeps the gather logic simple to verify.

## Book-informed snoop behavior

**Snoop-response sourcing (decided, amber BUG-009, 2026-12-10).** When a snoop address matches a pending fill, the coherence FSM responds from the fill once fill data has arrived (it may wait for the remaining beats, which the book allows), and responds not-present while no beat has arrived (`PF_GUARD`, on in every build that faces a fabric: `amber_top`, `amber_ace_top`). The snoop is never delayed waiting for unrelated resources such as victim buffers or write buffers; making the snoop response dependent on an event that may never occur breaks forward progress and can deadlock the system (Chinnakonda, §7.8, §8.2). amber's pending-fill bypass carries the state and the per-beat data-availability the rule needs. It is covered in simulation (the pair rig and the ACE rig model the answer); a formal target for it is still open.

**The commit window: a bounded snoop hold once the fill has completed (decided, amber TASK-009, 2026-12-11).** Once a request's fill response is complete, the line is this cache's, and the request commits before an incoming snoop can take it (Chinnakonda §8.1 items 1, 4 and 6, §10.11). This covers ordinary stores and `CleanUnique` upgrades (items 1 and 4) and loads (item 6), not only exclusives.

Without the window, a store whose `ReadUnique` or `CleanUnique` had completed could lose the line to a snoop in the cycles before it wrote, then replay and fetch again. Repeated, that is a livelock. The hold is permissible because the commit is guaranteed and its length is fixed: the install, the replayed lookup and the hit, at most 6 cycles to the granting idle cycle, never dependent on an outside event (§8.2).

The window opens where ACE first lets a same-line snoop in, after RACK (IHI0022E §C6). A snoop granted before the completion was ordered before the fill:
- An upgrade gives up the line and fetches again.
- A true fill with no beat landed is answered not present and installs normally (BUG-009).

Exclusive stores (`LR`/`SC`, not in amber v1.0) would use the same window.

Without the window, a store whose `ReadUnique` or `CleanUnique` had been granted could lose the line to a snoop in the cycles before it wrote, then replay and fetch again; repeated, that is a livelock. The hold is permissible because the commit is guaranteed and its length is fixed: the rest of an owed burst, then the install, the replayed lookup and the hit, 6 cycles from the fill's completion to the granting idle cycle. It never depends on any outside event other than beats already owed (§8.2).

A snoop that arrives before that point was ordered before the fill. It takes the line, and the request fetches again. Exclusive stores (`LR`/`SC`, not in amber v1.0) would use the same window.
