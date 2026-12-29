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

# Open Questions

This chapter lists what the tree does not settle, where the documents and
the RTL disagree, and the standing rulings the book relies on with the place
each is recorded. The questions are not decisions; each needs the Micro
Architect's ruling or a check on the bench.

Three matters are settled by rulings of 2026-12-27 and are not questions
here. The CAM store (`mc_store_cam`) is built only by pumice; the other
controllers are taken one at a time. DDR4 is not built in either class, and diorite is
taken up in its turn (Chapter 11). LPDDR is worked only once there is a
board for it (Chapters 9 and 10).

## Questions about the class

| # | Question | Why it is open |
|---|---|---|
| 1 | What is the supported range of slots per direction and of banks? | The RTL bounds the slots only at 256, by the width of the slot field (PK:140), and the class has only been built and measured at 8 and 16 slots (and on gabbro's board at 12) and 8 banks (Chapter 12). The values in use since 2026-12-29 are a pool of 8 on granite and a pool of 16 with 8-deep bank queues on gabbro (memory-controllers MC-065) |
| 2 | Is the register port to be APB? | Family doctrine 3 names AXI4 plus APB for the host side; the members' tops expose the generated register block's own bus (`s_cpuif_*`) |
| 3 | When does the pool age get a formal property? | None exists; the end-of-updates formal pass has not run since the pool age (Chapter 13) |

: Table 14.1: Open questions about the class

## Questions about the members

| # | Member | Question | Why it is open |
|---|---|---|---|
| 4 | granite | Does the Nexys A7 PHY supply DDR2 termination itself? | granite drives the DFI ODT pin constant 0 (Chapter 9; granite MAS, DFI chapter) |
| 5 | gabbro | When are write leveling and periodic ZQCS run on the board? | The rig does not connect the leveling pins; ZQCS is off at reset; BUG-008 (ZQ demand tied to 0) is open |

: Table 14.2: Open questions about the members

## Where documents and RTL disagree

Each row is a document or a comment that is stale against the RTL or the
record. They are listed for correction at their source.

| # | Document or comment | It says | The RTL or the record says |
|---|---|---|---|
| 1 | Common HAS, plane stack (`docs/family_has/ch02_architecture/01_plane_stack.md:87`) | the FIFO store's queues are `mc_bank_queue` | With the pool age built they are `gaxi_age_fifo_sync` (ST:54-56, ST:1327-1377) |
| 2 | `mc_bank_fifo_store.sv` header, lines 57-72 | an earlier form of the age, in which the size of the age threshold is not read | The body implements the pool age of Chapter 5 (ST:1268-1316) and compares the wait counter with the threshold (ST:1536-1537) |
| 3 | `granite_core.sv`, the comment at GC:463 | "AXI4 plane <-> entry store inter-plane nets" | The core instantiates `mc_store_bank_fifo` (GC:618), with `mc_bank_fifo_store` inside it; the entry store is archived |
| 4 | gabbro `README.md:35` | "Scaffold (2026-10-11), not built" | gabbro is built and board-proven (Chapter 10) |
| 5 | gabbro register description (`gabbro_csr.rdl`) | quoted granite measurements in field descriptions, and said of the row lane enable "Reset 0, as granite" | The row lane sentence is gone: with memory-controllers MC-063 the scheduler registers are the shared `common-ip/regs/mc_sched_csr.rdl`, and the enable resets to 1 on both members (`gabbro_csr.rdl:508`, `granite_csr.rdl:621`). Whether granite measurements are still quoted in the shared descriptions was not re-checked |
| 6 | diorite `README.md` | configuration intent "Full storage plane; RAS plane" | The class holds requests in per-bank FIFO queues (Chapter 4); the README predates that rule |
| 7 | Family doctrine 3 | host side is AXI4 plus APB | See question 2 |
| 8 | `common-ip/docs/03_dfi_boundary_lineage.md`, `04_jedec_generation_deltas.md` | stubs | The per-technology material in Chapters 9 to 11 is taken from the RTL and the member MAS books, not from these |

: Table 14.3: Disagreements between documents and RTL

## Standing rulings and where each is recorded

The date is given where the tracker, a commit, a handbook note or an RTL
comment records it.

| Ruling of the Micro Architect | Date | Recorded in |
|---|---|---|
| The class holds requests in per-bank FIFO queues; no CAM store | granite 2026-12-18; gabbro 2026-12-20 | commit 959490acf; `TRK/memory-controllers/task/dropped/MC-046.md` |
| Only pumice builds the CAM store; the other controllers are taken one at a time | 2026-12-27 | this book; not found in the tracker |
| One axi4-plane for every controller; two storage-planes, `mc_store_bank_fifo` and `mc_store_cam`; the read return ring is a parameter of the axi4-plane; a partial burst is padded in the axi4-plane | 2026-12-27 | `common-ip/rtl/macro/mc_axi4_plane.sv:8-12`, `:22-25`; SB:8-15; GC:464-469 |
| DDR4 is not built in either class; each controller is worked one at a time | 2026-12-27 | this book; not found in the tracker |
| LPDDR is worked only once there is a board for it | 2026-11-02, restated 2026-12-27 | `TRK/memory-controllers/INDEX.md:36` |
| The age comes out of the FIFO | 2026-12-25 | ST:1269-1270; `TRK/memory-controllers/task/active/MC-058.md` |
| granite and gabbro keep the read return ring | 2026-12-27 | `TRK/memory-controllers/task/dropped/MC-059.md` |
| One scheduler settings file per controller; granite is the reference of this class; a value may differ from the reference only with its reason stated in the file | 2026-12-28 | the headers of `granite_sched_cfg.svh`, `gabbro_sched_cfg.svh` and `diorite_sched_cfg.svh`; held by `common-ip/dv/tests/macro/test_mc_sched_cfg_alignment.py` |
| The bank FIFO store runs 8 entries per direction in every controller that builds it (granite, gabbro, diorite); it was 16 | 2026-12-29 | memory-controllers MC-065; line 16 of `granite_sched_cfg.svh` and `gabbro_sched_cfg.svh`, line 17 of `diorite_sched_cfg.svh`. Superseded for gabbro by the next row and for diorite by the row after it |
| gabbro alone: "Pool 16, queues 8 deep". gabbro keeps a pool of 16 entries per direction, with a `DRIFT` comment against granite's 8, and its bank queues are 8 deep; granite stays at 8 | 2026-12-29, after the gabbro board trials at 8 / 8, 12 / 12 and 16 / 8 | memory-controllers MC-065; line 16 of `gabbro_sched_cfg.svh`; `BANK_FIFO_DEPTH` 8 at `gabbro_core.sv:97` and `gabbro_top_geared.sv:74`; `gabbro_pkg.sv:55-61` |
| "my view on the settings is a moving target ... Now we know some settings will need to be updated for different technologies." Settings start at the class reference's value and drift, with a stated reason, where a technology needs it. diorite takes gabbro's pool of 16 as its starting value | 2026-12-29 | memory-controllers MC-065; line 17 of `diorite_sched_cfg.svh`. Not measured: diorite has no RTL; a 16-bank DDR4 device may need 32, to be priced in the model first |
| Every controller schedules FR-FCFS | date not recorded | `docs/family_has/ch02_architecture/01_plane_stack.md:124` |
| Settings are runtime register fields wherever that is safe; modes reset to the recommended value | date not recorded | `common-ip/docs/02_family_doctrine.md`, doctrine 1 |
| Sizing is stated as a range; the value belongs to the build | date not recorded | not found outside this book |
| Nothing is combined across AXI ids | 2026-11-03 | `TRK/perf-efficient-ip/granite-ddr2-lpddr2/task/closed/TASK-006.md:213` |
| Model first, then RTL | 2026-12-19 | `vault/handbook/dv/dram-cycle-model.md:1079` |
| Simulation, then board on every affected rig, then formal last | date not recorded | applied in `TRK/memory-controllers/task/closed/MC-045.md:17`, `TRK/memory-controllers/task/dropped/MC-059.md:37-38` |
| A technology is added without editing the working older controller | date not recorded | applied in `TRK/perf-efficient-ip/gabbro-ddr3-lpddr3/task/closed/TASK-001.md:222-224` |
| Configuration register fields are false paths | 2026-11-08 | `vault/handbook/fpga/cmn-infra/build-flows.md:308` |
| A slack near zero is not closure; budget 0.2 ns of clock uncertainty | date not recorded | `vault/handbook/fpga/cmn-infra/timing-closure.md`; memory-controllers MC-011 |

: Table 14.4: Standing rulings of the class and where each is recorded
