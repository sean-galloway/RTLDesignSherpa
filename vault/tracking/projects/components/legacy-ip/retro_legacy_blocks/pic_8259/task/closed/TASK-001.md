# TASK-001: 8259 cascade (master/slave) support

**Priority:** P2
**Status:** CLOSED 2026-09-28 -- cascade DV, rlb_top integration and docs all
landed; three suites green. Filed 2026-09-27 by the
Micro Architect's direction while implementing RLB/hpet TASK-003: "If more than one 8259
are needed use more."

The cascade RTL (scope items 1-3) is committed and lint-clean -- the Verilator
warning profile is byte-identical to HEAD's, 32 warnings in the same six
classes, verified by linting HEAD's own copies of the three changed files
through a redirected filelist. What is NOT done, by the Micro Architect's explicit
decision on sequencing (2026-09-27, "Commit cascade RTL now, DV next session"):

- **No test exercises the cascade path.** The block's DUT is the bare
  `apb4_pic_8259`, so two PICs cannot be instantiated in the existing harness at
  all. This needs a new `dv/tb/pic_8259_cascade_tb_top.sv` + `.f` (master and
  slave cross-connected, the master's ports re-exported under their original
  names so `PIC8259TB` binds unchanged -- the `ioapic_boot_intx_tb_top.sv`
  pattern), a `pic_8259_cascade_tests.py`, and a `dv/tests/` entry.
  `bin/filelists.toml` ALREADY registers
  `projects/components/retro_legacy_blocks/dv/tb` as a filelist_dir, so no
  registry edit is needed.
- `initialize_pic` hardcodes `icw1 |= 0x02  # SNGL=1`. A keyword-only
  `cascade=`/`slave_id=` pair defaulting to single mode leaves all 34 existing
  call sites byte-identical.
- **rlb_top integration (scope item 4) is not started.** Its `u_pic` cascade
  pins are tied off EXPLICITLY (`cas_vector=0`, `cas_ack_in=0`, `cas_ack()`,
  `inta_vector_o()`) so single-mode behaviour is bit-identical and no pin is
  silently missing. Still to do: widen `pic_irq_in` to `[15:0]`, put the slave
  PIC on crossbar slave 9, delete the three `rsvd_apb_*` tie-off assigns, and
  cross-connect the pair.
- Two rlb_top DV facts will then become false and must change in that same
  commit: `SLAVE_RESERVED = 9` with `test_reserved_window_errors` (asserts
  window 9 returns 0xDEADBEEF with PSLVERR), and `init_pic`'s docstring line
  "ICW3 is not written -- ICW1 sets SNGL, so there is no cascade word".

**Owner:** done

**Why this exists:**
RLB/hpet TASK-003 routes HPET timer 1 to **IRQ8** when
`HPET_CONFIG.legacy_replacement` is set, because that is the PC/AT slot the RTC
occupies and HPET replaces. But `rlb_top` instantiates a SINGLE `apb4_pic_8259`
whose `pic_irq_in` is `[7:0]` -- "IRQ inputs (IRQ0-7)". **There is no IRQ8 to
route to.** A PC/AT pair (master + slave cascaded on master IR2) is what makes
IRQ8-15 exist, and IRQ8 is slave input 0.

**What is already there (measured 2026-09-27, not assumed):**
- `PIC_ICW3.cascade[7:0]` exists in `rdl/pic_8259/pic_8259_regs.rdl` as
  `sw = w; hw = r;` -- write-only to software (correct for a real part) and
  already READABLE by hardware. The storage is reachable; nothing reads it.
- `pic_8259_config_regs` already outputs `sngl` (ICW1.SNGL) and the `icw3_wr`
  strobe. It does NOT output the cascade VALUE (see its line 456: ICW3 is
  deliberately unread).
- `pic_8259_core` takes `cfg_sngl` and uses it at exactly one place (line 334)
  to skip the `INIT_WAIT_ICW3` state. Cascade itself is absent.
- `docs/pic_8259_mas/assets/wavedrom/timing/pic_cascade.json` ALREADY depicts
  the intended behaviour: `slave_ir[2]` -> `slave_int` -> `master_ir[2]` ->
  `master_int`, with `cascade_sel = slave` and `vector = slave_vec`. The
  diagram is the spec; `ch01_overview/01_overview.md:196` appends a note saying
  it is illustrative only. That note is what this task deletes.
- `rtl/pic_8259/README.md` is already self-contradictory: line 34 advertises
  "cascade support for multi-level systems" and lines 56-61 list it as a
  feature, while line 177 says "No cascade." This task resolves that.

**The design constraint that shapes everything:**
This block does not acknowledge with an INTA pulse pair -- it acknowledges by
an APB READ of `PIC_INTA` (0x02C), turned into a one-cycle `inta_ack` strobe by
`pic_8259_config_regs`. So there are no CAS[2:0] lines to broadcast a slave ID
on. The equivalent, and the only honest one for this interface, is:

- the master ORs the slave's `int_out` into its cascade IR level, and
- when the level being acknowledged is a cascade level (an `ICW3.cascade` bit),
  the master's `PIC_INTA` read must FORWARD the acknowledge to the slave and
  return the SLAVE's vector instead of its own.

`inta_valid = w_ack_valid && w_running` is the single predicate driving both the
INT pin and the acknowledge, so the diversion has to happen without breaking
that invariant -- it is what guarantees a read can never acknowledge something
the pin did not offer.

**Scope:**
1. `pic_8259_config_regs`: expose `cascade[7:0]` from
   `hwif_out.PIC_ICW3.cascade.value`. ICW3 stays `sw = w` (write-only is the
   real 8259A behaviour; do NOT make it read back).
2. `pic_8259_core`: cascade port group -- slave INT in, acknowledge forward out,
   slave vector in -- and divert `inta_vector` on a cascade level.
3. `apb4_pic_8259`: role parameter plus the cascade ports. Its ONLY port-list
   consumer is `rlb_top.sv:539`; the `rtl/lint_reports/verilator/*.f` hits are
   generated artifacts, not consumers.
4. `rlb_top`: instantiate the slave PIC. Crossbar slave 9 (`0xFEC09000`) is
   currently `Reserved`, tied to `rsvd_apb_PSLVERR = 1'b1` and wired only to
   the xbar -- so the slave PIC takes an ALREADY-DECODED window and
   `apbx_xbar_1to10` does NOT need regenerating.
5. Tests: `initialize_pic` hardcodes `SNGL=1`, so no existing test touches
   cascade and none of the 33 should change. Needs a cascade-mode init path
   plus tests for: slave INT reaching master IR2, the master returning the
   SLAVE's vector, EOI to both, and a masked cascade level blocking the slave.
6. Docs: delete the "not implemented" note under Waveform 1.4, fix the IR2
   priority row, the ICW3 passages in `ch05_registers/01_register_map.md`
   (154-159, 374-377), `ch01_overview/01_overview.md:59`, the
   `pic_8259_mas_index.md` claims (32, 42) and `README.md:177`.

**Completion Criteria:**
- [x] `ICW3.cascade` reaches the core; ICW3 still reads back 0 to software
      (`config_regs` exports it from `hwif_out.PIC_ICW3.cascade.value`, which
      the regblock already emitted at `pic_8259_regs.sv:531` -- no RDL change
      and no regeneration were needed)
- [x] Slave `int_out` raises the master on its cascade level
      (`test_slave_int_raises_master`: slave INT high, master INT high, master
      IRR bit 2 latched)
- [x] A master `PIC_INTA` read on a cascade level returns the slave's vector
      and retires the level in BOTH controllers
      (`test_master_inta_returns_slave_vector`: vector 0x28 not 0x22, master
      ISR[2] and slave ISR[0] both set)
- [x] IRQ8-15 exist in `rlb_top`; slave PIC on crossbar slave 9, xbar NOT
      regenerated (confirmed: `apbx_xbar_1to10.sv` untouched)
- [x] All 33 existing PIC tests still pass (`run-apb4_pic_8259-full` 3/3 cells,
      and the two suite files have a ZERO diff -- the new init arguments are
      keyword-only, so all 34 call sites are byte-identical)
- [x] Docs no longer claim cascade is unimplemented or uncovered

**Blocks:** RLB/hpet TASK-003 (needs IRQ8 to exist before timer 1 can replace
the RTC there).

**Dependencies:** None.

---

## Outcome (2026-09-28)

**The cascade RTL landed in `fd330cb0b` with no test able to reach it** -- the
block's DUT is a bare `apb4_pic_8259`, so two PICs could not be instantiated in
the existing harness at all. That harness is now
`dv/tb/pic_8259_cascade_tb_top.sv`: master and slave cross-connected, the
slave's `int_out` driving master IR2, and **both PICs behind ONE APB port** with
`PADDR[11]` as a wrapper-level chip select (slave at +0x800). One interface
means `PIC8259TB` binds unchanged rather than needing a second master BFM. Bit
11 is masked off before the address reaches either block -- each decodes only
0x000-0x02C and would have answered an unmasked 0x80C with PSLVERR instead of
writing ICW3.

**What makes the tests mean something:** the master's own IR2 vector is 0x22 and
the slave's IR0 vector is 0x28 -- different numbers on purpose, so "the master
returned the SLAVE's vector" is a positive assertion rather than a coincidence.
RTL that forgot to divert would return 0x22 and fail loudly. The wrapper also
FORCES master IR2 from the slave rather than OR-ing it, so a test cannot fake
"the slave raised the master" by driving `irq_in[2]`. A sixth test covers the
OFF state -- a non-cascade level must still return the master's own vector --
because RTL returning `cas_vector` for every level would otherwise pass
everything else here.

**`initialize_pic` gained `cascade=`/`slave_id=`/`base_addr=`, all KEYWORD-ONLY**
so the 34 existing call sites keep writing ICW1.SNGL=1 with no ICW3 and did not
change by a byte. `base_addr` is what lets the same recipe program the slave
through the wrapper's +0x800 window.

**rlb_top integration.** The slave PIC took crossbar slave 9 (0xFEC09000), which
was already decoded and merely tied to PSLVERR -- so `apbx_xbar_1to10` was NOT
regenerated, exactly as scoped. `pic_irq_in` widened to `[15:0]` (IRQ0-7 master,
IRQ8-15 slave), the three `rsvd_apb_*` tie-off assigns are gone, and **there is
no reserved window left in the map**.

**CONSEQUENCE worth knowing, beyond the stated scope:** master IR2 is masked off
the external inputs (`& 8'hFB`) and driven from the slave's INT, because in a
PC/AT pair that level belongs to the cascade. So a boot-interrupt reroute of
IOAPIC **pin 2** now reaches nothing. `BOOT_INTX_PIC_MAP` still names legacy
input 2 -- left as the 82093AA identity mapping -- and the comment there records
the dead entry. The existing boot-intx smoke test passes only because it uses
IRQ3; this was checked, not assumed.

**Two rlb_top DV facts were false the moment the slave PIC landed**, and both
changed in the same commit: `SLAVE_RESERVED = 9` became `SLAVE_PIC_SLAVE`, and
`test_reserved_window_errors` was REPLACED by `test_slave_pic_window_responds`.
The old test asserted window 9 returns 0xDEADBEEF with PSLVERR -- against correct
hardware it now asserts exactly backwards. The replacement also writes
`pic_enable` and reads it back, which a tie-off could never do. `init_pic`'s
docstring now says single mode is a deliberate choice for a smoke test rather
than an absence of hardware.

**Verification.** `run-pic_8259_cascade-full` 3/3 cells with per-tier method
counts 6/6, 4/4, 2/2 -- every method actually ran, not just every cell.
`run-rlb_top-full` 3/3 (5/5, 4/4, 1/1), with the new window-9 test executing in
func and full and reporting three checks green. `run-apb4_pic_8259-full` 3/3.
All three RC=0 after `clean-all`. Verilator: rlb_top elaborates with SIX FEWER
warnings -- seven `rsvd_apb_*` UNUSEDSIGNAL entries gone, one
`spic_apb_PADDR[31:12]` added (the same benign upper-bits message the master PIC
and IOAPIC already carry) -- and all ten new signals are flagged-unused = 0, so
the slave is wired rather than dangling.

**Also corrected while here:** `rlb_top_tests.py` claimed "75 cells across the
area". Measured with `pytest --collect-only`: 54. The number was already stale
before this task added a root, so it was replaced with a measured figure and a
note saying how to re-measure it.
