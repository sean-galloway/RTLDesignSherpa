# ISSUE-003: gate rv32ui smoke passes a one-cycle-stale instruction fetch

**Priority:** P3
**Status:** closed (2027-01-01)
**Owner:** TBD

**From:** reports/riscv-ip-full-audit/final-audit-report.md (2026-12-30), confirmed 2027-01-01.

Found 2027-01-01 while adding the registered-read instruction-memory cell.
Mutation: in `dv/tb/merlin_tb_top.sv`, feed `imem_rdata_q` from `imem_addr`
instead of `imem_addr_next`. GATE (`simple`, `add`, `addi`) passed 3/3; FUNC,
which adds spike lockstep and the golden diff, failed nearly every image.
Question: should gate run the golden diff on its three images? The other rungs'
rv32ui gate cells have not been checked for the same weakness.

## Resolution (2027-01-01)

The golden diff and spike lockstep now run at every level, in the merlin,
kestrel, gatling and peregrine batteries (before, `full` cells skipped them
too).  merlin gate grew to seven images (adds lw, sw, beq, jalr), and rv32ui
and fuzz run {comb, regread} x {nowait, memwait}.  Mutation checks at GATE:
the stale fetch fails every regread cell; dropping `& ~mem_wait` from
`id_ex_flush_eff` fails every memwait cell and no nowait cell.
