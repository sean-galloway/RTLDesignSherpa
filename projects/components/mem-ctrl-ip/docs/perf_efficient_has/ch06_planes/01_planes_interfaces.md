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

# The Settled Planes and Interfaces

## What "settled" means

The family is a stack of planes with fixed contracts between them
([common HAS, the plane stack](../../family_has/ch02_architecture/01_plane_stack.md)).
For this class two of the planes are settled across the members: the
axi4-plane at the host edge and the DFI plane at the PHY edge. A new idea for the
class is tried in the store or the scheduler and priced in the model as a
storage, arbitration or scheduling change, with the AXI4 and DFI planes held
fixed (ruling of the Micro Architect, 2026-12-19, recorded in
`vault/handbook/dv/dram-cycle-model.md:1079`).

Since 2026-12-27 the axi4-plane is one module for the whole family, not
only for this class (rulings of the Micro Architect, 2026-12-27; built the
same day): `mc_axi4_plane` is the host edge of granite, gabbro and pumice,
and there are two storage-planes behind it, `mc_store_bank_fifo` (this
class) and `mc_store_cam` (the research class). Both see the same record
interface (`common-ip/rtl/macro/mc_axi4_plane.sv:8-12`, `:130-164`).

## Block diagram

### Figure 8.1: The edges of a class member: AXI4 host port, register port, DFI to the PHY, and the observe-only counters and monitor plane

![The edges of a class member](../assets/graphviz/06_planes_interfaces.png)

**Source:** [06_planes_interfaces.dot](../assets/graphviz/06_planes_interfaces.dot)

The centre box is everything Figure 3.1 drew between the host and the DFI
plane. This figure is about what surrounds it. Top centre is the host AXI4
port. Top left is the register port and the register block behind it; its
dashed arrow is the settings, which fan out to every block. Bottom centre is
the DFI plane and the DFI pin bus. The two blocks on the right only watch:
the performance counters take event strobes, and the Ocelus monitor plane
taps the AXI4 and DFI buses. Neither drives anything back into the data path.

## The host edge: AXI4

One AXI4 slave port: AW, W, B, AR, R. The axi4-plane (`mc_axi4_plane`)
registers the channels at skid buffers and does four things
(`common-ip/rtl/macro/mc_axi4_plane.sv:14-37`):

- **It cuts each host burst into records.** A record is one page chunk of
  an AW or AR: the part of the burst over which the mapped bank and row do
  not change. It carries the bank, the row, the column of its first DRAM
  burst, the AXI id, the QoS value, its length in DRAM bursts, and the
  window that says which beats of its first and last burst the host asked
  for (`common-ip/rtl/includes/mc_rec_pkg.sv:59-69`, `:122-133`). The
  address map is applied in the intakes.
- **It pads partial bursts.** A write that does not start or end on a
  DRAM-burst boundary gets zero-strobe beats added by the write padder
  (`mc_rec_wr_pad`, `mc_axi4_plane.sv:500-520`), so the storage-plane only
  ever receives whole DRAM bursts. On the read side the plane drops the
  beats outside each burst's window before R (Chapter 7).
- **It answers the host.** One B per AW, when the storage-plane reports the
  AW done; R through the read return.
- **It holds the read return.** For this class that is the read return ring
  (`RD_RETURN_RING` 1, GC:504, BC:598; Chapter 7).

The storage-plane of this class, `mc_store_bank_fifo`, expands each record
into its DRAM bursts and queues one entry per burst (Chapter 4).

The single plane does not carry three things the per-burst plane had: read
and write combining, snarf (a read answered from a queued write), and the
shared address mapper. Both member cores stop elaboration if
`STORE_MERGE_EN`, `HAS_SNARF` or `SHARED_ADDR_MAP` is set (GC:487-489,
BC:581-583), and their combining counters read 0 (GC:697-698, BC:789-790).
The per-burst plane is archived
(`common-ip/rtl/macro/archive/mc_axi4_plane.sv`).

Three properties are the same in every member:

- **Ids are honoured, not merged.** Nothing is combined across AXI ids
  (ruling of the Micro Architect, 2026-11-03,
  `TRK/perf-efficient-ip/granite-ddr2-lpddr2/task/closed/TASK-006.md:213`).
  Combining is not built at all in this class since 2026-12-27 (above).
- **Narrow transfers are a build option.** A packing stage in the plane
  handles them when `NARROW_EN` is 1. Both cores default to 0 (GC:107,
  BC:124). The granite board build keeps 0; the gabbro board build sets 1
  (`projects/fpga-systems/Genesys2/mem-ctrl-ip/gabbro/build-gabbro/rtl/gabbro_char_top.sv:71`).
- **The AXI data width may differ from the DFI word.** Each member's top
  adds width gearing between the host port and the core; when the widths
  match the gearing is bypassed.

The address map (which address bits select the bank) is a register field.
It is the setting that decides whether consecutive addresses stay in one
bank or rotate through them, and so it is the setting behind Table 7.1.

## The register edge

The members' tops expose the generated register block's own bus (a
`s_cpuif_*` passthrough of request, address, write data, acknowledge and
read data), not an APB port. The family doctrine names APB for the host
side; the difference is listed as an open question (Chapter 14).

The register block is generated from one description per member
(`<member>_csr.rdl`) with the repository's register tool. What is in it is
the same in kind for every member: the mode-register values, every JEDEC
timing, the scheduler's policy fields, the address map, init control, status
and the counter read-backs. A newer technology adds registers; it does not
move the class's.

Configuration registers are written before traffic starts and are then
static. The board constraints declare the paths from those register fields
false paths rather than registering around them in the RTL (ruling of the
Micro Architect, 2026-11-08, `vault/handbook/fpga/cmn-infra/build-flows.md:308`).
Both rigs do so:
`projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/targets/granite/fpga/constraints/ddr2_char_top.xdc:354`
and `:364`, and
`projects/fpga-systems/Genesys2/mem-ctrl-ip/gabbro/build-gabbro/fpga/constraints/timing.xdc:37`
and `:45`. Pulses, enables and status stay timed.

diorite has its register description since 2026-12-29
(`perf-efficient-ip/diorite-ddr4-lpddr4/regs/diorite_csr.rdl`), behind the
same passthrough bus in `diorite_top_geared`
(`diorite_top_geared.sv:594`). The class's six scheduler registers sit at
the class's offsets (`SCHED_POLICY` 0x068, `SCHED_WR_WM` 0x06C,
`PAGE_POLICY_CFG` 0x070, `PAGE_TIMEOUT_CFG` 0x074, `TIMINGS_RP_AP` 0x078,
`SCHED_DIR_RP` 0x194; `diorite_csr.rdl:171`, `:509-526`, `:596`). DDR4 adds
the mode-register images `MR4`, `MR5` and `MR6` at 0x240, 0x244 and 0x248
(`diorite_csr.rdl:932`, `:954`, `:966`). diorite has no rig and no
constraint file, so no false-path declaration exists for it.

## The PHY edge: DFI

One DFI plane per DFI revision: `mc_dfi_2p1_plane` for DDR2 / LPDDR2,
`mc_dfi_3p1_plane` for DDR3, `mc_dfi_4p0_plane` for DDR4. All three do the
same five jobs: decouple or cross the controller clock and the PHY clock;
put each command on the right DFI phase; drive write data at the PHY's write
latency after each WR; open the read-enable window after each RD and capture
the return; and carry the PHY init handshake. What a revision adds
(write-leveling pins in 3.1; parity, a gear select and data-bus inversion in
4.0) is added inside that revision's plane.

The 4.0 plane is not at the level of the other two. diorite builds it
(DC:1346) and so does the research DDR4 controller, andesite. It takes one
command per DFI cycle and has no row lane, it discards the PHY's
init-complete, it has no lost-beat event and no read-busy output, and its
read and write phase inputs are unused (memory-controllers MC-066; step 1
of six, moving the DDR4 command formatter into `common-ip` as
`mc_xddr4_dfi_cmd_formatter`, is done). Data-bus inversion is not supported
by either DDR4 controller: both tie the plane's inversion enables to 0
(DC:1386-1387; memory-controllers BUG-028). Its crossings from the
controller clock to the DFI clock are an open item (memory-controllers
ISSUE-035). The plane's chapter is
`docs/shared_mas/ch_dfi_4p0_plane/01_dfi_4p0_plane.md`.

The gear ratio is the one DFI setting that must be chosen with the PHY: the
controller's phases per cycle must equal the PHY's, set identically on both
sides. It is a build parameter, not a register field, because it changes
bus widths.

## Observability

Two blocks watch and never drive.

- **Performance counters** (`mc_perf_counters`, and `mc_age_perf_counters`
  for the pool age). Event strobes from the store and the scheduler are
  counted and read back through the register block. They are a build option
  of each core (`GRANITE_PERF_CNT`, GC:111; `GABBRO_PERF_CNT`, BC:128). The
  granite board build leaves them out; the gabbro board build has them
  (Chapter 12).
- **The Ocelus monitor plane** (`mc_ocelus_plane`): bus monitors on the AXI4
  and DFI sides that emit packets on a monitor bus. A build option
  (`HAS_MON`, GC:115, BC:130), off in both board builds (Chapter 12).

diorite's core has the same two options, both off by default
(`DIORITE_PERF_CNT`, DC:129; `HAS_MON`, DC:131).

Both are documented once for the two built members in the shared MAS
chapters
([counters](../../shared_mas/ch_perf_counters/01_perf_counters.md),
[Ocelus plane](../../shared_mas/ch_ocelus_plane/01_ocelus_plane.md)).
