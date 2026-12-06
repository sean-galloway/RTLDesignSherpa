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

# The Target Design Point

## The board

The Micro Architect, 2026-09-30: "Assume k7ddrphy on genesys2 if it helps." It
helps considerably — it converts most of this specification's build-time parameters
from open to fixed, and it gives every future bandwidth number a denominator.

The board decision for *verification* is unchanged: scoria is verified against a
DFI bus functional model in simulation. What follows is the **target** the
parameters are chosen for, not a claim that a bitstream exists.

| Item | Value | Source |
|---------------|----------------------------------|-------------------------------------------------------------|
| Board | Digilent Genesys 2 | already on the bench for STREAM and RAPIDS |
| FPGA | Xilinx Kintex-7 | board |
| PHY | `s7ddrphy.K7DDRPHY`, `memtype="DDR3"`, `nphases=4` | litex-boards `digilent_genesys2` |
| DRAM | 2 x MT41J256M16, 32-bit bus | platform: 32 DQ, 4 DQS pairs, 4 DM |
| Geometry | 8 banks, 32768 rows, 1024 columns | LiteDRAM `MT41J256M16` |
| Address pins | 15 address, 3 bank | platform; matches 2^15 rows and 2^3 banks |
| System clock | 100 MHz, the same as gabbro on this board | `SCORIA_G2_ACLK_MHZ` (`scoria_pkg.sv:48`), as `GABBRO_ACLK_MHZ` (`gabbro_pkg.sv:52`); the CSR timing resets are derived at it (`scoria_csr.rdl:18-21`). Scoria's earlier point was 75 MHz (scoria BUG-003, closed) |
| Gear ratio | 1:4 | `MT41J256M16(sys_clk_freq, "1:4")` |
| DRAM clock | 400 MHz | PHY PLL output from the 200 MHz board oscillator; not derived from sys |
| Data rate | 800 MT/s -- **DDR3-800** | 2 x CK |
| **Theoretical peak** | **3200 MB/s** | 800 MT/s x 32 bit / 8 |

: The target design point

**For comparison, pumice's peak is 600 MB/s** (300 MT/s on a 16-bit bus). scoria's
target is 5.3x that, from a wider bus and a higher rate — worth stating plainly
because it changes what the front end has to sustain, not just what the DRAM can
do.

**Important — 3200 MB/s is the denominator.** The house rule is that a bandwidth
table carries the measured figure *and* the theoretical maximum. For scoria on
this target the maximum is 3200 MB/s, and a percentage quoted without it is not
a result. pumice learned this twice: once by publishing percentages that were
understated 2x because the byte counter was per-phase, and once by quoting a
figure with no peak beside it.

## What this fixes

Build-time parameters that earlier editions left open now have values. They
are carried as the `SCORIA_G2_*` constants in `scoria_pkg`
(`scoria_pkg.sv:40-50`), which the Genesys 2 harness passes to
`scoria_top_geared`; `scoria_core` and the tops keep smaller simulation
defaults (Chapter 5.2).

| Parameter | Value | Why it is forced |
|----------------|------------|----------------------------------------------------------------------------------|
| `DFI_RATE` | **4** | must equal the PHY's `nphases`, which is 4. Not a choice, and a mismatch is a functional break that presents as data corruption |
| `NUM_BANKS` | 8 | DDR3 geometry |
| row width | 15 | 32768 rows; `ROW_WIDTH` is a parameter (the family head-record row field, `MC_HEAD_ROW_W`, is 18 bits, `mc_common_pkg.sv:139`) |
| column width | 10 | 1024 columns |
| DQ width | 32 | board wiring, 2 devices in parallel |
| `NUM_RANKS` | 1 | single rank per device, both in parallel on one chip select |
| `NUM_ENTRIES` | 16 | CAM depth per direction on the board build, pumice MC-031's value (`SCORIA_G2_NUM_ENTRIES`) |

: Build-time parameters fixed by the target

**`DFI_RATE = 4` is the happy accident worth noting:** pumice also runs four DFI
phases, so the inherited DFI datapath — the async-FIFO CDC, the bubble-free
pipeline, the per-phase `_pN` signalling — transfers at the same gear ratio it
was built and measured at. Had the target been 1:2, the datapath would still
work but none of pumice's phase-level measurements would carry over.

## The JEDEC timings for this part and bin

From LiteDRAM's `MT41J256M16` definition, DDR3-800 speed bin. These are the
values the CSRs are initialized to; they remain **runtime** registers.

| Parameter | Value |
|----------------|------------------|
| `tREFI` | 7812.5 ns (64 ms / 8192) |
| `tRP`, `tRCD`, `tWR` | 13.1 ns each |
| `tRAS` | 37.5 ns |
| `tRFC` | 139 ns |
| `tFAW` | 50 ns |
| `tRRD` | max(6 nCK, 10 ns) |
| `tWTR` | max(4 nCK, 7.5 ns) |
| `tCCD` | 4 nCK |
| `tZQCS` | max(64 nCK, 80 ns) |

: DDR3-800 timings for MT41J256M16

**Note:** several are stated as max(nCK, ns), which is JEDEC's form and the
reason the CSR derivation must take the larger of the two after converting at
the operating frequency. pumice's timing derivation was corrected once for
exactly this — a formula that matched one measured point but took the wrong
branch elsewhere.

**Warning — the cycle counts derived here are only correct at the MC clock
frequency they were derived for.** Every timing CSR is a count of `aclk`
cycles (the controller clock at this design point is 100 MHz / 10 ns; the
CSR reset values are that point's counts). Change the MC clock frequency and the
whole timing set — the JEDEC table above, the init and ZQ waits, the
write-leveling windows — must be re-derived at the new frequency and
reprogrammed before traffic resumes. A stale value violates a real DRAM
timing and presents as data corruption, not as an error. There is no hardware
frequency-change protocol in this generation; reprogramming is software's job.

At CK = 400 MHz (2.5 ns), the write-leveling windows of Chapter 3.6 become
concrete: `tWLMRD` 40 nCK = 100 ns minimum, `tWLDQSEN` 25 nCK = 62.5 ns.

## What is still open

- **The scoria board clock.** The board point is now 100 MHz, gabbro's, and
  the CSR resets are derived at it. Whether FR-FCFS with eight DDR3 banks
  closes 100 MHz on the Kintex-7 has not been measured: TASK-010 ran the
  Genesys 2 gate in simulation only, with no synthesis or place and route.
  Scoria's own scheduler missed 100 MHz by about 2 ns (scoria BUG-003);
  gabbro closes 100 MHz on this board with the BANK_PICK core, and pumice
  closes 75 MHz with FR-FCFS on the Nexys A7.
- **`tWLMRD`'s maximum**, which is scoria's to define as a timeout
  (`WRLVL_TIMING1.t_wlmrd_max`, reset 4096 cycles, Chapter 3.6). With CK at
  2.5 ns a generous bound is easy to pick; the requirement is that it exists
  and reports distinctly.
- **A scoria bitstream.** The Genesys 2 simulation gate passes; no scoria
  bitstream on the common planes exists yet.
