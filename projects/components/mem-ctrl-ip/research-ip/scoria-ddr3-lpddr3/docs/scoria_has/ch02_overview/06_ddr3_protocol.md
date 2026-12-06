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

# DDR3 and LPDDR3 Facts the Controller Depends On

This section collects the protocol facts the rest of the book relies on, so
each later chapter can refer here rather than restate them. Each row names the
block that honours it. Values are JESD79-3F (DDR3) or JESD209-3C (LPDDR3);
the MT41J256M16 numbers are in Chapter 2.4.

## Device organization

| Fact | DDR3 | LPDDR3 | Controller block |
|-------------|--------------------|--------------------|------------------------------------|
| Banks | 8 (BA[2:0]) | 8 | `NUM_BANKS = 8`; `mc_bank_timers` |
| Prefetch | 8n | 8n | one column command moves BL8 |
| Command bus | RAS#, CAS#, WE#, CS#, A, BA | 10-bit DDR CA bus | `mc_xddr3_dfi_cmd_formatter` memtype branch |
| Reset | `RESET#` pin, active low | none (CKE and the MRW reset) | `mc_xddr3_init_sequencer` |
| Mode registers | MR0 .. MR3 | MR1 .. MR63 (MRW / MRR) | `mc_xddr3_mode_register` |

: Device organization

## Burst length: BL8 and BC4

MR0[1:0] sets the burst mode: `00` fixed BL8, `01` on the fly (OTF), `10`
fixed BC4. Under OTF each RD or WR chooses with **A12**: 1 = BL8, 0 = BC4.
`mc_xddr3_mode_register` decodes all three (`mc_xddr3_mode_register.sv:135-150`).

- **tCCD is 4 nCK in every mode.** A BC4 burst occupies the bus for 2 nCK of
  data and leaves the other 2 idle; it does not let two column commands run
  closer together.
- **With OTF, the write-to-read and read-to-write turnarounds keep their BL8
  values** (WL + 4 + tWTR and RL + tCCD + 2 - WL); only fixed BC4 shortens
  them, and fixed BC4 halves every burst. This is the caveat filed with MC-037
  and was taken from memory of JESD79-3F, not checked against the spec, which
  is not in the repository.
- **Consequence:** OTF BC4 saves I/O and array power on a narrow access and
  buys no bandwidth. That is why MC-037 is under review (Chapter 3.8).
- **Today the formatter drives A12 = 0 on every column command**
  (`mc_xddr3_dfi_cmd_formatter.sv:155-189`: the address is the column, with
  A10 for auto precharge, nothing else). MR0 must therefore be programmed
  `BL = 00` (fixed BL8); programming OTF would turn every burst into BC4 and
  lose half of every write and read. Chapter 3.7.

## Latencies

| Latency | DDR3 definition | Where set | Controller use |
|--------------|---------------------------------------------------|------------|---------------------------------|
| CL | read command to first data | MR0 | read aligner window (`t_rddata_en`) |
| CWL | write command to first data; MR2[5:3] = CWL - 5, independent of CL | MR2 | write serializer delay (`t_phy_wrlat`) |
| AL | additive latency: 0, CL - 1 or CL - 2 | MR1[4:3] | RL = AL + CL, WL = AL + CWL |

: Read and write latency

DDR3 does not tie CWL to CL the way DDR2 does (DDR2 CWL = CL - 1); the mode
register decodes it separately (`mc_xddr3_mode_register.sv:197-208`). The DFI
phase CSRs (`DFI_PHASE`, `PHY_TIMING`) must be programmed from RL and WL
including AL; a non-zero AL that the DFI CSRs do not account for misplaces
every data window.

## Initialization, DLL and ZQ

`RESET#` low, release, 500 us, CKE high, tXPR, MR2, MR3, MR1 (DLL enable), MR0
(DLL reset), ZQCL, then both tDLLK (512 nCK) and tZQinit before normal
operation (JESD79-3F, "Power-up initialization"; Chapter 3.5). The MR0
DLL-reset bit is self-clearing, so DDR3 needs no second MR0 load. Periodic
ZQCS (tZQCS) and an operational ZQCL (tZQoper) keep the output drivers
calibrated; both are issued with all banks precharged.

## On-die termination

| Setting | Register | Meaning |
|--------------|---------------|----------------------------------------------------------------------|
| RTT_NOM | MR1 | termination when ODT is asserted and the device is not writing |
| RTT_WR | MR2 | dynamic ODT: termination the device switches to for the duration of a write it receives |

: DDR3 on-die termination

During init ODT is held statically low (if RTT_NOM is enabled) until init
completes. With dynamic ODT the device itself switches from RTT_NOM to RTT_WR
for the duration of each write it receives while its ODT pin is high; there is
no command for it. The formatter never asserts ODT (its per-phase ODT is
constant 0, `mc_xddr3_dfi_cmd_formatter.sv:136`); scoria holds ODT high
statically once init is done, as gabbro does (`scoria_core.sv:1302-1323`),
which is the single-rank case
dynamic ODT was designed for (Chapter 3.7). RTT_NOM and RTT_WR are values in
the MR1 / MR2 CSRs.

## Leveling

**Write leveling** (MR1[7]): the device samples CK with each DQS edge and
returns the result on DQ; the host walks the DQS delay until the result flips
(Chapter 3.6).

**MPR read leveling** (MR3[2]): with MPR enabled, every read returns a fixed
pattern from the multi-purpose register instead of the array, so the read
capture can be trained without first writing data. Scoria has no runtime MRS
path to toggle MR3 around a read sequence; on the Genesys 2 read capture is
trained by the host through the PHY's bitslip and delay CSRs (Chapter 3.6).

## Refresh

| Fact | DDR3 | LPDDR3 |
|---------------|--------------------------------------------------------|---------------------------------------|
| Refresh window | 64 ms (8192 REF per window) | 32 ms at normal temperature |
| tREFI | 7.8 us (3.9 us above 85 C) | 3.9 us all-bank |
| Postpone / pull-in | up to 8 REF postponed, up to 8 pulled in | as DDR3 for all-bank |
| Per-bank refresh | none | REFpb, bank chosen by the device in a fixed round-robin |
| Controller | `mc_xddr3_refresh_ctrl`, credits clamped 6 / 8 (`mc_xddr3_refresh_ctrl.sv:192-196`) | same block, `refpb_mode` |

: Refresh by memtype

The postpone ceiling is a hard JEDEC limit: after eight postponed refreshes
the ninth must issue. The controller clamps its postpone credit to 6, so the request
rises with a full tREFI of lead time to drain and issue the REF (Chapter 3.4).

## Power-down

DDR3 offers precharge power-down, active power-down and self-refresh through
CKE; LPDDR3 adds deep power-down. None is issued by scoria (Chapter 3.5).
