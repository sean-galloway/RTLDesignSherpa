# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway

"""andesite DRAM operating points: JEDEC nanoseconds -> programmed register values.

One place where a timing set is DERIVED rather than typed, because the
alternative has already cost this family real debugging: pumice's scheduler TB
once clocked at 100 MHz and programmed `t_rcd=3 t_rp=3 t_ras=5 t_rc=8 t_faw=6`
-- a set belonging to no part at no frequency -- and a root-cause writeup was
published against it claiming the board. The mechanism held anyway, but the
claim was false and had to be corrected.

So every number below comes out of two inputs and nothing else: the datasheet
nanoseconds, and the MC clock period. Both are quoted from the HAS design point
(Chapter 2.4), which is the authority for what andesite is built to run on.

THREE QUANTITIES, and keeping them apart is the point
----------------------------------------------------
`ns`        the JEDEC/datasheet figure.
`spacing`   the number of MC cycles that must separate the two commands:
            `ceil(ns / mc_ns)`, except tWTR, tWR and tRTW, which also carry the
            latency and the burst (`_command_ck`).
`prog`      what goes in the CSR, which is `spacing` itself.

A window programmed to N is enforced as EXACTLY N MC cycles of command spacing:
the bank timers since MC-003 (2026-10-17), the global timers since
memory-controllers BUG-004 (2026-11-18). Until BUG-004 the global timers
enforced N+1, andesite_csr.rdl stated that as the contract and this file wrote
`spacing - 1` for EVERY window -- which under-spaced the bank windows by one
cycle from MC-003 on (the stale bank-timer unit tests hid it). Programming the
datasheet cycle count is now exact for both blocks; subtracting one violates the
part. A test that wants to assert a spacing asks for `spacing`; a test that
wants to drive a port asks for `prog`; the two are equal and kept apart so a
future convention change has one place to land.

tREFI is the exception and is marked as such: it is a DEADLINE, not a minimum,
so it floors instead of ceiling and is not off-by-one adjusted.
"""

from math import ceil, floor

# ---------------------------------------------------------------------------
# The Genesys 2 design point, HAS Chapter 2.4.
#
#   2x MT41J256M16 (DDR3-800), 32-bit bus, 8 banks, row 15 / col 10
#   sys (MC) clock 100 MHz  -> 10.0 ns per MC cycle
#   DRAM clock     400 MHz  -> 2.5 ns per CK, i.e. DFI_RATE = 4
#
# Values in nanoseconds, exactly as the HAS table gives them. Where JEDEC
# specifies max(n nCK, t ns) the resolved figure is shown with its workings,
# because at CK = 2.5 ns the nCK term wins for tRRD and tWTR and the ns term
# would silently under-space.
# ---------------------------------------------------------------------------
GENESYS2_DDR3_800 = {
    'name':    'genesys2_ddr3_800',
    'mc_ns':   10.0,      # 100 MHz sys
    'ck_ns':   2.5,       # 400 MHz DRAM clock
    'dfi_rate': 4,
    'dram_bl': 8,         # BL8
    'CL': 6, 'CWL': 5,    # the DDR3-800 bin at a 400 MHz clock (JESD79-3F)
    'num_banks': 8,
    'row_width': 15,
    'col_width': 10,
    'ns': {
        'tRCD': 13.1,
        'tRP':  13.1,
        'tWR':  13.1,
        'tRAS': 37.5,
        'tRC':  37.5 + 13.1,          # tRAS + tRP
        'tRFC': 139.0,
        'tFAW': 50.0,
        'tRRD': max(6 * 2.5, 10.0),   # max(6 nCK, 10 ns) -> 15.0, nCK wins
        'tWTR': max(4 * 2.5, 7.5),    # max(4 nCK, 7.5 ns) -> 10.0, nCK wins
        'tRTP': max(4 * 2.5, 7.5),    # DDR3 tRTP, same shape -> 10.0
        'tCCD': 4 * 2.5,              # 4 nCK = one BL8 burst on the DQ bus
    },
    # A deadline, not a minimum: floor it.
    'tREFI_ns': 7812.5,               # 64 ms / 8192
}

# ---------------------------------------------------------------------------
# The andesite top suite design point (DDR4, DFI 4.0, 1:4; HAS Chapter 2.4).
#
#   DDR4-1600J speed bin, 16 flat banks {BG, BA} (4 x 4), row 14 / col 10
#   sys (MC) clock 200 MHz -> 5.0 ns per MC cycle
#   DRAM clock     800 MHz -> 1.25 ns per CK, DFI_RATE = 4
#
# Values in nanoseconds from JESD79-4A (DDR4-1600J).  tREFI is the standard
# 7.8 us ceiling; tRFC is the 2 Gb figure. tWTR is the same-bank-group value
# (tWTR_L): the controller has one tWTR for every pair of banks, so it must hold
# the longer one. The DRAM model also gets tWTR_S for the other pairs.
# ---------------------------------------------------------------------------
ANDESITE_DDR4_1600 = {
    'name':    'andesite_ddr4_1600',
    'mc_ns':   5.0,       # 200 MHz sys
    'ck_ns':   1.25,      # 800 MHz DRAM clock
    'dfi_rate': 4,
    'dram_bl': 8,         # BL8
    'CL': 11, 'CWL': 9,   # DDR4-1600J, the MR0 / MR2 resets
    'num_banks': 16,       # flat {BG, BA}: 4 bank groups x 4 banks
    'row_width': 14,
    'col_width': 10,
    'ns': {
        'tRCD': 13.75,
        'tRP':  13.75,
        'tWR':  15.0,
        'tRAS': 35.0,
        'tRC':  48.75,
        'tRFC': 260.0,
        'tFAW': 30.0,
        'tRRD': 5.0,       # tRRD_S (4 nCK)
        'tWTR': 7.5,       # tWTR_L (6 nCK)
        'tRTP': 7.5,
        'tCCD': 5.0,       # tCCD_S (4 nCK)
    },
    'tWTR_S_ns': 2.5,     # 2 nCK, DRAM model only
    'tREFI_ns': 7800.0,   # 64 ms / 8192
}


def _spacing(ns, mc_ns):
    """Datasheet ns -> MC cycles of required command spacing (at least 1)."""
    return max(1, int(ceil(ns / mc_ns)))


def _command_ck(cfg, cl, cwl):
    """The windows that start at a column command, in CK, command to command.

    The timers count from the WRITE (or READ) command, not from the end of its
    burst, so the JEDEC figure alone is short by the latency and the burst
    (memory-controllers BUG-038, which this file had):

        tWTR  WR -> RD   CWL + BL/2 + tWTR
        tWR   WR -> PRE  CWL + BL/2 + tWR
        tRTW  RD -> WR   CL + BL/2 + 2 - CWL

    Commands all go out on DFI phase 0 in these benches, so no phase margin is
    added. tRTW is the DRAM's own turnaround; a top with a PHY read window
    raises it in hardware.
    """
    half_bl = cfg['dram_bl'] // 2
    ck = {k: int(ceil(cfg['ns'][k] / cfg['ck_ns'] - 1e-9)) for k in ('tWTR', 'tWR')}
    return {
        'tWTR': cwl + half_bl + ck['tWTR'],
        'tWR':  cwl + half_bl + ck['tWR'],
        'tRTW': cl + half_bl + 2 - cwl,
    }


def dram_config(point=None, *, cl=None, cwl=None):
    """Return (spacing, prog, meta) for a named operating point.

    `spacing[k]` is the required separation in MC cycles, command to command;
    `prog[k]` is what to write to the CSR (= spacing: a window programmed to N
    enforces N); `meta` carries the clock, geometry and the point's name so a
    result can say what it measured. `cl` / `cwl` default to the point's own; a
    bench that programs other latencies passes them here too.
    """
    cfg = {
        None: ANDESITE_DDR4_1600,
        'andesite_ddr4_1600': ANDESITE_DDR4_1600,
        'genesys2_ddr3_800': GENESYS2_DDR3_800,
    }.get(point)
    if cfg is None:
        raise ValueError(
            f"unknown operating point {point!r}; andesite knows "
            f"{ANDESITE_DDR4_1600['name']} and {GENESYS2_DDR3_800['name']}")

    mc = cfg['mc_ns']
    assert abs(mc / cfg['ck_ns'] - cfg['dfi_rate']) < 1e-9, (
        f"{cfg['name']}: MC {mc} ns / CK {cfg['ck_ns']} ns is not DFI_RATE "
        f"{cfg['dfi_rate']}")
    cl = cfg['CL'] if cl is None else cl
    cwl = cfg['CWL'] if cwl is None else cwl
    spacing = {k: _spacing(v, mc) for k, v in cfg['ns'].items()}
    command_ck = _command_ck(cfg, cl, cwl)
    spacing.update({k: max(1, int(ceil(v / cfg['dfi_rate'])))
                    for k, v in command_ck.items()})
    prog = {k: v for k, v in spacing.items()}      # exactly N (BUG-004)

    # tREFI: a deadline. Floor it -- the
    # refresh engine counts down to a due time rather than blocking a command.
    spacing['tREFI'] = max(1, int(floor(cfg['tREFI_ns'] / mc)))
    prog['tREFI'] = spacing['tREFI']

    meta = {k: cfg[k] for k in ('name', 'mc_ns', 'ck_ns', 'dfi_rate',
                                'dram_bl', 'num_banks', 'row_width',
                                'col_width')}
    meta['ns'] = dict(cfg['ns'])
    meta['tREFI_ns'] = cfg['tREFI_ns']
    meta['CL'], meta['CWL'] = cl, cwl
    meta['tWTR_S_ns'] = cfg.get('tWTR_S_ns')
    meta['command_ck'] = command_ck
    return spacing, prog, meta


def describe(point=None):
    """One-line-per-timing table, for a test to log beside its result.

    A passing sim has to be able to prove which config it ran
    (feedback_sim_config_must_be_provable), and "the defaults" is not an
    answer when the defaults are what a bug hides behind.
    """
    spacing, prog, meta = dram_config(point)
    out = [f"operating point {meta['name']}: MC {meta['mc_ns']} ns "
           f"({1000.0 / meta['mc_ns']:.0f} MHz), CK {meta['ck_ns']} ns, "
           f"DFI_RATE {meta['dfi_rate']}, BL{meta['dram_bl']}, "
           f"{meta['num_banks']} banks, row {meta['row_width']} / "
           f"col {meta['col_width']}",
           f"{'timing':8s} {'ns':>8s} {'spacing':>8s} {'programmed':>11s}"]
    for k in meta['ns']:
        out.append(f"{k:8s} {meta['ns'][k]:8.1f} {spacing[k]:8d} "
                   f"{prog[k]:11d}")
    out.append(f"{'tRTW':8s} {'-':>8s} {spacing['tRTW']:8d} "
               f"{prog['tRTW']:11d}")
    out.append("command to command, CK: " + ", ".join(
        f"{k} {v}" for k, v in meta['command_ck'].items())
        + f" (CL {meta['CL']}, CWL {meta['CWL']})")
    out.append(f"{'tREFI':8s} {meta['tREFI_ns']:8.1f} {spacing['tREFI']:8d} "
               f"{prog['tREFI']:11d}   (deadline: floored)")
    return "\n".join(out)


# ---------------------------------------------------------------------------
# The same table, expressed for the DV framework's DFI slave model.
# ---------------------------------------------------------------------------
# `JedecTimings` counts in DRAM CLOCK cycles (tCK), a third unit alongside the
# ns and MC-cycle views above -- so this hands the framework NANOSECONDS and
# lets it do the conversion, rather than adding a conversion of mine for the
# same numbers.
#
# The framework vendors ddr3-1333/1600/1866 but NOT ddr3-800, and its loader
# says why: profiles are vendored "only where a public JEDEC speed bin fixes
# the numbers", otherwise build them with timings_from_params(). So that is
# what this does, from the HAS design point.


def jedec_ns(point=None, *, cl=None, cwl=None):
    """kwargs for `timings_from_params()`: the HAS ns table, in NANOSECONDS.

    Passing nanoseconds rather than a cycle count I computed myself is
    deliberate. The framework requires an explicit unit suffix on every value
    (`_ns` or `_ck`, and it raises listing the offenders if you leave it off),
    and it applies "exactly the same conversion the CSV loader does". So the
    ns -> CK step happens once, in the framework, from the datasheet figure --
    there is no second conversion of mine to disagree with it.

    That leaves exactly one table (`['ns']` above) with two consumers:

        the CONTROLLER's CSRs       <- prog[]    (MC cycles, = spacing)
        the DFI SLAVE's JEDEC model <- jedec_ns() (ns, converted by the
                                                   framework to CK cycles)

    If those ever came from different tables the slave would police a part the
    controller was not programmed for, and the disagreement would read as an
    RTL bug.

    CL and CWL default to the point's own. They are arguments rather than constants
    because MR0/MR2 are runtime values -- a test that programs a different CL
    must pass the same number here, or the slave models a different part.
    """
    _, _, meta = dram_config(point, cl=cl, cwl=cwl)
    n = meta['ns']
    extra = {} if meta['tWTR_S_ns'] is None else {'tWTR_S_ns': meta['tWTR_S_ns']}
    return dict(
        extra,
        tCK_ns=meta['ck_ns'],
        tRCD_ns=n['tRCD'],
        tRP_ns=n['tRP'],
        tRAS_min_ns=n['tRAS'],
        tRC_ns=n['tRC'],
        tWR_ns=n['tWR'],
        tWTR_ns=n['tWTR'],
        tRTP_ns=n['tRTP'],
        tRRD_ns=n['tRRD'],
        tFAW_ns=n['tFAW'],
        tREFI_ns=meta['tREFI_ns'],
        tRFC_ns=n['tRFC'],
        CL=meta['CL'],
        CWL=meta['CWL'],
        BL=meta['dram_bl'],
    )


if __name__ == "__main__":
    print(describe())
    print()
    print("DFI-slave view (ns in, the framework converts to CK):")
    for k, v in jedec_ns().items():
        print(f"  {k:14s} {v}")
