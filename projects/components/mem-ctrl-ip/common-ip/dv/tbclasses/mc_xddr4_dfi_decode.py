# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2024-2026 sean galloway

"""JESD79-4 reading of the DDR4 command pins, shared by every DDR4 bench.

One place for what a DDR4 device does with ACT_n / RAS_n / CAS_n / WE_n and
the address bus, so the formatter test, the cmd-path test and the andesite
and diorite DFI slaves all judge the wire the same way (memory-controllers
BUG-025). The authority is the JESD79-4 command truth table (in-repo digest:
research-ip/andesite-ddr4-lpddr4/docs/simplified_ddr4/ch03_commands/
01_truth_tables.md, ACT row) and the DFI 4.0 carriage of it
(simplified_dfi_4_0/ch04_command_data_carriage/01_command_mapping.md):

    with ACT_n low, RAS_n / CAS_n / WE_n ARE row bits A16 / A15 / A14.

A device has no A16..A14 address pins of its own; it reads those three bits
from the command pins and A17, A13..A0 from the address bus. Bits a part does
not have are driven 0 ("drive ... all reserved address bits to 0",
ch02_initialization_mode_registers/02_mode_registers.md; "unused address pins
are treated as 0 inside the DRAM", ch03_commands/02_commands.md).

The controller's own contract (BUG-025 option 1) is that the full row is ALSO
on dfi_address, so the two copies of A16..A14 must agree. `check_act_row`
returns the row the device opens and raises when they do not.
"""

#: dfi_address bits a DDR4 device has no pin for: A16..A14 share the command pins.
SHARED_PIN_MASK = 0x1C000


class Ddr4ActRowError(AssertionError):
    """An ACTIVATE whose command pins and address bus name different rows."""


def ddr4_act_pins(row: int):
    """(ras_n, cas_n, we_n) a JESD79-4 ACTIVATE of `row` carries: A16, A15, A14."""
    return ((row >> 16) & 1, (row >> 15) & 1, (row >> 14) & 1)


def ddr4_act_row(address: int, ras_n: int, cas_n: int, we_n: int) -> int:
    """The row a DDR4 device opens: A17 and A13..A0 from the address bus,
    A16 / A15 / A14 from RAS_n / CAS_n / WE_n (JESD79-4, ACT_n low)."""
    return ((address & ~SHARED_PIN_MASK & 0x3FFFF)
            | ((ras_n & 1) << 16) | ((cas_n & 1) << 15) | ((we_n & 1) << 14))


def check_act_row(address: int, ras_n: int, cas_n: int, we_n: int,
                  where: str = "") -> int:
    """Return the JESD79-4 row of an ACTIVATE; raise `Ddr4ActRowError` when
    dfi_address[16:14] (the controller's own copy of the row) disagrees with
    the pins the device reads."""
    row = ddr4_act_row(address, ras_n, cas_n, we_n)
    if row != (address & 0x3FFFF):
        raise Ddr4ActRowError(
            f"{where}ACT: the device reads row 0x{row:05x} from the pins "
            f"(RAS_n/A16={ras_n} CAS_n/A15={cas_n} WE_n/A14={we_n}) but "
            f"dfi_address carries row 0x{address & 0x3FFFF:05x} "
            f"(JESD79-4: ACT_n low makes RAS_n/CAS_n/WE_n A16/A15/A14; "
            f"memory-controllers BUG-025)")
    return row


def ddr4_ca_parity(act_n: int, ras_n: int, cas_n: int, we_n: int,
                   bank: int, bg: int, address: int) -> int:
    """JESD79-4 CA parity (even): XOR of ACT_n, RAS_n/A16, CAS_n/A15,
    WE_n/A14, BG, BA, A17 and A13..A0 -- every pin once. dfi_address[16:14]
    are not pins and do not count."""
    bits = (act_n & 1, ras_n & 1, cas_n & 1, we_n & 1)
    word = (bank, bg, address & ~SHARED_PIN_MASK & 0x3FFFF)
    par = 0
    for b in bits:
        par ^= b
    for w in word:
        par ^= bin(w).count("1") & 1
    return par


#: MRS order of mc_xddr4_init_sequencer (JESD79-4 3.3.1): MR3, MR6, MR5, MR4,
#: MR2, MR1, MR0.
DDR4_INIT_MRS_ORDER = (3, 6, 5, 4, 2, 1, 0)

#: MR5 A10: data mask enable (digest ch02 02_mode_registers.md, MR5 table).
MR5_DM_EN = 1 << 10
#: MR5 A11 / A12: write DBI / read DBI enable (same table).
MR5_WR_DBI = 1 << 11
MR5_RD_DBI = 1 << 12


def ddr4_mr_index(ba: int, bg: int) -> int:
    """The mode register a DDR4 device writes on an MRS: {BG0, BA1, BA0}
    (digest ch02 02_mode_registers.md). BG1 is reserved and must be 0; that
    is the caller's check (`ddr4_init_mrs_errors`)."""
    return ((bg & 1) << 2) | (ba & 3)


def ddr4_init_mrs_errors(mrs_wire) -> list:
    """What is wrong with the init MRS stream as a DDR4 device decodes it.
    `mrs_wire` is `Ddr4ActRowCheckMixin.mrs_wire`: (cycle, bank, bg, address)
    per MRS, straight off the pins. Returns a list of messages, empty when
    the first seven MRS are MR3, MR6, MR5, MR4, MR2, MR1, MR0 with BG1 = 0
    and A17 = 0."""
    errs = []
    got = [ddr4_mr_index(bank, bg) for _, bank, bg, _ in mrs_wire]
    n = len(DDR4_INIT_MRS_ORDER)
    if tuple(got[:n]) != DDR4_INIT_MRS_ORDER:
        errs.append(
            f"a DDR4 device decodes the init MRS stream as MR{got[:n]} "
            f"({{BG0, BA1, BA0}} of (dfi_bank, dfi_bg) "
            f"{[(b, g) for _, b, g, _ in mrs_wire[:n]]}); the init sequence "
            f"is MR{list(DDR4_INIT_MRS_ORDER)}")
    for cyc, bank, bg, addr in mrs_wire:
        if (bg >> 1) & 1:
            errs.append(f"cycle {cyc}: MRS with BG1 = 1 (dfi_bg {bg}); BG1 is "
                        f"reserved on MRS and must be 0")
        if (addr >> 17) & 1:
            errs.append(f"cycle {cyc}: MRS with A17 = 1; reserved, must be 0")
    return errs


def ddr4_mr_images(mrs_wire) -> dict:
    """{MR index as the device decodes it: the last image written}."""
    return {ddr4_mr_index(bank, bg): addr for _, bank, bg, addr in mrs_wire}


#: MR0 A8: DLL reset. JESD79-4 requires it in the init MR0 (digest ch02
#: 01_initialization.md, step 7); the controllers OR it into the init MRS.
MR0_DLL_RESET = 1 << 8


def ddr4_init_wire_image(mr: int, image: int) -> int:
    """What the init MRS carries for register image `image` of MR`mr`:
    MR0 with A8 (DLL reset) ORed in; MR5 with A12 / A11 (read / write DBI,
    not supported) forced to 0; every other register as held."""
    if mr == 0:
        return image | MR0_DLL_RESET
    if mr == 5:
        return image & ~(MR5_RD_DBI | MR5_WR_DBI)
    return image


def ddr4_init_image_errors(mrs_wire, images, relies_on_dm: bool = True) -> list:
    """What is wrong with the mode-register VALUES of the last init, as the
    device decodes them. `images` is {MR index: the register image the
    controller was given}. Checks, on the last seven MRS:
      * every register carries `ddr4_init_wire_image` of its image;
      * MR0 carries DLL reset (A8);
      * MR5 never asks for DBI (A12, A11), which the controller cannot do;
      * with `relies_on_dm` (always, for a controller on mc_axi4_plane: it
        pads partial bursts with zero-strobe beats and passes narrow writes
        as strobes), MR5 enables the data mask (A10) -- with DM off a device
        ignores DM_n and overwrites every masked byte."""
    errs = []
    n = len(DDR4_INIT_MRS_ORDER)
    if len(mrs_wire) < n:
        return [f"only {len(mrs_wire)} MRS on the wire, an init sends {n}"]
    wire = ddr4_mr_images(mrs_wire[-n:])
    for mr in range(n):
        if mr not in wire:
            errs.append(f"MR{mr} was not written by the last init (a device "
                        f"saw MR{sorted(wire)})")
            continue
        want = ddr4_init_wire_image(mr, images[mr])
        if wire[mr] != want:
            errs.append(f"MR{mr} on the wire 0x{wire[mr]:04X}, the image "
                        f"0x{images[mr]:04X} should be sent as 0x{want:04X}")
    if 0 in wire and not wire[0] & MR0_DLL_RESET:
        errs.append(f"init MR0 0x{wire[0]:04X} has no DLL reset (A8)")
    if 5 in wire:
        if wire[5] & (MR5_RD_DBI | MR5_WR_DBI):
            errs.append(f"init MR5 0x{wire[5]:04X} enables DBI (A12 / A11), "
                        f"which the controller does not implement")
        if relies_on_dm and not wire[5] & MR5_DM_EN:
            errs.append(f"init MR5 0x{wire[5]:04X} has the data mask DISABLED "
                        f"(A10 = 0) while the controller relies on masking: "
                        f"every padded or narrow write would overwrite the "
                        f"masked bytes")
    return errs


#: A DDR4 device has 4 bank groups of 4 banks whatever the controller builds:
#: the DRAM models are sized by this and index a bank as {BG[1:0], BA[1:0]}
#: taken from the pins (the TB tops build phy_dfi_bank that way).
DDR4_DEVICE_BANKS = 16

#: The bank probe: (label, BG, BA). Pairs that differ ONLY in the bank group
#: (one pair per BG bit), then a pair that differs ONLY in the bank address.
DDR4_BANK_PROBE = (("BG1 pair, BG 1", 1, 1), ("BG1 pair, BG 3", 3, 1),
                   ("BG0 pair, BG 0", 0, 2), ("BG0 pair, BG 1", 1, 2),
                   ("BA pair, BA 0", 2, 0), ("BA pair, BA 3", 2, 3))


def ddr4_bank_probe_addr(bg: int, ba: int, row: int, col: int,
                         col_width: int, device_bytes: int) -> int:
    """The host byte address of device coordinates (BG, BA, row, col) on the
    DDR4 controllers' reset address map: ROW_MAJOR, device-word addressed,
    [ row | BG[1:0] | BA[1:0] | col ] above the byte offset (mc_addr_mapper
    with HAS_BG 0, 16 banks, bank_lsb = COL_WIDTH)."""
    word = (row << (col_width + 4)) | (((bg << 2) | ba) << col_width) | col
    return word * device_bytes


async def ddr4_bank_probe(write, read, peek_device, settle, *, col_width: int,
                          device_bytes: int, beat_bytes: int, row: int = 5,
                          col: int = 0x40) -> list:
    """Write distinct data to the DDR4_BANK_PROBE points, then read them all
    back, then look for each where a DDR4 device keeps it. Returns the
    error messages.

    `write(addr, int)` / `read(addr) -> int` are one AXI beat; `settle()`
    waits for the writes to reach the DRAM model; `peek_device(bg, ba, row,
    col, nbytes) -> bytes` reads the DRAM model at DEVICE coordinates.

    Two failures this is built to see: host address bits that reach no
    device coordinate (two points alias: the later write is read at both),
    and data that lands under another bank group / bank address than the
    address names (the read-back is self-consistent, the device peek is not).
    """
    errs = []
    pts = []
    for i, (label, bg, ba) in enumerate(DDR4_BANK_PROBE):
        addr = ddr4_bank_probe_addr(bg, ba, row, col, col_width, device_bytes)
        data = int.from_bytes(bytes(((0x31 * (i + 1)) + 7 * k) & 0xFF
                                    for k in range(beat_bytes)), "little")
        pts.append((label, bg, ba, addr, data))
    for label, bg, ba, addr, data in pts:
        await write(addr, data)
    await settle()
    for label, bg, ba, addr, data in pts:
        got = await read(addr)
        if got != data:
            who = [l for l, _, _, _, d in pts if d == got]
            errs.append(f"{label} (BG {bg} BA {ba}, 0x{addr:X}): read back "
                        f"0x{got:X}, wrote 0x{data:X}"
                        + (f" -- that is the data of '{who[0]}': the two "
                           f"addresses alias" if who else ""))
    for label, bg, ba, addr, data in pts:
        want = data.to_bytes(beat_bytes, "little")
        held = peek_device(bg, ba, row, col, beat_bytes)
        if held != want:
            errs.append(f"{label} (0x{addr:X}): a DDR4 device keeps this at "
                        f"BG {bg} BA {ba} row 0x{row:X} col 0x{col:X}; the "
                        f"DRAM model, keyed by the pins, holds {held.hex()} "
                        f"there, expected {want.hex()}")
    return errs


class Ddr4ActRowCheckMixin:
    """Mix into a `DFISlavePHY` subclass (ahead of it in the bases): every
    ACTIVATE the slave handles has its row rebuilt from the pins the JESD79-4
    way and held against the row on dfi_address, which is the row the stock
    model opens. A disagreement is recorded in `act_row_errors` and raised
    (a hard failure inside the sim), so the DRAM model never runs on a row
    the device would not have opened. `act_rows_checked` is the count a test
    asserts is non-zero.

    Every MRS is logged raw in `mrs_wire` as (cycle, BA = dfi_bank[1:0],
    BG = dfi_bg, address) for `ddr4_init_mrs_errors` / `ddr4_mr_images`."""

    act_rows_checked = 0

    def _handle_command(self, cmd, phase_override=None) -> None:
        name = getattr(cmd, "name", "")
        if name in ("ACT", "MRS") and not self._uses_ca_bus():
            p = self._active_phase() if phase_override is None else phase_override
            rate = self._infer_dfi_rate()
            aw = max(1, len(self.bus.address) // rate)
            addr = (int(self.bus.address.value) >> (p * aw)) & ((1 << aw) - 1)
        if name == "MRS" and not self._uses_ca_bus():
            # The pins a device reads the MR address from: BA = dfi_bank[1:0],
            # BG = dfi_bg (not in the stock BFM's signal set: the wrapper's
            # phy_dfi_bg). Kept raw; `ddr4_init_mrs_errors` judges them.
            bw = max(1, len(self.bus.bank) // rate)
            bank = (int(self.bus.bank.value) >> (p * bw)) & ((1 << bw) - 1)
            bg_sig = self.entity.phy_dfi_bg
            gw = max(1, len(bg_sig) // rate)
            bg = (int(bg_sig.value) >> (p * gw)) & ((1 << gw) - 1)
            if not hasattr(self, "mrs_wire"):
                self.mrs_wire = []
            self.mrs_wire.append((self.dram.cycle, bank & 3, bg, addr))
        if name == "ACT" and not self._uses_ca_bus():
            pins = [(int(getattr(self.bus, n).value) >> p) & 1
                    for n in ("ras_n", "cas_n", "we_n")]
            self.act_rows_checked += 1
            try:
                check_act_row(addr, *pins, where=f"cycle {self.dram.cycle}: ")
            except Ddr4ActRowError as e:
                if not hasattr(self, "act_row_errors"):
                    self.act_row_errors = []
                self.act_row_errors.append(str(e))
                raise
        super()._handle_command(cmd, phase_override)
