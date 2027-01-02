# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
#
# RTL Design Sherpa - Industry-Standard RTL Design and Verification
# https://github.com/sean-galloway/RTLDesignSherpa
#
# Module: tetrad_golden
# Purpose: Expected result lines for a gatling tetrad: what each cell's
#          alu-infer ALU returns for the operand lines a POP x0 issues, from
#          alu-infer's own golden model (alu_infer_golden, built on the
#          rtl/math reference models), and the line comparison that model's
#          tests use.
#
# Documentation: projects/components/riscv-ip/gatling-rv32i/docs/gatling_mas
# Subsystem: riscv-ip/gatling-rv32i
#
# Created: 2026-11-26

"""A bf16 cell model for the tetrad tests.

``CellModel`` takes one cell's configuration and the sequence of POP x0
invocations (operand lines plus acc_ctrl) and returns the expected
``(line, lanes)`` list a PUSH x0 retires, where ``lanes`` is the per-lane
tolerance spec ``alu_infer_golden.lanes_match`` checks.  The compare row
returns its mask, which PUSH x0 writes as ``result_line | result_flags``.
"""

import alu_infer_golden as g

BF16 = g.FP_FORMAT[g.FMT_BF16]
LANES = 2                         # 32-bit line, 2 bf16 lanes


def bf16_pool(rng, n: int) -> list:
    """Finite normal bf16 values of moderate range (no subnormals: every row
    is FTZ), so sums and products stay informative."""
    out = []
    for _ in range(n):
        sign = rng.getrandbits(1)
        exp = rng.randint(118, 136)
        man = rng.getrandbits(7)
        out.append((sign << 15) | (exp << 7) | man)
    return out


def bf16_line(rng) -> int:
    a, b = bf16_pool(rng, 2)
    return a | (b << 16)


def operand_line(rng, fmt: int) -> int:
    """One 32-bit operand line of ``fmt``: any int8 byte, or finite normal
    floats of moderate range (every row is FTZ)."""
    if fmt == g.FMT_BF16:
        return bf16_line(rng)
    if fmt == g.FMT_INT8:
        return rng.getrandbits(32)
    if fmt == g.FMT_FP32:
        return (rng.getrandbits(1) << 31) | (rng.randint(118, 136) << 23) \
            | rng.getrandbits(23)
    return g.join([(rng.getrandbits(1) << 7) | (rng.randint(5, 9) << 3)
                   | rng.getrandbits(3) for _ in range(4)], g.FMT_FP8)


class CellModel:
    """Expected results for one cell configured with ``opcode``/``sub_op``."""

    def __init__(self, opcode: int, sub_op: int = 0, threshold: int = 0,
                 fmt: int = g.FMT_BF16):
        self.opcode, self.sub_op, self.threshold = opcode, sub_op, threshold
        self.fmt = fmt
        self.model = g.Int8Model if fmt == g.FMT_INT8 else g.FpModel(fmt)
        self.bank = [0] * LANES                # fp32 accumulator, per lane

    @property
    def func_sel(self) -> int:
        return g.func_sel(self.opcode, self.sub_op, self.fmt)

    @property
    def op_lines(self) -> int:
        return 2 if self.opcode in (g.OP_ADD, g.OP_SUB, g.OP_MUL, g.OP_MAC, g.OP_MINMAX) else 1

    def step(self, a: int, b: int, acc: int) -> list:
        """One invocation: the expected lane spec of its result line."""
        a_l, b_l = g.split(a, self.fmt), g.split(b, self.fmt)
        width = g.LANE_BITS[self.fmt]
        if self.opcode == g.OP_MAC:
            assert self.fmt == g.FMT_BF16, "MAC is modelled for bf16 only"
            if acc == g.ACC_CLEAR:
                self.bank = [0] * LANES
            elif acc == g.ACC_ACCUM:
                self.bank = [g.pwl.bf16_fma_fp32(a_l[i], b_l[i], self.bank[i])
                             for i in range(LANES)]
            return [(g.view_fp32_to_bf16(v), 16, BF16, 1) for v in self.bank]
        if self.opcode == g.OP_CMP:
            imm = g.imm_lane(self.fmt, self.threshold)
            mask = sum(self.model.lt(a_l[i], b_l[i] if b_l else 0, imm, self.sub_op) << i
                       for i in range(len(a_l)))
            return [(mask, 32, None, 0)]
        exact = self.fmt == g.FMT_INT8 or self.model.exact(self.opcode)
        fmt_obj = None if exact else g.FP_FORMAT[self.fmt]
        return [(self.model.lane(self.opcode, self.sub_op, a_l[i],
                                 b_l[i] if self.op_lines == 2 else 0, 0),
                 width, fmt_obj, 0 if exact else 1) for i in range(len(a_l))]


def line_ok(got: int, spec: list) -> bool:
    return g.lanes_match(got, spec)


def spec_str(spec: list) -> str:
    return "[" + ", ".join(f"0x{v:0{w // 4}x}" for v, w, _, _ in spec) + "]"
