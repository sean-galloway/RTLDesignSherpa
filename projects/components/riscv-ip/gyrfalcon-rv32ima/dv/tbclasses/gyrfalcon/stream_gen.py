# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
#
# RTL Design Sherpa - Industry-Standard RTL Design and Verification
# https://github.com/sean-galloway/RTLDesignSherpa
#
# Module: stream_gen
# Purpose: The house random-stream generator (PRD G18): seeded,
#          constrained-random RV32IM programs that always terminate, for
#          gyrfalcon's spike-lockstep stream test.
#
# Documentation: projects/components/riscv-ip/gyrfalcon-rv32ima/PRD.md
# Subsystem: riscv-ip/gyrfalcon-rv32ima
#
# Author: sean galloway
# Created: 2026-11-30

"""Constrained-random RV32IM streams (G18).

The generator does not model values: spike is the reference, locked to the
core's retire trace instruction by instruction.  Its constraints are the
ones that keep a program legal and finite:

* Control flow only goes forward, except bounded loops: a counter (x27)
  set to 2..5, a straight-line body that never writes it, and a
  decrement-and-branch back.  Jumps (JAL, and JALR through x28) skip
  forward over wrong-path filler, which may hold anything straight-line,
  memory operations included, so squashed work reaches the core.
* Memory operations address the data area through x31 (never written)
  with offsets aligned to the access size.
* Traps: ``ecall`` and an all-zero word (illegal).  The handler (x30,
  swapped through mscratch) returns to mepc + 4.
* CSR reads only of registers spike and the core agree on (mtvec, misa,
  mie): no counters.

Two shapes are there for the predictor and the checkpoints (stage 4): a
loop whose body holds a JAL and a branch on the counter's parity, so the
BTB sees the same control flow again (hits, a JAL followed to its target,
an alternating branch that mispredicts), and a burst of four to six
branches that all wait on one divide, so the checkpoints fill and several
branches resolve in one cycle when the quotient arrives.

Register pool x1..x26.  Draws come from a small hot set part of the time,
so neighbouring instructions depend on each other often; the pair shapes
place a dependence, a same-rd pair or two stores side by side, which
lands inside a dispatch pair or a commit pair whenever the alignment
allows (the generator does not align them: both alignments occur).

``tohost`` takes 1 at the end; every run's outcome is spike's verdict, not
the program's.
"""

import random
from dataclasses import dataclass, field

POOL = tuple(range(1, 27))
LOOP_REG = 27
JALR_REG = 28
HANDLER_REG = 30
BASE_REG = 31
DATA_BYTES = 1024
MASK32 = 0xFFFF_FFFF

ALU_RR = ("add", "sub", "sll", "slt", "sltu", "xor", "srl", "sra", "or", "and")
ALU_RI = ("addi", "slti", "sltiu", "xori", "ori", "andi")
SHIFT_I = ("slli", "srli", "srai")
M_OPS = ("mul", "mulh", "mulhsu", "mulhu", "div", "divu", "rem", "remu")
LOADS = (("lb", 1), ("lbu", 1), ("lh", 2), ("lhu", 2), ("lw", 4))
STORES = (("sb", 1), ("sh", 2), ("sw", 4))
BRANCHES = ("beq", "bne", "blt", "bge", "bltu", "bgeu")
CSRS = ("mtvec", "misa", "mie")
EDGES = (0, 1, 2, MASK32, 0x8000_0000, 0x7FFF_FFFF, 0x8000_0001, 0xFFFF_FFFE)


@dataclass
class Stream:
    """Assembly text and what the generator placed in it."""
    text: str
    seed: int
    insns: int = 0
    shapes: dict = field(default_factory=dict)


class _Gen:
    def __init__(self, rng: random.Random) -> None:
        self.rng = rng
        self.lines: list = []
        self.labels = 0
        self.insns = 0
        self.shapes: dict = {}
        self.hot = list(rng.sample(POOL, 4))

    # -- helpers ----------------------------------------------------------
    def emit(self, line: str) -> None:
        self.lines.append(f"    {line}")
        self.insns += 1

    def label(self) -> str:
        self.labels += 1
        return f"L{self.labels}"

    def place(self, name: str) -> None:
        self.lines.append(f"{name}:")

    def reg(self, exclude=()) -> int:
        """A pool register; the hot set 40% of the time (dependences)."""
        rng = self.rng
        if rng.random() < 0.4:
            hot = [r for r in self.hot if r not in exclude]
            if hot:
                return rng.choice(hot)
        return rng.choice([r for r in POOL if r not in exclude])

    def rd(self, exclude=()) -> int:
        """A destination: x0 now and then, and the hot set drifts."""
        if self.rng.random() < 0.04:
            return 0
        r = self.reg(exclude)
        if self.rng.random() < 0.1:
            self.hot[self.rng.randrange(len(self.hot))] = r
        return r

    def imm12(self) -> int:
        return self.rng.randint(-2048, 2047)

    # -- single instructions ------------------------------------------------
    def i_alu_rr(self, rd=None, rs1=None, rs2=None) -> int:
        rd = self.rd() if rd is None else rd
        rs1 = self.reg() if rs1 is None else rs1
        rs2 = self.reg() if rs2 is None else rs2
        self.emit(f"{self.rng.choice(ALU_RR)} x{rd}, x{rs1}, x{rs2}")
        return rd

    def i_alu_ri(self, rd=None, rs1=None) -> int:
        rd = self.rd() if rd is None else rd
        rs1 = self.reg() if rs1 is None else rs1
        if self.rng.random() < 0.3:
            self.emit(f"{self.rng.choice(SHIFT_I)} x{rd}, x{rs1}, {self.rng.randrange(32)}")
        else:
            self.emit(f"{self.rng.choice(ALU_RI)} x{rd}, x{rs1}, {self.imm12()}")
        return rd

    def i_upper(self) -> int:
        rd = self.rd()
        op = self.rng.choice(("lui", "auipc"))
        self.emit(f"{op} x{rd}, {self.rng.randrange(1 << 20):#x}")
        return rd

    def i_m(self, rd=None, rs1=None, rs2=None) -> int:
        rd = self.rd() if rd is None else rd
        rs1 = self.reg() if rs1 is None else rs1
        rs2 = self.reg() if rs2 is None else rs2
        self.emit(f"{self.rng.choice(M_OPS)} x{rd}, x{rs1}, x{rs2}")
        return rd

    def i_load(self, rd=None) -> int:
        op, size = self.rng.choice(LOADS)
        rd = self.rd() if rd is None else rd
        off = self.rng.randrange(0, DATA_BYTES, size)
        self.emit(f"{op} x{rd}, {off}(x{BASE_REG})")
        return rd

    def i_store(self, rs=None, off=None) -> None:
        op, size = self.rng.choice(STORES)
        rs = self.reg() if rs is None else rs
        if off is None:
            off = self.rng.randrange(0, DATA_BYTES, size)
        else:
            off -= off % size
        self.emit(f"{op} x{rs}, {off}(x{BASE_REG})")

    def straight(self, exclude_rd=()) -> None:
        """One straight-line instruction (no control flow, no traps)."""
        rng = self.rng
        pick = rng.random()
        if pick < 0.30:
            self.i_alu_rr(rd=self.rd(exclude_rd))
        elif pick < 0.50:
            self.i_alu_ri(rd=self.rd(exclude_rd))
        elif pick < 0.58:
            rd = self.rd(exclude_rd)
            op = rng.choice(("lui", "auipc"))
            self.emit(f"{op} x{rd}, {rng.randrange(1 << 20):#x}")
        elif pick < 0.72:
            self.i_m(rd=self.rd(exclude_rd))
        elif pick < 0.86:
            self.i_load(rd=self.rd(exclude_rd))
        else:
            self.i_store()

    # -- shapes -----------------------------------------------------------
    def shape_straight(self):
        for _ in range(self.rng.randint(1, 6)):
            self.straight()

    def shape_dep_pair(self):
        # The second reads the first's result: the intra-pair bypass when
        # both sit in one dispatch pair.
        a = self.i_alu_rr() if self.rng.random() < 0.5 else self.i_m()
        if a == 0:
            a = self.reg()
        if self.rng.random() < 0.5:
            self.i_alu_rr(rs1=a)
        else:
            self.i_alu_rr(rs2=a, rs1=a if self.rng.random() < 0.3 else None)

    def shape_waw_pair(self):
        rd = self.reg()
        self.i_alu_ri(rd=rd)
        if self.rng.random() < 0.5:
            self.i_alu_rr(rd=rd, rs1=rd)
        else:
            self.i_alu_ri(rd=rd)

    def shape_store_pair(self):
        # Two stores side by side: two store commits in one cycle.
        self.i_store()
        if self.rng.random() < 0.5:
            self.straight()
        self.i_store()

    def shape_store_load(self):
        off = self.rng.randrange(0, DATA_BYTES, 4)
        self.i_store(off=off)
        if self.rng.random() < 0.5:
            self.straight()
        op, size = self.rng.choice(LOADS)
        self.emit(f"{op} x{self.rd()}, {off - off % size}(x{BASE_REG})")

    def shape_alu_burst(self):
        # Independent ALU work: both ALU stations, and the second insert
        # port when one fills.
        for _ in range(self.rng.randint(4, 10)):
            if self.rng.random() < 0.6:
                self.i_alu_rr()
            else:
                self.i_alu_ri()

    def shape_branch(self):
        skip = self.label()
        self.emit(f"{self.rng.choice(BRANCHES)} x{self.reg()}, x{self.reg()}, {skip}")
        for _ in range(self.rng.randint(1, 3)):
            self.straight()
        self.place(skip)

    def shape_jal(self):
        skip = self.label()
        self.emit(f"jal x{self.rd()}, {skip}")
        for _ in range(self.rng.randint(1, 3)):
            self.straight()          # never executed
        self.place(skip)

    def shape_jalr(self):
        skip = self.label()
        self.emit(f"la x{JALR_REG}, {skip}")
        self.insns += 1               # la is two instructions
        self.emit(f"jalr x{self.rd()}, 0(x{JALR_REG})")
        for _ in range(self.rng.randint(1, 3)):
            self.straight()          # fetched behind a mispredicted JALR
        self.place(skip)

    def shape_loop(self):
        top = self.label()
        self.emit(f"li x{LOOP_REG}, {self.rng.randint(2, 5)}")
        self.place(top)
        for _ in range(self.rng.randint(3, 8)):
            self.straight(exclude_rd=(LOOP_REG,))
        self.emit(f"addi x{LOOP_REG}, x{LOOP_REG}, -1")
        self.emit(f"bnez x{LOOP_REG}, {top}")

    def shape_loop_ctl(self):
        top = self.label()
        par = self.reg()
        self.emit(f"li x{LOOP_REG}, {self.rng.randint(3, 6)}")
        self.place(top)
        self.straight(exclude_rd=(LOOP_REG,))
        skip = self.label()
        self.emit(f"jal x{self.rd((LOOP_REG,))}, {skip}")
        self.straight(exclude_rd=(LOOP_REG,))      # never executed
        self.place(skip)
        odd = self.label()
        self.emit(f"andi x{par}, x{LOOP_REG}, 1")
        self.emit(f"bnez x{par}, {odd}")           # alternates
        self.straight(exclude_rd=(LOOP_REG,))
        self.place(odd)
        self.emit(f"addi x{LOOP_REG}, x{LOOP_REG}, -1")
        self.emit(f"bnez x{LOOP_REG}, {top}")

    def shape_branch_burst(self):
        slow = self.reg()
        self.emit(f"{self.rng.choice(('div', 'divu', 'rem', 'remu'))} x{slow}, "
                  f"x{self.reg()}, x{self.reg()}")
        for _ in range(self.rng.randint(4, 6)):
            skip = self.label()
            self.emit(f"{self.rng.choice(BRANCHES)} x{slow}, x{self.reg()}, {skip}")
            self.straight(exclude_rd=(slow,))
            self.place(skip)

    def shape_csr(self):
        self.emit(f"csrr x{self.rd()}, {self.rng.choice(CSRS)}")

    def shape_trap(self):
        if self.rng.random() < 0.5:
            self.emit("ecall")
        else:
            self.emit(".word 0")      # illegal

    def shape_fence(self):
        self.emit(self.rng.choice(("fence", "fence", "fence.i")))

    def shape_reload(self):
        for _ in range(2):
            rd = self.reg()
            self.emit(f"li x{rd}, {self.rng.choice(EDGES):#x}")
            self.insns += 1

    SHAPES = (("straight", 22), ("dep_pair", 12), ("waw_pair", 6), ("store_pair", 8),
              ("store_load", 6), ("alu_burst", 8), ("branch", 10), ("jal", 4),
              ("jalr", 4), ("loop", 6), ("csr", 3), ("trap", 2), ("fence", 2),
              ("reload", 3), ("loop_ctl", 5), ("branch_burst", 4))

    # -- program ----------------------------------------------------------
    def build(self, blocks: int) -> list:
        out = self.lines
        out += [".section .text", ".globl _start", "_start:"]
        self.emit(f"la x{HANDLER_REG}, trap_handler")
        self.emit(f"csrw mtvec, x{HANDLER_REG}")
        self.emit(f"la x{BASE_REG}, data")
        for r in POOL:
            self.emit(f"li x{r}, {self.rng.choice(EDGES + (self.rng.getrandbits(32),) * 4):#x}")
        names = [n for n, _ in self.SHAPES]
        weights = [w for _, w in self.SHAPES]
        for _ in range(blocks):
            name = self.rng.choices(names, weights)[0]
            self.shapes[name] = self.shapes.get(name, 0) + 1
            getattr(self, f"shape_{name}")()
        self.emit(f"la x{JALR_REG}, tohost")
        self.emit(f"li x{HANDLER_REG}, 1")
        self.emit(f"sw x{HANDLER_REG}, 0(x{JALR_REG})")
        out.append("1:")
        self.emit("j 1b")
        out.append("trap_handler:")
        self.emit(f"csrrw x{HANDLER_REG}, mscratch, x{HANDLER_REG}")
        self.emit(f"csrr x{HANDLER_REG}, mepc")
        self.emit(f"addi x{HANDLER_REG}, x{HANDLER_REG}, 4")
        self.emit(f"csrw mepc, x{HANDLER_REG}")
        self.emit(f"csrrw x{HANDLER_REG}, mscratch, x{HANDLER_REG}")
        self.emit("mret")
        out += [".section .data", ".align 3",
                ".globl tohost", "tohost: .dword 0",
                ".globl fromhost", "fromhost: .dword 0",
                ".align 2", "data:"]
        out += [f"    .word {self.rng.getrandbits(32):#x}" for _ in range(DATA_BYTES // 4)]
        return out


def generate(seed: int, blocks: int) -> Stream:
    """A seeded stream of ``blocks`` shapes."""
    gen = _Gen(random.Random(seed))
    lines = gen.build(blocks)
    return Stream(text="\n".join(lines) + "\n", seed=seed, insns=gen.insns,
                  shapes=dict(gen.shapes))
