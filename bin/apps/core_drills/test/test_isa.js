// test_isa.js -- encode/decode round trip over every RV32I format and the
// immediate edges; the decoder's legal set is merlin's (rv32i_decode.sv).
var SUITES = (typeof window !== 'undefined' ? window : globalThis).CORED_TEST_SUITES ||
             ((typeof window !== 'undefined' ? window : globalThis).CORED_TEST_SUITES = []);

(function () {
  'use strict';

  var CORED = (typeof window !== 'undefined' ? window : globalThis).CORED;
  var ISA = CORED.ISA;

  var CASES = {
    R: [{ rd: 1, rs1: 2, rs2: 3 }, { rd: 31, rs1: 31, rs2: 31 }, { rd: 0, rs1: 0, rs2: 0 }],
    I: [{ rd: 5, rs1: 6, imm: 0 }, { rd: 5, rs1: 6, imm: 2047 }, { rd: 5, rs1: 6, imm: -2048 },
        { rd: 5, rs1: 6, imm: -1 }],
    L: [{ rd: 7, rs1: 8, imm: 2047 }, { rd: 7, rs1: 8, imm: -2048 }],
    JR: [{ rd: 1, rs1: 2, imm: -4 }, { rd: 0, rs1: 1, imm: 0 }],
    SH: [{ rd: 3, rs1: 4, imm: 0 }, { rd: 3, rs1: 4, imm: 31 }],
    S: [{ rs1: 9, rs2: 10, imm: 2047 }, { rs1: 9, rs2: 10, imm: -2048 }, { rs1: 9, rs2: 10, imm: 31 }],
    B: [{ rs1: 1, rs2: 2, imm: 4094 }, { rs1: 1, rs2: 2, imm: -4096 }, { rs1: 1, rs2: 2, imm: 2048 },
        { rs1: 1, rs2: 2, imm: -2 }],
    U: [{ rd: 11, imm: 0 }, { rd: 11, imm: 0xfffff }, { rd: 11, imm: 0x80000 }],
    J: [{ rd: 1, imm: 1048574 }, { rd: 1, imm: -1048576 }, { rd: 0, imm: 2048 }, { rd: 1, imm: -2 }]
  };

  var OPS = ['lui', 'auipc', 'jal', 'jalr', 'beq', 'bne', 'blt', 'bge', 'bltu', 'bgeu', 'lb', 'lh',
             'lw', 'lbu', 'lhu', 'sb', 'sh', 'sw', 'addi', 'slti', 'sltiu', 'xori', 'ori', 'andi',
             'slli', 'srli', 'srai', 'add', 'sub', 'sll', 'slt', 'sltu', 'xor', 'srl', 'sra', 'or',
             'and', 'fence', 'fence.i', 'ecall', 'ebreak'];

  SUITES.push({
    name: 'isa: encode/decode round trip, merlin legal set, disassembler',
    run: function (t) {
      OPS.forEach(function (op) {
        var e = ISA.entry(op);
        t.ok(!!e, op + ' is in the I table');
        var cases = CASES[e.fmt] || [{}];
        cases.forEach(function (f) {
          var w = ISA.encode(op, f);
          var d = ISA.decode(w);
          t.eq(d.op, op, op + ' ' + JSON.stringify(f) + ' decodes back');
          if (f.rd !== undefined && e.fmt !== 'S' && e.fmt !== 'B') { t.eq(d.rd, f.rd, op + ' rd'); }
          if (f.rs1 !== undefined) { t.eq(d.rs1, f.rs1, op + ' rs1'); }
          if (f.rs2 !== undefined) { t.eq(d.rs2, f.rs2, op + ' rs2'); }
          if (f.imm !== undefined) {
            var want = e.fmt === 'U' ? (f.imm << 12) | 0 : f.imm;
            t.eq(d.imm, want, op + ' imm ' + f.imm);
          }
        });
      });
      // GNU words for known instructions (from the merlin DV hex images).
      t.eq(ISA.encode('addi', { rd: 1, rs1: 0, imm: 10 }), 0x00a00093, 'addi x1,x0,10');
      t.eq(ISA.encode('beq', { rs1: 1, rs2: 2, imm: 8 }), 0x00208463, 'beq x1,x2,+8');
      t.eq(ISA.encode('lui', { rd: 2, imm: 0x12345 }), 0x12345137, 'lui x2,0x12345');
      t.eq(ISA.encode('jalr', { rd: 2, rs1: 1, imm: 0 }), 0x00008167, 'jalr x2,0(x1)');
      t.eq(ISA.encode('sw', { rs1: 1, rs2: 2, imm: 0 }), 0x0020a023, 'sw x2,0(x1)');
      t.eq(ISA.encode('bne', { rs1: 2, rs2: 5, imm: 32 }), 0x02511063, 'bne x2,x5,+32');
      t.eq(ISA.encode('ecall', {}), 0x00000073, 'ecall');
      // Range checks.
      t.throws(function () { ISA.encode('addi', { rd: 1, rs1: 0, imm: 2048 }); }, 'I imm 2048 rejected');
      t.throws(function () { ISA.encode('beq', { imm: 3 }); }, 'odd branch offset rejected');
      t.throws(function () { ISA.encode('slli', { imm: 32 }); }, 'shift 32 rejected');
      t.throws(function () { ISA.encode('add', { rd: 32 }); }, 'x32 rejected');
      t.throws(function () { ISA.encode('mul', {}); }, 'M is not registered');
      // merlin's decoder: what is illegal, what is a stub.
      var ill = [0x40001033, 0x02000033, 0x40001013, 0x00009067, 0x0000a063, 0x0000b063,
                 0x00003003, 0x00006003, 0x00007003, 0x00003023, 0x00004073, 0x10500073, 0x00000000];
      ill.forEach(function (w) { t.eq(ISA.decode(w).op, 'illegal', '0x' + w.toString(16) + ' illegal'); });
      t.eq(ISA.decode(0x30200073).op, 'mret_nop', 'mret decodes as a no-op (ZICSR=0)');
      t.eq(ISA.decode(0x300022f3).op, 'csr_stub', 'csrrs is the CSR stub');
      t.eq(ISA.decode(0x00008f73).op, 'ecall', 'ecall ignores the rd/rs1 fields');
      t.eq(ISA.decode(0x0ff0000f).op, 'fence', 'fence');
      // Raw fields are always the raw fields.
      var d = ISA.decode(ISA.encode('addi', { rd: 6, rs1: 7, imm: 5 }));
      t.eq(d.rs2, 5, 'addi imm[4:0] shows up as the raw rs2 field');
      t.ok(!d.readsRs2, 'but addi does not read rs2');
      t.eq(ISA.disasm(0x00208463, 8), 'beq x1,x2,0x10', 'disasm absolute branch target');
      t.eq(ISA.disasm(0x0000a183, 0), 'lw x3,0(x1)', 'disasm load');
      t.eq(ISA.parseReg('a0'), 10, 'ABI a0');
      t.eq(ISA.parseReg('fp'), 8, 'fp = s0');
      t.eq(ISA.parseReg('x32'), -1, 'x32 is not a register');
      t.deepEq(ISA.extensions(), ['I'], 'only the I extension is registered');
    }
  });
})();
