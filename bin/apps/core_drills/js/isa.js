// isa.js -- RV32I encode/decode tables and disassembler (pure).
// The decode set is exactly the merlin decoder's legal set
// (common-rv32i/rtl/fub/rv32i_decode.sv, M_EXT=0, ZICSR=0): anything else
// decodes as 'illegal'. Two non-table cases mirror that decoder too: a
// Zicsr encoding is the CSR stub (rd <- 0) and mret is a no-op.
// The table is keyed by extension so M/A/F can register later (spec sec. 12).
var CORED = (typeof window !== 'undefined' ? window : globalThis).CORED ||
           ((typeof window !== 'undefined' ? window : globalThis).CORED = {});

(function (CORED) {
  'use strict';

  var ABI = ['zero', 'ra', 'sp', 'gp', 'tp', 't0', 't1', 't2', 's0', 's1',
             'a0', 'a1', 'a2', 'a3', 'a4', 'a5', 'a6', 'a7', 's2', 's3', 's4',
             's5', 's6', 's7', 's8', 's9', 's10', 's11', 't3', 't4', 't5', 't6'];

  var OPC = { LOAD: 0x03, FENCE: 0x0f, OPIMM: 0x13, AUIPC: 0x17, STORE: 0x23,
              OP: 0x33, LUI: 0x37, BRANCH: 0x63, JALR: 0x67, JAL: 0x6f,
              SYSTEM: 0x73 };

  // fmt: R, I (alu imm), SH (shift imm), L (load), S, B, U, J, JR (jalr),
  // SYS (fixed imm12), FENCE (fixed word when assembled).
  var EXT = {};
  var ORDER = [];
  var BY_OP = {};

  function register(ext, entries) {
    if (EXT[ext]) { throw new Error('extension ' + ext + ' already registered'); }
    EXT[ext] = entries.slice();
    ORDER.push(ext);
    entries.forEach(function (e) { BY_OP[e.op] = e; });
  }

  register('I', [
    { op: 'lui', fmt: 'U', opcode: OPC.LUI },
    { op: 'auipc', fmt: 'U', opcode: OPC.AUIPC },
    { op: 'jal', fmt: 'J', opcode: OPC.JAL },
    { op: 'jalr', fmt: 'JR', opcode: OPC.JALR, f3: 0 },
    { op: 'beq', fmt: 'B', opcode: OPC.BRANCH, f3: 0 },
    { op: 'bne', fmt: 'B', opcode: OPC.BRANCH, f3: 1 },
    { op: 'blt', fmt: 'B', opcode: OPC.BRANCH, f3: 4 },
    { op: 'bge', fmt: 'B', opcode: OPC.BRANCH, f3: 5 },
    { op: 'bltu', fmt: 'B', opcode: OPC.BRANCH, f3: 6 },
    { op: 'bgeu', fmt: 'B', opcode: OPC.BRANCH, f3: 7 },
    { op: 'lb', fmt: 'L', opcode: OPC.LOAD, f3: 0 },
    { op: 'lh', fmt: 'L', opcode: OPC.LOAD, f3: 1 },
    { op: 'lw', fmt: 'L', opcode: OPC.LOAD, f3: 2 },
    { op: 'lbu', fmt: 'L', opcode: OPC.LOAD, f3: 4 },
    { op: 'lhu', fmt: 'L', opcode: OPC.LOAD, f3: 5 },
    { op: 'sb', fmt: 'S', opcode: OPC.STORE, f3: 0 },
    { op: 'sh', fmt: 'S', opcode: OPC.STORE, f3: 1 },
    { op: 'sw', fmt: 'S', opcode: OPC.STORE, f3: 2 },
    { op: 'addi', fmt: 'I', opcode: OPC.OPIMM, f3: 0 },
    { op: 'slti', fmt: 'I', opcode: OPC.OPIMM, f3: 2 },
    { op: 'sltiu', fmt: 'I', opcode: OPC.OPIMM, f3: 3 },
    { op: 'xori', fmt: 'I', opcode: OPC.OPIMM, f3: 4 },
    { op: 'ori', fmt: 'I', opcode: OPC.OPIMM, f3: 6 },
    { op: 'andi', fmt: 'I', opcode: OPC.OPIMM, f3: 7 },
    { op: 'slli', fmt: 'SH', opcode: OPC.OPIMM, f3: 1, f7: 0x00 },
    { op: 'srli', fmt: 'SH', opcode: OPC.OPIMM, f3: 5, f7: 0x00 },
    { op: 'srai', fmt: 'SH', opcode: OPC.OPIMM, f3: 5, f7: 0x20 },
    { op: 'add', fmt: 'R', opcode: OPC.OP, f3: 0, f7: 0x00 },
    { op: 'sub', fmt: 'R', opcode: OPC.OP, f3: 0, f7: 0x20 },
    { op: 'sll', fmt: 'R', opcode: OPC.OP, f3: 1, f7: 0x00 },
    { op: 'slt', fmt: 'R', opcode: OPC.OP, f3: 2, f7: 0x00 },
    { op: 'sltu', fmt: 'R', opcode: OPC.OP, f3: 3, f7: 0x00 },
    { op: 'xor', fmt: 'R', opcode: OPC.OP, f3: 4, f7: 0x00 },
    { op: 'srl', fmt: 'R', opcode: OPC.OP, f3: 5, f7: 0x00 },
    { op: 'sra', fmt: 'R', opcode: OPC.OP, f3: 5, f7: 0x20 },
    { op: 'or', fmt: 'R', opcode: OPC.OP, f3: 6, f7: 0x00 },
    { op: 'and', fmt: 'R', opcode: OPC.OP, f3: 7, f7: 0x00 },
    { op: 'fence', fmt: 'FENCE', opcode: OPC.FENCE, f3: 0, word: 0x0ff0000f },
    { op: 'fence.i', fmt: 'FENCE', opcode: OPC.FENCE, f3: 1, word: 0x0000100f },
    { op: 'ecall', fmt: 'SYS', opcode: OPC.SYSTEM, f3: 0, imm12: 0x000 },
    { op: 'ebreak', fmt: 'SYS', opcode: OPC.SYSTEM, f3: 0, imm12: 0x001 }
  ]);

  function sext(v, bits) {
    var s = 32 - bits;
    return (v << s) >> s;
  }

  function immOf(fmt, w) {
    switch (fmt) {
      case 'I': case 'L': case 'JR': case 'SH': case 'SYS':
        return w >> 20;
      case 'S':
        return ((w >> 25) << 5) | ((w >>> 7) & 0x1f);
      case 'B':
        return sext((((w >>> 31) & 1) << 12) | (((w >>> 7) & 1) << 11) |
                    (((w >>> 25) & 0x3f) << 5) | (((w >>> 8) & 0xf) << 1), 13);
      case 'U':
        return (w & 0xfffff000) | 0;
      case 'J':
        return sext((((w >>> 31) & 1) << 20) | (((w >>> 12) & 0xff) << 12) |
                    (((w >>> 20) & 1) << 11) | (((w >>> 21) & 0x3ff) << 1), 21);
      default:
        return 0;
    }
  }

  function match(e, w) {
    var opcode = w & 0x7f;
    var f3 = (w >>> 12) & 7;
    var f7 = (w >>> 25) & 0x7f;
    if (e.opcode !== opcode) { return false; }
    if (e.fmt === 'U' || e.fmt === 'J') { return true; }
    if (e.f3 !== f3) { return false; }
    if (e.fmt === 'R' || e.fmt === 'SH') { return e.f7 === f7; }
    if (e.fmt === 'SYS') { return ((w >>> 20) & 0xfff) === e.imm12; }
    return true;
  }

  // decode(word) -> {op, fmt, ext, rd, rs1, rs2, imm, f3, opcode, word,
  //                  readsRs1, readsRs2, writesRd}
  // rd/rs1/rs2 are the RAW fields insn[11:7]/[19:15]/[24:20], always.
  function decode(word) {
    var w = word | 0;
    var base = {
      word: word >>> 0, opcode: w & 0x7f, f3: (w >>> 12) & 7,
      rd: (w >>> 7) & 0x1f, rs1: (w >>> 15) & 0x1f, rs2: (w >>> 20) & 0x1f
    };
    var found = null;
    for (var x = 0; x < ORDER.length && !found; x++) {
      var list = EXT[ORDER[x]];
      for (var i = 0; i < list.length; i++) {
        if (match(list[i], w)) { found = { e: list[i], ext: ORDER[x] }; break; }
      }
    }
    var d = {
      word: base.word, opcode: base.opcode, f3: base.f3, rd: base.rd,
      rs1: base.rs1, rs2: base.rs2, op: 'illegal', fmt: null, ext: null,
      imm: 0, readsRs1: false, readsRs2: false, writesRd: false
    };
    if (found) {
      var f = found.e.fmt;
      d.op = found.e.op;
      d.fmt = f;
      d.ext = found.ext;
      d.imm = immOf(f, w);
      if (f === 'SH') { d.imm = (w >>> 20) & 0x1f; }
      d.readsRs1 = ['R', 'I', 'SH', 'L', 'S', 'B', 'JR'].indexOf(f) !== -1;
      d.readsRs2 = ['R', 'S', 'B'].indexOf(f) !== -1;
      d.writesRd = ['R', 'I', 'SH', 'L', 'U', 'J', 'JR'].indexOf(f) !== -1;
    } else if (base.opcode === OPC.SYSTEM && base.f3 !== 0 && base.f3 !== 4) {
      d.op = 'csr_stub';            // ZICSR=0: rd <- 0, nothing else
      d.fmt = 'CSR';
      d.writesRd = true;
    } else if (base.opcode === OPC.SYSTEM && base.f3 === 0 &&
               ((w >>> 20) & 0xfff) === 0x302) {
      d.op = 'mret_nop';            // ZICSR=0: decodes as no operation
      d.fmt = 'SYS';
    }
    return d;
  }

  function checkReg(r, what) {
    if (typeof r !== 'number' || r < 0 || r > 31 || r !== Math.floor(r)) {
      throw new Error(what + ' is not a register');
    }
  }

  function checkRange(v, lo, hi, what) {
    if (typeof v !== 'number' || v !== Math.floor(v) || v < lo || v > hi) {
      throw new Error(what + ' ' + v + ' out of range [' + lo + ', ' + hi + ']');
    }
  }

  // encode(op, {rd, rs1, rs2, imm}) -> unsigned word. Throws on a bad field.
  // B/J imm is the byte offset; U imm is the 20-bit upper value (as GNU's
  // `lui rd, 0x12345`).
  function encode(op, f) {
    var e = BY_OP[op];
    if (!e) { throw new Error('unknown instruction ' + op); }
    f = f || {};
    var rd = f.rd || 0;
    var rs1 = f.rs1 || 0;
    var rs2 = f.rs2 || 0;
    var imm = f.imm || 0;
    var w;
    switch (e.fmt) {
      case 'R':
        checkReg(rd, 'rd'); checkReg(rs1, 'rs1'); checkReg(rs2, 'rs2');
        w = (e.f7 << 25) | (rs2 << 20) | (rs1 << 15) | (e.f3 << 12) | (rd << 7) | e.opcode;
        break;
      case 'I': case 'L': case 'JR':
        checkReg(rd, 'rd'); checkReg(rs1, 'rs1');
        checkRange(imm, -2048, 2047, 'immediate');
        w = ((imm & 0xfff) << 20) | (rs1 << 15) | (e.f3 << 12) | (rd << 7) | e.opcode;
        break;
      case 'SH':
        checkReg(rd, 'rd'); checkReg(rs1, 'rs1');
        checkRange(imm, 0, 31, 'shift amount');
        w = (e.f7 << 25) | (imm << 20) | (rs1 << 15) | (e.f3 << 12) | (rd << 7) | e.opcode;
        break;
      case 'S':
        checkReg(rs1, 'rs1'); checkReg(rs2, 'rs2');
        checkRange(imm, -2048, 2047, 'offset');
        w = (((imm >> 5) & 0x7f) << 25) | (rs2 << 20) | (rs1 << 15) |
            (e.f3 << 12) | ((imm & 0x1f) << 7) | e.opcode;
        break;
      case 'B':
        checkReg(rs1, 'rs1'); checkReg(rs2, 'rs2');
        checkRange(imm, -4096, 4094, 'branch offset');
        if (imm & 1) { throw new Error('branch offset ' + imm + ' is odd'); }
        w = (((imm >> 12) & 1) << 31) | (((imm >> 5) & 0x3f) << 25) |
            (rs2 << 20) | (rs1 << 15) | (e.f3 << 12) |
            (((imm >> 1) & 0xf) << 8) | (((imm >> 11) & 1) << 7) | e.opcode;
        break;
      case 'U':
        checkReg(rd, 'rd');
        checkRange(imm, 0, 0xfffff, 'upper immediate');
        w = (imm << 12) | (rd << 7) | e.opcode;
        break;
      case 'J':
        checkReg(rd, 'rd');
        checkRange(imm, -1048576, 1048574, 'jump offset');
        if (imm & 1) { throw new Error('jump offset ' + imm + ' is odd'); }
        w = (((imm >> 20) & 1) << 31) | (((imm >> 1) & 0x3ff) << 21) |
            (((imm >> 11) & 1) << 20) | (((imm >> 12) & 0xff) << 12) |
            (rd << 7) | e.opcode;
        break;
      case 'SYS':
        w = (e.imm12 << 20) | e.opcode;
        break;
      case 'FENCE':
        w = e.word;
        break;
      default:
        throw new Error('no encoder for ' + e.fmt);
    }
    return w >>> 0;
  }

  function reg(n) { return 'x' + n; }

  function hex(v) { return '0x' + (v >>> 0).toString(16); }

  // disasm(word, pc) -> GNU-style text with xN register names (the RTL and
  // GTKW names) and absolute branch/jump targets.
  function disasm(word, pc) {
    var d = decode(word);
    pc = pc || 0;
    switch (d.fmt) {
      case 'R': return d.op + ' ' + reg(d.rd) + ',' + reg(d.rs1) + ',' + reg(d.rs2);
      case 'I': case 'SH': return d.op + ' ' + reg(d.rd) + ',' + reg(d.rs1) + ',' + d.imm;
      case 'L': case 'JR': return d.op + ' ' + reg(d.rd) + ',' + d.imm + '(' + reg(d.rs1) + ')';
      case 'S': return d.op + ' ' + reg(d.rs2) + ',' + d.imm + '(' + reg(d.rs1) + ')';
      case 'B': return d.op + ' ' + reg(d.rs1) + ',' + reg(d.rs2) + ',' + hex(pc + d.imm);
      case 'U': return d.op + ' ' + reg(d.rd) + ',' + hex(d.imm >>> 12);
      case 'J': return d.op + ' ' + reg(d.rd) + ',' + hex(pc + d.imm);
      case 'CSR': return 'csr (stub, rd <- 0) ' + reg(d.rd);
      default:
        if (d.op === 'illegal') { return 'illegal ' + hex(word); }
        return d.op === 'mret_nop' ? 'mret (no-op)' : d.op;
    }
  }

  function parseReg(name) {
    if (typeof name !== 'string') { return -1; }
    var s = name.trim().toLowerCase();
    var m = /^x([0-9]|[12][0-9]|3[01])$/.exec(s);
    if (m) { return parseInt(m[1], 10); }
    if (s === 'fp') { return 8; }
    return ABI.indexOf(s);
  }

  CORED.ISA = {
    OPC: OPC,
    ABI: ABI.slice(),
    register: register,
    extensions: function () { return ORDER.slice(); },
    entry: function (op) { return BY_OP[op] || null; },
    decode: decode,
    encode: encode,
    disasm: disasm,
    parseReg: parseReg,
    sext: sext
  };
})(CORED);
