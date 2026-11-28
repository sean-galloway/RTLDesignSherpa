// interp.js -- RV32I interpreter -> dynamic trace (pure).
// The trace entry is the app's common currency (spec sec. 6); every mode
// reads it. Memory is unified (the kestrel/merlin TB arrangement), so a
// store into text changes what is fetched later. Halt follows merlin's
// contract: ecall, ebreak, illegal, a misaligned taken target or a
// misaligned load/store halts; the halting instruction is the last entry.
var CORED = (typeof window !== 'undefined' ? window : globalThis).CORED ||
           ((typeof window !== 'undefined' ? window : globalThis).CORED = {});

(function (CORED) {
  'use strict';

  var ISA = CORED.ISA;

  function u32(v) { return v >>> 0; }

  // A word memory over a plain object, copied from the image (never shared).
  function makeMem(words) {
    var m = {};
    for (var i = 0; i < words.length; i++) {
      if (words[i]) { m[i] = words[i] >>> 0; }
    }
    return {
      read: function (addr) { return m[(addr >>> 2)] || 0; },
      write: function (addr, value, strb) {
        var idx = addr >>> 2;
        var old = m[idx] || 0;
        var out = 0;
        for (var b = 0; b < 4; b++) {
          var src = ((strb >> b) & 1) ? value : old;
          out |= ((src >>> (8 * b)) & 0xff) << (8 * b);
        }
        m[idx] = out >>> 0;
      }
    };
  }

  function alu(op, a, b) {
    switch (op) {
      case 'add': return u32(a + b);
      case 'sub': return u32(a - b);
      case 'sll': return u32(a << (b & 31));
      case 'slt': return (a | 0) < (b | 0) ? 1 : 0;
      case 'sltu': return u32(a) < u32(b) ? 1 : 0;
      case 'xor': return u32(a ^ b);
      case 'srl': return u32(a) >>> (b & 31);
      case 'sra': return u32((a | 0) >> (b & 31));
      case 'or': return u32(a | b);
      case 'and': return u32(a & b);
      default: throw new Error('alu: ' + op);
    }
  }

  var IMM_ALU = { addi: 'add', slti: 'slt', sltiu: 'sltu', xori: 'xor', ori: 'or',
                  andi: 'and', slli: 'sll', srli: 'srl', srai: 'sra' };

  function branchTaken(op, a, b) {
    switch (op) {
      case 'beq': return a === b;
      case 'bne': return a !== b;
      case 'blt': return (a | 0) < (b | 0);
      case 'bge': return (a | 0) >= (b | 0);
      case 'bltu': return a < b;
      case 'bgeu': return a >= b;
      default: return false;
    }
  }

  function loadValue(op, word, addr) {
    var sh = (addr & 3) * 8;
    var v = word >>> sh;
    switch (op) {
      case 'lb': return u32(ISA.sext(v & 0xff, 8));
      case 'lbu': return v & 0xff;
      case 'lh': return u32(ISA.sext(v & 0xffff, 16));
      case 'lhu': return v & 0xffff;
      default: return word >>> 0;
    }
  }

  var SIZE = { lb: 1, lbu: 1, sb: 1, lh: 2, lhu: 2, sh: 2, lw: 4, sw: 4 };

  // step(state) -> trace entry (state is the interpreter's own copy).
  function step(st, seq) {
    var pc = st.pc;
    var insn = st.mem.read(pc);
    var d = ISA.decode(insn);
    var x = st.regs;
    var rs1v = x[d.rs1];
    var rs2v = x[d.rs2];
    var e = {
      seq: seq, pc: pc, insn: insn, op: d.op, rs1: d.rs1, rs2: d.rs2, rd: d.rd,
      rs1v: rs1v, rs2v: rs2v, rdv: null, memAddr: null, isLoad: false,
      isStore: false, ctrl: null, taken: false, target: null,
      nextPc: u32(pc + 4), halt: null, flags: null
    };
    var rdv = null;
    var f = d.fmt;
    if (f === 'R') {
      rdv = alu(d.op, rs1v, rs2v);
    } else if (f === 'I' || f === 'SH') {
      rdv = alu(IMM_ALU[d.op], rs1v, u32(d.imm));
    } else if (d.op === 'lui') {
      rdv = u32(d.imm);
    } else if (d.op === 'auipc') {
      rdv = u32(pc + d.imm);
    } else if (f === 'L' || f === 'S') {
      var addr = u32(rs1v + d.imm);
      var size = SIZE[d.op];
      e.memAddr = addr;
      if (addr % size) {
        e.halt = f === 'L' ? 'load-misaligned' : 'store-misaligned';
      } else if (f === 'L') {
        e.isLoad = true;
        rdv = loadValue(d.op, st.mem.read(addr), addr);
      } else {
        e.isStore = true;
        var strb = (size === 1 ? 1 : size === 2 ? 3 : 15) << (addr & 3);
        st.mem.write(addr & ~3, u32(rs2v << ((addr & 3) * 8)), strb);
      }
    } else if (f === 'B') {
      e.ctrl = 'br';
      e.taken = branchTaken(d.op, u32(rs1v), u32(rs2v));
      e.target = u32(pc + d.imm);
    } else if (d.op === 'jal') {
      e.ctrl = 'jal';
      e.taken = true;
      e.target = u32(pc + d.imm);
      rdv = u32(pc + 4);
    } else if (d.op === 'jalr') {
      e.ctrl = 'jalr';
      e.taken = true;
      e.target = u32((rs1v + d.imm) & ~1);
      rdv = u32(pc + 4);
    } else if (d.op === 'csr_stub') {
      rdv = 0;
    } else if (d.op === 'ecall' || d.op === 'ebreak' || d.op === 'illegal') {
      e.halt = d.op;
    }
    if (e.ctrl && e.taken) {
      if (e.target & 3) {
        e.halt = 'insn-misaligned';
      }
      e.nextPc = e.target;
    }
    if (rdv !== null && d.rd !== 0 && !e.halt) {
      x[d.rd] = rdv;
      e.rdv = rdv;
    }
    if (e.halt) { e.rdv = null; }
    if (!e.ctrl) { e.target = null; }
    st.pc = e.nextPc;
    return e;
  }

  // run(image, {resetPc, maxSteps}) -> {trace, halt, regs}
  // image: array of words (word i at byte 4i) or an assemble() result.
  function run(image, opts) {
    var words = Array.isArray(image) ? image : image.words;
    var o = opts || {};
    var st = { pc: (o.resetPc || 0) >>> 0, mem: makeMem(words), regs: [] };
    for (var r = 0; r < 32; r++) { st.regs.push(0); }
    var maxSteps = o.maxSteps || 100000;
    var trace = [];
    var halt = null;
    for (var i = 0; i < maxSteps; i++) {
      var e = step(st, i);
      trace.push(e);
      if (e.halt) { halt = { cause: e.halt, pc: e.pc }; break; }
    }
    return { trace: trace, halt: halt, regs: st.regs.slice() };
  }

  CORED.interp = { run: run, alu: alu, branchTaken: branchTaken,
                   loadValue: loadValue, makeMem: makeMem, IMM_ALU: IMM_ALU };
})(CORED);
