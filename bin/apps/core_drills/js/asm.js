// asm.js -- RV32I assembler: text -> {words, listing, labels, errors} (pure).
// One section, linked at `base` (0). Pseudo-ops expand exactly as
// riscv-none-elf-as does without compressed or relaxation (li = addi, or
// lui + optional addi with the carry adjust; la = auipc + addi; call =
// auipc + jalr), so the words match GNU as bit for bit -- held by the merlin
// fixture (test/fixtures/merlin_pipe.js), which records GNU's words.
// Errors carry the 1-based line number; the first error stops nothing, so a
// learner sees every bad line at once.
var CORED = (typeof window !== 'undefined' ? window : globalThis).CORED ||
           ((typeof window !== 'undefined' ? window : globalThis).CORED = {});

(function (CORED) {
  'use strict';

  var ISA = CORED.ISA;
  var NOP = 0x00000013;

  function AsmError(msg) { this.message = msg; }

  function fail(msg) { throw new AsmError(msg); }

  function stripComment(line) {
    var i = line.indexOf('#');
    return i === -1 ? line : line.slice(0, i);
  }

  function splitOperands(s) {
    var out = [];
    var depth = 0;
    var cur = '';
    for (var i = 0; i < s.length; i++) {
      var c = s[i];
      if (c === '(') { depth++; }
      if (c === ')') { depth--; }
      if (c === ',' && depth === 0) { out.push(cur.trim()); cur = ''; } else { cur += c; }
    }
    if (cur.trim() !== '' || out.length) { out.push(cur.trim()); }
    return out;
  }

  function reg(s) {
    var r = ISA.parseReg(s);
    if (r < 0) { fail('bad register "' + s + '"'); }
    return r;
  }

  // -- expressions: term ((+|-) term)*; term = number | symbol | Nb/Nf |
  //    %hi(expr) | %lo(expr) | (expr) | -term
  function evalExpr(src, ctx) {
    var s = src.replace(/\s+/g, '');
    var pos = 0;

    function peek() { return s[pos]; }

    function parseTerm() {
      if (peek() === '-') { pos++; return -parseTerm(); }
      if (peek() === '+') { pos++; return parseTerm(); }
      if (peek() === '(') {
        pos++;
        var v = parseSum();
        if (peek() !== ')') { fail('missing ) in "' + src + '"'); }
        pos++;
        return v;
      }
      var m = /^%(hi|lo)\(/.exec(s.slice(pos));
      if (m) {
        pos += m[0].length;
        var inner = parseSum();
        if (peek() !== ')') { fail('missing ) in "' + src + '"'); }
        pos++;
        var hi = ((inner + 0x800) >>> 12) & 0xfffff;
        if (m[1] === 'hi') { return hi; }
        return ISA.sext(inner & 0xfff, 12);
      }
      m = /^(0x[0-9a-fA-F]+|0b[01]+|[0-9]+)([bf])?/.exec(s.slice(pos));
      if (m) {
        pos += m[0].length;
        if (m[2]) { return ctx.local(m[1], m[2]); }
        if (/^0b/.test(m[1])) { return parseInt(m[1].slice(2), 2); }
        return Number(m[1]);
      }
      m = /^[A-Za-z_.$][A-Za-z0-9_.$]*/.exec(s.slice(pos));
      if (m) {
        pos += m[0].length;
        return ctx.symbol(m[0]);
      }
      fail('bad expression "' + src + '"');
      return 0;
    }

    function parseSum() {
      var v = parseTerm();
      while (peek() === '+' || peek() === '-') {
        var op = s[pos++];
        var t = parseTerm();
        v = op === '+' ? v + t : v - t;
      }
      return v;
    }

    if (s === '') { fail('missing operand'); }
    var val = parseSum();
    if (pos !== s.length) { fail('bad expression "' + src + '"'); }
    return val;
  }

  function toSigned32(v) { return v | 0; }

  // GNU li for RV32 (no C): addi when it fits 12 bits signed, else lui of
  // the carry-adjusted upper part, plus addi when the low part is nonzero.
  function liExpand(rd, value) {
    var v = toSigned32(value);
    if (v >= -2048 && v <= 2047) {
      return [['addi', { rd: rd, rs1: 0, imm: v }]];
    }
    var hi = ((v + 0x800) >>> 12) & 0xfffff;
    var lo = ISA.sext(v & 0xfff, 12);
    var out = [['lui', { rd: rd, imm: hi }]];
    if (lo !== 0) { out.push(['addi', { rd: rd, rs1: rd, imm: lo }]); }
    return out;
  }

  function memOperand(s) {
    var m = /^(.*)\(\s*([A-Za-z0-9]+)\s*\)$/.exec(s.trim());
    if (!m) { fail('expected offset(reg), got "' + s + '"'); }
    return { off: m[1].trim() === '' ? '0' : m[1], rs1: reg(m[2]) };
  }

  function needOps(ops, n, mn) {
    if (ops.length !== n) {
      fail(mn + ' takes ' + n + ' operand' + (n === 1 ? '' : 's') + ', got ' + ops.length);
    }
  }

  var BRANCH_SWAP = { bgt: 'blt', ble: 'bge', bgtu: 'bltu', bleu: 'bgeu' };
  var BRANCH_ZERO = { beqz: ['beq', 'rs', 'x0'], bnez: ['bne', 'rs', 'x0'],
                      blez: ['bge', 'x0', 'rs'], bgez: ['bge', 'rs', 'x0'],
                      bltz: ['blt', 'rs', 'x0'], bgtz: ['blt', 'x0', 'rs'] };

  // Size in words of an instruction statement, known in pass 1.
  function sizeOf(mn, ops, ctx) {
    if (mn === 'la' || mn === 'call') { return 2; }
    if (mn === 'li') {
      needOps(ops, 2, 'li');
      return liExpand(0, evalExpr(ops[1], ctx.constOnly())).length;
    }
    return 1;
  }

  // Expand one statement to [[op, fields]...] at address pc (pass 2).
  function expand(mn, ops, pc, ctx) {
    var t;
    var e = ISA.entry(mn);
    if (e) {
      switch (e.fmt) {
        case 'R':
          needOps(ops, 3, mn);
          return [[mn, { rd: reg(ops[0]), rs1: reg(ops[1]), rs2: reg(ops[2]) }]];
        case 'I': case 'SH':
          needOps(ops, 3, mn);
          return [[mn, { rd: reg(ops[0]), rs1: reg(ops[1]), imm: evalExpr(ops[2], ctx) }]];
        case 'L':
          needOps(ops, 2, mn);
          t = memOperand(ops[1]);
          return [[mn, { rd: reg(ops[0]), rs1: t.rs1, imm: evalExpr(t.off, ctx) }]];
        case 'S':
          needOps(ops, 2, mn);
          t = memOperand(ops[1]);
          return [[mn, { rs2: reg(ops[0]), rs1: t.rs1, imm: evalExpr(t.off, ctx) }]];
        case 'B':
          needOps(ops, 3, mn);
          return [[mn, { rs1: reg(ops[0]), rs2: reg(ops[1]),
                         imm: evalExpr(ops[2], ctx) - pc }]];
        case 'U':
          needOps(ops, 2, mn);
          return [[mn, { rd: reg(ops[0]), imm: evalExpr(ops[1], ctx) }]];
        case 'J':
          if (ops.length === 1) {
            return [[mn, { rd: 1, imm: evalExpr(ops[0], ctx) - pc }]];
          }
          needOps(ops, 2, mn);
          return [[mn, { rd: reg(ops[0]), imm: evalExpr(ops[1], ctx) - pc }]];
        case 'JR':
          if (ops.length === 1) {
            if (/\(/.test(ops[0])) {
              t = memOperand(ops[0]);
              return [[mn, { rd: 1, rs1: t.rs1, imm: evalExpr(t.off, ctx) }]];
            }
            return [[mn, { rd: 1, rs1: reg(ops[0]), imm: 0 }]];
          }
          if (ops.length === 2) {
            if (/\(/.test(ops[1])) {
              t = memOperand(ops[1]);
              return [[mn, { rd: reg(ops[0]), rs1: t.rs1, imm: evalExpr(t.off, ctx) }]];
            }
            return [[mn, { rd: reg(ops[0]), rs1: reg(ops[1]), imm: 0 }]];
          }
          needOps(ops, 3, mn);
          return [[mn, { rd: reg(ops[0]), rs1: reg(ops[1]), imm: evalExpr(ops[2], ctx) }]];
        default:
          needOps(ops, 0, mn);
          return [[mn, {}]];
      }
    }
    if (BRANCH_SWAP[mn]) {
      needOps(ops, 3, mn);
      return [[BRANCH_SWAP[mn], { rs1: reg(ops[1]), rs2: reg(ops[0]),
                                  imm: evalExpr(ops[2], ctx) - pc }]];
    }
    if (BRANCH_ZERO[mn]) {
      needOps(ops, 2, mn);
      var z = BRANCH_ZERO[mn];
      var r = reg(ops[0]);
      return [[z[0], { rs1: z[1] === 'rs' ? r : 0, rs2: z[2] === 'rs' ? r : 0,
                       imm: evalExpr(ops[1], ctx) - pc }]];
    }
    switch (mn) {
      case 'nop': needOps(ops, 0, mn); return [['addi', { rd: 0, rs1: 0, imm: 0 }]];
      case 'mv': needOps(ops, 2, mn); return [['addi', { rd: reg(ops[0]), rs1: reg(ops[1]), imm: 0 }]];
      case 'not': needOps(ops, 2, mn); return [['xori', { rd: reg(ops[0]), rs1: reg(ops[1]), imm: -1 }]];
      case 'neg': needOps(ops, 2, mn); return [['sub', { rd: reg(ops[0]), rs1: 0, rs2: reg(ops[1]) }]];
      case 'seqz': needOps(ops, 2, mn); return [['sltiu', { rd: reg(ops[0]), rs1: reg(ops[1]), imm: 1 }]];
      case 'snez': needOps(ops, 2, mn); return [['sltu', { rd: reg(ops[0]), rs1: 0, rs2: reg(ops[1]) }]];
      case 'j': needOps(ops, 1, mn); return [['jal', { rd: 0, imm: evalExpr(ops[0], ctx) - pc }]];
      case 'jr': needOps(ops, 1, mn); return [['jalr', { rd: 0, rs1: reg(ops[0]), imm: 0 }]];
      case 'ret': needOps(ops, 0, mn); return [['jalr', { rd: 0, rs1: 1, imm: 0 }]];
      case 'li':
        needOps(ops, 2, mn);
        return liExpand(reg(ops[0]), evalExpr(ops[1], ctx.constOnly()));
      case 'la': case 'call': {
        var rd = mn === 'call' ? 1 : reg(ops[0]);
        needOps(ops, mn === 'call' ? 1 : 2, mn);
        var off = evalExpr(ops[mn === 'call' ? 0 : 1], ctx) - pc;
        var hi = ((off + 0x800) >>> 12) & 0xfffff;
        var lo = ISA.sext(off & 0xfff, 12);
        return [['auipc', { rd: rd, imm: hi }],
                [mn === 'call' ? 'jalr' : 'addi', { rd: rd, rs1: rd, imm: lo }]];
      }
      default:
        fail('unknown instruction "' + mn + '"');
        return [];
    }
  }

  // Parse into statements: {line, labels[], kind: 'insn'|'dir', name, ops, src}
  function parse(text, errors) {
    var stmts = [];
    var lines = String(text).split(/\r?\n/);
    for (var i = 0; i < lines.length; i++) {
      var raw = lines[i];
      if (!/^[\x00-\x7F]*$/.test(raw)) {
        errors.push({ line: i + 1, msg: 'non-ASCII character' });
        continue;
      }
      var s = stripComment(raw).trim();
      var labels = [];
      var m;
      while ((m = /^([A-Za-z_.$][A-Za-z0-9_.$]*|[0-9]+):/.exec(s))) {
        labels.push(m[1]);
        s = s.slice(m[0].length).trim();
      }
      var st = { line: i + 1, labels: labels, src: raw.trim() };
      if (s === '') {
        st.kind = 'none';
      } else {
        m = /^(\S+)\s*(.*)$/.exec(s);
        st.name = m[1].toLowerCase();
        st.ops = splitOperands(m[2]);
        st.kind = st.name[0] === '.' ? 'dir' : 'insn';
      }
      stmts.push(st);
    }
    return stmts;
  }

  var IGNORED = { '.text': 1, '.globl': 1, '.global': 1, '.option': 1, '.type': 1,
                  '.size': 1, '.section': 1 };

  function makeCtx(symbols, locals, here, constOnly) {
    return {
      symbol: function (name) {
        if (constOnly && !Object.prototype.hasOwnProperty.call(symbols.equ, name)) {
          fail('li needs a constant; use la for the address of "' + name + '"');
        }
        if (Object.prototype.hasOwnProperty.call(symbols.equ, name)) { return symbols.equ[name]; }
        if (Object.prototype.hasOwnProperty.call(symbols.labels, name)) { return symbols.labels[name]; }
        if (name === '.') { return here; }
        fail('undefined symbol "' + name + '"');
        return 0;
      },
      local: function (num, dir) {
        if (constOnly) { fail('li needs a constant'); }
        var list = locals[num] || [];
        var best = null;
        for (var i = 0; i < list.length; i++) {
          var a = list[i];
          if (dir === 'b' && a <= here) { best = a; }
          if (dir === 'f' && a > here && best === null) { best = a; }
        }
        if (best === null) { fail('no local label ' + num + dir); }
        return best;
      },
      constOnly: function () { return makeCtx(symbols, locals, here, true); }
    };
  }

  // assemble(text, {base}) -> {words, listing, labels, errors, ok}
  function assemble(text, opts) {
    var base = (opts && opts.base) || 0;
    var errors = [];
    var stmts = parse(text, errors);
    var symbols = { labels: {}, equ: {} };
    var locals = {};
    var pc = base;

    // Pass 1: addresses. Local numeric labels resolve against the address
    // of the statement they label (1: on its own line labels what follows).
    stmts.forEach(function (st) {
      st.addr = pc;
      st.size = 0;
      try {
        st.labels.forEach(function (l) {
          if (/^[0-9]+$/.test(l)) {
            (locals[l] = locals[l] || []).push(pc);
          } else {
            if (symbols.labels[l] !== undefined || symbols.equ[l] !== undefined) {
              fail('duplicate label "' + l + '"');
            }
            symbols.labels[l] = pc;
          }
        });
        var ctx = makeCtx(symbols, locals, pc, false);
        if (st.kind === 'dir') {
          st.size = dirSize(st, ctx, symbols);
        } else if (st.kind === 'insn') {
          st.size = 4 * sizeOf(st.name, st.ops, ctx);
        }
      } catch (e) {
        if (!(e instanceof AsmError)) { throw e; }
        errors.push({ line: st.line, msg: e.message });
        st.bad = true;
      }
      pc += st.size;
    });

    // Pass 2: encode.
    var words = [];
    var listing = [];
    stmts.forEach(function (st) {
      if (st.bad || st.kind === 'none') {
        if (st.kind === 'none' && st.labels.length) {
          listing.push({ line: st.line, addr: st.addr, words: [], src: st.src });
        }
        return;
      }
      var out = [];
      try {
        var ctx = makeCtx(symbols, locals, st.addr, false);
        if (st.kind === 'dir') {
          out = dirWords(st, ctx);
        } else {
          var parts = expand(st.name, st.ops, st.addr, ctx);
          for (var k = 0; k < parts.length; k++) {
            try {
              out.push(ISA.encode(parts[k][0], parts[k][1]));
            } catch (enc) {
              fail(enc.message);
            }
          }
          if (out.length * 4 !== st.size) { fail('internal: size changed between passes'); }
        }
      } catch (e2) {
        if (!(e2 instanceof AsmError)) { throw e2; }
        errors.push({ line: st.line, msg: e2.message });
        out = [];
        for (var z = 0; z < st.size / 4; z++) { out.push(0); }
      }
      var idx = (st.addr - base) / 4;
      for (var j = 0; j < out.length; j++) { words[idx + j] = out[j] >>> 0; }
      listing.push({ line: st.line, addr: st.addr, words: out, src: st.src });
    });
    for (var w = 0; w < words.length; w++) {
      if (words[w] === undefined) { words[w] = 0; }
    }
    // GNU as pads the end of a code section to the largest alignment it
    // used, with nops (a .balign 128 makes .text a multiple of 128 bytes).
    var maxAlign = 4;
    stmts.forEach(function (st) { if (st.align > maxAlign) { maxAlign = st.align; } });
    while ((words.length * 4) % maxAlign) { words.push(NOP); }
    errors.sort(function (a, b) { return a.line - b.line; });
    return { ok: errors.length === 0, words: words, listing: listing,
             labels: Object.assign({}, symbols.labels), errors: errors };
  }

  function dirSize(st, ctx, symbols) {
    var n = st.name;
    if (IGNORED[n]) {
      if (n === '.section' && !/^\.text/.test(st.ops[0] || '')) {
        fail('only one section (.text) is supported');
      }
      return 0;
    }
    if (n === '.equ' || n === '.set') {
      needOps(st.ops, 2, n);
      symbols.equ[st.ops[0]] = evalExpr(st.ops[1], ctx);
      return 0;
    }
    if (n === '.word') { return 4 * st.ops.length; }
    if (n === '.skip' || n === '.space' || n === '.zero') {
      var b = evalExpr(st.ops[0], ctx.constOnly());
      if (b < 0 || b % 4) { fail(n + ' size must be a multiple of 4'); }
      return b;
    }
    if (n === '.balign' || n === '.align' || n === '.p2align') {
      var a = evalExpr(st.ops[0], ctx.constOnly());
      if (n !== '.balign') { a = Math.pow(2, a); }
      if (a < 4 || (a & (a - 1))) { fail(n + ' alignment must be a power of two >= 4'); }
      if (st.ops.length > 1) { fail(n + ' fill value is not supported'); }
      st.align = a;
      return (a - (st.addr % a)) % a;
    }
    fail('unknown directive "' + n + '"');
    return 0;
  }

  function dirWords(st, ctx) {
    var n = st.name;
    var out = [];
    var i;
    if (n === '.word') {
      for (i = 0; i < st.ops.length; i++) { out.push(evalExpr(st.ops[i], ctx) >>> 0); }
    } else if (n === '.skip' || n === '.space' || n === '.zero') {
      for (i = 0; i < st.size / 4; i++) { out.push(0); }
    } else if (st.align) {
      // GNU fills alignment padding in a code section with nops.
      for (i = 0; i < st.size / 4; i++) { out.push(NOP); }
    }
    return out;
  }

  CORED.assemble = assemble;
  CORED.ASM = { assemble: assemble, liExpand: liExpand, evalExpr: function (s) {
    return evalExpr(s, makeCtx({ labels: {}, equ: {} }, {}, 0, false));
  } };
})(CORED);
