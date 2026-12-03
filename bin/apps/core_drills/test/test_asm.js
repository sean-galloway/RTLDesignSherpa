// test_asm.js -- labels, pseudo expansion, directives and errors.
// Golden: every pack program assembles to the words GNU as produced, as the
// merlin fixture records them (test_merlin_drill_fixture.py checks GNU
// against the app before it writes the fixture).
var SUITES = (typeof window !== 'undefined' ? window : globalThis).CORED_TEST_SUITES ||
             ((typeof window !== 'undefined' ? window : globalThis).CORED_TEST_SUITES = []);

(function () {
  'use strict';

  var G = typeof window !== 'undefined' ? window : globalThis;
  var CORED = G.CORED;

  function words(text) {
    var a = CORED.assemble(text);
    if (!a.ok) { throw new Error(JSON.stringify(a.errors)); }
    return a.words;
  }

  function hexs(ws) { return ws.map(function (w) { return '0x' + w.toString(16); }); }

  SUITES.push({
    name: 'asm: labels, pseudo-ops, directives, errors, GNU golden words',
    run: function (t) {
      // li: GNU's expansion (addi, lui, or lui + addi with the carry adjust).
      t.deepEq(hexs(words('li x5, 5')), ['0x500293'], 'li small = addi');
      t.deepEq(hexs(words('li x5, -2048')), ['0x80000293'], 'li -2048 = addi');
      t.deepEq(hexs(words('li x5, 2048')), ['0x12b7', '0x80028293'], 'li 2048 = lui 1 + addi -2048');
      t.deepEq(hexs(words('li x5, 0x1000')), ['0x12b7'], 'li 0x1000 = lui only');
      t.deepEq(hexs(words('li x9, 0x12345fff')), ['0x123464b7', '0xfff48493'],
               'li 0x12345fff: lui 0x12346 then addi -1');
      t.deepEq(hexs(words('li x11, 0x80000000')), ['0x800005b7'], 'li 0x80000000 = lui only');
      t.deepEq(hexs(words('li x5, -1')), ['0xfff00293'], 'li -1 = addi');
      t.eq(words('li x5, 0x7ffff800').length, 2, 'li 0x7ffff800 = lui 0x80000 + addi -2048');
      // Labels, local labels, branch pseudo-ops.
      var w = words(['top:', 'addi x1, x0, 1', '1: bnez x1, 1b', 'beqz x1, 1f', 'nop', '1: j top',
                     'bgt x1, x2, top', 'ble x1, x2, top', 'ret', 'jr x5', 'mv x3, x4',
                     'jal fwd', 'fwd: jalr x6', 'ecall'].join('\n'));
      t.eq(w[1], CORED.ISA.encode('bne', { rs1: 1, rs2: 0, imm: 0 }), '1b binds the label on its own line');
      t.eq(w[2], CORED.ISA.encode('beq', { rs1: 1, rs2: 0, imm: 8 }), 'beqz 1f skips the nop');
      t.eq(w[4], CORED.ISA.encode('jal', { rd: 0, imm: -16 }), 'j top');
      t.eq(w[5], CORED.ISA.encode('blt', { rs1: 2, rs2: 1, imm: -20 }), 'bgt swaps its operands');
      t.eq(w[6], CORED.ISA.encode('bge', { rs1: 2, rs2: 1, imm: -24 }), 'ble swaps its operands');
      t.eq(w[7], 0x00008067, 'ret = jalr x0, 0(x1)');
      t.eq(w[8], CORED.ISA.encode('jalr', { rd: 0, rs1: 5, imm: 0 }), 'jr');
      t.eq(w[9], CORED.ISA.encode('addi', { rd: 3, rs1: 4, imm: 0 }), 'mv');
      t.eq(w[10], CORED.ISA.encode('jal', { rd: 1, imm: 4 }), 'jal label links ra');
      t.eq(w[11], CORED.ISA.encode('jalr', { rd: 1, rs1: 6, imm: 0 }), 'jalr rs links ra');
      // la / call: auipc + addi / jalr.
      var la = words(['la x3, data', 'call fn', 'fn: ret', 'data: .word 0xdeadbeef, 7'].join('\n'));
      t.eq(la[0], CORED.ISA.encode('auipc', { rd: 3, imm: 0 }), 'la: auipc');
      t.eq(la[1], CORED.ISA.encode('addi', { rd: 3, rs1: 3, imm: 20 }), 'la: addi of the pc offset');
      t.eq(la[3], CORED.ISA.encode('jalr', { rd: 1, rs1: 1, imm: 8 }), 'call: jalr ra, lo(ra)');
      t.deepEq(la.slice(5), [0xdeadbeef, 7], '.word');
      // Alignment pads with nops, and the section end is padded like GNU.
      var al = words(['nop', '.balign 16', 'ecall'].join('\n'));
      t.deepEq(hexs(al), ['0x13', '0x13', '0x13', '0x13', '0x73', '0x13', '0x13', '0x13'],
               '.balign 16: nop fill, end padded to 16 bytes');
      t.eq(words('.skip 8\necall').length, 3, '.skip 8');
      t.eq(words('.equ K, 12\naddi x1, x0, K')[0], CORED.ISA.encode('addi', { rd: 1, imm: 12 }), '.equ');
      t.eq(words('addi x1, x0, %lo(0x12345678)')[0], CORED.ISA.encode('addi', { rd: 1, imm: 0x678 }), '%lo');
      t.eq(words('lui x1, %hi(0x12345fff)')[0], CORED.ISA.encode('lui', { rd: 1, imm: 0x12346 }), '%hi carry');
      // Errors carry their line, and every bad line is reported.
      var bad = CORED.assemble(['addi x1, x0, 1', 'frob x1', 'addi x1, x0, 4096', 'beq x1, x2, nowhere',
                                'lw x1, x2', 'dup:', 'dup:', 'addi x40, x0, 1', 'li x1, lbl', 'lbl: .data'].join('\n'));
      t.ok(!bad.ok, 'bad program does not assemble');
      var lines = bad.errors.map(function (e) { return e.line; });
      t.deepEq(lines, [2, 3, 4, 5, 7, 8, 9, 10], 'one error per bad line, with its line number');
      t.ok(/unknown instruction/.test(bad.errors[0].msg), 'unknown mnemonic named');
      t.ok(/out of range/.test(bad.errors[1].msg), 'range error named');
      t.ok(/undefined symbol/.test(bad.errors[2].msg), 'undefined label named');
      t.ok(/duplicate label/.test(bad.errors[4].msg), 'duplicate label named');
      t.ok(!CORED.assemble('addi x1, x0, 1 # caf\u00e9').ok, 'non-ASCII rejected');
      t.eq(CORED.assemble('').words.length, 0, 'empty program');

      // Golden: GNU as words, from the merlin fixture.
      var F = G.CORED_FIXTURES && G.CORED_FIXTURES.merlin_pipe;
      t.ok(!!F, 'merlin fixture loaded');
      CORED.listPacks().filter(function (pk) { return pk.assembler !== 'gnu'; }).forEach(function (pack) {
        pack.programs.forEach(function (p) {
          var key = pack.id + '/' + p.id;
          var fx = F && F.programs[key];
          t.ok(!!fx, key + ' is in the merlin fixture');
          if (fx) { t.deepEq(CORED.assemble(p.asm).words, fx.words, key + ': words == GNU as'); }
        });
      });
    }
  });
})();
