// test_interp.js -- hand cases, then the golden: the RTL's RVFI
// rd_addr / rd_wdata / pc_wdata for every pack program, from the merlin
// fixture (merlin_tb_top, beats in retire order).
var SUITES = (typeof window !== 'undefined' ? window : globalThis).CORED_TEST_SUITES ||
             ((typeof window !== 'undefined' ? window : globalThis).CORED_TEST_SUITES = []);

(function () {
  'use strict';

  var G = typeof window !== 'undefined' ? window : globalThis;
  var CORED = G.CORED;

  function runAsm(text) {
    var a = CORED.assemble(text);
    if (!a.ok) { throw new Error(JSON.stringify(a.errors)); }
    return CORED.interp.run(a.words);
  }

  SUITES.push({
    name: 'interp: RV32I semantics, merlin halt contract, RTL RVFI golden',
    run: function (t) {
      var r = runAsm(['li x1, -8', 'srai x2, x1, 1', 'srli x3, x1, 28', 'slt x4, x1, x0',
                      'sltu x5, x1, x0', 'li x6, 0x100', 'li x7, 0x80ff', 'sh x7, 2(x6)',
                      'lw x8, 0(x6)', 'lb x9, 3(x6)', 'lbu x10, 3(x6)', 'lh x11, 2(x6)',
                      'sub x12, x0, x1', 'xori x13, x1, -1', 'sll x14, x7, x5', 'auipc x15, 0',
                      'ecall'].join('\n'));
      var x = r.regs;
      t.eq(x[2], 0xfffffffc, 'srai is arithmetic');
      t.eq(x[3], 0xf, 'srli is logical');
      t.eq(x[4], 1, 'slt signed');
      t.eq(x[5], 0, 'sltu unsigned');
      t.eq(x[8], 0x80ff0000, 'sh merges into the upper half');
      t.eq(x[9], 0xffffff80, 'lb sign-extends');
      t.eq(x[10], 0x80, 'lbu zero-extends');
      t.eq(x[11], 0xffff80ff, 'lh sign-extends');
      t.eq(x[12], 8, 'sub');
      t.eq(x[13], 7, 'xori -1 = not');
      t.eq(x[14], 0x80ff, 'sll by 0');
      t.eq(x[15], 64, 'auipc');
      t.eq(r.halt.cause, 'ecall', 'ecall halts');
      t.eq(r.trace[r.trace.length - 1].rdv, null, 'the halting instruction writes nothing');

      var j = runAsm(['li x1, 13', 'jalr x2, 0(x1)', 'ecall', 'addi x3, x0, 1', 'ecall'].join('\n'));
      t.eq(j.trace[1].target, 12, 'jalr clears bit 0 of the target');
      t.eq(j.regs[2], 8, 'jalr links pc + 4');
      t.eq(j.regs[3], 1, 'jalr landed');

      t.eq(runAsm('li x1, 2\nlw x2, 0(x1)\necall').halt.cause, 'load-misaligned', 'misaligned load halts');
      t.eq(runAsm('li x1, 1\nsh x2, 0(x1)\necall').halt.cause, 'store-misaligned', 'misaligned store halts');
      t.eq(runAsm('li x1, 6\njalr x0, 0(x1)\necall').halt.cause, 'insn-misaligned', 'misaligned jump target halts');
      t.eq(runAsm('.word 0x02000033').halt.cause, 'illegal', 'M is illegal on merlin');
      t.eq(runAsm('ebreak').halt.cause, 'ebreak', 'ebreak halts');
      var sm = runAsm(['li x1, 0x00100093', 'sw x1, 16(x0)', 'addi x0, x0, 0', 'addi x1, x0, 7', 'ecall'].join('\n'));
      t.eq(sm.regs[1], 1, 'a store into text changes what is fetched later (unified memory)');
      var csr = runAsm('li x5, 3\n.word 0x300022f3\necall');
      t.eq(csr.regs[5], 0, 'the CSR stub writes 0 (merlin ZICSR=0)');
      var seqs = r.trace.map(function (e) { return e.seq; });
      t.eq(seqs[seqs.length - 1], seqs.length - 1, 'seq numbers the trace');
      t.eq(r.trace[0].flags, null, 'flags is reserved (null) for F');

      // Golden: the RTL's retire beats.
      var F = G.CORED_FIXTURES.merlin_pipe;
      var fields = F.beatFields;
      var iRd = fields.indexOf('rd_addr');
      var iRdv = fields.indexOf('rd_wdata');
      var iPcw = fields.indexOf('pc_wdata');
      var iPc = fields.indexOf('pc');
      var iInsn = fields.indexOf('insn');
      Object.keys(F.programs).forEach(function (key) {
        var fx = F.programs[key];
        var tr = CORED.interp.run(fx.words).trace;
        t.eq(tr.length, fx.beats.length, key + ': interp retires as many instructions as the RTL');
        var bad = null;
        for (var i = 0; i < fx.beats.length && !bad; i++) {
          var b = fx.beats[i];
          var e = tr[i];
          if (!e) { bad = 'beat ' + i + ' missing'; break; }
          var rd = e.rdv === null ? 0 : e.rd;
          var rdv = e.rdv === null ? 0 : e.rdv;
          if (e.pc !== b[iPc] || e.insn !== b[iInsn] || rd !== b[iRd] || rdv !== b[iRdv] ||
              e.nextPc !== b[iPcw]) {
            bad = 'beat ' + i + ' pc 0x' + b[iPc].toString(16) + ': interp ' +
                  JSON.stringify([e.pc, rd, rdv, e.nextPc]) + ' rtl ' +
                  JSON.stringify([b[iPc], b[iRd], b[iRdv], b[iPcw]]);
          }
        }
        t.ok(!bad, key + ': rd_addr/rd_wdata/pc_wdata == RTL' + (bad ? ' (' + bad + ')' : ''));
      });
    }
  });
})();
