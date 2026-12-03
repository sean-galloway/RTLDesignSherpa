// test_packs.js -- every pack validates; every program assembles, halts
// with ecall within its cycle cap, writes each register before reading it
// (the merlin regfile has no reset), has `look` cycles the model agrees
// with, and appears in the merlin fixture; every stream resolves; the
// schema rejects non-ASCII and missing citations.
var SUITES = (typeof window !== 'undefined' ? window : globalThis).CORED_TEST_SUITES ||
             ((typeof window !== 'undefined' ? window : globalThis).CORED_TEST_SUITES = []);

(function () {
  'use strict';

  var G = typeof window !== 'undefined' ? window : globalThis;
  var CORED = G.CORED;
  var CYCLE_CAP = 2000;

  var EXPECT_KEYS = { fwdA: 'fwdA', fwdB: 'fwdB', stallLu: 'stallLu', stallLdbr: 'stallLdbr',
                      exFlush: 'exFlush' };

  function readsBeforeWrite(trace) {
    var written = { 0: true };
    for (var i = 0; i < trace.length; i++) {
      var e = trace[i];
      var d = CORED.ISA.decode(e.insn);
      if (d.readsRs1 && !written[d.rs1]) { return 'pc 0x' + e.pc.toString(16) + ' reads x' + d.rs1; }
      if (d.readsRs2 && !written[d.rs2]) { return 'pc 0x' + e.pc.toString(16) + ' reads x' + d.rs2; }
      if (d.writesRd && !e.halt) { written[d.rd] = true; }
    }
    return null;
  }

  SUITES.push({
    name: 'packs: schema, programs, look cycles, streams, citations',
    run: function (t) {
      var packs = CORED.listPacks();
      t.deepEq(packs.map(function (p) { return p.id; }), ['merlin', 'peregrine', 'gyrfalcon'], 'three packs');
      var MF = G.CORED_FIXTURES.merlin_pipe;
      var BF = G.CORED_FIXTURES.bpred_streams;
      packs.forEach(function (pack) {
        var v = CORED.validatePack(pack);
        t.ok(v.ok, pack.id + ' validates' + (v.ok ? '' : ': ' + v.errors.join('; ')));
        t.ok(pack.cite.rtl.length > 0 && pack.cite.prd, pack.id + ' cites its PRD and RTL');
        // A GNU-assembled pack (gyrfalcon: M and A code) has no app-side
        // assembly or merlin run; test_rob holds its programs to the RTL fixture.
        if (pack.assembler === 'gnu') {
          t.ok(pack.programs.every(function (p) { return p.cite && p.look.length > 0; }),
               pack.id + ': every program has a citation and look notes');
          return;
        }
        pack.programs.forEach(function (p) {
          var tag = pack.id + '/' + p.id;
          var a = CORED.assemble(p.asm);
          t.ok(a.ok, tag + ' assembles' + (a.ok ? '' : ': ' + JSON.stringify(a.errors)));
          var it = CORED.interp.run(a.words, { maxSteps: 50000 });
          t.eq(it.halt && it.halt.cause, 'ecall', tag + ' halts with ecall');
          var rbw = readsBeforeWrite(it.trace);
          t.ok(!rbw, tag + ' writes every register before reading it' + (rbw ? ' (' + rbw + ')' : ''));
          var res = CORED.pipeMerlin.simulate(a.words, { maxCycles: CYCLE_CAP });
          t.ok(!!res.halt, tag + ' halts within ' + CYCLE_CAP + ' merlin cycles');
          t.ok(!!MF.programs[tag], tag + ' is in the merlin fixture');
          t.ok(p.cite.length > 0, tag + ' has a citation');
          (p.look || []).forEach(function (l) {
            var cy = res.cycles[l.cycle];
            t.ok(!!cy, tag + ' look cycle ' + l.cycle + ' is inside the run (' + res.cycles.length + ' cycles)');
            Object.keys(l.expect || {}).forEach(function (k) {
              var got = k === 'bypass' ? ((cy.bypass.rs1 || cy.bypass.rs2) ? 1 : 0) : cy[EXPECT_KEYS[k]];
              t.eq(got, l.expect[k], tag + ' look cycle ' + l.cycle + ': ' + k);
            });
          });
        });
        (pack.streams || []).forEach(function (s) {
          if (s.fixture) {
            t.ok(!!BF.streams[s.fixture], pack.id + ' stream ' + s.fixture + ' is in the bpred fixture');
          } else {
            t.ok(!!CORED.findProgram(pack, s.program), pack.id + ' stream program ' + s.program + ' exists');
          }
        });
      });
      var mer = CORED.getPack('merlin');
      t.ok(mer.programs.length === 12, 'merlin has the 12 starter programs');
      t.ok(mer.programs.every(function (p) { return p.look.length > 0; }), 'every merlin program has a look note');
      var per = CORED.getPack('peregrine');
      t.deepEq(per.params, { btbEntries: BF.config.btbEntries, bhtEntries: BF.config.bhtEntries,
                             installCtr: BF.config.installCtr }, 'peregrine params == as-built fixture config');
      // Schema rejections.
      var good = { id: 'x', name: 'X', book: { title: 'B', chapters: [] }, modes: ['stage'],
                   cite: { prd: 'p', rtl: ['r'], dv: [] }, programs: [] };
      t.ok(CORED.validatePack(good).ok, 'minimal pack validates');
      var bad1 = JSON.parse(JSON.stringify(good));
      bad1.name = 'caf\u00e9';
      t.ok(!CORED.validatePack(bad1).ok, 'non-ASCII rejected');
      var bad2 = JSON.parse(JSON.stringify(good));
      bad2.programs = [{ id: 'p', title: 'P', asm: 'ecall', focus: 'f', look: [] }];
      t.ok(!CORED.validatePack(bad2).ok, 'a program without a citation is rejected');
      var bad3 = JSON.parse(JSON.stringify(good));
      bad3.modes = ['bpred'];
      t.ok(!CORED.validatePack(bad3).ok, 'a bpred pack without params is rejected');
      var bad4 = JSON.parse(JSON.stringify(good));
      bad4.modes = ['warp'];
      t.ok(!CORED.validatePack(bad4).ok, 'an unknown mode is rejected');
      t.throws(function () { CORED.registerPack(mer); }, 'duplicate pack id rejected');
    }
  });
})();
