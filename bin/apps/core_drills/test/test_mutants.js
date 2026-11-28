// test_mutants.js -- every misconception mutant differs from pipe_merlin on
// at least one starter program; a mutant that agrees everywhere is dead and
// generates no distractors.
var SUITES = (typeof window !== 'undefined' ? window : globalThis).CORED_TEST_SUITES ||
             ((typeof window !== 'undefined' ? window : globalThis).CORED_TEST_SUITES = []);

(function () {
  'use strict';

  var CORED = (typeof window !== 'undefined' ? window : globalThis).CORED;

  SUITES.push({
    name: 'mutants: each misconception is alive on a starter program',
    run: function (t) {
      var progs = CORED.getPack('merlin').programs.map(function (p) {
        return { id: p.id, words: CORED.assemble(p.asm).words };
      });
      var ids = CORED.mutants.list();
      t.deepEq(ids, ['textbook_branch', 'id_resolve', 'memwb_priority', 'no_bypass', 'decoded_sources'],
               'the five named mutants');
      ids.forEach(function (id) {
        var m = CORED.mutants.get(id);
        t.ok(m.name && m.explain, id + ' has a name and an explanation');
        var hits = progs.filter(function (p) { return CORED.mutants.differs(id, p.words); })
                        .map(function (p) { return p.id; });
        t.ok(hits.length > 0, id + ' differs from pipe_merlin on: ' + hits.join(', '));
      });
      // Each mutant shows its rule where the rule lives.
      var w = function (id) { return progs.filter(function (p) { return p.id === id; })[0].words; };
      t.ok(CORED.mutants.differs('textbook_branch', w('load_branch')), 'textbook_branch shows on load_branch');
      t.ok(CORED.mutants.differs('id_resolve', w('branch_flush_backtoback')), 'id_resolve shows on back-to-back branches');
      t.ok(CORED.mutants.differs('memwb_priority', w('x0_never_forwards')), 'memwb_priority shows on the double write');
      t.ok(CORED.mutants.differs('no_bypass', w('wb_bypass_distance2')), 'no_bypass shows at distance 2');
      t.ok(CORED.mutants.differs('decoded_sources', w('raw_field_stall')), 'decoded_sources shows on the raw-field stall');
      var bb = CORED.mutants.run('id_resolve', w('branch_flush_backtoback'));
      var ok = CORED.pipeMerlin.simulate(w('branch_flush_backtoback'));
      t.eq(ok.insts[3].retireCycle - bb.insts[3].retireCycle, 2, 'id_resolve saves one bubble per taken branch');
      var tb = CORED.mutants.run('textbook_branch', w('load_branch'));
      var lb = CORED.pipeMerlin.simulate(w('load_branch'));
      t.eq(tb.insts.length, lb.insts.length, 'textbook_branch takes the same path (it forwards the right value)');
      t.ok(tb.insts[tb.insts.length - 1].retireCycle < lb.insts[lb.insts.length - 1].retireCycle,
           'textbook_branch finishes earlier: no load-to-branch bubbles');
      t.ok(!!tb.halt, 'textbook_branch halts');
      t.throws(function () { CORED.mutants.run('nope', w('load_branch')); }, 'unknown mutant throws');
    }
  });
})();
