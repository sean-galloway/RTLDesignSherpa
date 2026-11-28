// test_quizgen.js -- pinned seeds: deterministic, answer == model,
// distinct answers (at least 2, correct first), an explanation and a cite.
var SUITES = (typeof window !== 'undefined' ? window : globalThis).CORED_TEST_SUITES ||
             ((typeof window !== 'undefined' ? window : globalThis).CORED_TEST_SUITES = []);

(function () {
  'use strict';

  var CORED = (typeof window !== 'undefined' ? window : globalThis).CORED;
  var Q = CORED.quizgen;

  SUITES.push({
    name: 'quizgen: seeded snippets, model answers, mutant distractors',
    run: function (t) {
      var pack = CORED.getPack('merlin');
      var kinds = {};
      ['basic', 'loads', 'control', 'all'].forEach(function (tier) {
        for (var s = 1; s <= 12; s++) {
          var seed = s * 101 + tier.length;
          var q = Q.generate(CORED.mulberry32(seed), pack, tier);
          var tag = tier + ' seed ' + seed;
          t.ok(!!q, tag + ': a question');
          if (!q) { continue; }
          kinds[q.kind] = true;
          var again = Q.generate(CORED.mulberry32(seed), pack, tier);
          t.deepEq([again.snippet, again.question, again.answers], [q.snippet, q.question, q.answers],
                   tag + ': deterministic');
          t.ok(q.answers.length >= 2, tag + ': at least 2 answers');
          var uniq = q.answers.filter(function (a, i) { return q.answers.indexOf(a) === i; });
          t.eq(uniq.length, q.answers.length, tag + ': answers are distinct');
          var res = CORED.pipeMerlin.simulate(q.words, { maxCycles: 400 });
          var sn = { consIdx: q.target, cons: q.consumer };
          t.eq(Q.answer(q.kind, res, sn, q.lines), q.answers[0], tag + ': answers[0] is the model answer');
          t.ok(q.explanation.length > 20 && q.distractorNotes.length === q.answers.length - 1,
               tag + ': explanation and one note per distractor');
          t.ok(/merlin_core/.test(q.cite), tag + ': cites the RTL');
          t.ok(/^[\x00-\x7F]*$/.test(q.snippet + q.question + q.answers.join('') + q.explanation),
               tag + ': ASCII');
          if (q.multi) {
            var want = Q.flushedPcs(res).map(function (pc) { return pc / 4; });
            t.deepEq(q.multi.correct, want, tag + ': multi-select set is the flushed lines');
          }
          var tierDef = Q.TIERS[tier];
          t.ok(tierDef.kinds.indexOf(q.kind) !== -1 && tierDef.cons.indexOf(q.consumer) !== -1,
               tag + ': respects the tier filter');
        }
      });
      ['bubbles', 'source', 'flush', 'retire', 'why'].forEach(function (k) {
        t.ok(kinds[k], 'question kind ' + k + ' appears over the pinned seeds');
      });
      var b = Q.fromBank(CORED.mulberry32(5), pack, 'loads');
      t.ok(b && b.answers.length >= 2 && b.kind === 'bank', 'conceptual bank question');
      t.ok(Q.fromBank(CORED.mulberry32(5), { quizBank: [] }, 'all') === null, 'empty bank gives null');
    }
  });
})();
