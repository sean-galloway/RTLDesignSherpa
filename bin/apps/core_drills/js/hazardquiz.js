// hazardquiz.js -- mode 2 UI: the merlin Hazard Quiz (DOM).
// One generated snippet and a question; single-select, or exact-set
// multi-select for "which flush". The feedback opens the snippet in an
// embedded Stage Viewer at the cycle that matters, so the explanation is
// the pipeline diagram. Tiers filter the templates; the pack's conceptual
// bank is mixed in (about one question in four). The score is per session
// and nothing is stored. The seed is shown, so a question can be repeated.
var CORED = (typeof window !== 'undefined' ? window : globalThis).CORED ||
           ((typeof window !== 'undefined' ? window : globalThis).CORED = {});

(function (CORED) {
  'use strict';

  function h(tag, cls, text) {
    var e = document.createElement(tag);
    if (cls) { e.className = cls; }
    if (text !== undefined && text !== null) { e.textContent = String(text); }
    return e;
  }

  var state = null;

  function mount(el, pack) {
    state = { seed: (Date.now() >>> 0) % 1000000, right: 0, asked: 0 };
    var head = h('div', 'mode-head');
    head.appendChild(h('h2', '', 'Hazard Quiz'));
    head.appendChild(h('p', 'hint', 'Answers come from the merlin model as built; every wrong ' +
      'answer is what a named misconception predicts.'));
    var tier = h('select', 'tier-pick');
    tier.setAttribute('aria-label', 'Tier');
    Object.keys(pack.quizTiers).forEach(function (t) {
      var o = h('option', '', t + ' -- ' + pack.quizTiers[t]);
      o.value = t;
      tier.appendChild(o);
    });
    tier.value = 'all';
    var next = h('button', '', 'New question');
    var score = h('span', 'score');
    var seedLbl = h('span', 'seed');
    [tier, next, score, seedLbl].forEach(function (x) { head.appendChild(x); });
    var card = h('div', 'quiz-card');
    el.appendChild(head);
    el.appendChild(card);

    function updateScore() {
      score.textContent = 'score ' + state.right + ' / ' + state.asked;
    }

    function ask() {
      card.innerHTML = '';
      state.seed = (state.seed + 1) >>> 0;
      seedLbl.textContent = 'seed ' + state.seed;
      var rng = CORED.mulberry32(state.seed);
      var q = CORED.rchance(rng, 0.25) ? CORED.quizgen.fromBank(rng, pack, tier.value) : null;
      if (!q) { q = CORED.quizgen.generate(rng, pack, tier.value); }
      if (!q) { card.appendChild(h('p', '', 'No question for this seed; try again.')); return; }
      if (q.snippet) {
        var pre = h('ol', 'snippet');
        q.lines.forEach(function (ln, i) {
          pre.appendChild(h('li', i === q.target ? 'target' : '', ln));
        });
        card.appendChild(pre);
      }
      card.appendChild(h('p', 'question', q.question));
      var fb = h('div', 'feedback');
      var done = false;

      function finish(ok, picked) {
        if (done) { return; }
        done = true;
        state.asked++;
        if (ok) { state.right++; }
        updateScore();
        fb.appendChild(h('p', ok ? 'right' : 'wrong', (ok ? 'Right. ' : 'Not quite. ') +
          'Answer: ' + q.answers[0] + (ok || !picked ? '' : ' (you chose: ' + picked + ')')));
        fb.appendChild(h('p', 'expl', q.explanation));
        (q.distractorNotes || []).forEach(function (n) { fb.appendChild(h('p', 'distractor', n)); });
        fb.appendChild(h('p', 'cite', 'Source: ' + q.cite));
        if (q.words) {
          var v = h('div', 'viewer');
          fb.appendChild(v);
          var res = CORED.pipeMerlin.simulate(q.words, { maxCycles: 400 });
          CORED.stageView.render(v, res, q.focusCycle, []);
        }
      }

      if (q.multi) {
        var boxes = [];
        var list = h('ul', 'multi');
        q.multi.options.forEach(function (ln, i) {
          var li = h('li');
          var lab = h('label');
          var cb = h('input');
          cb.type = 'checkbox';
          cb.value = String(i);
          boxes.push(cb);
          lab.appendChild(cb);
          lab.appendChild(document.createTextNode(' line ' + (i + 1) + ': ' + ln));
          li.appendChild(lab);
          list.appendChild(li);
        });
        var submit = h('button', '', 'Check');
        submit.addEventListener('click', function () {
          var got = boxes.filter(function (b) { return b.checked; })
                         .map(function (b) { return parseInt(b.value, 10); });
          var want = q.multi.correct;
          var ok = got.length === want.length && got.every(function (g) { return want.indexOf(g) !== -1; });
          finish(ok, got.length ? got.map(function (g) { return 'line ' + (g + 1); }).join(', ') : 'none');
        });
        card.appendChild(list);
        card.appendChild(submit);
      } else {
        var opts = CORED.rshuffle(rng, q.answers);
        var ul = h('div', 'answers');
        opts.forEach(function (a) {
          var b = h('button', 'answer', a);
          b.addEventListener('click', function () { finish(a === q.answers[0], a); });
          ul.appendChild(b);
        });
        card.appendChild(ul);
      }
      card.appendChild(fb);
    }

    next.addEventListener('click', ask);
    tier.addEventListener('change', ask);
    updateScore();
    ask();
  }

  function unmount() { state = null; }

  CORED.hazardMode = { mount: mount, unmount: unmount };
})(CORED);
