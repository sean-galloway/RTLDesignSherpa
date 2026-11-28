// bpreddrill.js -- mode 3 UI: the peregrine Predictor Drill (DOM).
// The dynamic stream on the left; the BTB (valid, tag, target, U/C) and the
// BHT grid on the right, with the indexed row and cell outlined. Before
// each event the learner commits a guess; the step reveals the lookup, the
// outcome, the update-table row that fired and the counter's move.
// Streams: the 12 stress streams (read-only, from the bpred_model.py
// fixture) and the pack's RV32I programs, run live through interp.js and
// editable. Replay is in program order (decision D5, stated in the UI).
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

  function hex(v) { return '0x' + (v >>> 0).toString(16); }

  function ctr2(v) { return ((v >> 1) & 1) + '' + (v & 1); }

  function fixtureStreams() {
    var F = (typeof window !== 'undefined' ? window : globalThis).CORED_FIXTURES;
    return (F && F.bpred_streams && F.bpred_streams.streams) || {};
  }

  function selectBox(label, values, current, fmt) {
    var wrap = h('label', 'knob', label + ' ');
    var s = h('select');
    values.forEach(function (v) {
      var o = h('option', '', fmt ? fmt(v) : v);
      o.value = String(v);
      s.appendChild(o);
    });
    s.value = String(current);
    wrap.appendChild(s);
    return { wrap: wrap, sel: s };
  }

  var state = null;

  function mount(el, pack, item) {
    var params = pack.params;
    state = { el: el };
    var head = h('div', 'mode-head');
    head.appendChild(h('h2', '', 'Predictor Drill'));
    head.appendChild(h('p', 'hint', 'Replay is in program order: each lookup sees every older ' +
      'update, as bpred_model.py defines it. The RTL looks up in IF and can miss the one or two ' +
      'newest updates (what check_trace tolerates); this drill does not show that lag.'));
    var pick = h('select', 'stream-pick');
    pick.setAttribute('aria-label', 'Stream');
    pack.streams.forEach(function (s) {
      var id = s.fixture || s.program;
      var o = h('option', '', (s.fixture ? 'stress stream: ' : 'program: ') + id);
      o.value = id;
      pick.appendChild(o);
    });
    var initial = pack.streams.filter(function (s) { return (s.fixture || s.program) === item; })[0];
    pick.value = initial ? item : (pack.streams[0].fixture || pack.streams[0].program);
    head.appendChild(pick);
    var btbK = selectBox('BTB entries', [8, 16, 32, 64], params.btbEntries);
    var bhtK = selectBox('BHT entries', [64, 128, 256, 512], params.bhtEntries);
    var insK = selectBox('install', [1, 2], params.installCtr, function (v) { return ctr2(v); });
    var whatIf = h('span', 'whatif');
    [btbK.wrap, bhtK.wrap, insK.wrap, whatIf].forEach(function (x) { head.appendChild(x); });
    var editor = h('textarea', 'asm-edit');
    editor.setAttribute('aria-label', 'Program source');
    editor.rows = 8;
    var errs = h('ul', 'asm-errors');
    var guess = h('div', 'guess');
    var reveal = h('div', 'reveal');
    var tallies = h('div', 'tallies');
    var grid = h('div', 'bp-grid');
    var left = h('div', 'bp-left');
    var right = h('div', 'bp-right');
    var list = h('ol', 'events');
    left.appendChild(guess);
    left.appendChild(reveal);
    left.appendChild(tallies);
    left.appendChild(list);
    grid.appendChild(left);
    grid.appendChild(right);
    el.appendChild(head);
    el.appendChild(editor);
    el.appendChild(errs);
    el.appendChild(grid);

    var run = null;

    function cfg() {
      return { btbEntries: parseInt(btbK.sel.value, 10), bhtEntries: parseInt(bhtK.sel.value, 10),
               installCtr: parseInt(insK.sel.value, 10), bhtInit: 0 };
    }

    function streamEvents() {
      var id = pick.value;
      var fx = fixtureStreams()[id];
      errs.innerHTML = '';
      if (fx) {
        editor.hidden = true;
        return fx.events;
      }
      editor.hidden = false;
      var prog = CORED.findProgram(pack, id);
      if (editor.getAttribute('data-prog') !== id) {
        editor.value = prog.asm;
        editor.setAttribute('data-prog', id);
      }
      var a = CORED.assemble(editor.value);
      if (!a.ok) {
        a.errors.forEach(function (e) { errs.appendChild(h('li', '', 'line ' + e.line + ': ' + e.msg)); });
        return [];
      }
      var t = CORED.interp.run(a.words, { maxSteps: 20000 });
      if (!t.halt) { errs.appendChild(h('li', '', 'No halt within 20000 instructions.')); }
      return CORED.bpred.eventsFromTrace(t.trace, cfg());
    }

    function restart() {
      var c = cfg();
      whatIf.textContent = CORED.bpred.isAsBuilt(c) ? 'as built (32 / 256 / install 01)'
                                                    : 'what-if: not the RTL';
      whatIf.className = 'whatif' + (CORED.bpred.isAsBuilt(c) ? '' : ' off');
      if (!CORED.bpred.isAsBuilt(c) && fixtureStreams()[pick.value]) {
        whatIf.textContent += ' (a stress stream holds the events the as-built tables see; ' +
          'a kill only a what-if would raise is not in it)';
      }
      var evs = streamEvents();
      run = { events: evs, i: 0, st: CORED.bpred.create(c), log: [], mp: 0, taken: 0,
              guessRight: 0, guessed: 0, last: null };
      draw();
    }

    function stepOne(g) {
      if (!run || run.i >= run.events.length) { return; }
      var ev = CORED.bpred.normEvent(run.events[run.i]);
      var p = CORED.bpred.predict(run.st, ev.pc);
      var mp = p.taken !== ev.taken || (ev.taken && p.target !== ev.target);
      var u = CORED.bpred.update(run.st, ev, p.taken);
      if (g) {
        run.guessed++;
        if (g.taken === p.taken && g.mp === mp) { run.guessRight++; }
      }
      run.last = { ev: ev, p: p, mp: mp, u: u, g: g, i: run.i };
      run.log.push(run.last);
      run.mp += mp ? 1 : 0;
      run.taken += ev.taken ? 1 : 0;
      run.st = u.state;
      run.i++;
    }

    function drawGuess() {
      guess.innerHTML = '';
      if (run.i >= run.events.length) {
        guess.appendChild(h('p', '', run.events.length ? 'End of stream.' : 'No events.'));
        return;
      }
      var ev = CORED.bpred.normEvent(run.events[run.i]);
      guess.appendChild(h('p', 'next-ev', 'Next: event ' + run.i + ' at ' + hex(ev.pc) +
        ' (' + ev.kind + '). Predict the predictor:'));
      var choice = { taken: null, mp: null };
      var row1 = h('div', 'guess-row');
      var row2 = h('div', 'guess-row');
      function pickBtn(row, text, key, val) {
        var b = h('button', 'gbtn', text);
        b.addEventListener('click', function () {
          choice[key] = val;
          Array.prototype.forEach.call(row.children, function (c) { c.classList.remove('on'); });
          b.classList.add('on');
        });
        row.appendChild(b);
      }
      pickBtn(row1, 'predict taken', 'taken', true);
      pickBtn(row1, 'predict not taken', 'taken', false);
      pickBtn(row2, 'mispredict', 'mp', true);
      pickBtn(row2, 'correct', 'mp', false);
      var go = h('button', '', 'Reveal');
      go.addEventListener('click', function () {
        stepOne(choice.taken === null || choice.mp === null ? null : choice);
        draw();
      });
      var skip = h('button', '', 'Run to end');
      skip.addEventListener('click', function () {
        while (run.i < run.events.length) { stepOne(null); }
        draw();
      });
      [row1, row2, go, skip].forEach(function (x) { guess.appendChild(x); });
    }

    function drawReveal() {
      reveal.innerHTML = '';
      var L = run.last;
      if (!L) { return; }
      var p = L.p;
      reveal.appendChild(h('p', '', 'Event ' + L.i + ' ' + hex(L.ev.pc) + ' ' + L.ev.kind + ': lookup BTB[' +
        p.btbIdx + '] ' + (p.hit ? 'hit' : 'miss') + ', BHT[' + p.bhtIdx + '] = ' + ctr2(p.ctr) +
        ' -> predict ' + (p.taken ? 'taken to ' + hex(p.target) : 'not taken')));
      reveal.appendChild(h('p', L.mp ? 'wrong' : 'right', 'Outcome: ' +
        (L.ev.taken ? 'taken to ' + hex(L.ev.target) : 'not taken') + (L.mp ? ' -- MISPREDICT' : ' -- correct')));
      reveal.appendChild(h('p', 'row', 'Update row: ' + L.u.row + ' -- ' + CORED.bpred.ROWS[L.u.row] +
        (L.ev.kind === 'br' ? '  (counter ' + ctr2(L.u.ctrBefore) + ' -> ' + ctr2(L.u.ctrAfter) + ')' : '')));
      if (L.g) {
        var ok = L.g.taken === p.taken && L.g.mp === L.mp;
        reveal.appendChild(h('p', ok ? 'right' : 'wrong', ok ? 'Your guess was right.' : 'Your guess was off.'));
      }
    }

    function drawTallies() {
      tallies.innerHTML = '';
      var n = run.i;
      tallies.appendChild(h('p', '', 'events ' + n + ' / ' + run.events.length + ', mispredicts ' + run.mp +
        ' (BP_EN=0, every taken transfer: ' + run.taken + ')'));
      tallies.appendChild(h('p', 'hint', 'Bubble estimate at 2 per mispredict: ' + (2 * run.mp) +
        ' with the predictor, ' + (2 * run.taken) + ' without. An estimate, not the book\'s measured table.'));
      if (run.guessed) {
        tallies.appendChild(h('p', '', 'your guesses: ' + run.guessRight + ' / ' + run.guessed));
      }
      list.innerHTML = '';
      run.log.forEach(function (L) {
        list.appendChild(h('li', L.mp ? 'mp' : '', hex(L.ev.pc) + ' ' + L.ev.kind + ' ' +
          (L.ev.taken ? 'T' : 'N') + (L.mp ? '  mispredict' : '') + '  [' + L.u.row + ']'));
      });
    }

    function drawTables() {
      right.innerHTML = '';
      var st = run.st;
      var L = run.last;
      var bt = h('table', 'btb');
      var hr = h('tr');
      ['idx', 'V', 'tag', 'target', 'U/C'].forEach(function (c) { hr.appendChild(h('th', '', c)); });
      bt.appendChild(hr);
      st.btb.forEach(function (e, i) {
        var tr = h('tr', L && L.p.btbIdx === i ? 'hit-row' : '');
        tr.appendChild(h('td', '', i));
        tr.appendChild(h('td', '', e ? 1 : 0));
        tr.appendChild(h('td', '', e ? hex(e.tag) : ''));
        tr.appendChild(h('td', '', e ? hex(e.target) : ''));
        tr.appendChild(h('td', '', e ? (e.uncond ? 'U' : 'C') : ''));
        bt.appendChild(tr);
      });
      right.appendChild(h('h3', '', 'BTB (' + st.cfg.btbEntries + ')'));
      right.appendChild(bt);
      right.appendChild(h('h3', '', 'BHT (' + st.cfg.bhtEntries + ' 2-bit counters, no reset)'));
      var g = h('div', 'bht');
      st.bht.forEach(function (v, i) {
        var c = h('span', 'cell c' + v + (L && L.p.bhtIdx === i ? ' hit-cell' : ''), ctr2(v));
        c.title = 'BHT[' + i + ']';
        g.appendChild(c);
      });
      right.appendChild(g);
    }

    function draw() {
      drawGuess();
      drawReveal();
      drawTallies();
      drawTables();
    }

    [pick, btbK.sel, bhtK.sel, insK.sel].forEach(function (s) { s.addEventListener('change', restart); });
    editor.addEventListener('input', restart);
    restart();
  }

  function unmount() { state = null; }

  CORED.bpredMode = { mount: mount, unmount: unmount };
})(CORED);
