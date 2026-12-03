// robview.js -- mode 4 UI: the gyrfalcon ROB Viewer (DOM).
// Steps a program through gyrfalcon one cycle at a time from the RTL
// fixture (no model: decision D1). Panels: the instruction window (every
// dispatched instruction with its dispatch / issue / done / commit-or-kill
// cycles), the ROB, the three reservation stations with ready bits, the
// execute units and the two CDBs, the speculative and committed map
// tables with busy bits, the free list with its three pointers, the store
// buffer and the checkpoint ring (D2). A ckpt / flush toggle, and a
// compare view that puts both recovery modes side by side (D3). Before
// each step the learner may answer a prompt built from the next cycle's
// real events (D5). Design: 2026-12-02-core-drills-rob-viewer-design.md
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

  var ABI = ['zero', 'ra', 'sp', 'gp', 'tp', 't0', 't1', 't2', 's0', 's1', 'a0', 'a1', 'a2',
             'a3', 'a4', 'a5', 'a6', 'a7', 's2', 's3', 's4', 's5', 's6', 's7', 's8', 's9',
             's10', 's11', 't3', 't4', 't5', 't6'];
  var UNIT_TEXT = { alu0: 'ALU0', alu1: 'ALU1', mul: 'MUL', div: 'DIV', lsA: 'LSU addr' };
  var STATION_TEXT = { alu0: 'ALU0 station', alu1: 'ALU1 station (and M)', ls: 'LS station' };

  // The state of a uop at cycle c, for the instruction window.
  // mask: hide what cycle c's own edge does (commits, kills) while the
  // learner's guess about it is open.
  function status(u, c, mask) {
    if (c < u.dispatch) { return ''; }
    if (u.end >= 0 && c > u.end) { return u.fate === 'k' ? 'killed' : 'committed'; }
    if (u.end === c && !mask) { return u.fate === 'k' ? 'killed now' : 'commits now'; }
    if (u.done >= 0 && c >= u.done) { return 'done, waiting to commit'; }
    if (u.issue >= 0 && c >= u.issue) { return 'executing'; }
    if (u.unit === 'none') { return 'in ROB (no station)'; }
    return 'in ' + u.unit + ' station';
  }

  function windowPanel(run, c, mask) {
    var wrap = h('div', 'pipe-wrap');
    var t = h('table', 'pipe rob-win');
    var hr = h('tr');
    ['instruction', 'ROB', 'rd -> p (old)', 'unit', 'D', 'I', 'done', 'end', 'at this cycle']
      .forEach(function (x, i) { hr.appendChild(h('th', i === 0 ? 'pipe-insn' : '', x)); });
    t.appendChild(hr);
    run.uops.forEach(function (u) {
      if (u.dispatch > c) { return; }
      var st = status(u, c, mask);
      var ended = u.end >= 0 && (u.end < c || (u.end === c && !mask));
      var cls = (u.fate === 'k' && ended ? 'flushed ' : '') + (CORED.rob.present(u, c) ? 'live' : 'gone');
      var tr = h('tr', cls);
      tr.appendChild(h('td', 'pipe-insn', u.text));
      tr.appendChild(h('td', '', u.rob));
      tr.appendChild(h('td', '', u.rd ? ABI[u.rd] + ' -> p' + u.pd + ' (p' + u.pdOld + ')' : '-'));
      tr.appendChild(h('td', '', u.unit));
      tr.appendChild(h('td', '', u.dispatch));
      // never issued / never done shows as '-' only once the uop has ended
      tr.appendChild(h('td', u.issue === c ? 'cur' : '',
                       u.issue >= 0 && u.issue <= c ? u.issue : (ended ? '-' : '?')));
      tr.appendChild(h('td', u.done === c ? 'cur' : '',
                       u.done >= 0 && u.done <= c ? u.done : (ended ? '-' : '?')));
      tr.appendChild(h('td', u.end === c && !mask ? 'cur' : '',
                       ended ? u.end + (u.fate === 'k' ? ' kill' : ' commit') : '?'));
      tr.appendChild(h('td', '', st));
      t.appendChild(tr);
    });
    wrap.appendChild(t);
    return wrap;
  }

  function panel(title) {
    var p = h('div', 'rob-panel');
    p.appendChild(h('h3', '', title));
    return p;
  }

  function robPanel(run, c, mask) {
    var cy = run.cycles[c];
    var n = run.params.robEntries;
    var p = panel('ROB (' + n + ' entries)');
    var ents = CORED.rob.robAt(run, c);
    p.appendChild(h('p', 'hint', 'head ' + (cy.robHead % n) + ', tail ' + (cy.robTail % n) +
      ', ' + ents.length + ' in flight' +
      (mask ? '' : '; ' + cy.nCommit + ' commit at the end of this cycle')));
    var ol = h('ol', 'rob-list');
    ents.forEach(function (e, k) {
      var u = e.uop;
      var li = h('li', (u && u.done >= 0 && c >= u.done ? 'done' : '') +
                       (!mask && k < cy.nCommit ? ' committing' : '') +
                       (!mask && u && u.end === c && u.fate === 'k' ? ' dying' : ''));
      li.textContent = '[' + e.idx + '] ' + (u ? u.text : '?') +
        (u && u.done >= 0 && c >= u.done ? '  done' : '') + (k === 0 ? '  <- head' : '');
      ol.appendChild(li);
    });
    if (!ents.length) { ol.appendChild(h('li', 'quiet', 'empty')); }
    p.appendChild(ol);
    return p;
  }

  function stationPanel(run, c) {
    var p = panel('Reservation stations');
    var names = run.fx.stations;
    CORED.rob.stationsAt(run, c).forEach(function (st, i) {
      var box = h('div', 'rs-box');
      box.appendChild(h('div', 'stage-name', STATION_TEXT[names[i]] + ' (' + run.params.rsEntries[i] + ')'));
      if (!st.length) { box.appendChild(h('div', 'quiet', 'empty')); }
      st.forEach(function (e) {
        var u = e.uop;
        box.appendChild(h('div', 'stage-insn' + (e.issued ? ' issued' : ''),
          (u ? u.text : 'rob ' + e.rob) + '  src1 ' + (e.rdy1 ? 'ready' : 'WAIT') +
          ', src2 ' + (e.rdy2 ? 'ready' : 'WAIT') + (e.issued ? '  (issued)' : '')));
      });
      p.appendChild(box);
    });
    return p;
  }

  function execPanel(run, c) {
    var p = panel('Execute units and result buses');
    var ul = h('ul', 'arrows');
    CORED.rob.execAt(run, c).forEach(function (x) {
      ul.appendChild(h('li', 'arrow' + (x.uop ? '' : ' idle'),
        UNIT_TEXT[x.unit] + ': ' + (x.uop ? x.uop.text : 'idle')));
    });
    p.appendChild(ul);
    var cd = CORED.rob.cdbAt(run, c);
    var ul2 = h('ul', 'arrows');
    [0, 1].forEach(function (bus) {
      var b = cd.filter(function (x) { return x.bus === bus; })[0];
      ul2.appendChild(h('li', 'arrow bypass' + (b ? '' : ' idle'), 'CDB' + bus + ': ' +
        (b ? 'p' + b.preg + ' = ' + hex(b.value) + (b.uop ? ' (' + b.uop.text + ')' : '') : 'idle')));
    });
    p.appendChild(ul2);
    var fl = CORED.rob.flagNames(run, c);
    if (fl.length) {
      fl.forEach(function (f) { p.appendChild(h('span', 'badge flush', f)); });
    }
    return p;
  }

  function renamePanel(run, c, showAll) {
    var cy = run.cycles[c];
    var p = panel('Map tables and busy bits');
    var used = {};
    run.cycles.forEach(function (x) {
      x.specDiff.forEach(function (d) { used[d[0]] = true; });
    });
    var specCh = {};
    var comCh = {};
    cy.specDiff.forEach(function (d) { specCh[d[0]] = true; });
    cy.comDiff.forEach(function (d) { comCh[d[0]] = true; });
    var t = h('table', 'btb');
    var hr = h('tr');
    ['reg', 'speculative', 'committed', 'busy'].forEach(function (x) { hr.appendChild(h('th', '', x)); });
    t.appendChild(hr);
    for (var a = 1; a < 32; a++) {
      if (!showAll && !used[a]) { continue; }
      var tr = h('tr');
      tr.appendChild(h('td', '', 'x' + a + ' ' + ABI[a]));
      tr.appendChild(h('td', specCh[a] ? 'changed' : '', 'p' + cy.specMap[a]));
      tr.appendChild(h('td', comCh[a] ? 'changed' : '', 'p' + cy.comMap[a]));
      tr.appendChild(h('td', '', CORED.rob.busy(run, c, cy.specMap[a]) ? 'busy' : ''));
      t.appendChild(tr);
    }
    p.appendChild(t);
    p.appendChild(h('p', 'hint', 'The tables as they stand at the start of this cycle; a ' +
      'highlighted cell was written at the previous edge. busy = the speculative register\'s ' +
      'value is not yet on a CDB.'));
    return p;
  }

  function freePanel(run, c) {
    var cy = run.cycles[c];
    var n = cy.flArr.length;
    var p = panel('Free list (' + n + '-slot FIFO)');
    p.appendChild(h('p', 'hint', 'head ' + (cy.flHead % n) + ' (next pop), committed head ' +
      (cy.flChead % n) + ', tail ' + (cy.flTail % n) + '. Free now: [head, tail); free in the ' +
      'committed state: [committed head, tail).'));
    var g = h('div', 'fl-ring');
    var freeSet = {};
    CORED.rob.freeNow(run, c).forEach(function (r) { freeSet[r] = true; });
    var chg = {};
    cy.flDiff.forEach(function (d) { chg[d[0]] = true; });
    for (var k = 0; k < n; k++) {
      var tags = [];
      if (k === cy.flHead % n) { tags.push('H'); }
      if (k === cy.flChead % n) { tags.push('C'); }
      if (k === cy.flTail % n) { tags.push('T'); }
      var inFree = ((k - cy.flHead % n + n) % n) < (((cy.flTail - cy.flHead) % (2 * n) + 2 * n) % (2 * n));
      var cell = h('span', 'cell' + (inFree ? ' c2' : '') + (chg[k] ? ' hit-cell' : ''),
                   'p' + cy.flArr[k] + (tags.length ? ' ' + tags.join('') : ''));
      cell.title = 'slot ' + k;
      g.appendChild(cell);
    }
    p.appendChild(g);
    return p;
  }

  function memPanel(run, c) {
    var cy = run.cycles[c];
    var nsb = run.params.sbEntries;
    var p = panel('Store buffer (' + nsb + ') and checkpoints');
    p.appendChild(h('p', 'hint', 'head ' + (cy.sqHead % nsb) + ', committed up to ' + (cy.sqCmt % nsb) +
      ', tail ' + (cy.sqTail % nsb) + '. Entries before the committed pointer drain to memory; the ' +
      'rest are younger than the ROB head and can still be squashed.'));
    var ul = h('ul', 'why');
    cy.sq.forEach(function (e) {
      ul.appendChild(h('li', e[1] ? '' : 'wrong', 'slot ' + e[0] + ': ' +
        (e[1] ? 'addr ' + hex(e[2]) + ', data ' + hex(e[3]) : 'address not yet known (the store has not executed)')));
    });
    if (!cy.sq.length) { ul.appendChild(h('li', 'quiet', 'empty')); }
    p.appendChild(ul);
    if (run.mode === 'ckpt') {
      var used = ((cy.ckTail - cy.ckHead) % 8 + 8) % 8;
      p.appendChild(h('p', 'hint', 'Checkpoints in use: ' + used + ' of ' + run.params.ckpts +
        ' (one per unresolved-or-uncommitted branch and JALR).'));
    } else {
      p.appendChild(h('p', 'hint', 'FLUSH_RESTART builds no checkpoints.'));
    }
    return p;
  }

  var state = null;

  function mount(el, pack, item) {
    var fx = CORED.rob.fixture();
    state = { el: el };
    var head = h('div', 'mode-head');
    head.appendChild(h('h2', '', 'ROB Viewer'));
    head.appendChild(h('p', 'hint', 'Every cycle here was recorded from the RTL (gyrfalcon_tb_top, ' +
      'cacheless) and checked against spike; nothing is modelled. Each cycle shows the state it ' +
      'starts from and what its edge does: what is on a CDB, what commits, what a recovery removes.'));
    if (!fx) {
      head.appendChild(h('p', 'wrong', 'The gyrfalcon fixture is not loaded.'));
      el.appendChild(head);
      return;
    }
    var pick = h('select', 'stream-pick');
    pick.setAttribute('aria-label', 'Program');
    pack.programs.forEach(function (p) {
      var o = h('option', '', p.title);
      o.value = p.id;
      pick.appendChild(o);
    });
    pick.value = CORED.findProgram(pack, item) ? item : pack.programs[0].id;
    var modeSel = h('select');
    modeSel.setAttribute('aria-label', 'Recovery mode');
    [['ckpt', 'CKPT_RESTORE (default)'], ['flush', 'FLUSH_RESTART'], ['both', 'compare both']]
      .forEach(function (m) { var o = h('option', '', m[1]); o.value = m[0]; modeSel.appendChild(o); });
    var allRegs = h('label', 'knob');
    var allBox = h('input');
    allBox.type = 'checkbox';
    allRegs.appendChild(allBox);
    allRegs.appendChild(document.createTextNode(' all registers'));
    [pick, modeSel, allRegs].forEach(function (x) { head.appendChild(x); });
    var focus = h('p', 'focus');
    var looks = h('ul', 'why');
    var controls = h('div', 'controls');
    var guess = h('div', 'guess quiz-card');
    var body = h('div', 'rob-body');
    [head, focus, looks, controls, guess, body].forEach(function (x) { el.appendChild(x); });

    // shown: the cycle whose edge the learner chose to see without guessing
    var S = { runs: [], c: 0, score: 0, asked: 0, pending: null, shown: -1 };

    function runs() {
      var key = 'gyrfalcon/' + pick.value;
      var modes = modeSel.value === 'both' ? pack.recoveryModes : [modeSel.value];
      return modes.map(function (m) { return CORED.rob.load(fx, key, m); });
    }

    function maxC() {
      return Math.max.apply(null, S.runs.map(function (r) { return r.cycles.length - 1; }));
    }

    // The record starts at reset release; the first cycles fill the fetch
    // buffer and hold nothing worth stepping through.
    function firstDispatch() {
      return Math.min.apply(null, S.runs.map(function (r) {
        return r.uops.length ? r.uops[0].dispatch : 0;
      }));
    }

    function restart() {
      S.runs = runs();
      S.c = firstDispatch();
      var prog = CORED.findProgram(pack, pick.value);
      focus.textContent = prog.focus;
      draw();
    }

    function go(c) {
      S.c = Math.max(0, Math.min(maxC(), c));
      S.shown = -1;
      draw();
    }

    // The guess is open (and the edge hidden) until answered or shown.
    function masked() {
      var run = S.runs[0];
      return S.shown !== S.c && S.c < run.cycles.length - 1;
    }

    function drawControls() {
      controls.innerHTML = '';
      var mk = function (t, fn) { var b = h('button', '', t); b.addEventListener('click', fn); controls.appendChild(b); };
      mk('|<', function () { go(firstDispatch()); });
      mk('< back', function () { go(S.c - 1); });
      mk('step >', function () { go(S.c + 1); });
      mk('>|', function () { go(maxC()); });
      var slider = h('input');
      slider.type = 'range';
      slider.min = '0';
      slider.max = String(maxC());
      slider.value = String(S.c);
      slider.setAttribute('aria-label', 'Cycle');
      slider.addEventListener('input', function () { go(parseInt(slider.value, 10)); });
      controls.appendChild(slider);
      controls.appendChild(h('span', 'cycle-label', 'cycle ' + S.c + ' / ' + maxC()));
    }

    function drawLooks() {
      looks.innerHTML = '';
      var prog = CORED.findProgram(pack, pick.value);
      var shown = S.runs.map(function (r) { return r.mode; });
      prog.look.forEach(function (l) {
        if (l.mode && shown.indexOf(l.mode) === -1) { return; }
        var li = h('li', l.cycle === S.c ? 'look' : 'quiet',
          'cycle ' + l.cycle + (l.mode ? ' (' + l.mode + ')' : '') + ': ' + l.note);
        li.addEventListener('click', function () { go(l.cycle); });
        looks.appendChild(li);
      });
    }

    function drawGuess() {
      guess.innerHTML = '';
      var run = S.runs[0];
      var g = S.c < run.cycles.length ? CORED.rob.guessAt(run, S.c) : null;
      guess.appendChild(h('p', 'score', 'your answers: ' + S.score + ' / ' + S.asked));
      if (!g) {
        guess.appendChild(h('p', 'quiet', S.c >= run.cycles.length - 1 ? 'End of the record: the tohost store retired.' : ''));
        return;
      }
      guess.appendChild(h('p', 'question', 'Before you step (' + run.mode + '): ' + g.question));
      var picked = {};
      var list = h('div', 'answers');
      g.choices.forEach(function (ch) {
        var b = h('button', 'answer gbtn', ch.label);
        b.addEventListener('click', function () {
          if (!g.multi) { picked = {}; Array.prototype.forEach.call(list.children, function (x) { x.classList.remove('on'); }); }
          picked[ch.id] = !picked[ch.id];
          b.classList.toggle('on', !!picked[ch.id]);
        });
        list.appendChild(b);
      });
      guess.appendChild(list);
      var reveal = h('button', '', 'Check and step');
      reveal.addEventListener('click', function () {
        var mine = Object.keys(picked).filter(function (k) { return picked[k]; })
                         .map(function (k) { return parseInt(k, 10); });
        var ok = CORED.rob.sameSet(mine, g.answer);
        S.asked++;
        if (ok) { S.score++; }
        var names = g.answer.map(function (id) {
          var ch = g.choices.filter(function (x) { return x.id === id; })[0];
          return ch ? ch.label : String(id);
        });
        S.pending = { ok: ok, text: (ok ? 'Right. ' : 'Not quite. ') + 'Answer: ' +
          (names.length ? names.join('; ') : 'none') + '.' };
        go(S.c + 1);
      });
      guess.appendChild(reveal);
      if (S.shown !== S.c) {
        var show = h('button', '', 'Show this cycle\'s edge');
        show.addEventListener('click', function () { S.shown = S.c; drawBody(); });
        guess.appendChild(show);
      }
      if (S.pending) {
        guess.appendChild(h('p', S.pending.ok ? 'right' : 'wrong', S.pending.text));
        S.pending = null;
      }
    }

    function drawBody() {
      body.innerHTML = '';
      var cols = h('div', S.runs.length > 1 ? 'rob-compare' : 'rob-single');
      var mask = masked();
      S.runs.forEach(function (run) {
        var col = h('div', 'rob-col');
        var c = Math.min(S.c, run.cycles.length - 1);
        var m = mask && c === S.c;
        col.appendChild(h('h3', '', (run.mode === 'ckpt' ? 'CKPT_RESTORE' : 'FLUSH_RESTART') +
          ' -- cycle ' + c + (S.c > c ? ' (finished)' : '')));
        col.appendChild(windowPanel(run, c, m));
        var grid = h('div', 'rob-grid');
        grid.appendChild(robPanel(run, c, m));
        grid.appendChild(execPanel(run, c));
        if (S.runs.length === 1) {
          grid.appendChild(stationPanel(run, c));
          grid.appendChild(renamePanel(run, c, allBox.checked));
          grid.appendChild(freePanel(run, c));
          grid.appendChild(memPanel(run, c));
        }
        col.appendChild(grid);
        cols.appendChild(col);
      });
      body.appendChild(cols);
    }

    function draw() {
      drawControls();
      drawLooks();
      drawGuess();
      drawBody();
    }

    [pick, modeSel].forEach(function (s) { s.addEventListener('change', restart); });
    allBox.addEventListener('change', draw);
    restart();
  }

  function unmount() { state = null; }

  CORED.robMode = { mount: mount, unmount: unmount };
})(CORED);
