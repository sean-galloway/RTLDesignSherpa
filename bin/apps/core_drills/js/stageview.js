// stageview.js -- mode 1 UI: the merlin Stage Viewer (DOM).
// Steps a program through IF/ID/EX/MEM/WB one cycle at a time: a pipeline
// diagram (rows = fetched instructions, columns = cycles; flushed slots
// struck out), a five-box datapath strip for the current cycle with the
// forwarding / bypass arrows and stall/flush badges, and a signal panel
// with the RTL signal names. The program is editable and reassembles live.
// CORED.stageView.render() is reused by the Hazard Quiz feedback panel.
var CORED = (typeof window !== 'undefined' ? window : globalThis).CORED ||
           ((typeof window !== 'undefined' ? window : globalThis).CORED = {});

(function (CORED) {
  'use strict';

  var STAGES = ['IF', 'ID', 'EX', 'MEM', 'WB'];
  var FWD_TEXT = ['FWD_IDEX', 'FWD_EXMEM', 'FWD_MEMWB'];

  function h(tag, cls, text) {
    var e = document.createElement(tag);
    if (cls) { e.className = cls; }
    if (text !== undefined && text !== null) { e.textContent = String(text); }
    return e;
  }

  function hex(v) { return '0x' + (v >>> 0).toString(16); }

  function fetchText(res, fid) {
    var f = res.fetches[fid];
    return f ? CORED.ISA.disasm(f.insn, f.pc) : '';
  }

  // Architectural registers after every retire up to and including `cycle`.
  function regsAt(res, cycle) {
    var r = [];
    for (var i = 0; i < 32; i++) { r.push(0); }
    res.insts.forEach(function (x) {
      if (x.retireCycle <= cycle && x.rd) { r[x.rd] = x.rdv; }
    });
    return r;
  }

  function diagram(res, cycle, onPick) {
    var wrap = h('div', 'pipe-wrap');
    var t = h('table', 'pipe');
    var head = h('tr');
    head.appendChild(h('th', 'pipe-insn', 'instruction'));
    var n = res.cycles.length;
    for (var c = 0; c < n; c++) {
      var th = h('th', c === cycle ? 'cur' : '', c);
      th.setAttribute('data-cycle', String(c));
      th.addEventListener('click', (function (cc) { return function () { onPick(cc); }; })(c));
      head.appendChild(th);
    }
    t.appendChild(head);
    res.fetches.forEach(function (f) {
      var st = f.stages;
      if (!st.IF && !st.ID) { return; }
      var row = h('tr', f.seq === null ? 'flushed' : '');
      row.appendChild(h('td', 'pipe-insn', hex(f.pc) + '  ' + CORED.ISA.disasm(f.insn, f.pc)));
      for (var cy = 0; cy < n; cy++) {
        var label = '';
        STAGES.forEach(function (s) {
          if (st[s] && cy >= st[s][0] && cy <= st[s][1]) { label = label ? label : s; }
        });
        var stall = label && st[label] && st[label][1] > st[label][0] && cy > st[label][0];
        var td = h('td', (cy === cycle ? 'cur ' : '') + (label ? 'st-' + label : '') +
                         (stall ? ' held' : ''), label || '');
        row.appendChild(td);
      }
      t.appendChild(row);
    });
    wrap.appendChild(t);
    return wrap;
  }

  function strip(res, cycle) {
    var cy = res.cycles[cycle];
    var box = h('div', 'strip');
    STAGES.forEach(function (s) {
      var fid = cy.stage[s];
      var b = h('div', 'stage-box' + (fid === null ? ' bubble' : ''));
      b.appendChild(h('div', 'stage-name', s));
      b.appendChild(h('div', 'stage-insn', fid === null ? '--' : fetchText(res, fid)));
      if (s === 'ID' && (cy.stallLu || cy.stallLdbr)) {
        b.appendChild(h('span', 'badge stall', cy.stallLu ? 'stall_lu' : 'stall_ldbr'));
      }
      if (s === 'EX' && cy.exFlush) { b.appendChild(h('span', 'badge flush', 'ex_flush')); }
      if (s === 'WB' && cy.haltNow) { b.appendChild(h('span', 'badge flush', 'halt')); }
      box.appendChild(b);
    });
    var arrows = h('ul', 'arrows');
    if (cy.fwdA) { arrows.appendChild(h('li', 'arrow', (cy.fwdA === 1 ? 'EX/MEM' : 'MEM/WB') + ' -> EX operand A')); }
    if (cy.fwdB) { arrows.appendChild(h('li', 'arrow', (cy.fwdB === 1 ? 'EX/MEM' : 'MEM/WB') + ' -> EX operand B')); }
    if (cy.bypass.rs1 || cy.bypass.rs2) {
      arrows.appendChild(h('li', 'arrow bypass', 'WB -> ID bypass (' +
        (cy.bypass.rs1 ? 'rs1' : '') + (cy.bypass.rs1 && cy.bypass.rs2 ? ', ' : '') +
        (cy.bypass.rs2 ? 'rs2' : '') + ')'));
    }
    var out = h('div');
    out.appendChild(box);
    if (arrows.children.length) { out.appendChild(arrows); }
    var why = h('ul', 'why');
    cy.why.forEach(function (w) { why.appendChild(h('li', '', w)); });
    if (!cy.why.length) { why.appendChild(h('li', 'quiet', 'No hazard this cycle.')); }
    out.appendChild(why);
    return out;
  }

  function signals(res, cycle) {
    var cy = res.cycles[cycle];
    var p = h('div', 'signals');
    var rows = [['ex_fwd_a', FWD_TEXT[cy.fwdA]], ['ex_fwd_b', FWD_TEXT[cy.fwdB]],
                ['stall_lu', cy.stallLu], ['stall_ldbr', cy.stallLdbr], ['ex_flush', cy.exFlush],
                ['pc (IF)', hex(cy.pc)]];
    var retired = res.insts.filter(function (x) { return x.retireCycle <= cycle; }).length;
    rows.push(['retired', retired]);
    rows.push(['running CPI', retired ? ((cycle + 1 - 4) / retired).toFixed(2) : '--']);
    var dl = h('dl', 'sig-list');
    rows.forEach(function (r) {
      dl.appendChild(h('dt', '', r[0]));
      dl.appendChild(h('dd', r[1] ? 'on' : '', r[1]));
    });
    p.appendChild(dl);
    var regs = regsAt(res, cycle);
    var rg = h('div', 'regs');
    for (var i = 1; i < 32; i++) {
      if (regs[i]) { rg.appendChild(h('span', 'reg', 'x' + i + '=' + hex(regs[i]))); }
    }
    p.appendChild(rg);
    return p;
  }

  // render(el, res, cycle, notes) -- the reusable viewer body with
  // back / step / run-to controls. Returns {go(cycle)}.
  function render(el, res, startCycle, notes) {
    var cycle = Math.max(0, Math.min(startCycle || 0, res.cycles.length - 1));
    var ctl = h('div', 'controls');
    var back = h('button', '', 'Back');
    var step = h('button', '', 'Step');
    var to = h('input');
    to.type = 'number';
    to.min = '0';
    to.max = String(res.cycles.length - 1);
    to.setAttribute('aria-label', 'Run to cycle');
    var go = h('button', '', 'Run to cycle');
    var label = h('span', 'cycle-label');
    [back, step, to, go, label].forEach(function (x) { ctl.appendChild(x); });
    var body = h('div', 'viewer-body');
    el.appendChild(ctl);
    el.appendChild(body);

    function draw() {
      body.innerHTML = '';
      label.textContent = 'cycle ' + cycle + ' of ' + (res.cycles.length - 1) +
        (res.cpi ? '   CPI ' + res.cpi.toFixed(2) : '');
      var note = (notes || []).filter(function (n) { return n.cycle === cycle; });
      note.forEach(function (n) { body.appendChild(h('p', 'look', 'Look: ' + n.note)); });
      body.appendChild(strip(res, cycle));
      body.appendChild(signals(res, cycle));
      body.appendChild(diagram(res, cycle, function (c) { cycle = c; draw(); }));
    }
    back.addEventListener('click', function () { if (cycle > 0) { cycle--; draw(); } });
    step.addEventListener('click', function () {
      if (cycle < res.cycles.length - 1) { cycle++; draw(); }
    });
    go.addEventListener('click', function () {
      var v = parseInt(to.value, 10);
      if (!isNaN(v)) { cycle = Math.max(0, Math.min(v, res.cycles.length - 1)); draw(); }
    });
    draw();
    return { go: function (c) { cycle = c; draw(); } };
  }

  var state = null;

  function mount(el, pack, item) {
    state = { el: el };
    var top = h('div', 'mode-head');
    top.appendChild(h('h2', '', 'Stage Viewer'));
    top.appendChild(h('p', 'hint', 'Step a program through merlin one cycle at a time. ' +
      'Signal names are merlin_core\'s, as the GTKW save file shows them. ' +
      'mem_wait is not modeled.'));
    var pick = h('select', 'prog-pick');
    pick.setAttribute('aria-label', 'Program');
    pack.programs.forEach(function (p) {
      var o = h('option', '', p.title);
      o.value = p.id;
      pick.appendChild(o);
    });
    var prog = CORED.findProgram(pack, item) || pack.programs[0];
    pick.value = prog.id;
    top.appendChild(pick);
    var focus = h('p', 'focus');
    top.appendChild(focus);
    var editor = h('textarea', 'asm-edit');
    editor.setAttribute('aria-label', 'Assembly source');
    editor.spellcheck = false;
    editor.rows = 10;
    var errs = h('ul', 'asm-errors');
    var viewer = h('div', 'viewer');
    el.appendChild(top);
    el.appendChild(editor);
    el.appendChild(errs);
    el.appendChild(viewer);

    function rebuild(text, notes) {
      errs.innerHTML = '';
      viewer.innerHTML = '';
      var a = CORED.assemble(text);
      if (!a.ok) {
        a.errors.forEach(function (e) { errs.appendChild(h('li', '', 'line ' + e.line + ': ' + e.msg)); });
        return;
      }
      var res = CORED.pipeMerlin.simulate(a.words, { maxCycles: 2000 });
      if (!res.halt) {
        errs.appendChild(h('li', '', 'No halt within 2000 cycles: end the program with ecall.'));
      }
      if (!res.cycles.length) { return; }
      render(viewer, res, notes && notes.length ? notes[0].cycle : 0, notes);
    }

    function load(p) {
      focus.textContent = p.focus + '  (Source: ' + p.cite + ')';
      editor.value = p.asm;
      rebuild(p.asm, p.look);
    }
    pick.addEventListener('change', function () { load(CORED.findProgram(pack, pick.value)); });
    editor.addEventListener('input', function () { rebuild(editor.value, []); });
    load(prog);
  }

  function unmount() { state = null; }

  CORED.stageView = { render: render, regsAt: regsAt };
  CORED.stageMode = { mount: mount, unmount: unmount };
})(CORED);
