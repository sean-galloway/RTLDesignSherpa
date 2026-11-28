// quizgen.js -- seeded snippet + question generators for the Hazard Quiz (pure).
// A template combines a producer (ALU, load, LUI, JAL link, or none) with a
// consumer (ALU rs1/rs2, store data, store address, branch rs1/rs2, JALR)
// at a distance 0-3 (merlin DV convention: 0 = the next instruction).
// pipe_merlin computes the answer; every wrong answer is what a named
// pipe_mutants misconception predicts. Mutants that agree with the model
// are skipped, and a question no mutant distinguishes is rejected, so each
// question has at least 2 distinct answers, the correct one first (the UI
// shuffles). All randomness comes from the rng argument.
var CORED = (typeof window !== 'undefined' ? window : globalThis).CORED ||
           ((typeof window !== 'undefined' ? window : globalThis).CORED = {});

(function (CORED) {
  'use strict';

  var PRODUCERS = ['alu', 'load', 'lui', 'jal', 'none'];
  var CONSUMERS = ['alu_rs1', 'alu_rs2', 'store_data', 'store_addr', 'branch_rs1',
                   'branch_rs2', 'jalr', 'raw_field'];
  var KINDS = ['bubbles', 'source', 'flush', 'retire', 'why'];

  // Tier -> allowed producers / consumers / question kinds.
  var TIERS = {
    basic: { prod: ['alu', 'lui', 'jal'], cons: ['alu_rs1', 'alu_rs2', 'store_data', 'store_addr'],
             kinds: ['source', 'bubbles', 'retire'] },
    loads: { prod: ['load'], cons: ['alu_rs1', 'alu_rs2', 'store_data', 'store_addr', 'branch_rs1',
                                    'branch_rs2', 'jalr', 'raw_field'],
             kinds: ['bubbles', 'source', 'why', 'retire'] },
    control: { prod: ['alu', 'load', 'none'], cons: ['branch_rs1', 'branch_rs2', 'jalr'],
               kinds: ['flush', 'bubbles', 'retire'] },
    all: { prod: PRODUCERS, cons: CONSUMERS, kinds: KINDS }
  };

  var SRC_TEXT = {
    regfile: 'the register file read in ID',
    wb_bypass: 'the WB-to-ID bypass (the regfile read in ID takes wb_rd_wdata)',
    exmem: 'the EX/MEM forward (ex_fwd = FWD_EXMEM)',
    memwb: 'the MEM/WB forward (ex_fwd = FWD_MEMWB)'
  };

  var FILLER = 'addi x2%d, x0, 64';     // imm[4:0] = 0: the raw fields never alias

  var CITE = 'merlin-rv32i/rtl/top/merlin_core.sv, rtl/fub/merlin_hazard.sv; ' +
             'dv/tests/test_merlin_hazards.py';

  function compatible(prod, cons) {
    if (prod === 'none') { return cons === 'branch_rs1' || cons === 'branch_rs2'; }
    if (cons === 'raw_field') { return prod === 'load'; }
    if (cons === 'jalr') { return prod === 'alu' || prod === 'load'; }
    if (prod === 'jal' && (cons === 'branch_rs1' || cons === 'branch_rs2')) { return true; }
    return true;
  }

  // Build a snippet. Every line is one word (no pseudo-ops), so addresses
  // are line index * 4 and a JALR target can be computed up front.
  function build(rng, prod, cons, dist) {
    var P = CORED.rint(rng, 5, 15);
    var Q = CORED.rint(rng, 16, 19);
    var C = CORED.rint(rng, 26, 31);
    var qv = CORED.rint(rng, 1, 40);
    var L = [];
    var fillers = [];
    var i;
    L.push('addi x1, x0, 256');
    L.push('addi x' + Q + ', x0, ' + qv);
    var needAddr = cons === 'store_addr' || cons === 'jalr';
    var val = needAddr ? 0x100 + 4 * CORED.rint(rng, 2, 8) : CORED.rint(rng, 1, 40);
    var taken = CORED.rchance(rng, 0.5);
    if (cons === 'branch_rs1' || cons === 'branch_rs2') {
      val = taken ? qv : qv + CORED.rint(rng, 1, 5);
    }
    if (prod === 'load') {
      L.push('addi x2, x0, VAL');
      L.push('sw   x2, 0(x1)');
    }
    var prodIdx = L.length;
    if (prod === 'alu') { L.push('addi x' + P + ', x0, VAL'); }
    else if (prod === 'load') { L.push('lw   x' + P + ', 0(x1)'); }
    else if (prod === 'lui') { L.push('lui  x' + P + ', ' + CORED.rint(rng, 1, 3)); }
    else if (prod === 'jal') { L.push('jal  x' + P + ', JNEXT'); }
    else { P = Q; }                 // none: the branch compares prologue registers
    for (i = 0; i < dist && prod !== 'none'; i++) {
      fillers.push(L.length);
      L.push(FILLER.replace('%d', String(i)));
    }
    var consIdx = L.length;
    var tail = [];
    switch (cons) {
      case 'alu_rs1': L.push('add  x' + C + ', x' + P + ', x' + Q); break;
      case 'alu_rs2': L.push('add  x' + C + ', x' + Q + ', x' + P); break;
      case 'store_data': L.push('sw   x' + P + ', 4(x1)'); break;
      case 'store_addr': L.push('sw   x' + Q + ', 0(x' + P + ')'); break;
      case 'raw_field': L.push('addi x' + C + ', x' + Q + ', ' + P); break;
      case 'branch_rs1': L.push((prod === 'none' ? 'beq  x' + Q + ', x' + Q : 'beq  x' + P + ', x' + Q) + ', SKIP'); break;
      case 'branch_rs2': L.push((prod === 'none' ? 'bne  x0, x' + Q : 'beq  x' + Q + ', x' + P) + ', SKIP'); break;
      case 'jalr': L.push('jalr x0, 0(x' + P + ')'); break;
      default: break;
    }
    if (cons === 'branch_rs1' || cons === 'branch_rs2' || cons === 'jalr') {
      tail.push(L.length);
      L.push('addi x24, x0, 1');
      tail.push(L.length);
      L.push('addi x25, x0, 2');
    }
    var landIdx = L.length;
    L.push('addi x23, x0, 3');
    L.push('ecall');
    // jalr / store_addr / branch values.
    var landAddr = landIdx * 4;
    if (cons === 'jalr') { val = landAddr; }
    if (prod === 'jal') { val = (prodIdx + 1) * 4; }
    if (prod === 'jal' && (cons === 'branch_rs1' || cons === 'branch_rs2')) {
      // compare the link against a register set to it (taken) or not
      L[1] = 'addi x' + Q + ', x0, ' + (taken ? val : val + 4);
    }
    var text = L.map(function (s) {
      return s.replace('VAL', String(val)).replace('JNEXT', String((prodIdx + 1) * 4))
              .replace('SKIP', String(landAddr));
    });
    return { lines: text, prodIdx: prod === 'none' ? null : prodIdx, consIdx: consIdx,
             tailIdx: tail, P: P, Q: Q, prod: prod, cons: cons, dist: dist };
  }

  function instAt(res, pc) {
    for (var i = 0; i < res.insts.length; i++) {
      if (res.insts[i].pc === pc) { return res.insts[i]; }
    }
    return null;
  }

  // Why did X wait in ID?
  function whyOf(res, x) {
    var lu = false;
    var raw = false;
    var ldbr = false;
    res.cycles.forEach(function (cy) {
      if (cy.stage.ID !== x.fid) { return; }
      if (cy.stallLu) {
        lu = true;
        if (cy.why.join(' ').indexOf('raw field') !== -1) { raw = true; }
      }
      if (cy.stallLdbr) { ldbr = true; }
    });
    if (lu && ldbr) { return 'load-use (stall_lu), then load-to-branch (stall_ldbr)'; }
    if (raw) { return 'raw-field stall_lu: the matching field is not a source'; }
    if (lu) { return 'load-use (stall_lu)'; }
    if (ldbr) { return 'load-to-branch (stall_ldbr)'; }
    return 'no stall';
  }

  function flushedPcs(res) {
    var seen = {};
    var out = [];
    res.fetches.forEach(function (f) {
      if (f.seq === null && f.flushedAt !== null && !res.halt) { return; }
      if (f.seq === null && f.flushedAt !== null && f.flushedAt < res.halt.cycle) {
        if (!seen[f.pc]) { seen[f.pc] = true; out.push(f.pc); }
      }
    });
    return out.sort(function (a, b) { return a - b; });
  }

  // answer(kind, res, snippet) -> string | null (null: not answerable)
  function answer(kind, res, sn, lines) {
    if (!res.halt) { return null; }
    var x = instAt(res, sn.consIdx * 4);
    if (!x) { return null; }
    switch (kind) {
      case 'bubbles':
        return x.bubblesBefore + (x.bubblesBefore === 1 ? ' bubble' : ' bubbles');
      case 'retire':
        return 'cycle ' + x.retireCycle;
      case 'source': {
        var op = (sn.cons === 'alu_rs2' || sn.cons === 'store_data' || sn.cons === 'branch_rs2') ? 'b' : 'a';
        var s = x.opSrc[op];
        return s ? SRC_TEXT[s] : null;
      }
      case 'why':
        return whyOf(res, x);
      case 'flush': {
        var f = flushedPcs(res);
        if (!f.length) { return 'none'; }
        return f.map(function (pc) { return lines[pc / 4].trim(); }).join(' ; ');
      }
      default:
        return null;
    }
  }

  function questionText(kind, sn, lines) {
    var x = 'line ' + (sn.consIdx + 1) + ' (' + lines[sn.consIdx].trim() + ')';
    var op = (sn.cons === 'alu_rs2' || sn.cons === 'store_data' || sn.cons === 'branch_rs2')
             ? 'operand B (rs2)' : 'operand A (rs1)';
    switch (kind) {
      case 'bubbles': return 'How many bubbles retire ahead of ' + x + ' (cycles with no retire just before it)?';
      case 'retire': return 'In which cycle does ' + x + ' retire? Cycle 0 is the first fetch; the first instruction retires in cycle 4.';
      case 'source': return 'Where does ' + x + ' get ' + op + ' x' + sn.P + ' when it is in EX?';
      case 'why': return 'Why does ' + x + ' wait in ID, if it waits at all?';
      case 'flush': return 'Which fetched instructions are flushed (fetched but never retired)?';
      default: return '';
    }
  }

  function focusCycle(res, sn) {
    var x = instAt(res, sn.consIdx * 4);
    if (!x) { return 0; }
    var s = x.stageCycles.ID || x.stageCycles.EX;
    return s ? s[0] : x.retireCycle;
  }

  // generate(rng, pack, tier) -> question or null (after 60 attempts)
  function generate(rng, pack, tier) {
    var T = TIERS[tier] || TIERS.all;
    for (var attempt = 0; attempt < 60; attempt++) {
      var prod = CORED.rpick(rng, T.prod);
      var cons = CORED.rpick(rng, T.cons);
      if (!compatible(prod, cons)) { continue; }
      var kind = CORED.rpick(rng, T.kinds);
      if (kind === 'flush' && ['branch_rs1', 'branch_rs2', 'jalr'].indexOf(cons) === -1 &&
          prod !== 'jal') { continue; }
      var sn = build(rng, prod, cons, cons === 'raw_field' ? 0 : CORED.rint(rng, 0, 3));
      var text = sn.lines.join('\n') + '\n';
      var a = CORED.assemble(text);
      if (!a.ok) { throw new Error('quizgen built a bad snippet: ' + JSON.stringify(a.errors)); }
      var res = CORED.pipeMerlin.simulate(a.words, { maxCycles: 400 });
      var correct = answer(kind, res, sn, sn.lines);
      if (correct === null) { continue; }
      var answers = [correct];
      var notes = [];
      CORED.mutants.list().forEach(function (mid) {
        var mr = CORED.mutants.run(mid, a.words, { maxCycles: 400 });
        var ma = answer(kind, mr, sn, sn.lines);
        if (ma === null || answers.indexOf(ma) !== -1) { return; }
        answers.push(ma);
        var m = CORED.mutants.get(mid);
        notes.push('"' + ma + '" is what the ' + m.id + ' misconception (' + m.name +
                   ') predicts. ' + m.explain);
      });
      if (answers.length < 2) { continue; }
      var x = instAt(res, sn.consIdx * 4);
      var fc = focusCycle(res, sn);
      var expl = 'merlin (as built): ' + correct + '. ';
      var cy = res.cycles.filter(function (c) { return c.stage.ID === x.fid || c.stage.EX === x.fid; });
      var whys = [];
      cy.forEach(function (c) {
        c.why.forEach(function (w) { whys.push('cycle ' + c.cycle + ': ' + w); });
      });
      expl += whys.join(' | ');
      return {
        snippet: text, words: a.words, lines: sn.lines, kind: kind, producer: prod,
        consumer: cons, distance: sn.dist, target: sn.consIdx,
        question: questionText(kind, sn, sn.lines),
        answers: answers, explanation: expl, distractorNotes: notes,
        cite: CITE, focusCycle: fc, tier: tier,
        multi: kind === 'flush' ? { options: sn.lines.slice(), correct: flushedPcs(res).map(function (pc) { return pc / 4; }) } : null
      };
    }
    return null;
  }

  // A conceptual question from the pack bank, filtered by tier.
  function fromBank(rng, pack, tier) {
    var bank = (pack.quizBank || []).filter(function (q) {
      return tier === 'all' || q.tier === tier || q.tier === 'all';
    });
    if (!bank.length) { return null; }
    var q = CORED.rpick(rng, bank);
    return { snippet: null, question: q.q, answers: q.answers.slice(), explanation: q.explanation,
             cite: q.cite, kind: 'bank', tier: q.tier, multi: null, distractorNotes: [] };
  }

  CORED.quizgen = {
    TIERS: TIERS, KINDS: KINDS, PRODUCERS: PRODUCERS, CONSUMERS: CONSUMERS, SRC_TEXT: SRC_TEXT,
    generate: generate, fromBank: fromBank, answer: answer, build: build, whyOf: whyOf,
    flushedPcs: flushedPcs
  };
})(CORED);
