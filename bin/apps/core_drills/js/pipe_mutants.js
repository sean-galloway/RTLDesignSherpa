// pipe_mutants.js -- misconception variants of pipe_merlin (pure).
// Each mutant is pipe_merlin with ONE rule changed; each names a mistake a
// learner (or a book) makes about merlin. quizgen builds its wrong answers
// by running these, so every distractor is what a named misconception
// predicts and the explanation can name it (ddr_drills' mutate.js idea,
// applied at the level of the model). test_mutants holds that every mutant
// differs from pipe_merlin on at least one starter program.
var CORED = (typeof window !== 'undefined' ? window : globalThis).CORED ||
           ((typeof window !== 'undefined' ? window : globalThis).CORED = {});

(function (CORED) {
  'use strict';

  var MUTANTS = [
    { id: 'textbook_branch', rules: { ldbrInterlock: false },
      name: 'no load-to-branch interlock',
      explain: 'The textbook pipeline lets load data reach the branch compare from MEM/WB. ' +
               'merlin does not (TASK-004): a branch or JALR fed by a load waits in ID.' },
    { id: 'id_resolve', rules: { resolveInId: true },
      name: 'branches resolve in ID',
      explain: 'Resolving in ID would cost one bubble per taken transfer. merlin resolves ' +
               'branches, JAL and JALR in EX and flushes IF/ID and ID/EX: two bubbles.' },
    { id: 'memwb_priority', rules: { exmemPriority: false },
      name: 'MEM/WB wins over EX/MEM',
      explain: 'When both stages write the register, the newer value is in EX/MEM; ' +
               'merlin_hazard checks EX/MEM first.' },
    { id: 'no_bypass', rules: { wbBypass: false },
      name: 'no WB-to-ID bypass',
      explain: 'A producer three ahead is in WB while its consumer is in ID. The regfile ' +
               'writes at the end of that cycle, so merlin bypasses wb_rd_wdata into ID; ' +
               'without it the consumer reads a stale value.' },
    { id: 'raw_field_stall', rules: { rawFieldStall: true },
      name: 'every encoded field is a source',
      explain: 'insn[19:15] and insn[24:20] hold immediate bits in LUI, AUIPC, JAL and ' +
               'the rs2 slot of an I-type. merlin_core decodes which fields the format ' +
               'reads (f_reads_rs1 / f_reads_rs2) and the load-use compare checks only ' +
               'those, so an immediate that aliases the load rd does not stall.' }
  ];

  function byId(id) {
    for (var i = 0; i < MUTANTS.length; i++) {
      if (MUTANTS[i].id === id) { return MUTANTS[i]; }
    }
    return null;
  }

  // run(id, image, opts) -> pipe_merlin.simulate result under the mutant.
  function run(id, image, opts) {
    var m = byId(id);
    if (!m) { throw new Error('unknown mutant ' + id); }
    var o = {};
    var k;
    for (k in (opts || {})) { o[k] = opts[k]; }
    o.rules = {};
    for (k in m.rules) { o.rules[k] = m.rules[k]; }
    return CORED.pipeMerlin.simulate(image, o);
  }

  // Comparable summary: retire pcs + cycles + values + operand sources.
  function signature(res) {
    return res.insts.map(function (x) {
      return [x.pc, x.retireCycle, x.rd, x.rdv, x.opSrc.a, x.opSrc.b].join(':');
    }).join('|');
  }

  function differs(id, image, opts) {
    return signature(run(id, image, opts)) !==
           signature(CORED.pipeMerlin.simulate(image, opts));
  }

  CORED.mutants = {
    list: function () { return MUTANTS.map(function (m) { return m.id; }); },
    get: byId,
    run: run,
    signature: signature,
    differs: differs
  };
})(CORED);
