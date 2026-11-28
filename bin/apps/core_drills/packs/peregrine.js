// packs/peregrine.js -- peregrine (RV32IM, BTB + BHT) content pack:
// Predictor Drill only (decision D6: modes 1-2 are merlin's). The 12 stress
// streams come read-only from test/fixtures/bpred_streams.js (decision D2:
// they need M, Zicsr traps and fence.i, which the app interpreter does not
// run); the RV32I programs below run live through interp.js and are
// editable. The programs also appear in the merlin fixture, so their GNU
// words and interpreter values are held to the RTL like merlin's.
var CORED = (typeof window !== 'undefined' ? window : globalThis).CORED ||
           ((typeof window !== 'undefined' ? window : globalThis).CORED = {});

(function (CORED) {
  'use strict';

  var BP = 'peregrine-rv32im/rtl/fub/peregrine_bpred.sv';
  var MODEL = 'peregrine-rv32im/dv/tbclasses/peregrine/bpred_model.py';

  function lines(a) { return a.join('\n') + '\n'; }

  var STREAMS = ['loop_trip1', 'loop_trip2', 'loop_trip3', 'loop_trip4', 'btb_alias',
                 'bht_alias', 'jalr_targets', 'interlock', 'stale_entry', 'trap_shadow',
                 'stale_target', 'jalr_odd'];

  CORED.registerPack({
    id: 'peregrine',
    name: 'peregrine (RV32IM, BTB + BHT)',
    book: {
      title: 'Simplified RV32IM',
      chapters: ['ch02 Speculation', 'ch02.1 The BTB and the BHT', 'ch02.2 Measured: install 01 or 10']
    },
    modes: ['bpred'],
    cite: {
      prd: 'projects/components/riscv-ip/peregrine-rv32im/PRD.md sec. 4.2, P5',
      rtl: ['projects/components/riscv-ip/' + BP],
      dv: ['projects/components/riscv-ip/' + MODEL,
           'projects/components/riscv-ip/peregrine-rv32im/dv/tbclasses/peregrine/predictor_streams.py',
           'projects/components/riscv-ip/peregrine-rv32im/dv/tbclasses/peregrine/bpred_fixture.py']
    },
    params: { btbEntries: 32, bhtEntries: 256, installCtr: 1 },
    programs: [
      {
        id: 'nested_loop', title: 'Nested loop',
        asm: lines([
          'li   x9, 0x12345678   # lui + addi',
          'addi x1, x0, 3        # outer trips',
          'outer:',
          'addi x2, x0, 4        # inner trips',
          'inner:',
          'addi x2, x2, -1',
          'bnez x2, inner        # taken 3 of 4',
          'addi x1, x1, -1',
          'bnez x1, outer        # taken 2 of 3',
          'ecall'
        ]),
        focus: 'The inner exit mispredicts every outer trip; watch its counter fall to 10 and climb back.',
        look: [], cite: BP + ' w_up_ctr_next'
      },
      {
        id: 'if_else_alternating', title: 'Alternating if/else',
        asm: lines([
          'li   x9, 0x12345fff   # the carry adjust: lui 0x12346, addi -1',
          'addi x1, x0, 8',
          'addi x3, x0, 0',
          'loop:',
          'andi x2, x1, 1',
          'beqz x2, even         # alternates taken / not taken',
          'addi x3, x3, 1',
          'j    next',
          'even:',
          'addi x3, x3, 2',
          'next:',
          'addi x1, x1, -1',
          'bnez x1, loop',
          'ecall'
        ]),
        focus: 'A 2-bit counter cannot learn a strict alternation: the beqz mispredicts about half the time.',
        look: [], cite: BP + ' r_bht'
      },
      {
        id: 'aliasing_pair_movable', title: 'Two branches, one BTB entry',
        asm: lines([
          'addi x1, x0, 4',
          'j    loop',
          '.balign 128',
          'loop:                 # 0x80: BTB index 0, tag 1',
          'beq  x0, x0, a_t      # always taken',
          'nop',
          'a_t:',
          'addi x1, x1, -1',
          'j    b_site',
          '.balign 128           # try .balign 64: b_site moves to index 16',
          'b_site:               # 0x100: BTB index 0, tag 2 -- evicts loop',
          'bnez x1, loop',
          'ecall'
        ]),
        focus: 'Both branches index BTB entry 0 with different tags, so each evicts the other. Move b_site to break the alias.',
        look: [], cite: BP + ' w_lk_btb_idx / tag'
      },
      {
        id: 'jump_table_jalr', title: 'Jump table through jalr',
        asm: lines([
          'addi x1, x0, 0        # i',
          'addi x5, x0, 0        # acc',
          'loop:',
          'andi x2, x1, 3',
          'slli x2, x2, 3        # 8 bytes per case',
          'la   x3, table',
          'add  x3, x3, x2',
          'jalr x0, 0(x3)        # one BTB entry, four targets',
          'table:',
          'addi x5, x5, 1',
          'j    next',
          'addi x5, x5, 2',
          'j    next',
          'addi x5, x5, 3',
          'j    next',
          'addi x5, x5, 4',
          'j    next',
          'next:',
          'addi x1, x1, 1',
          'li   x6, 8',
          'blt  x1, x6, loop',
          'ecall'
        ]),
        focus: 'The jalr hits every time but its target changed: a taken jump with the wrong target is a mispredict.',
        look: [], cite: MODEL + ' check_trace mispredict rule'
      },
      {
        id: 'two_site_call_return', title: 'Two call sites, one return (no RAS)',
        asm: lines([
          'li   x11, 0x80000000',
          'addi x10, x0, 0',
          'addi x7, x0, 3',
          'loop:',
          'call inc              # site 1: auipc ra + jalr ra',
          'call inc              # site 2',
          'addi x7, x7, -1',
          'bnez x7, loop',
          'ecall',
          'inc:',
          'addi x10, x10, 1',
          'ret                   # one entry, two return addresses'
        ]),
        focus: 'peregrine has no return-address stack: the ret entry always holds the other call site.',
        look: [], cite: 'peregrine-rv32im/PRD.md sec. 4.2 (no RAS)'
      }
    ],
    quizTiers: { all: 'predictor rules' },
    quizBank: [
      { q: 'A conditional branch is taken and has no conditional BTB hit. What is its counter set to?',
        answers: ['01 (weakly not taken)', '10 (weakly taken)', '11 (strongly taken)'],
        explanation: 'The install writes 01, a zeroed counter after one taken step; the old value may be one nothing wrote (the BHT has no reset).',
        cite: BP + ' w_up_ctr_next', tier: 'all' },
      { q: 'When does peregrine predict taken?',
        answers: ['BTB hit and (unconditional entry or counter[1])', 'Counter[1] alone', 'Any BTB hit'],
        explanation: 'pred_taken = w_lk_hit & (uncond | r_bht[idx][1]).',
        cite: BP + ' pred_taken', tier: 'all' },
      { q: 'A non-control instruction hits a stale taken BTB entry. What happens at update?',
        answers: ['Its entry is cleared (the kill row)', 'Nothing', 'Its counter steps down'],
        explanation: 'w_up_btb_kill clears the valid bit when a non-control instruction was predicted taken.',
        cite: BP + ' w_up_btb_kill', tier: 'all' }
    ],
    streams: STREAMS.map(function (s) { return { fixture: s }; }).concat([
      { program: 'nested_loop' }, { program: 'if_else_alternating' },
      { program: 'aliasing_pair_movable' }, { program: 'jump_table_jalr' },
      { program: 'two_site_call_return' }
    ])
  });
})(CORED);
