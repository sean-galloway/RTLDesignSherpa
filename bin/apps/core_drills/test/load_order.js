// load_order.js -- the one list of what loads in which order. run_tests.js
// and export_programs.js require() from it; test_shell.js holds index.html
// and selftest.html to it (script order and the ?v= cache-bust query).
// Keep a new file here and in both html files in the same commit.
'use strict';

module.exports = {
  // Pure model files, in dependency order (node-loadable).
  JS_MODEL: ['registry.js', 'rng.js', 'isa.js', 'asm.js', 'interp.js',
             'pipe_merlin.js', 'pipe_mutants.js', 'quizgen.js', 'bpred.js', 'rob.js'],
  // DOM mode UIs and the shell (browser; test_shell loads app.js itself).
  JS_UI: ['stageview.js', 'hazardquiz.js', 'bpreddrill.js', 'robview.js', 'app.js'],
  PACK_ORDER: ['merlin.js', 'peregrine.js', 'gyrfalcon.js'],
  // index.html needs the stress streams and the gyrfalcon RTL record (the
  // ROB Viewer shows nothing else); selftest.html needs all three.
  APP_FIXTURES: ['bpred_streams.js', 'gyrfalcon_rob.js'],
  TEST_FIXTURES: ['merlin_pipe.js', 'bpred_streams.js', 'gyrfalcon_rob.js'],
  TEST_ORDER: ['test_isa.js', 'test_asm.js', 'test_interp.js', 'test_pipe_merlin.js',
               'test_mutants.js', 'test_quizgen.js', 'test_bpred.js', 'test_rob.js', 'test_packs.js',
               'test_shell.js']
};
