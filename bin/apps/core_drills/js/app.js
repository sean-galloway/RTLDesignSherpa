// app.js -- shell: pack picker, mode tabs, hash routing #/mode/pack[/item].
// Browser-only (DOM); test_shell.js drives it against a fake DOM. Mode
// modules register as CORED.<name>Mode = { mount(el, pack, item), unmount() }.
//
// A tab is enabled only when the current pack lists its mode AND the mode
// module is loaded, so a new core rung is a pack plus mode files (rob and
// fpsched are reserved for gyrfalcon and garuda, spec sec. 12).
// Mount policy (ddr_drills'): each mode's <section> mounts at most once per
// pack and stays in the document, hidden, when its tab is not active, so a
// detour never disturbs an in-progress drill. A pack change re-mounts the
// active mode; a deep-link item (#/stage/merlin/load_branch) re-mounts only
// when it names a different item than the one mounted.
(function () {
  'use strict';

  var CORED = window.CORED;
  if (!CORED) { return; }

  var MODE_IDS = CORED.MODES.slice();
  var current = { mode: null, packId: null, item: '' };
  var mounted = {};     // mode -> {packId, item}

  function packs() { return CORED.listPacks(); }

  function parseHash() {
    var h = (window.location.hash || '').replace(/^#\/?/, '');
    var parts = h.split('/');
    return { mode: parts[0] || '', packId: parts[1] || '', item: parts[2] || '' };
  }

  function writeHash() {
    var h = '#/' + current.mode + '/' + current.packId + (current.item ? '/' + current.item : '');
    if (window.location.hash !== h) { window.location.hash = h; }
  }

  function modeModule(mode) { return CORED[mode + 'Mode'] || null; }

  function packHas(pack, mode) { return !!pack && pack.modes.indexOf(mode) !== -1; }

  function usable(pack, mode) { return packHas(pack, mode) && !!modeModule(mode); }

  function populatePicker(selectedId) {
    var sel = document.getElementById('pack-picker');
    sel.innerHTML = '';
    packs().forEach(function (p) {
      var opt = document.createElement('option');
      opt.value = p.id;
      opt.textContent = p.name;
      sel.appendChild(opt);
    });
    sel.value = selectedId;
  }

  function refreshTabs() {
    var pack = CORED.getPack(current.packId);
    document.querySelectorAll('.mode-tab').forEach(function (tab) {
      var mode = tab.getAttribute('data-mode');
      tab.disabled = !usable(pack, mode);
      tab.classList.toggle('active', mode === current.mode);
      tab.title = tab.disabled ? (modeModule(mode) ? 'Not in this core pack' : 'Reserved for a later core') : '';
    });
  }

  function showContainer(mode) {
    MODE_IDS.forEach(function (m) {
      var sec = document.getElementById('mode-' + m);
      if (sec) { sec.hidden = (m !== mode); }
    });
  }

  function updateFooter(pack) {
    var el = document.getElementById('pack-citation');
    if (el && pack) {
      el.textContent = pack.name + ': ' + pack.book.title + '. Rules as built: ' +
                       pack.cite.rtl.join(', ') + '.';
    }
  }

  function mountCurrent() {
    var mod = modeModule(current.mode);
    var pack = CORED.getPack(current.packId);
    if (!mod || !pack) { return; }
    var el = document.getElementById('mode-' + current.mode);
    var m = mounted[current.mode];
    var stale = !m || m.packId !== pack.id || (current.item && current.item !== m.item);
    if (stale) {
      if (m && mod.unmount) { mod.unmount(); }
      el.innerHTML = '';
      mod.mount(el, pack, current.item || '');
      mounted[current.mode] = { packId: pack.id, item: current.item || '' };
    }
    showContainer(current.mode);
    refreshTabs();
    updateFooter(pack);
  }

  // Pick a (mode, pack) pair that works. From the hash (keepPack false) the
  // mode wins: a pack that lacks it gives way to the first pack that has it.
  // From the picker (keepPack true) the pack wins and the mode falls back to
  // the pack's first loaded mode.
  function resolve(mode, packId, keepPack) {
    var list = packs();
    var pack = CORED.getPack(packId) || CORED.getPack(current.packId) || list[0];
    if (MODE_IDS.indexOf(mode) === -1 || !modeModule(mode)) { mode = null; }
    if (mode && !usable(pack, mode) && !keepPack) {
      var other = list.filter(function (p) { return usable(p, mode); })[0];
      if (other) { pack = other; }
    }
    if (!mode || !usable(pack, mode)) {
      mode = pack.modes.filter(function (x) { return !!modeModule(x); })[0];
    }
    return { mode: mode, packId: pack.id };
  }

  function route() {
    var h = parseHash();
    var r = resolve(h.mode, h.packId, false);
    var item = (r.mode === h.mode && r.packId === h.packId) ? h.item : '';
    var changed = r.mode !== current.mode || r.packId !== current.packId ||
                  (item && item !== current.item);
    current.mode = r.mode;
    current.packId = r.packId;
    current.item = item;
    populatePicker(r.packId);
    writeHash();
    if (changed) { mountCurrent(); }
  }

  function boot() {
    var sel = document.getElementById('pack-picker');
    sel.addEventListener('change', function () {
      var r = resolve(current.mode, sel.value, true);
      current.packId = r.packId;
      current.mode = r.mode;
      current.item = '';
      writeHash();
      mountCurrent();
    });
    document.querySelectorAll('.mode-tab').forEach(function (tab) {
      tab.addEventListener('click', function () {
        var mode = tab.getAttribute('data-mode');
        if (usable(CORED.getPack(current.packId), mode)) {
          current.mode = mode;
          current.item = '';
          writeHash();
          mountCurrent();
        }
      });
    });
    window.addEventListener('hashchange', route);
    route();
  }

  if (document.readyState === 'loading') {
    document.addEventListener('DOMContentLoaded', boot);
  } else {
    boot();
  }
})();
