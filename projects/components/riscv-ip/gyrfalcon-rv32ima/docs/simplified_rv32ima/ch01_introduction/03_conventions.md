# Conventions

## Names

- **Architectural register** (`x0` to `x31`): the name in the program.
  **Physical register** (`p0` to `p63`): where a value actually lives.
  `x0` maps permanently to `p0`, which reads as zero.
- **Dispatch** is the in-order step that decodes, renames, allocates a
  ROB entry and writes a station entry, up to two instructions a cycle
  (slot 0 is the older). **Issue** is the out-of-order step at which a
  station selects a ready entry for execution. **Complete** means the
  ROB entry is marked done (for an instruction with a result, as the
  result goes out on a CDB). **Commit** (or
  retire) is the in-order step at the ROB head that makes it
  architectural.
- H&P calls the same four steps issue, execute, write result and commit
  (H&P §3.7); S&L's pipeline overview names dispatch, execute, complete
  and retire (S&L §4.3), and S&L's "complete" is this book's commit.
  This book uses the names above, which are the RTL's.
- Signal names are the RTL's (`r_iss`, `w_flush`, `am_cdb1_claim`), so the
  MAS and the source can be searched for them.

## The two recovery modes

gyrfalcon builds misprediction recovery two ways, selected by the
`RECOVERY_MODE` parameter:

| Mode | When the repair happens | What it restores |
|------|-------------------------|------------------|
| `FLUSH_RESTART` | When the mispredicted branch reaches the ROB head | Everything younger is flushed; the speculative map is copied from the committed map |
| `CKPT_RESTORE` (default) | In the cycle the branch resolves | The rename checkpoint taken when the branch dispatched; only the younger entries are killed |

: The recovery modes

Every measurement in this book names the mode it ran in. Where a mode is
not named, it is the default, `CKPT_RESTORE`.

## Builds

- **The core** is `gyrfalcon_core`: cacheless, with a simple
  one-cycle data port. **The cached top** is `gyrfalcon_top`: the core
  with the I\$, amber as the D\$, the CLINT, the uncached port and the
  AXI4 fabric.
- `DISPATCH_W = COMMIT_W = 2` is the default; the width-1 build exists as
  the scalar out-of-order bring-up stage and as an A/B (Chapter 3).
- `A_EXT = 1` is gyrfalcon-A; `A_EXT = 0` is the baseline, behaviour-
  identical to peregrine's ISA.

## Citations

The PRD is cited by section (§4.1) or decision row (G14). The
implementation record is cited as TASK-001 with its stage number, and
the later records by their task number. The MAS and HAS are cited by
chapter. Textbooks are cited by author and section: H&P is Hennessy and
Patterson, *Computer Architecture: A Quantitative Approach* (the edition
whose §3.7 is "Hardware-Based Speculation"); S&L is Shen and Lipasti,
*Modern Processor Design*.

## Further reading

- H&P Chapter 3: dynamic scheduling (§3.2, §3.3), hardware-based
  speculation (§3.7) and the P6 (§3.10).
- S&L Chapters 4 and 5: superscalar organization, register data flow,
  memory data flow.
- S&L Chapter 6 (the PowerPC 620) and Chapter 7 (the P6), which Chapter 8
  of this book uses as its case study and contrast.
- peregrine's book, *Simplified RV32IM*, for everything gyrfalcon
  inherits.
