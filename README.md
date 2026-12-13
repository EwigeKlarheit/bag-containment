# Undecidability of Bag Conjunctive Query Containment
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25144641.svg)](https://doi.org/10.5281/zenodo.25144641)

**Main result.** Containment of two Boolean conjunctive queries under bag semantics is undecidable, even for connected, constant-free queries over a single ternary relation. The Lean development also verifies the restricted cases and counterexample-size results stated in [the paper](PAPER.md).

Public review draft. The proof covers the conclusions and restrictions in Theorems 23–25 of the supplied notes via a partly different construction.

**Read first:** [short paper](PAPER.md) and [claim-by-claim map](FORMALIZATION.md). The combined entry is [EffectiveSharpFinal.lean](Bag/EffectiveSharpFinal.lean); the quantifiers live in [EffectiveSharpGoal.lean](Bag/EffectiveSharpGoal.lean). [Statements.lean](Statements.lean) prints their types, several bridges, two concrete sanity tests and their transitive logical dependencies.

## One verification command

From this directory, with the dependencies below already prepared:

```sh
python3 -B replay.py /path/to/mathlib4
```

The only argument is a clean, Git-backed Mathlib checkout with its own dependencies and compiled oleans. The script checks every distribution hash, all dependency HEADs and the Mathlib lockfile, locates Lean's own bin directory, and constructs a fresh search path, ignoring existing project build directories. It then runs the unmodified source checker in a new empty output directory. The checker topologically sorts the modules, compiles them individually, examines the printed axiom dependencies and runs `leanchecker -v` separately on every local module. The statement probe runs on those same fresh artifacts. The standalone [description supplement](Descriptions.lean) is then built and kernel-replayed in another empty directory, without altering the core. A successful run ends with `Verified sharp CQ formalization`. No database, external solver, generated local oracle, or precompiled Bag file is needed. The trusted base includes Lean and the prepared Mathlib environment; pinning a checkout is not a separate rebuild of all library dependencies.

### Dependencies

* Python 3.10+, Git, Lean 4.30.0 (`leanprover/lean4:v4.30.0`, commit `d024af099ca4bf2c86f649261ebf59565dc8c622`), including `leanchecker`. Tested on x86_64 Linux. The `lean-toolchain` file selects this version with elan.
* Mathlib tag `v4.30.0`, commit `c5ea00351c28e24afc9f0f84379aa41082b1188f` and the eight Git revisions in its `lake-manifest.json` (SHA-256 `1ffeaefb8feffb4ea9c4826b952882bfc54df39fd8c9952acb066eccb841b1a8`). A fresh checkout can be prepared with `git clone --branch v4.30.0 --depth 1 https://github.com/leanprover-community/mathlib4.git`, then `lake exe cache get` in that checkout. Dependency preparation is separate from the proof replay.
* Original checker SHA-256 `6569a73c99ea22c9ee2fababb0695377486353c1bc4596751a6268ad957055a8`. The source checker reads all 242 modules and normalizes newlines for its import-order digest. The distribution manifest independently checks raw file bytes. Extract as-is; do not rewrite line endings.
* Expected normalized proof-source SHA-256: `e00a6ef5ca154a2e555cf7f9db16d336a5f520778795b51461b8e3fd8f888f42`. There are 100 base modules from the supplied 2026-12-12 snapshot (archive SHA-256 `a6dfcc271b9e7d54ca45be7d749d0bc69edd7c844327a76248f2b358c0cb11d2`) plus 142 further modules. The CLI probe is not a proof module. The independent supplement has its own source SHA-256 `ba82d71ee88e6bc2c575a52b9c4a763d7fa351c777250496dba6a381cb459579`.
* `receipts/` contains a clean core replay log, a separate 22-entry statement probe and the supplement’s three-entry replay receipt. The stored receipts were obtained by invoking the corresponding stages separately, not by timing the wrapper. Timings, paths and diagnostics from untrusted reruns are not part of the theorem. The four combined entries use only `propext`, `Classical.choice` and `Quot.sound`. The two examples use only `propext`.

