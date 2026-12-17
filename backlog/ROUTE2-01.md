---
id: ROUTE2-01
title: "Route 2's cost per certified program: raise the budget, cache a per-program export by content hash, or split what the external kernels re-check"
ring: 0
tier: G-0
deps: [RC-03]
closes: ['S-USABLE §2: lean4lean re-checks each program at about 20 times Lean kernel cost (an estimate from one pair), so route 2 holds a handful of real functions']
acceptance: the user's choice among USABLE-L §2's (a), (b), (c), with route 2's time measured before and after on M1
kill: -
status: in-progress
---

## Plan

For the user's key. [`USABLE-L`](../research/2026-11/USABLE-L.md) §2 recommends (b): a per-program export, checked once per content hash by all six kernels and cached, so every check is kept and each is paid once. Measured first on `RC-03`, and the ratio is re-estimated from more than one pair.

## Plan for (b), the cache (2026-12-17, before any code)

On branch `claude/nifty-maxwell-5s28l9`, from `rc-03/image` (`9898249`). Everything in `tools/` is Ring 0, so this item's script is a proposal for
the user's key; the measurements and the narrowed import are not Ring 0.

1. **Measure before building**, on a second host (4 cores, 15 GB, a cloud container), so the WSL box's numbers are not the only ones:
   each kernel alone on the whole export, then all six side by side, with time and peak memory each. This answers the log's open
   question: how much of route 2's 337 s is contention, and so how much a cache can save at all.
2. **Narrow `LAdapter`'s import** from all of `LCore` to the kernel it adapts (`LCore.Kernel.*`), so a base part can leave the programs out.
   Every theorem keeps its statement; the build says whether anything else used a program module.
3. **Parts.** The base is the workspace without the certified programs' modules; each program is a part with its module and its
   imports. Measure each part alone and all parts, and check that the parts' declarations cover the whole export's.
4. **The cache, as a proposal** (`tools/gate/export-cache.sh`), on the rules in the log below: the key is the sha256 of the part's export
   bytes, of the seven checker binaries and of the settings; a hit needs all six accepting; a miss runs the part; any declaration of the
   whole export outside an accepted part fails the step; a refusal is never cached; no cache means the full check. Witnesses each way: a
   hit is taken, a changed byte misses, a refused part is not cached, a declaration outside every part fails.
5. **Measure after**, on a cold cache and on a warm one with one program changed, and report against the budget of 319 s.

## Log

- 2026-12-17, **the user chose (b), the cache.** Nothing is built yet. Measured first: lean4lean alone, one part at a time, whole-module exports.

  | Part | Seconds |
  |---|---|
  | `Init` only | 74 |
  | the whole project | 212 (322 earlier, with another job running) |
  | `Caps` / `CTBytes` / `AddBytes` | 120 / 135 / 137 |
  | `HChaChaBytes` / `C32Wit` | 165 / 165 |

  - **`Init` is in every part**, 346 MB of the whole export's 454 MB, so a change to the core library re-checks it once per part.
  - **The base cannot leave the programs out yet:** `conf-typing/ConfTyping/LAdapter.lean` imports all of `LCore`. Narrow that import first.
  - **Exports of single theorems are not reliable:** lean4lean refused one with "unknown constant 'Char.ofNat'", though the export declared it. Use whole modules.
  - **Rules for the design:** a hit needs the same export bytes, checker binaries and settings, accepted by all six; every declaration of the whole export is in an
    accepted part, or the step fails; no cache means a full check; a refusal is never cached.
  - **Open:** route 2 took 337 s in CI while lean4lean alone takes 212 s, so running six kernels side by side may cost much of the time. Measure that before building.
- 2026-12-17, **plan for (b) written** (above), then steps 1 to 3 measured on a second host: a cloud container, 4 CPUs, 15 GB, the export of `9898249` with
  `LAdapter` narrowed (step 2, recorded in `CI-02`). Data in `bench/route2/`, scripts `measure.py` and `decls.py`. Receipts `route2-measure-whole` and `route2-measure-parts`.
  - **Each kernel alone, on the whole export** (453.5 MB, 74179 declarations): lean 227 s, paranoid 280 s, lean4lean 299 s, nanoda 237 s,
    con-leche 84 s, con-ron 43 s, the axiom scan 2 s. The sum is 1170 s.
  - **All six side by side, as `export-check.sh` runs them: 491 s**, 1.64 times the slowest alone. Their peaks add to about 14.9 GB, all
    of this host's memory. So on 4 CPUs most of route 2's time beyond lean4lean is contention, which answers the log's open question.
  - **Scheduled, at most one kernel per CPU, longest first: 357 s**, 27 % less, with at most four resident (about 10.4 GB). Every kernel still
    checks the whole export, so nothing is dropped.
  - **Parts.** `LAdapter` narrowed, the base is the workspace without `LCore`'s seven leaf modules (`AddBytes`, `C32Wit`, `CTBytes`, `Caps`,
    `HChaChaBytes`, `Shl`, `Witnesses`), and each leaf is a part with its imports.
    - **The parts cover the whole exactly:** 0 declarations missing, 0 extra (`parts.txt`). Vacuity: with the base left out, `decls.py` reports
      8801 missing and exits 1 (`parts-vacuity.txt`).
    - **The leaves are 353 of 74179 declarations.** The base export is 452.1 MB of 453.5. Each leaf part is 347 to 392 MB, nearly all of it
      `Init` and the shared library.
    - lean4lean, alone: 206 s on the `HChaChaBytes` part, 95 s on the `Witnesses` part (about `Init` and the kernel), 299 s on the whole.
  - **So (b), as planned, does not pay on this repository today.**
    - A commit that changes one program only re-checks that program's part: 206 s against 299 s in lean4lean, about 31 % less.
    - A commit that changes the shared library (`Slice2`'s source, passes, front end: every RC item so far) re-checks the base and all
      seven parts. In lean4lean that is about 299 + 7 × 200 s, roughly 5.7 times today.
    - The cause is that every part carries `Init` and the library, and none of the six kernels can start from an environment it has
      already accepted. A cache keyed by part saves only what is unique to a part, and here that is under 1 %.
  - **Stopped before step 4, for the user's decision**, because the measurement contradicts the premise (b) was chosen on. Options, each Ring 0:
    - (d) **schedule the kernels**, at most one per CPU and longest first, in `export-check.sh`. Measured: 491 to 357 s here. No check is dropped.
    - (e) **cache the whole export by content hash**, with the rules above. It saves every run whose export is unchanged (a CI rerun, a
      commit that touches no Lean file), and costs nothing when it misses.
    - (b) as planned, for when programs outnumber library changes. The data say that is not yet.
    - I would choose (d) and (e) together. Neither is built: both are `tools/`, the user's key.
  - **Not measured:** the WSL box, whose budget of 319 s is the one CI applies. This host's times are its own, and the ratios are what carry over.
- 2026-12-17, **CI on this branch, on the same host: exit 0** (receipt `route2-ci3`, 1251 s). 27 steps pass; Verus is absent here and reported, not
  run. Route 2 took 412 s inside CI, beside the 491 s of `measure.py`'s side-by-side run: one more sample of how much contention varies.
  The host has no time budgets, so no step's time was checked. Two earlier runs were stopped by hand and left their `.end` receipts: `route2-ci`
  (it was compiling mathlib from source; `lake exe cache get` fixed that) and `route2-ci2` (`bwrap` was missing, so route 1 and the comparator
  reported ABSENT; `bubblewrap` was installed and the run restarted).
