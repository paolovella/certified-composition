---
id: ROUTE2-01
title: "Route 2's cost per certified program: raise the budget, cache a per-program export by content hash, or split what the external kernels re-check"
ring: 0
tier: G-0
deps: [RC-03]
closes: ['S-USABLE §2: lean4lean re-checks each program at about 20 times Lean kernel cost (an estimate from one pair), so route 2 holds a handful of real functions']
acceptance: the user's choice among USABLE-L §2's (a), (b), (c), with route 2's time measured before and after on M1
kill: -
status: done
---

## Plan

For the user's key. [`USABLE-L`](../research/2026-11/USABLE-L.md) §2 recommends (b): a per-program export, checked once per content hash by all six kernels and cached, so every check is kept and each is paid once. Measured first on `RC-03`, and the ratio is re-estimated from more than one pair.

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
- 2026-12-19, **started**, on branch `g0/route2-cache` from `rc-03/image`. **Step 1, before any design:** `bench/route2/measure.sh` times the export and each
  of route 2's seven checks alone, then all of them side by side as the gate runs them, on one export and an otherwise idle machine. It changes no gate.
- 2026-12-19, **step 1 measured** (`bench/route2/measure.tsv`, `schedule.tsv`; receipts `route2-measure`, `route2-schedule`). All seven checks accept in every mode.
  - Alone, in seconds: lean4lean 184, paranoid 166, nanoda 139, lean 134, con-leche 35, con-ron 20, axioms 2. The export takes 20. Side by side, the same seven take 303.
  - **The open question is answered: yes.** Running together costs lean4lean 119 s more than running alone.
  - **Scheduling does not fix it.** Two other schedules took 307 s and 333 s, and the gate's own took 341 s in that session, against 303 s in the first. The
    differences are inside the machine's noise, 38 s between two runs of one schedule.
  - **So a full check does not reliably fit 319 s, with or without a cache.** The cache removes repeats only. The budget for a full check is the user's decision.
  - **Parts do not pay yet.** From the table above, a part costs 120 to 165 s of the whole's 212 s, so a changed program would save about a fifth, and a changed
    library would pay for every part. Parts win when there are more programs.
  - Two exports of one tree are byte-identical. Of 143 past full or fast CI runs, 61 had the Lean tree of an earlier run (by commit; uncommitted edits are not seen).
- 2026-12-19, **step 2, the design, before any code.** The whole export is the one part, so each rule above holds as written, and "every declaration is in an
  accepted part" holds by construction.
  - **Key:** SHA-256 over the export's bytes, the six checker binaries, Lean's shared libraries (`leanchecker` loads them), `export-check.sh` (it holds the
    settings) and `export-axioms.py`. Not covered: the system's own C library and kernel.
  - **Hit:** an entry whose content names that key and says all accept. The axiom check still runs. The output says `cached` and when the full check ran; CI prints it.
  - **Stored** only after a full run in which every check accepts, and only if the key computed again afterwards is the same. A refusal or a partial run stores nothing.
  - **The gate never uses it.** `base-gate.sh` and `ci.sh --require-heavy` turn it off: they run a PR's code as the user who owns the cache, so a PR could write an entry.
    What an entry is worth: it trusts whoever can write to this account's cache directory. It speeds up working runs and is not merge evidence.
  - **Witness:** `route2-cache-witness.sh`, on stub checkers, so it takes seconds: accepted and refused cases for each rule.
- 2026-12-19, **step 2 built**. `route2-cache-witness.sh`: 12 passed, 0 failed, in under a second. Nine faults planted in copies (a key without the export, the
  binaries or the libraries; a stored refusal; a partial run that writes; an entry not read; a cache that never hits; `off` ignored; the gate using it): all nine caught.
  Next: full CI twice, first with nothing cached, then again on the same tree.
- 2026-12-19, **the first full CI run did not finish** (receipt `route2-ci-cold`, HEAD `fd5b290`): the VM stopped (I-0007). Before that, with nothing cached, all
  six kernels accepted in 361 s against 319 s, and the verdict was cached. Four other steps were over budget too, so the host was slow.
- 2026-12-19, **full CI with the cache filled: red on time only** (receipt `route2-ci-warm`, HEAD `465cde5`, 1103 s). Route 2 took **20 s** (cached, full check of
  01:23), against 337 to 361 s uncached in CI. Every step ran, and every verdict is right. Six steps this item does not change went over budget, rule mutants 412 s of 217 among them.
  - **The host was not idle.** Measured just after: a game on Windows was using 3 cores, and the CPU ran at 55 to 66% of its base frequency while `guard-selftest` ran
    alone (117 passed). Whether the same held during the run is not known. These times are not evidence about the budgets, and no budget is changed.
  - **Open, for the user:** the budget of a full route 2 check (303, 341, 337 and 361 s measured, against 319), and a CI run on an idle host before the merge.
- 2026-12-19, **the user's decision: "Raise to 439 s".** `tools/ci-budget/Paolo.tsv`, `export accepted by all six kernels (route 2)`: 319 to 439 s, and no other row.
  - The number is `ci-budget.sh`'s own rule, `max(ceil(1.3 x s), s + 15)`, on the quietest full CI check measured, 337 s (receipt `rc03-ci2`). The user was shown the number and the reason.
  - What it costs: a real slowdown of up to about 100 s can pass unnoticed.
  - **Left:** a green CI run on an idle host, then the user's key for the merge.
- 2026-12-19, **full CI on an idle host, with the cache off: green** (receipt `route2-ci-quiet2`, HEAD `fe6851f`, 965 s, 29 of 29 steps ok). Route 2 took 285 s, with all six kernels run.
  - The run before it on the same commit (`route2-ci-quiet`, 992 s) was red on one step: `conf-typing builds`, 44 s of 15. Route 2 took 278 s. The step rebuilt
    20 modules, because the checkout had just moved from `rc/oct-01`, which changes `l-core/LCore/Slice2/CFront.lean`, and `conf-typing` depends on `l-core`. Build after a
    branch switch, before a timed run.
  - **Correction of record.** This log said on 2026-12-19 that ~~a full check does not reliably fit 319 s~~, and the raise above was put to the user with 337 s as
    the quietest full CI check. Both came from runs slower than these two, which fit 319 s. The same rule on 278 s gives **362 s**, not 439.
  - **Open, for the user:** keep 439 s, or lower it to 362 s. It stays at 439 s, the user's decision, until they say otherwise. Then the user's key for the merge.
- 2026-12-20, **the user's decision: "Lower to 362 s".** `tools/ci-budget/Paolo.tsv`, `export accepted by all six kernels (route 2)`: 439 to 362 s, and no other row.
  - The number is `ci-budget.sh`'s rule on 278 s, the quietest full CI check (receipt `route2-ci-quiet`). It replaces the 439 s above, whose basis was corrected.
  - The green run `route2-ci-quiet2` (285 s) is within it. A check on a busy host may not be: `route2-ci-cold` took 361 s.
  - **Left:** the user's key for the merge.
- 2026-12-20, **combined with OCT-01 and GitHub's master, full CI green** (receipt `merge-ci`, HEAD `4e59d9b`, branch `merge/rc-03-route2-oct01`, 922 s, 29 of 29 steps ok). The cache was off,
  and route 2 took 272 s of 362. Not pushed and not merged: the merge into `master` waits for the user's key.
- 2026-12-20, **the user's decision: "Yes, merge to master".** The user's key accepts this item's Ring 0 changes, `tools/ci-budget/Paolo.tsv`, `tools/ci.sh`,
  `tools/gate/base-gate.sh`, `tools/gate/export-check.sh` and `tools/gate/route2-cache-witness.sh`, and the merge into `master` by #28 past the `gate` check, whose
  `ring0` part fails on them by design. **ROUTE2-01 is done.** D1 in `tools/milestones.tsv` stays `open`: that file is Ring 0 and was not part of the decision.
- 2026-12-20, **D1 marked `done`** in `tools/milestones.tsv`, on the user's word, in the same PR. That file joins the Ring 0 files above.
