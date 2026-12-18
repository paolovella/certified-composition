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
