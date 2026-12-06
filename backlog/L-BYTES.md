---
id: L-BYTES
title: "Connect L's checkers to machine code: compile UCmd, or a language that replaces it, so the map's rows reach bytes"
ring: 0
tier: G-0
deps: [VS-2]
closes: ['VS-1: the path to bytes is for a separate language; bcheck and the map stop before machine code']
acceptance: decided after VS-2; at minimum, one vulnerability-map row holds on literal bytes, by transfer from the checker that row names
kill: -
status: in-progress
---

## Plan

Recorded on the user's word of 2026-11-03. Not started, and blocked on VS-2's result.

**The gap.** `LCore.Slice` compiles to RV64 bytes. `UCmd`, which `bcheck` and every row of `VULN-COVERAGE.md` §3.0 are about, does not, and no theorem
links the two languages. So no checker or row in the map reaches machine code.

**The two routes** (`research/2026-11/VS-1-ACCOUNT.md` §6), for the user to choose after VS-2:
- **Grow `sliceLang`** into L's core, adding heap, strings and mediation one at a time, each through to the bytes. Every row is re-proved, and is real when it lands.
- **Lower `UCmd`** by bridging it to `W64`. It keeps F5's work, and has to settle what an unbounded integer means on a machine.

`L-UNIFY`, the directive design and `REL-01` are about a language that may not be the one that compiles, so they wait on this choice.

### The first row: a proposal, for the user to accept or change (2026-12-01)

Nothing below is started. The acceptance line says "decided after VS-2", so it is the user's to fix, and this proposes it.

**An audit first: what already reaches bytes, unrecorded.** `VULN-COVERAGE.md` §3.0 still says ~~No row reaches machine code~~, written before VS-2,
BOUND-01 and RC-01. Its rows name `bcheck` on `ucmdLangS`. Those three items put the *same certificate shapes* on literal RV64 images, from the
slice's checkers on `sliceLang`. The question for the user is whether that counts as the row. What exists, read from the tree on 2026-12-01 and checked
against a build of `l-core` at `870c4e4` (every name below is a theorem in it; the only `¬ Cert.bound`/`¬ Cert.boundR` theorems are on
`Witnesses.lean`'s toy languages):

| row | the row's certificate on `ucmdLangS` | accepted, on bytes | refused, on bytes | what the slice lacks for the row |
|---|---|---|---|---|
| 1 direct leaks | `Cert.rel` (`bcheck_relS`) | `Slice2.scan_carries` | `Slice2.Teeth.throughArray_compiled_leaks` (only the result differs) | output channels: the machine emits only `ret`; no `emit` to named sinks, no I/O |
| 2 timing | `Cert.rel`, cost in the observation | `scan_carries`; `verify16C_ct_bytes` (`relView`, real C) | `secretLoop_compiled_leaks_when` | `earlyExit`, RC-01's own teeth, is refused on the source only (`CT.earlyExit_leaks`), and by the parser for the C |
| 13 termination | `Cert.rel`, outcome at every fuel | `spin_carries` (never finishes) | `secretLoop_compiled_leaks_whether` | nothing named |
| 10 resource exhaustion | `Cert.bound` (`bcheck_boundS`) | `capped_bound_bytes`, `verify16_bound_bytes` | **none**: no theorem says an image has no budget | the attack half on bytes |

**The proposal: row 10, both halves, on the row's own programs.** Row 10 is the one whose attack is not yet on bytes, and its witnesses are
external (CWE-835 ex.1 and ex.2, `conf-typing/corpus/ext/b09`–`b12`), so it closes on code this repo did not write for itself. Its §3.10 text names
the pair exactly: `dos_unbounded` (a trip count read from input has no constant budget) and `budget_cost` (a countdown from a constant has one).

**Acceptance, proposed:**
1. **The fix on bytes.** `b10` (CWE-835 ex.1 good: `for i = 5 { tries++ }`) written as a slice program, accepted by the slice's budget checker,
   and `Cert.bound (rvLang _) k` on its literal image by the kernel's transfer alone.
2. **The attack on bytes.** For `countUp`'s image (trip count from input `n`): `∀ k, ¬ Cert.bound (rvLang sec0) k countUpImage`, the bytes'
   `dos_unbounded`. With a vacuity witness beside it: the same lemma's lower bound is met on two concrete runs.
3. **The row's other witnesses, measured, not fitted.** `b09` (retry forever) and `b11` (counter never decreases at rate 0) refused by the
   checker; `b12` (the up-front guard) recorded as accepted or as a false rejection, whichever it is, as `corpus/ext/RESULTS.md` did for `UCmd`.
4. **The map moves with it.** §3.0 gains an "on bytes" column: row 10 names the two theorems. A correction of record for "No row reaches
   machine code", and the user's ruling on rows 1, 2 and 13 from the audit above, either way.
5. **A guard** in `check-claims.sh` that the "on bytes" column names only theorems that exist and are axiom-audited. That file is Ring 0, so it is
   proposed on the branch for the user's key, not merged.

**Steps, riskiest first.**
1. **The lower bound on the machine** (acceptance 2). The passes give the image's cost as `Xform.cost` of the source cost
   (`countUp_cost`: `8c + 5`). The risk is whether that is an equality on finished runs or only an upper bound; if only an upper bound, the
   lower bound needs a new lemma about the passes (Ring 1), not the kernel. **Kill:** if it needs a kernel change, stop and report.
2. **`b10`, `b09`, `b11`, `b12` as slice programs**, by hand, each line of the transcription said, with what does not fit recorded as
   INEXPRESSIBLE rather than adapted.
3. **`b10` to bytes** with `Cert.bound`, and the checker's verdicts on the other three.
4. **The map, the correction, the guard.**
5. **An account**, `research/2026-12/L-BYTES-ROW10-ACCOUNT.md`.

**What this would not claim.** That `UCmd`'s row 10 reaches bytes: `UCmd` still does not compile, on the route the user chose. That the slice
is L. That the attack half covers non-termination on bytes: `b09` never finishes, and a "never finishes on the machine, at every fuel" theorem is
not in reach of `decide`; its refusal would be by the checker, with the bytes' leak left open and said so.

## Log
- 2026-12-01, **status to in-progress, and the plan above proposed**, on the user's choice of this item. AUTONOMY is `off`, the item is G-0, and
  its acceptance is the user's: no code until the user accepts or changes the proposal. The toolchain was installed in the session (Lean 4.35.0,
  linked by hand, since elan's own download is refused by the session's network proxy) and `l-core` was built to check it (receipt
  `lbytes-lcore-build`).
- 2026-12-06, **research for the two decisions** ([`L-BYTES-RESEARCH`](../research/2026-12/L-BYTES-RESEARCH.md)), on the user's request.
  - **Step 1's risk, read from the code:** the kernel cannot transfer "no budget": `PassCert.cost_sim` bounds the target's cost from above only.
    The lower bound is reachable from the slice's own pass lemmas (`slotPass` lockstep, `behind_top` with `t.fuel m = m`, and `rvLang_lawful`'s
    divergence law with `d = 0`), so no kernel change. A plan, not yet checked by Lean.
  - **Literature:** verified compilers carry resource bounds down as upper bounds (CerCo, verified stack bounds, verified WCET); CerCo alone claims
    exact cost. The constant-time line states the property on the target's semantics, whatever checked the source, which supports counting rows 1,
    2 and 13 on `sliceLang` in a column of their own.
  - **Recommendation:** keep row 10's acceptance, with acceptance 2 reworded as "from the slice's pass lemmas", not "by transfer". The decisions stay
    the user's.
- 2026-11-06: VS-2 is done, so this item is no longer blocked: the route is the user's to choose. [`VS-2-ACCOUNT`](../research/2026-11/VS-2-ACCOUNT.md) §6 recommends growing `sliceLang`, since loops, an array and negative immediates each reached bytes in one step, and `UCmd`'s unbounded integers still cannot.
- 2026-11-06, **correction of record** to the entry above. It said `UCmd`'s unbounded integers ~~still cannot~~ reach bytes. That is false: CakeML compiles unbounded integers to RISC-V through a verified bignum runtime ([`VS-2-RESEARCH`](../research/2026-11/VS-2-RESEARCH.md) §1). The reason that holds is narrower: for secret data a bignum's size shows in its time and addresses, which `rel` observes. So lowering `UCmd` needs a constant-time bignum runtime or bounded integers. The recommendation to grow `sliceLang` stands, for that reason.
- 2026-11-06, **the route is chosen, by the user: grow `sliceLang`** into L's core, one construct at a time, each through to the bytes. The first is a counted `for` loop with a budget (`BOUND-01`, also the user's decision). `UCmd`'s rows are re-proved on the grown language, one at a time.
