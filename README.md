# Certified composition

This repo is becoming **L**: a secure language whose compiler carries every certificate down to RISC-V bytes, on top of a small frozen
kernel that no party can weaken. The plan of record is [`PLAN-2026-11.md`](PLAN-2026-11.md): what L 1.0 is, in dated milestones. Its design
is [`PLAN-2026-10.md`](PLAN-2026-10.md). [`STATE.md`](STATE.md) says where each item stands and which milestone is next. "Bulletproof" is always relative to a stated model, a spec and a trusted base, and each claim below names its versions.

Four Lean 4 packages, each `no sorry` and axiom-audited:

| dir | what | deps | status |
|---|---|---|---|
| [`l-core/`](l-core) | **L's kernel** (observations, `Lang`, seven certificate shapes, certified passes and their transfers) and **the slices**: small languages compiled through certified passes to literal RV64 images | none (mathlib-free) | kernel locked (F6); two slices to bytes; BOUND-01 in progress |
| [`conf-typing/`](conf-typing) | the checkers and the `UCmd` language the vulnerability map is about, and the security seam/reception modules | `transport-calculus`, `l-core` (paths) | map on L (F5); `UCmd` does not compile to bytes |
| [`transport-calculus/`](transport-calculus) | the transport interface, its qualitative frontier, and the set-theoretic research line it opened | none (mathlib-free) | core proved; frontier reduced to one open question |
| [`transport-kernel/`](transport-kernel) | instances of the interface against libraries other people built | mathlib, Physlib, `transport-calculus` | tiers 1–5 done |

## Where this stands

**Certificates now reach machine code, for small languages built for the purpose.** Two vertical slices compile through two certified
passes to literal RV64 images. In each, the kernel's transfer alone takes the checker's certificate to the bytes, with no proof about any
certificate inside a pass. QEMU runs the bytes and agrees with the model.

- **VS-1** (`l-core/LCore/Slice/`, [`VS-1-ACCOUNT`](research/2026-11/VS-1-ACCOUNT.md)): one 76-byte program carries `rel` and a
  budget. No loops, and every address constant.
- **VS-2** (`l-core/LCore/Slice2/`, [`VS-2-ACCOUNT`](research/2026-11/VS-2-ACCOUNT.md)): loops, an array at a public index, and a
  program that never finishes. `scan_carries`: the image has `rel` on every input and in every environment. Every refused program compiles,
  and its bytes provably leak, through an address, the PCs, the result, or whether and when it finishes. **No kernel change was forced
  by either slice.** Over loops only `rel` reached the bytes, with no budget.
- **BOUND-01** ([`BOUND-01-ACCOUNT`](research/2026-11/BOUND-01-ACCOUNT.md)): the kernel's seventh shape, `Cert.boundR`, a budget that may depend on the input, with its transfer and
  three frozen statements; counted loops `forN` and `forMax`; and the checker's budget for them, proved by a potential. **A budget over
  loops now reaches the bytes:** `countUp_bytes_budget` (`l-core/LCore/Slice2/BoundBytes.lean`), on every input and environment, at most
  `32n + 21` instructions, where QEMU measures `19n + 9`. The capped loop has a constant budget of 97 instructions, and runs at most 83.
- **Real C, on its bytes** (RC-01, RC-02, RC-03). Three functions of libsodium 1.0.20, read from their pinned source text by front ends that run in
  Lean's kernel, each certified constant-time with a constant budget on its literal RV64 image, by transfer alone:

  | function | image | budget | account |
  |---|---|---|---|
  | `crypto_verify_16` | 180 bytes | 905 instructions | [`RC-01-ACCOUNT`](research/2026-11/RC-01-ACCOUNT.md) |
  | `sodium_add`, at 32 bytes | 204 bytes | 1825 instructions | [`RC-02-ACCOUNT`](research/2026-11/RC-02-ACCOUNT.md) |
  | `crypto_core_hchacha20`, with `c == NULL` | 6636 bytes | 11595 instructions | [`RC-03-ACCOUNT`](research/2026-12/RC-03-ACCOUNT.md) |

  Under QEMU each image agrees with the model and with clang's build of the C on every input tried, and the third gives libsodium's ten HChaCha20 vectors.
  "Constant-time" here covers PCs, addresses, instruction count and termination on the machine model. It does not cover cycles, caches or speculation, and it
  is **not** a claim about the libsodium binaries people ship, which another compiler makes.

**What it is not, yet.** The slices are not L: `UCmd`, which the checkers and the vulnerability map are about, does not compile, so no
row of the map reaches bytes. The user chose to grow the slice language into L's core, one construct at a time, each through to the bytes
(`backlog/L-BYTES.md`). The RISC-V model is compared with QEMU and not linked to Sail, and QEMU is not hardware. The kernel's meaning is
locked (F6): changing it needs the user's key, and each slice language joins the lock as it becomes part of L.

### Earlier stages (PLAN-2026-08, history)

[`PLAN-2026-08.md`](PLAN-2026-08.md) was the honest assessment before L: what was rigged in the earlier tests, where this sat against
seL4, Jasmin, CN, Verasco and the IFC languages that failed to be adopted, and a staged plan with a kill criterion per stage.

Two of those stages have since closed, neither by tripping its kill criterion:

- **Stage A — the false-rejection rate, now measured.** 4% on 25 author-written programs
  (`conf-typing/corpus/`), and **6-of-7 detection with 1 false rejection in 5** on twelve
  transcribed CWE examples (`conf-typing/corpus/ext/`) — code neither written by this repo
  nor for it. The external pass also found a **scope hole**: no certificate here detects a
  memory leak, and `VULN-COVERAGE.md` says so.
- **Stage B — the first certificate this repo did not prove** (`ConfTyping/CNReceive.lean`).
  CN's ownership clause, received as a graded action: footprints accumulate by union, the
  trusted base by append, and the composite's base comes out **strictly smaller** than the
  three entries every CN result would otherwise carry. The reception is an encoding done by
  hand and unchecked against CN — stated in the module, and guarded.
- **Stage C — the interaction term, located** (`ConfTyping/HeteroCompose.lean`). Composing
  a bundle really is free and componentwise; what costs is `Bridge.pair`'s `hmap`, the
  hypothesis that both certificates are about the *same artifact*. Across two tools over
  different semantics that is a semantic reconciliation obligation — and agreement on the
  architectural state is **not enough**, shown by a bounds-check-bypass gadget that keeps
  its CN footprint architecturally and violates it transiently. The literature's
  intersections are the price of that ticket, not a defect in the algebra.
- **Stage D — the kill criterion, checked** (`ConfTyping/JasminCert.lean`, `certcompose`).
  Does any real tool actually *emit* a certificate? **Jasmin does** — its SCT checker prints
  per-function signatures stable enough that the project diffs them in CI, and
  `certcompose` reads those bytes, composes two, and prints the result with its trusted
  base (20 of 57 receivable, measured). **CN does not** — its JSON is a timing log and its
  Coq export is proof *obligations*. So the criterion **half-fires**: a pipeline for one
  tool, a hand encoding for the other, and a composite across two *different* tools still
  cannot be built from consumed artifacts alone.
- **Stage C, second pass — the gap already had a name** (`ConfTyping/JasminSCT.lean`).
  Transcribing Jasmin's real SCT levels showed they are **pairs** — ⟨normal, speculative⟩ —
  and that a CN certificate carried into a speculative world lands on the middle one:
  **`transient`**, which Jasmin distinguishes from `public` for exactly the reason the first
  pass built a counterexample to expose. Heterogeneity is now a fact about two real tools:
  CN's footprints **union**, Jasmin's levels **join**, one composition law.

## Running it

The one thing here you can run without reading any Lean:

```
cd conf-typing
lake build certcheck
./.lake/build/bin/certcheck examples/handler.uc
```

It parses a source file into the language the certificates are about, runs the checker,
and prints the certificate — a cost budget good for every input and every fuel, the
authority the program requires, and the delimiter count of everything it emits.
`examples/rejected/` has one file per failure class (unmediated access, use-after-free,
unsanitized emit, secret leak, secret branch, unbounded loop); exit 0 accept, 2 parse
error, 3 reject. The two secret examples name their secret input:
`certcheck examples/rejected/secret-branch.uc --secret pw`. `tools/ci.sh` checks every one of
these verdicts. `source_certified` is the verdict as a theorem.

A cell for secret data is allocated with `secret p`, and **the pointer `p` must be marked secret
too** (`--secret pw,p`): the checker refuses `secret p` otherwise (`FullCert`'s `allocS` case).
No document said so until 2026-10-28, when a blind author hit it three times
(`conf-typing/corpus/blind/RESULTS.md`). `certcheck` now names the unmarked pointer when it
refuses for this reason.

**`san` neutralizes the `'` delimiter and nothing else.** It is not a general sanitizer: it
does not stop `../` in a path, or control characters in a log. `certcheck` certifies
`'`-delimiter integrity for every sink. Path containment (`PathCert`) is proved in the repo, but
`certcheck` does not run it, so an accepted program that emits a non-literal path to `fs` gets
a note saying path traversal is not certified (EXPR-04; S-EXPR's blind 06 was accepted with
exactly that hole).

*Correction of record (2026-10-26, P0-06):* from `a9e5c62` until this correction, this
paragraph gave no `--secret` flag, and nothing ran the examples; a guard checked only that the
files exist. Run as the paragraph said, `secret-branch.uc` is *accepted*, because no variable is
secret, and `secret-leak.uc` is rejected by the string-integrity checker rather than as a leak.
With `--secret pw` both are rejected by the certificate checker.

Two honest limits, both stated at more length in `conf-typing/README.md`: the parser's
round trip is proved for the expression layer and **not** for the statement layer, so the
link from your text to the checked term is not yet machine-checked; and the language is
still this repo's `UCmd` — no functions, no records, no arrays.


**The slices, under QEMU** (from `l-core/`; needs `qemu-riscv64`, and none of these is in CI yet):

```
python3 test/image_diff.py <scratch>     # VS-1's image against the model
python3 test/image2_diff.py <scratch>    # VS-2's images: every PC and address, a run that never ends, secrets that do not show
python3 test/refused2_diff.py <scratch>  # VS-2's refused programs: their bytes leak where the theorems say
```

## The through-line

The same accountancy appears at every level:

- **`conf-typing`** — a discharge of a confidentiality obligation carries its
  evidence: `Discharge.pol` bundles `(φ, proof)`, not bare membership;
  `confidential_transport` carries both strata across the conformance gate;
  the assumption ledger tracks which theorem consumes which condition.
- **`transport-calculus`** — that accountancy made the primitive object. A
  `Bridge` is a map bundled with a certificate; `Bridge.comp` accumulates
  certificates (a monoid action on a distance order), and dropping the
  accumulation makes the composite's proof fail to type-check. Zero axioms.
- **`transport-kernel`** — the interface receives objects *someone else
  built*, and the receptions compose under **one generic law**: mathlib's
  `LipschitzWith` and `HolderWith`, finite Markov kernels, measure-theoretic
  kernels, and quantum channels all land in graded actions served by the same
  `Bridge.comp`. Advanced composition — classical, measure-theoretic, and
  quantum — is certificate accumulation, as theorems.

## What each sub-project actually proves

**`conf-typing`** (mathlib-free; core meta-theorems axiom-free):
- the parametric framework — admissibility (A1–A3), joint generation, bounded
  delimited-release policy, the conformance gate, Boolean soundness;
- the typed rejection of cross-stratum evidence, proved *J-invariant*;
- the corrected §10: among admissible properties the only nondegenerate
  2-safety one is noninterference; separability is the congruence-refinement
  of 2-safety; the k-safety hierarchy above 2 is kernel-determined.

**`transport-calculus`** (mathlib-free; `Bridge.comp` axiom-free):
- `GradedAction M D` and `Bridge.comp` — the interface and its composition law;
- `GradedAction.prod` / `Bridge.pair` — **bundles**: several certificates carried
  by one artifact, with `Bridge.pair_comp_cert` proving composition is
  componentwise (no interaction term), witnessed by two different accumulation
  laws advancing side by side (`bundle_accumulates_componentwise`);
- the **qualitative frontier**, bracketed by theorems: complete-lattice /
  image-sup / bounded / directed-finite factorization; the `D3` escapee; the
  cofinal-ruler and countable-cofinality theorems; the transfinite selection
  theorem (`prefix_bounded_cofinal_factors`) with `PrefixBounded` as the
  cardinal-free κ-directedness; the hunt's walls
  (`sigma_directed_cofinal_factors`, `lists_bounded_factors`, `Fb`);
- the **reps engine, machine-checked**: over an abstract index with least
  witnesses, σ-directedness, and countable segments, a coherent sequence with
  a level-monotone representative system is trivial
  (`reps_implies_trivial`), paired with the ω-boundary witness showing the
  regularity hypothesis is load-bearing (`omega_concentration_fails`);
- the **research line** the frontier opened, in prose at graded rigor:
  [`NOTES-coherent-escapee.md`](transport-calculus/NOTES-coherent-escapee.md)
  (fifty-seven sections: reps ⟺ trivial in ZFC, chain-freeness of the fiber
  order, the no-go for kill templates, forcing-locality, Theorem B —
  uniformizing dip systems ⟺ trivial — and its downward dual Theorem B⁻,
  the reduction of the whole question
  to one game invariant, the game's Φ-completeness, the ◊-side kill of
  "everything schedules" (Theorem C), the descent of the crux to a
  threshold sequence θ(ρ₃) whose nontriviality is now settled in ZFC
  (Theorem P) — killing the dense failure mode of the residual question
  (Theorem Q), the explicit trace formula and Theorem V — which closes the
  natural `thr_β`-transfer route as vacuous and reduces the residual to
  limits of limits — the frame audit (§55: *special ⟹ Lipschitz* for coherent
  trees, so `T(ρ₁)` clears in ZFC the gate that is open for `ρ₃`; and PID as a
  CH-compatible route), **the correction of the reduction itself** (§56: the
  crux is a *conjunction* — fiber-specialness controls the leftover only block
  by block, so §51–§54 narrowed one conjunct), its residual (Q-spread)
  localized to level-minima and its level-factored side refuted (§57,
  Theorem X), and then **reframed as a rate race** (§58: fiber-specialness
  *already* diverges the level-minima, so both sides of (C2) diverge and it
  compares their rates; and a single down-set is free, so the whole residual
  is simultaneity), then **budgeted** (§59: Lemma Z2, one finite set of
  ordinals governs the perturbation at *every* level at once, machine-checked
  at 732000 instances; §60 **withdraws** that section's further claim that the
  residual reduced to a question about the C-sequence, with the two gaps
  written out, and salvages Lemma W1; §61 then *uses* W1 — on an uncountable
  set of levels the canonical elements freeze, giving **Theorem W2**:
  (Q-spread) falls if `ρ₁` has countable columns at `S`-levels; §62 then
  **answers that YES unconditionally** from `ρ₁`'s coherence, closing the
  route, and generalises W1 to **double freezing** — trace and bar freeze
  together on an uncountable set, so no frozen family obstructs (C2) and the
  residual lives in the interaction *between* families; §63 carries that out
  for a single element and gets (C2)'s canonical half in final form —
  *dominate `ρ₁(α,·)` on every coherence fibre* — with the **first explicit
  candidate rank** and a single scalar question **(Q-fib)** deciding whether
  it is well-defined; §64 shows (Q-fib) is the **dividing line** between an
  exception-free rank and mandatory exceptions, with a scaling experiment
  pointing — as evidence of the explicitly unreliable kind — at the second
  horn; §65 then **kills the candidate in ZFC** — it ranks infinitely many
  elements of every down-set at 0, the flaw §58 had already recorded — shows
  the two open conditions were **one** (is the defect-to-cost map total and
  finite-to-one?), ; §66 then **withdraws** §65's third claim — the tool is *not*
  blind to defects, the sample was two successor ordinals — and with it §64's
  reading of its own table, while confirming the review's prediction that
  realized defects are extremely thin; §67 is a source pass finding four
  properties of `ρ` — **subadditivity** above all — pinned in the Handbook
  and unused for sixteen sections, and `ρ ≥ ρ₁` makes the `ρ`-bar a
  legitimate target carrying the triangle inequality the simultaneity
  residual lacks) — and the two-sided independence
  program whose standing open problem is the canonical walk sequence ρ₃
  under CH), and the standalone problem statement for set theorists,
  [`PROBLEM-dip-schedulability.md`](transport-calculus/PROBLEM-dip-schedulability.md):
  **is every strongly dip-schedulable coherent sequence on ω₁ trivial?** —
  level-factored case proved, toolbox machine-checked; conjectured false
  under MA_ω₁ with canonical witness ρ₃ (the hard part, a ccc, is in ZFC),
  open under CH.

**`transport-kernel`** (mathlib + Physlib + `transport-calculus`):
- **Tier 2** — `comp_reconstructs_lipschitz`, `comp_reconstructs_holder`: the
  generic `Bridge.comp` reconstructs mathlib's own composition lemmas, for a
  scalar and a non-scalar (semidirect-product) certificate algebra.
- **Tier 3** — the Dobrushin data-processing inequality for finite Markov
  kernels, proved from scratch (mathlib has no DPI), with
  `comp_reconstructs_dobrushin` and `coeff_submul`.
- **Tier 3b** — the measure-theoretic DPI over arbitrary measurable state
  spaces (`DobrushinMeasureReceive.lean`: `tvDist`, `tvDist_comp_le`,
  `comp_reconstructs_dobrushin_measure`), built on mathlib's
  `Measure`/`Kernel`.
- **Tier 3c** — discretization consistency: the finite and measure-theoretic
  developments provably agree (`tvDist_toMeasure`, `dpi_via_measure`).
- **Tier 4** — the **quantum** DPI against Physlib
  (`QuantumDobrushinReceive.lean`): trace-distance contraction at
  positive-trace-preserving generality (`traceNorm_map_le` — complete
  positivity not assumed), the quantum Dobrushin bound, the reception in the
  *same* graded action as the finite classical tier
  (`comp_reconstructs_quantum_dobrushin`), and diagonal consistency
  (`classical_contraction_via_quantum`): the finite development embeds into
  both generalizations, all machine-checked to agree. The DPI core is
  PR-shaped for Physlib upstreaming.
- **Tier 5** — the reps theorem at **actual ω₁** (`OmegaOneCoherent.lean`):
  mathlib's `ω₁.ToType` models the abstract index (σ-directedness *is* the
  regularity of ℵ₁), giving `omega1_reps_implies_trivial` — every coherent
  sequence on ω₁ with a pointwise level-monotone representative system is
  trivial — and its contrapositive for nontrivial sequences. To our knowledge
  the first machine-checked theorem about coherent sequences on ω₁. The
  mathlib-free engine and its mathlib model are verified separately and
  compose. **Now unconditional**: `omega1_finiteToOne_not_trivial` machine-checks
  the classical ZFC engine — a coherent sequence on ω₁ with *finite-to-one rows*
  (Todorcevic's Handbook 1.16(a) for ρ₁, verbatim) is nontrivial — so
  `omega1_finiteToOne_no_reps` needs no imported nontriviality theorem; what
  stays cited is only the positive existence of such a sequence. And
  `omega1_downDip_iff_trivial` machine-checks **Theorem B⁻** — a coherent sequence
  on ω₁ admits a *downward dip system* iff it is trivial — the program's first
  formal dip theorem, and the one Theorem Q rests on.

## The security claim (the original goal)

*Correction of record (2026-11-03).* This section reads as a claim about a working framework. It is not
one. What runs is one tiny program in a separate language (item VS-1, `l-core/LCore/Slice/`), with no loops
or heap, on a machine model compared with QEMU. Nothing in `UCmd` compiles to anything that runs: its integers
are unbounded and its pointers are `Int`s. Most results below are proved over small models, not over L.
`VULN-COVERAGE.md` §3.0 says which hold on an L language, and on which. The user's assessment of
2026-11-03 is that the foundation is not yet solid enough to deliver the goal
([`FOUNDATION-2026-11-03`](research/2026-11/FOUNDATION-2026-11-03.md)). What VS-1 found is in
[`VS-1-ACCOUNT`](research/2026-11/VS-1-ACCOUNT.md).

The program's origin is a framework for coding that is *inherently* free of
vulnerabilities. The honest form of that claim — which real vulnerability classes
are excluded by construction, relative to which model, spec, and TCB, and which are
merely carried, assumed, or out of scope — is maintained as a verdict-per-class map
in [`VULN-COVERAGE.md`](VULN-COVERAGE.md), built on the proved classification
machinery (`qualitative_admissible_is_JNI`, `simA3_iff_respectsCoarsening`,
`summary_not_composable`, `confidential_transport`, `Bridge.comp`) and the
integrity module it forced into existence (`taint_is_JNI` — integrity NI is a
relabeling, axiom-free; `blacklist_not_admissible` — output-blacklist
sanitization fails A3, axiom-free). Thirteen classes, eight verdicts, every verdict
graded; the popular-but-wrong formulations (output blacklists,
`(ε,δ)`-composition) are rejected by theorems, not by taste. The seam row is
proved end-to-end: certified components compose with *computed* certificates
(`releases_seq`, axiom-free; the non-scalar `seqRelease`), the reception into
the transport interface is an equivalence (`bridge_iff_releases`), the generic
`Bridge.comp` reconstructs the seam theorem (`comp_reconstructs_seq_release`),
and both seam hypotheses are proved load-bearing by explicit failure witnesses
(`broken_seam`, `channel_certs_do_not_compose`). And the flow-property verdicts
are **generated, not hand-proved**: a syntax-directed checker (`secCheck`,
`secCheckD`) manufactures the boundary certificates, so a component earns its
verdict by `decide` — `checker_rederives_pleak_bound` reproduces the hand-proved
Paper-1 release bound as checker output (choice-free), multi-tenant isolation is
checked both ways (`multiplex_isolates_A/B`), and two syntactic checks compose
into one certified Bridge in the transport interface (`certified_pipeline`). And
every guarantee carries its **trusted base** as a composable ledger: a component's
assumptions (`CondBoundary c P Γ`) accumulate by union under the same `Bridge.comp`
(`ledgerBridge_comp_ledger`), can never be silently laundered into evidence
(`ledger_no_silent_discharge`), and are surfaced automatically for a composed
supply chain (`supply_chain_ledger`) — the bill of materials as a theorem. And the
clock is a certified channel, not just a caveat: a timing-sensitive checker
(`secCheckT`) forbids secret-dependent branching and certifies the whole
instrumented outcome — store, running time, and branch trace (`secTyT_sound`) —
rejecting the store-checker's timing-leak witness (`ptime_rejected_T`) — and a
secret branch whose duration is *declared* released is bounded rather than forbidden
(`ptime_timing_released`), so the clock is closed by construction or opened exactly
as far as declared. And the language now has **loops**: a fuel-indexed semantics
opens the *termination* channel (a secret-guarded loop leaks its bit through
whether it halts), which a termination-sensitive checker closes (`wsecTy_sound`),
with the loop-free fragment embedding faithfully (`wexec_embed_eq`) — the model
grew rather than forked. And the seam composes looping components too
(`WOutNI_seq`), with divergence threading through the boundary in lockstep — the
composition differentiator now covers unbounded iteration. And looping components
land in the transport interface itself (`Bridge.ofWComponent`,
`wbridge_iff_sound`), with a **halting query** making termination a first-class
coordinate of the distance — so termination-sensitive security is literally a
contraction, in the same `GradedAction` as Lipschitz and Dobrushin. And the model
now grows to a **heap**: a machine that can get *stuck* on a wild dereference, with
a flow-sensitive checker whose programs provably never do (`mcheck_safe`) — memory
safety generated by construction, not merely carried, and the first *safety*
property (vs. the confidentiality channels) in the framework — extended to rule
out **use-after-free and double-free** (`fcheck_safe`) via a liveness-tracking
machine and a linearity checker. And the two halves of the framework — the
confidentiality channels and the memory machine — **unify**: noninterference now
holds over a labeled heap (`hsecTy_ni`), so a secret in a High heap cell cannot
leak into a Low variable, with memory safety and information flow as two
independent, composable invariants of one machine. And one channel is made
**real**: injection is no longer an abstract property shape but an actual query
with a real tokenizer — string concatenation is proved injectable
(`concat_injectable`, `' OR …` as a theorem) and parameterized queries proved
injection-safe by construction (`param_immune`), the real attack and the real fix
— and connected to a running program by a flow-sensitive taint checker
(`qcheck_ni`) that rejects the injectable sink with acceptance proved sound, the
shape of a real SQL-injection static analyzer — extended to **stored
(second-order) injection** over a persistent database, where per-cell taint
catches what the per-request shortcut misses (`dbcheck_ni`, the shortcut proved
unsound). The same "make a channel real" method then generalizes to a second
class: **path traversal** (CWE-22) — the `../../etc/passwd` attack proved
(`traversal_escapes`) and the leaf-name API proved safe by construction
(`openLeaf_contained`). And the confidentiality core is generalized past binary
High/Low to an arbitrary **security label lattice**: noninterference holds for any
lattice and any observer level (`latSecTy_ni`), with a diamond-lattice witness of
two mutually-incomparable secret compartments that the binary model cannot express.
And **pointer aliasing** is handled: exact-address tracking rules out
use-after-free through an alias (`acheck_safe`) — `alloc p; copy q p; free p;
access q` is caught (`alias_uaf_rejected`), dropping the no-copy restriction that
kept brick 12's `free` sound. And memory safety extends to **loops**: when
allocation addresses stop being static under `while`, a fixed-point (loop-invariant)
checker keeps it sound (`hlcheck_safe`, by fuel induction) — brick 11's heap meets
brick 7's loops. Finally, the injection guarantee attaches to **source text**: a
recursive-descent parser with a proved round-trip theorem (`parse_print`) chains
through the checker to an end-to-end result (`source_injection_free`) — a security
claim about parsed source, not a hand-built AST — and a **lexer** (`lex_print`)
takes it down to a character string, so the whole chain string → lex → parse →
check → theorem is machine-checked. Finally, the last hard memory combination:
**free under loops** (`flsafe`) — `free` and unbounded iteration coexist soundly
via linearity carried as a loop invariant, with the fixed-point rule catching the
cross-iteration double-free. The named depth follow-ons then land: **may-alias
under loops** (`alsafe`) — a may-alias partition makes pointer `copy` + `free` +
loops sound, the aliasing case linearity forbade; **a richer alphabet**
(`rich_source_injection_free`) — multi-character lexemes under a maximal-munch
scanner with a proved longest-match round trip; **a fuller query grammar**
(`param_correct_N`) — parameterization proved injection-safe over a template with
`n` literal slots; and **a second real sink** (`argv_correct`) — OS command
injection (CWE-78) closed by the same data-not-structure discipline as SQL
injection and path traversal; and **decimal identifiers** (`ofDigits_toDigits`) —
a verified mathlib-free decimal codec so the lexer reads real multi-digit numbers,
closing brick 25's last residual; and **log injection** (`field_correct`) — a
fourth made-real sink (CWE-117), the newline record-separator, with structured
logging immune by construction; and **fixpoint may-alias** (`ALInv_coarsen`) — the
may-alias loop analysis now infers a coarsening invariant by iterating to a fixed
point (the iteration proved to terminate, `loopFix_terminates`, and complete for the
lattice top, `loopSearch_complete`), folded into a full recursive checker
(`alsafe2`) — mutually recursive with the fixpoint iterator, so a whole program
containing such a loop, nested to any depth, is proved safe end to end (`prog_safe`,
`nested_prog_safe`), with a body-guided merge (`findMerge2`) that unifies the classes
the loop actually aliased — reaching the strict-intermediate fixed points a blind
heuristic misses (`weak_prog_safe`) — accepting alias-maintaining loops the one-pass
rule rejected; and **string literals with escapes** (`segsE_buildEsc`) — the last
injection-axis follow-on: complete escaping is proved sound for every value and
faithful to it, the unescaped-escape-character bug is proved injectable
(`escBad_injectable`) and located (`escBad_noBS_ok`), and — the point — each escaper
is injectable against the *other* dialect's tokenizer
(`escaping_is_convention_relative`), so escaping carries a load-bearing assumption
that lands in brick 4's ledger (`escaping_no_silent_discharge`) while
parameterization needs the empty one (`escaping_reducible_parameterization_in`);
and **complete mediation** (`medCheck_sound`) — brick 35 splits row 7's
last `[classified]` grade in two: missing authorization is a decidable
all-paths program property, generated and proved, while policy correctness is
proved *not* to be program-decidable (`policy_correctness_not_witnessed`), so
the CARRIED half is now demonstrated rather than asserted;
and **resource exhaustion** (`cost_seq_is_mul`, `dos_unbounded`) — brick 34
proves row 10's reduction: a uniform cost budget whose accumulation is a
`GradedAction`, so a security row lands in the transport calculus's own algebra;
algorithmic-complexity DoS is proved to admit *no* uniform budget, and a
constant-initialised budget restores one; and **speculative execution** (`spec_inert`) — brick 33 closes the
**last** OUT-OF-MODEL row by running the same recipe a third time: a
transient-execution machine where Spectre-v1 really does leak the secret as a
touched address (`spectre_leaks`) while the architectural machine sees nothing at
all (`arch_indistinguishable`), and a fence check whose soundness makes
speculation *observationally inert*, so every architectural guarantee transfers;
and **races / TOCTOU** (`racefree_all_schedules`) — the last wholly-unmodelled
common class, closed by building the map's named extension: a demonic-scheduling
small-step machine where the check-then-act withdrawal really does go negative
(`toctou_interleaving_unsafe`) while every *sequential* schedule of it is safe
(`sequential_model_misses_races` — the model gap as a theorem), the atomic fix is
proved safe under every interleaving, and the decidable race-freedom check reduces
the concurrent obligation to a sequential one per critical section.

### The composable core (in progress)

The security program's bricks were, structurally, sixteen separate toy languages with no
cross-brick composition — so no program could carry two guarantees at once, which is the
one place the repo's own headline most needs to hold. Two stages have landed:
`GradedAction.prod` / `Bridge.pair_comp_cert` (bundles accumulate componentwise, no
interaction term) and `ConfTyping/Unified.lean` (`UCmd` = `WCmd` + `check`/`access`, with
`uexec_embed_eq` proving the While development is a *fragment* of it, so brick results
transfer — `ucost_of_cost` — instead of forking). Stage 1c has landed
(`ConfTyping/Bundle.lean`): one checker `ucheck` emitting a bundle, one soundness
theorem, and a worked request handler carrying a **cost budget and complete
mediation at once** (`handler_bundle_end_to_end`) — the first program here holding
two guarantees simultaneously, with the two halves composing by *different* laws
(budgets add, authorization sets thread, no interaction term). Stage 1d adds the
third (`ConfTyping/UnifiedNI.lean`): noninterference lifts to `UCmd`, and because
resource names are syntactic constants `check`/`access` add no flow channel at all.
`handler_three_certificates` is the deliverable — **one program carrying a budget,
mediation and noninterference**, composing by three different laws. Stage 1e then tested whether the
mechanism *scales*: a fourth component — the **trusted base**, accumulating by
`++` — slotted in with a four-line lemma (`UCertL.seq`), and carried a real
payload: row 7's CARRIED half stopped being prose and became a load-bearing
ledger entry (`row7_carried_is_a_ledger_entry`). Stage 1f then removed the
loop-free limit: three lemmas pin down what an aborted run does — the abort is
*total*, and a dead run inside a live loop never returns — so `UCert.ofEmbedded`
admits any certified While program, loops included, and `handlerBounded` does
bounded work while keeping its certificates. Stage 1g then corrected the
claim **upward**: because the observation carries the clock and the halting bit,
one NI certificate discharges three map rows, so the bundle covers **six** of the
sixteen classes, not three (`handler_covers_six_rows`). Stage 1h then grew the language:
`UCmd` gains a **heap**, and memory safety arrives as a *separate* certificate
(`umcheck_no_fault`) added without touching any existing checker — the honest test
of the bundle's extensibility. That closed the wild-access half of row 6.
Stage 1i then closed the other half: a **separating** invariant gives `free` a rule
(`slcheck_no_fault`, CWE-416) — and `memInv_not_preserved_by_free` proves stage 1h's
missing rule was a genuine obstruction rather than an unfinished proof, by exhibiting
a state where one `free` step breaks the weaker invariant. Stage 1j then took the heap to the noninterference
layer and found something that changes the bundle's story: allocation into a High
variable is free (`USecTy.allocH`, no change to the observation), but `deref` can
**fault**, a fault sets `dead`, and `dead` is observable — so `deref` has no
unconditional NI rule at any level, and is noninterferent exactly on memory-safe states.
`ni_and_memory_do_not_factor` states both halves. This is the first pair of certificates
in the repo that cannot be derived independently and conjoined, so the "n properties
cost n independent accumulations" reading of `Bridge.pair_comp_cert` is now qualified
where it is made. Stage 1k then built what that counterexample forced: `JSecTy P V c V'`
carries the partition and the tracked set together, so one induction proves
noninterference and memory safety at once — and `indexed_beats_the_conjunction`
certifies a heap program that neither of the two separate checkers could. Stage 1l
then removed 1k's last engineering conservatism with a widening step — `narrowFix`
computes the loop invariant for the tracked set by descending iteration, reusing
brick 30's fixpoint idea on a second lattice — and stage 1m dissolved the `allocL` design question
rather than deciding it: because no guard may depend on a secret, the allocator stays
synchronised, so allocation is noninterferent with **no side condition** and the
observation never had to change. Stage 1n then merged the two artifacts: `allcheck` produces a budget, an
authorization set, noninterference and memory safety in **one pass**, and `fullProg`
carries all four with a tight budget. Merging them exposed the one asymmetry two
separate refusals had hidden — three of the four laws compose over loops, the budget
cannot, because a cost bound needs an iteration bound
(`only_the_budget_lacks_a_loop_rule`). Stage 1o then closed the scope gap that every stage since 1h had
recorded: `UCmd` gains **strings**, and injection becomes expressible on the unified
machine. The certificate tracks exact delimiter counts rather than a taint bit, and the
row is four theorems — a real attack that changes a query's shape, a refusal at the
emit, an accepted fix, and a guarantee that holds for every attacker input. Stage 1p
then fixed a real weakness in 1o: the sink was an *output channel* left outside the
noninterference observation, so a program could emit a secret and still be
"noninterferent". With it observed, `emit_of_secret_rejected` catches that, and
`sanitising_does_not_declassify` records that `san` removes delimiters and not secrets —
the two certificates answer different questions. `fiveProg` carries **five**
certificates: budget (tight), mediation, noninterference, memory safety and structural
integrity. Stage 1q then closed the last row, path traversal, and corrected the guess
that it was "injection with a different character": traversal is a **prefix** condition,
not a count — `a/..` and `../a` carry the same symbols and only one escapes — so it
needs its own property and its own rule, layered on the taint environment and applied
per-sink. Stage 1r then gave both string certificates loop rules by narrowing, and
corrected a count that had quietly slipped: stage 1n's "three of four compose over
loops" was measured before the string certificates existed, so the honest figure had
become three of six. It is now **five of six**, with the budget still the only law that
cannot — a cost bound over a loop needs an iteration bound, which is a termination
argument rather than a typing side-condition. Stage 1s then threaded stage 1e's ledger
through the whole core and answered the question it exists for — what must be true of
the *world*. The sorting is the result: noninterference and memory safety need nothing
(they are about the machine), the budget needs nothing (it is in the machine's own
steps), and mediation, structural integrity and path safety need exactly one entry
each, belonging to three different external components. **The trusted base of a
fully-certified program is three lines long, and enumerated.**

Stage 1t then attacked the core on purpose. Twelve adversarial programs are refused and
no unsoundness was found — but three defects were, all of the same kind: a guarantee
narrower than its name. The exported noninterference statement was **vacuous for
strings** (it started from `initU`, where every string variable is empty, so two runs
could not differ in a secret string); the `heap` field is never touched by any command,
so memory safety means liveness of addresses and nothing more; and the allocator never
reuses an address, which is a hypothesis stage 1i's use-after-free result depended on
without saying so. All three were in the statements rather than the proofs.

Stage 1u then removed the third: the allocator now **reuses** freed addresses. The
separation argument survived — with two new invariant conjuncts, and a real case split
in the proof — and the ABA hazard is handled: after `alloc p; free p; alloc q` both
variables hold the same address, and the stale one is still refused. But reuse turned
the free list into a **channel**: freeing a *High* pointer makes two Low-equal runs'
allocators diverge, so a later public allocation publishes a secret address
(`freeing_a_secret_pointer_leaks`). `free` therefore gained a typing restriction it had
never needed — the model had been too kind to require it.

Stage 1v then removed stage 1t's second finding: the heap gets real `load` and `store`,
so memory safety is about stored values and not only about liveness. The two properties
reacted differently to the same change — memory safety extended for free, because the
separation invariant never mentioned heap contents, while noninterference needed the
heap in the observation and three new rules. The consequence is that **the heap is a
public resource**: a secret value cannot be stored at any address, and lifting that
needs per-address labels rather than another rule. Stage 1w then built the invariant
half of exactly that: cells are labelled at allocation, **allocation zeroes** (with
reuse, a recycled secret cell would otherwise leak into a public one), and `LabInv` —
every tracked pointer points at a cell of its own level — is proved inductive, resting
on stage 1i's separation. The observation does not yet use the labels, so the heap is
still public; that is the next stage, and splitting it this way audits the invariant
before anything depends on it. Stage 1x then spent it: the observation became **per
address**, `storeH` lets a secret live in the heap when it is reached through a secret
pointer, and the heap is now **two-level** rather than public. The stage is short
because 1w did the work — which is what the split was for. Stage 1y then attacked the
result: the new guarantee is **not** vacuous (unlike the string one stage 1t caught),
but two correct rules compose into one that is too strong — since `free` needs a Low
pointer (1u) and a secret cell is reached through a High one (1w), **a secret cell can
never be freed**. Stage 1z then closed it far more cheaply than 1y predicted: a secret address is
**retired** rather than recycled, so freeing through a secret pointer perturbs only
unobserved state and `free` needs no level condition. One branch in the evaluator, one
dropped hypothesis, no new invariant. The price is that secret addresses are never
reused — address-space consumption, not safety. Stage 2a then took the first step on
concurrency: `uexecPar` interleaves two threads at command granularity, and
**memory safety does not compose** — two individually certified threads have a faulting
interleaving, because the tracked set is thread-local with no ownership discipline. The
budget does compose. Stage 2b then pinned the failure at the *invariant* rather than the
run: `SepInv` is **not conjunctive** — one state satisfies it for each thread's tracked
set and fails it for the union, because the pointers alias — so the object to maintain
is the union, and the frame rule decomposes into a dull majority, `alloc` (interesting,
proved) and `free` (impossible without an ownership hypothesis).

## Scope — what is *not* claimed

- The transport interface is **not** asserted to be the "correct general
  notion" of certified transport. It is a small interface that five
  independent instance families now inhabit under one composition law —
  status earned by instances, revisable by counterexamples.
- The qualitative frontier's last question — dip-schedulability — is **open**,
  not settled: the notes record sixteen verdict flips, each forced by a proof
  or a refutation, and the problem statement grades every arrow ([proved] /
  [argued] / [open]). The MA side of the independence program is a conjecture
  on a cited ccc, not a theorem; the CH side is one standing open problem
  (ρ₃), not a verdict.
- The quantum-DP row (Q4) is a research-pass verdict with two live readings
  (literature gap vs. genuine interface boundary), deliberately unresolved.
- "First machine-checked theorem about coherent sequences on ω₁" is a
  to-our-knowledge claim after an adversarial literature pass (notes §13),
  not a certainty.
- The **method** — adversarially attacking one's own statements and narrowing
  to machine-checked theorems — is how the work was produced, not a validated
  methodology. It travels only if a second hand runs it.

## Verification

Everything the repo claims is checked by one script, and CI calls that script and nothing
else — so what gates a push is exactly what a working session runs, and the two cannot
drift:

```
tools/ci.sh                  # all four packages, no-sorry, and every guard
tools/ci.sh --fast           # skips the mathlib package, for the inner loop
tools/ci.sh --require-heavy  # the heavy runner: a missing tool (cargo, Verus) is a failure
```

A step that does not run says so: `DEFERRED` or `ABSENT` with the reason, and the last line
lists every step not run. A pull request is also judged by **master's** gate, not its own
(`tools/gate/base-gate.sh`, run by `.github/workflows/gate.yml` on `pull_request_target`):
master's `tools/` and `.github/` are laid over the PR tree before `ci.sh` runs. A PR that
touches a Ring 0 path fails the gate's `ring0` check and needs the user's key. A PR that
removes or changes a line of `tools/axioms.expected` fails `manifest`.

**Frozen statements** (Ring 0). `workspace/Statements.lean` states 42 results the repo rests on:
every checker's soundness theorem, `leakSafe_sound`, `source_certified`, `Bridge.comp_cert`, and
L's meaning for UCmd: `bcheck`'s four guarantees on the lawful languages `ucmdLangT` (F2) and
`ucmdLangS` (step fuel, F4), each language's lawfulness, and that each admits every input; and
the kernel's own theorems: the transfers, `bound_finishes`, and how `seq` composes (F6), and the seventh shape's transfer, its agreement with `bound`, and `boundR_finishes` (BOUND-01).
These lock what "certified" means on L: the language, its run, its events and leakage, the
inputs its certificates cover, the kernel's certificate shapes, and what a certified pass must
prove (`l-core`), so no agent can redefine them and re-prove a weaker guarantee under the same
name.
`lake comparator` (`comparator.json`) checks that `workspace/StatementsProof.lean` proves exactly
those statements, with no axiom beyond the standard three. That file is the only one allowed
`sorry`, as the challenge's bodies. A statement can also be weakened by editing a definition it
mentions, which the comparator cannot see. So `tools/ring0.lock` hashes every definition in the
frozen statements' dependency closure that does not pass through a checker, 524 of them, and CI
fails on any change. The checkers the statements name are left out: an edit to one cannot weaken
a statement, which must still be proved against the locked definitions. Their hashes are in
`tools/checkers.lock`, which a change may rewrite (`tools/ring0-lock.sh --checkers`), and the base
gate passes such a change without the user's key if it touches at most 3 checkers and every
row of `tools/mutants.expected` is still `killed`. A change may also grow the witness registry
(`tools/witnesses.expected`, P0-13): it may add a checker that has an accepted and a refused
witness, but it may not drop a checker or lower a checker's witness counts without the key.

The limit is per change, so several changes in a row may rewrite every checker; that is how
they evolve. A **boundary warden** watches the sum. `tools/checkers.baseline` records the
checkers as of the user's last sign-off. When a change touches a checker, the gate workflow's
`warden` job hands an agent (`.claude/agents/boundary-warden.md`, read-only tools, prompt from
master) the drift since that sign-off (`tools/gate/boundary-report.sh`). The agent can only
escalate: its `clear` grants nothing the mechanical gate did not, while `escalate`, a malformed
answer, a fork or a missing key mean the change needs the user's key. The user moves the
baseline (`tools/ring0-lock.sh --baseline`) after reading a report. It looks for what no rule
states: a checker that no longer does what its docstring says, collapses in what it accepts,
rebuilds locked meaning out of the lock's reach, or picks up trust (`implemented_by`, `partial`).

The gates are: the four Lean packages build; no `sorry` in any tracked source;
`check-claims` (drift between prose and theorem names, and now between CI and this
script); `guard-selftest` (each guard family is mutated and must fire — a negative test
that goes stale is worse than none); and `walk-check` (the numeric claims in the
set-theory notes, with each measurement asserting its own preconditions).

## Building

```sh
# mathlib-free — instant
cd l-core             && lake build
cd conf-typing        && lake build
cd transport-calculus && lake build

# mathlib + Physlib — needs the olean cache; Physlib's modules compile locally
cd transport-kernel   && lake exe cache get && lake build
```

l-core, conf-typing, transport-calculus and transport-kernel are pinned to Lean `v4.35.0`, and so is
the repo-root workspace that `lake check` runs from (see each `lean-toolchain`). transport-kernel
pins mathlib `v4.35.0`, and Physlib to the commit of its `v4.35.0` tag, which asks for the same
mathlib, so the cache is shared. (transport-kernel stayed on `v4.31.0` until P0-10.)

`tools/check-claims.sh` guards the READMEs against status drift (retired
claims resurfacing, modules or notes going unmentioned); run it after landing
anything. Per-subdir `README.md` and `CHANGELOG.md` carry the detail; the
top-level [`CHANGELOG.md`](CHANGELOG.md) traces the arc across all four.
