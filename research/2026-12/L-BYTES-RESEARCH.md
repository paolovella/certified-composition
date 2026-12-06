# L-BYTES: research behind the two open decisions (2026-12-06)

`backlog/L-BYTES.md` asks the user two things: whether to accept the proposed first row (row 10, both halves, on bytes), and whether rows 1, 2
and 13, whose certificate already holds on literal images from the slice's checkers, count as the rows holding on bytes. This note reports what the
repo's own code says about the riskiest step, and what published work says about both decisions.

**How the sources were read.** §1 is read from this tree, at `870c4e4` with `l-core` built (receipt `lbytes-lcore-build`); its argument is a plan
for a proof, and nothing in it has been checked by Lean yet. §2 and §3 rest on abstracts, project pages and search summaries, **not full papers**, as
`VS-2-RESEARCH` did. A claim marked *unverified* rests on less than that.

## 1. The riskiest step, read from the code: the attack's lower bound needs no kernel change

The plan's step 1 asked whether the passes give the image's cost exactly or only as an upper bound. **Only as an upper bound, at the kernel's
interface.** `PassCert.cost_sim` (`Kernel/Pass.lean`) says `target cost ≤ t.cost (source cost)`, and nothing else in `PassCert` bounds the target's cost
from below. `reflect` says a finished target run has a finished source run with the same outcome and events, but at some fuel `n` it does not tie to
`m`. So **"this image has no constant budget" cannot be obtained by transfer through `PassCert` as it stands.** That is a property of the kernel's
interface, not a gap in the slice.

**It is reachable one level down, from facts the slice's passes already prove** (Ring 1 and 2, no kernel change):
1. `slotPass` is lockstep: "the compiled run is the source's, exactly, at every fuel" (`Slice2/Slots.lean`, header).
2. The machine pass has `t.fuel m = m` (`Slice2/Pass.lean`, `xf`), and `behind_top`'s third clause says: if the machine run at fuel `m` has
   finished, the slot run at fuel `m` has finished with the same outcome. Contrapositive: **source still running at fuel `m` ⇒ machine still running
   at fuel `m`.**
3. `rvLang_lawful` (`Slice/Rv.lean`) proves the divergence law with constant `d = 0`: a machine run still running at fuel `m` has cost at least `m`.

So for `countUp` it is enough to prove, on the source, that the run on input `n` is still running at some fuel `F(n)` that grows without limit in
`n`, for example `F(n) = n`, since each iteration takes at least one step. Then the image's cost at fuel `F(n)` is at least `F(n)`, so for every `k`
there is an admissible input whose cost exceeds `k`, and `Cert.boundR_unbounded`'s argument gives `∀ k, ¬ Cert.bound (rvLang sec0) k countUpImage`.

**What remains uncertain:** relating the pipeline's input encoding (`(pipeline sec0).enc`) to the `init (code …) d e` form that `behind_top` is stated
for, and the source lemma itself, an induction over the loop. Both are ordinary proof work. **The plan's kill criterion ("if it needs a kernel change,
stop") should not fire.**

**What it says about the kernel, for the user.** Every certificate shape the kernel transfers is an *upper* bound or an equality (`trace`, `rel`,
`bound`, `boundR`, `relView`, `live`, `hyper`). A refutation, "this image has no budget", is the one kind of statement the interface cannot carry.
Each future "the attack is on the bytes" theorem will need this Ring-1 route again, pass by pass. A kernel field that ties target fuel to source fuel
for unfinished runs (a fuel-indexed `reflect`) would make it one lemma for every pass. That is a G-0 change, and **this note does not propose it
now**: one use does not justify widening a locked interface. It is worth reconsidering when a second pass that is not lockstep needs it.

## 2. Row 10: how others carry a resource bound to machine code

| Work | What survives compilation | Relevance to row 10 on bytes |
|---|---|---|
| **CerCo** (Amadio et al., FOPARA 2013; Ayache, Amadio, Régis-Gianas, FMICS 2012) | Cost annotations on the C source that are "sound and precise" for the object code's cost model; the object code takes "precisely the time given by the cost annotations" for measurable programs | The only work found that claims **exact** cost, lower as well as upper. That is what a refutation needs. Their method is labelled simulation, not a cost inequality. The final deliverable says the compiler was "fully functional, even if not fully certified yet" |
| **Verified stack bounds** (Carbonneaux, Hoffmann, Ramananandro, Shao, PLDI 2014) | The compiler emits a cost metric; the weight of a trace under it is a verified **upper** bound on stack use in the generated x86 | The same shape as `cost_sim`: bounds carry down, refutations do not |
| **Formally verified WCET in CompCert** (Maroneze, Blazy, Pichardie, Puaut, WCET 2014; VSTTE 2013) | Loop bounds computed on CompCert's RTL and transported as annotations to the assembly; the estimate is proved an **upper** bound on the WCET | The same direction. The loop-bound analysis is the counterpart of `Budget.lean`'s potential. Whether bound preservation is itself a stated theorem there is *unverified* |

**What this suggests.** The field carries resource bounds down as upper bounds, which `bound_transfer` and `boundR_transfer` already do. No work
found states a machine-level "no budget exists" theorem from a verified compiler. Acceptance 2 (the attack on the bytes) would be new in that
sense, *unverified* beyond the sources read, and §1 shows it is reachable here only because both of this slice's passes keep the source's fuel.

**What it does not say.** None of these is about denial of service: they bound a program's own cost. Row 10's attack is that the bound depends on an
input the attacker controls. That is the uniformity property §3.10 of the map defines, and it is a two-input (or all-inputs) statement, closer to
the quantitative-information-flow literature than to WCET. Not searched further.

## 3. Rows 1, 2 and 13: when does a property "hold on the binary"?

**The criterion in the constant-time line of work.** Barthe, Grégoire and Laporte (CSF 2018) and Barthe, Blazy, Grégoire, Hutin, Laporte, Pichardie and
Trieu (POPL 2020, eprint 2019/926) state constant-time against an **instrumented semantics of each intermediate language**, and prove the
compiler preserves it by "CT-simulation", reusing CompCert's correctness proof. The claim about the binary is: the property, defined on the target's
semantics, holds of the compiled code. **Which checker established it on the source does not enter the claim.** Jasmin certifies programs written
in Jasmin, not in C, and its constant-time result is about Jasmin programs.

**What that implies here.** By that criterion, rows 1, 2 and 13 do hold on bytes, **for programs of the slice language, against the slice's
observation**: `Cert.rel` on `rvLang` is the property defined on the target semantics, and `slice_carries` is the preservation. What the
criterion does not license is "row 1 holds on bytes" without the language: the map's rows were stated about `UCmd` programs, which have named
output channels, a heap and strings, and the slice has one result channel. The honest record is a separate "on bytes" column naming the language,
like §3.0's "language" column already does for the four `UCmd` languages.

**Two limits the literature adds.**
- **Speculation.** Arranz Olmos, Barthe, Blatter, Grégoire and Laporte (eprint 2024/1203) show that *speculative* constant-time is not preserved in
  practice by GCC or by Jasmin's compiler, and prove preservation only for a proof-of-concept compiler targeting Spectre-PHT. `rvLang` has no
  speculation, so row 9 stays off the bytes, and a "row 2 on bytes" entry should say it is sequential constant-time.
- **Robust preservation.** Abate, Blanco, Garg, Hriţcu, Patrignani and Thibault (CSF 2019) map criteria for preserving properties *against an
  adversarial context linked with the compiled code*. The slice's images are whole programs with no linking (RC-01 §5: one function per image), so
  that question does not arise yet. It will at PH6 (separate compilation), and the criterion to aim for there is theirs, not `PassCert`'s.

**One gap in row 2 that the audit already found, and that this confirms.** RC-01's own refused example, `earlyExit`, is refused on the source
(`CT.earlyExit_leaks`) and by the C parser, not on the bytes. The constant-time papers state the leak of the insecure variant on the target. For
row 2 the same is cheap here: compile `earlyExit` and show the image's two runs differ, as `Teeth.lean` does for `secretLoop`.

## 4. Recommendations

1. **Row 10: keep the proposed acceptance**, with one change of wording. Acceptance 2 should say the attack's lower bound is proved from the slice's
   pass lemmas (§1), **not** "by transfer": the kernel cannot transfer a refutation, and saying so is part of the result.
2. **Rows 1, 2 and 13: count them, in a column of their own.** "On bytes: yes, on `sliceLang`, result channel only" for row 1; "yes, sequential
   constant-time, `sliceLang`" for row 2, once `earlyExit` is refused on the bytes; "yes, `sliceLang`" for row 13. This is the user's ruling; the
   literature supports the criterion, not the ruling.
3. **Do not change the kernel now.** Record §1's observation in F6's log, so the next non-lockstep pass that needs a refutation on the bytes starts
   from it.

## Sources

- CerCo: [Certified Complexity (CerCo), FOPARA 2013](https://link.springer.com/doi/10.1007/978-3-319-12466-7_1); [Certifying cost annotations in compilers](https://arxiv.org/pdf/1010.1697); [final deliverable D5.2](https://cordis.europa.eu/docs/projects/cnect/1/243881/080/deliverables/001-D52.pdf)
- [End-to-End Verification of Stack-Space Bounds for C Programs, PLDI 2014](https://www.cs.yale.edu/homes/hoffmann/papers/veristack2014.pdf)
- [A Formally Verified WCET Estimation Tool, WCET 2014](https://hal.archives-ouvertes.fr/hal-01087194); [loop bound analysis, VSTTE 2013](https://davidpichardie.github.io/papers/vstte13.pdf)
- [Secure Compilation of Side-Channel Countermeasures: the Case of Cryptographic "Constant-Time", CSF 2018](https://members.loria.fr/VLaporte/files/CSF2018_ConstantTimePreservation.pdf); [Formal verification of a constant-time preserving C compiler, eprint 2019/926](https://eprint.iacr.org/2019/926)
- [Preservation of speculative constant-time by compilation, eprint 2024/1203](https://eprint.iacr.org/2024/1203)
- [Journey Beyond Full Abstraction, CSF 2019](https://arxiv.org/pdf/1807.04603)
