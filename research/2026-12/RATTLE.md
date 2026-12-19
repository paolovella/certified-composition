# Rattle and L: what to learn, where to differ

*2026-12-19. On the user's request: "Look for stuff we can learn from it and where we can differentiate." Read from
[`anthropics/rattle`](https://github.com/anthropics/rattle) at `3237c1496` (2026-12-17), a research preview: its `README.md`,
`rattle/docs/THREAT_MODEL.md` and `THREAT_MODEL_DETAILS.md`, `antt/README.md`, `rattle/compiler/backend/refinement/README.md`,
`x86-model/x86/docs/CLAIM.md`, `skills/` and `AGENTS.md`. Nothing of Rattle was built or run here. Everything said about Rattle is what
its documents say. A document is not a measurement.*

## 1. What Rattle is, in one paragraph

A Rust-like language whose `requires`/`ensures` contracts and proofs are written in AnTT, a new cubical type theory with its own proof
checker. Contracts are proved about MIR, which has formal semantics. Verified backends, up to an O3 optimizer, prove `IsCompiledFrom`:
every fair run of the x86-64 Linux executable corresponds to a fair run of its MIR, with the same system calls in the same order and the
same ending. Its x86 and Linux model is in Lean (4.33.1) and has an AnTT twin. Its scale is far beyond L's: functional correctness, threads,
a verified zlib and ray tracer, a translation of most of Mathlib, and Linux booting on the model.

## 2. Where L differs, and should keep differing

| | Rattle (its documents) | L (this repository) |
|---|---|---|
| **Two-run properties** | "We make no claims about time, memory usage or side channels." Its open questions list constant time as unsolved. Its x86 model warns: "A value that the model leaves free may depend on secrets, so a statement about two runs carries over only if it holds of every pair." | Rows 1, 2 and 13 on the literal RV64 image, by `Cert.rel`/`Cert.relView` and transfer alone (`hchachaC_ct_bytes`, `add_ct_bytes`). The observation is PCs, addresses, instruction count and termination. |
| **What the backend preserves** | Trace inclusion: each executable run matches *some* MIR run. Inclusion keeps one-run properties. It does not keep two-run properties in general: a refinement may resolve a choice differently on two inputs. | `PassCert` carries a leakage transformer, so a two-run certificate moves through each pass by theorem. `rvLang` is deterministic, which is what lets a two-run statement mean what it says on the machine. |
| **Running cost** | "Nothing bounds how long the executable takes." A program that overflows its stack satisfies any contract. | Row 10 on bytes: `Cert.bound`/`Cert.boundR`, for example at most 11595 instructions for HChaCha20's image, on every input. |
| **Who computes the bytes** | The `rattle` executable. Its source is verified, but the binary is trusted, with its bootstrap and the AnTT and musl it links. | The image is a value the kernel evaluates (`decide`/`rfl`). No compiler binary is in the trusted base, at the cost of route 2's time (`ROUTE2-01`). |
| **Proof checker** | AnTT's fast kernel, new, written by AI agents in December 2026, "no person has read it line by line". A slow kernel is verified through Aeneas, about its rules only. | Lean's kernel, then six kernels on the same export (route 2): Lean's two checkers, lean4lean, nanoda, con-leche, con-ron. Diversity, not one new kernel. |
| **Trusted front end** | The Rust-like front end is trusted and "silently miscompiles some programs". | The C front end runs inside the kernel: `readAdd CSrc.addC = some Add.sodiumAdd` is a `decide` fact about the pinned text. What is trusted is the reading's *rules* (that they match C), which are tested against clang per program. |
| **Target** | x86-64-v3 and Linux 6.18. | RV64, a slice, compared with QEMU. |

**So the differentiation, stated narrowly:** L certifies *information-flow and cost* properties, which are two-run or quantitative, on
the literal bytes, through passes that are proved to preserve them, with no compiler binary trusted. Rattle certifies *functional and
safety* properties, which are one-run, at a scale L does not attempt. The two are complements more than rivals. That window is open only
while Rattle's "proving constant time" stays an open question. Its own README names it, so expect it to close.

**Do not compete on breadth.** Functional correctness, threads, an optimizer and a full x86 are years of work there. PLAN-2026-11 already
keeps L 1.0 to the vulnerability map's rows on one language, and this reading supports that scope.

## 3. What to learn

Each lesson cites where Rattle says it, then what it would mean here. None is built. The ones that touch Ring 0 are the user's key.

1. **A cache is where checkers go wrong.** AnTT "reports that over half of the false statements that it is known to have accepted came through
   the cache": stale files, axioms that changed under a cached step, names crafted to collide in a hash.
   - *Here:* `ROUTE2-01`'s cache, built on 2026-12-18, is keyed by the sha256 of the *whole* export, of every checker binary, of the axiom scanner
     and of the gate script. It never reuses a part, so none of AnTT's stale-step faults has a counterpart. What remains is forgery by whoever
     can write the cache folder, which the script states.
   - *Proposed:* `V1`'s release check runs route 2 with `EXPORT_CHECK_NOCACHE=1` from an empty cache, as AnTT advises for "an important
     theorem", and `ENG-04`'s scheduled adversary always does.
2. **The reader states the claim, and the build proves it equal by `refl`.** Rattle's `Guarantee.antt` writes `main`'s expected guarantee out
   in the logic's own names and proves `main-guarantee ≡ …` by `refl`, so a contract that quietly says less fails the build.
   - *Here:* `workspace/Statements.lean` and `lake comparator` do this for the kernel's statements. The per-program headline theorems
     (`hchachaC_ct_bytes`, `add_ct_bytes`, `hchacha_bound_bytes`) are not frozen anywhere.
   - *Proposed:* each certified program gets a reader-written statement, fully applied (image literal, observer, input relation), checked
     equal to the theorem's statement. It belongs in `PH3`'s freezing of the 1.0 statements.
3. **A catalogue of statements that mislead.** Rattle lists about thirty ways a contract can say less than it reads, the first being that a
   constant's name in a pattern binds a fresh variable: `Some LIMIT` matches any `Some`.
   - *Here, the same trap exists in Lean:* checked on 4.35, `| some LIMIT => true` matches any `some`, and an example that
     `isLimit (some 7) = true` checks by `rfl`. The only notice is an "unused variable" warning, which does not fail a build. Lean's
     `linter.constructorNameAsVariable` catches the constructor case (`| red =>`), not a constant's name.
   - `autoImplicit` off (AI-01, AI-02) closed the statement-level version of this trap. The pattern-level version is open.
   - One partial build log here (receipt `route2-build-lcore`) has 12 distinct unused-variable sites, which read as ordinary unused binders.
     That is not an audit.
   - *Proposed:* a check-claims rule refusing any `constructorNameAsVariable` warning, and any unused pattern variable whose name starts with a
     capital letter, in the packages' build output, with an accepted and a refused witness. A short `MISLEADING.md` beside it, started with
     these two cases and the ones this repository already learned (`autoImplicit`, the struck-text rule).
4. **Differential testing of a trusted front end at volume.** Rattle compared its front end with an independent compiler on about 26,000 generated
   programs, and found dozens of bugs, miscompilations among them.
   - *Here:* the C reading is compared with clang on each certified function (77 pairs for `sodium_add`, 212 inputs for HChaCha20). That tests
     the functions, not the reading's rules.
   - *Proposed:* a generator of programs in L's C subset (loops with stated bounds, the casts, `+=`, `>>=`, byte stores), each read by `readD`,
     compiled by L and by clang, and run on random inputs. It belongs beside `CPP-01`'s mutants.
5. **Attacks by agents, reported as counts with their limits.** Rattle reports each campaign's size, what it found and what it did not cover
   ("about 230 programs", "4,710 of 7,081 faults planted", "every search has found something, so expect more").
   - *Here:* mutants and witnesses require *every* planted fault killed, which is stricter. There is no campaign against the statements
     themselves.
   - *Proposed:* `ENG-04` adds a campaign whose target is "a theorem whose statement says less than its prose", scored like Rattle's.
6. **A soundness record.** AnTT keeps a running record of every wrong answer its checker gave, open or fixed.
   - *Here:* corrections of record and incidents exist, but per item. *Proposed:* one ledger of every wrong verdict found in L's own checkers and
     gates (the silent retargets of RC-01 and RC-02, the deviation that passed on any difference), so the rate is visible.
7. **Skills for agents.** Rattle ships `skills/rattle` and `skills/antt`, in the Agent Skills format, with a work loop, the refusals ("Never get a
   pass by weakening a contract"), and the open goals as the thing to read.
   - *Here:* `CLAUDE.md` governs the repository, but nothing teaches an agent to certify a C function with L.
   - *Proposed:* a skill for exactly that, written from RC-01 to RC-03's steps, before `BLIND-01`, whose 40 tasks are agent cells.
8. **Name what the model says nothing about, in the model's own file.** Rattle's x86 `CLAIM.md` says, beside the claim: tested not proved,
   one-sided, silent on side channels, false in rare runs.
   - *Here:* `Slice/Rv.lean`'s header does this. Two things it should add: that `rvLang` is deterministic, and that this is what two-run
     certificates rely on; and that `rv_diff.py` compares one run at a time, so no test checks that the real machine's leakage is a function of
     the model's.
9. **Reproducible bootstrap.** Rattle's compiler "rebuilds its Rattle part byte for byte". L has no compiler binary to rebuild, which is the
   difference in §2. The analogue is the export: two exports of one build have the same sha256 (`ROUTE2-01`, 2026-12-18), which no guard checks.
   *Proposed:* a witness that exports twice and compares.

## 4. What would change PLAN-2026-11

Nothing in its scope or dates. Two items gain a clause each, if the user agrees: `PH3` freezes each certified program's headline statement
(lesson 2), and `V1` runs route 2 from an empty cache (lesson 1). Lessons 3, 4 and 7 would be new items: 3 is Ring 0 (`tools/`), 4 and 7 are not.
