---
id: CPP-01
title: "The C front end reads macros, inline helpers with pointer arguments, do-while(0), and a public branch on a stated pointer"
ring: 1
tier: G-X
deps: [W32-01]
closes: ['S-USABLE §4: crypto_core_hchacha20 as written uses QUARTERROUND, ROTL32, LOAD32_LE and STORE32_LE']
acceptance: the front end reads core_hchacha20.c lines 16-69 with private/common.h's helpers, all pinned by sha256, into one L program by decide; refused witnesses for a recursive macro, an unbounded expansion, a helper whose pointer argument is not a fixed offset into a stated array, and a pointer branch with no stated value
kill: if macro expansion cannot be bounded so the kernel evaluates it, stop and report
status: done
---

## Plan

From [`USABLE-L`](../research/2026-11/USABLE-L.md) §5, item 4. Function-like macros are expanded by a bounded pass before parsing. `static inline` helpers with pointer arguments (`k + 16`) are inlined, with each pointer read as a fixed window of a stated array. ~~`if (c == NULL)` is read with `c` stated non-null, and the other branch is refused, not read.~~ (Corrected below, 2026-11-10.) The `NATIVE_LITTLE_ENDIAN` question (`memcpy` against the portable branch) is settled in a READING note first.

## Plan in detail (2026-11-10, before any code)

On branch `cpp-01/front`, from `m0/close-old`. The reading is fixed first, in [`CPP-01-READING`](../research/2026-11/CPP-01-READING.md); this plan is how it is built.

**Correction of record.** The plan above, filed 2026-11-10, said ~~`if (c == NULL)` is read with `c` stated non-null~~. All nine calls of `crypto_core_hchacha20` in the release pass `NULL` for `c`, so that is the branch no caller takes. The front end takes a statement per pointer parameter, `NULL` or an array of a stated length, reads the branch the statement selects, and refuses a pointer with no statement. Both statements get a witness. `RC-03` certifies `c = NULL`.

**The source.** Three files of libsodium 1.0.20 are added to `third_party/libsodium-1.0.20/`, each pinned by sha256 and checked against the release tarball: `core_hchacha20.c`, `private/common.h` (as `common.h`) and `crypto_core_hchacha20.h`. A fourth, `test/default/xchacha20.c` (as `xchacha20.c`), is pinned for its HChaCha20 test vectors. `test/cfront_gen.py` writes the texts into a second generated file, `Slice2/CSrcH.lean`, which rebuilds each excerpt from the vendored file at compile time, as `CSrc.lean` does. `CSrc.lean` is not regenerated.

**The code.** A second front end beside the first. `readC` and `readD` are not changed, so every existing reading and image stays as it is.
- `Slice2/CPre.lean`: a lexer with hexadecimal literals, `==` and `#`; backslash-newline joining; the `#define` table; expansion.
- `Slice2/C32.lean`: a parser for the statement forms of READING §3 to §5, and a reader that inlines helpers through windows and applies W32-01's masks.
- `Slice2/HChaCha.lean`: the reading of the pinned text, its shape, and the witnesses.

**Expansion has two bounds, not one.** Fuel alone bounds the depth of the recursion, and neither the work nor the size:
- a chain `K2(X) = K(K(X) K(X))`, `K3(X) = K2(K2(X) K2(X))`, … whose innermost macro drops its argument does work that doubles per level and yields one token. A **budget on macro calls** (1024) refuses it;
- a chain whose macros repeat their argument eight times yields `8^n` tokens in `n` calls. A **cap on the tokens of one expansion** and of the whole output (4096) refuses it.
The pinned text needs 64 calls (measured in step 1). Each bound gets a refused witness and, beside it, the next smaller case accepted.

**Steps.**
1. **The kill rule's spike, first.** Lexer and expansion only, on the pinned text: does `decide +kernel` evaluate them, and in how long? If not after restructuring (accumulators, splitting the text by line), stop and report.
2. The parser and the reader. The pinned text read with `c = NULL` and with `c` an array of 16, each by `decide +kernel`, with the shape of the result stated.
3. **Tests of the reading** (READING §7):
   - the expansion's tokens against `clang -E` on the same text;
   - the L program, run by the source semantics, against libsodium's own HChaCha20 vectors (`test/default/xchacha20.c`, pinned), and against clang compiled from the original with and without `-DNATIVE_LITTLE_ENDIAN`, on random inputs;
   - `sliceCheck`, `ctCheck` and `fits` on the program, if the kernel manages them. The image, its budget and QEMU are `RC-03`'s.
4. **Refused witnesses**, each a theorem naming the stage that refuses, each beside an accepted neighbour: the four of the acceptance (a recursive macro; an expansion past each bound; a helper called with `k + i`; a pointer with no statement) and those of READING §7.
5. Mutants of the new rules in `research/2026-11/cfront_mut.py`, each killed.
6. Rows in `tools/axioms.expected` for the new declarations (data that moves with the code). Documents that state this item's status. `bash tools/ci.sh` through `tools/run-job.sh`.

**Not here.** The image, `ctCheck` on bytes, the budget and the QEMU differential: `RC-03`. Any change to `readC`, `readD` or the kernel. A CI step for the new differential tests: `tools/ci.sh` is Ring 0, so it is proposed, not made.

**A suspicion to test on the way.** The first front end's `digits` reads every digit run as decimal, so `010` would be read as ten where C reads eight. If a witness confirms it, it is recorded here as a finding with a planned fix; the new lexer refuses a decimal literal with a leading zero.

## Corrections of record to the plan (2026-11-14)

Each line quotes what the plan above said, from 2026-11-10 to 2026-11-14, and what the code does.
- ~~A **budget on macro calls** (1024)~~ is 256 (`CPre.BUDGET`), and ~~a cap on the tokens of one expansion and of the whole output
  (4096)~~ is 2048 (`CPre.CAP`), checked in three places: each expanded argument, each body after substitution, and the whole output.
  An expansion is not checked on its own: it ends in an argument or in the output. The smaller bounds still leave the pinned text room
  (64 calls of 256, 1194 tokens of 2048) and make the refused witnesses cheaper in the kernel.
- ~~`test/cfront_gen.py` writes the texts~~: the generator is a new script, `test/cfront32_gen.py`, so the first front end's generator
  and its `CSrc.lean` are not touched.
- ~~Mutants of the new rules in `research/2026-11/cfront_mut.py`~~: they are in their own script, `research/2026-11/cfront32_mut.py`,
  since they mutate other modules and need other witnesses beside them.

## Log
- 2026-11-10, **started** on branch `cpp-01/front` from `m0/close-old` (`5af53e4`), with the plan in detail above written first.
- 2026-11-11, **steps 1 and 2 done.** `Slice2/CPre.lean` (the macro pass), `Slice2/C32.lean` (parser and reader), `Slice2/CSrcH.lean`
  (generated), `Slice2/HChaCha.lean` (the reading) and `Slice2/C32Wit.lean` (the rules' witnesses). The kill rule did not fire: the
  kernel evaluates the pass on the pinned text.
  - The pass gives **1194 tokens after 64 macro calls**. The program read with `c == NULL` has 10 inputs and 276 commands (179 outside
    the loop, 97 in it); with `c` an array of 16, 12 inputs and 308 (211 and 97). Both are stated whole (`HChaCha.reads`, `read_null`,
    `read_c`), and vector 1 of `xchacha20.c` is run on the first by `decide` (`vector1`).
  - Stated as theorems: `CT.ctOutCheck secIK hchacha = true` and `CT.ctCheck secIK hchacha = false` (`checks`), and from the first
    `Cert.relView` at `CT.noOut` for the program and for the text (`hchacha_ct`, `hchachaC_ct`). Evaluated only, not stated:
    `Slots.fits` and `Lower.okP` are true for both programs, `sliceCheck secIK hchacha` is false, and `ctOutCheck` is true for
    `hchachaWithC`.
  - **Kernel cost**, measured before deciding anything about it: one read theorem built in about 2.2 s; route 2's leanchecker went from
    79.88 to 84.29 s and lean4lean from 112.87 to 121.82 s. With the five modules imported (receipt `cpp01-routes`, standalone, run by a
    scratch script that ran `lake build && lake check`, then `tools/gate/export-check.sh`): **route 1 150.6 s of its 216 s budget,
    route 2 249.8 s of 319 s**, and all seven kernels accept. No budget was raised. The numbers are `ROUTE2-01`'s input.
  - `cap_refuses` was not trimmed to save kernel time: each of its texts is the only one that pins one place of the cap.
- 2026-11-14, **step 4 extended.** Three groups of witnesses for rules the first set left without one, in `C32Wit.lean`, from five new
  variants in the generator: `helper_loops` (a helper with a loop is read after `mini`'s loop; a helper without one is read inside it;
  the two together are refused), `loop_bound` (`i < 2147483647` read, `i < 2147483648` refused) and `statements_refused` (an extra
  statement refused; a length of 64 read and of 24 refused). `lake build`: 53.8 s, all 44 jobs, the three hold.
- 2026-11-14, **finding: the first front end reads `010` as ten.** Checked by `#eval`: `CFront.lex` of `010` is `[num 10]`. C reads 8.
  No text the first front end reads has such a literal (a scan of the 29 texts of `CSrc.lean`), so no stated program is affected. Filed
  as `OCT-01`, with its plan; not fixed here, since it changes the first front end, which this item leaves as it is.
- 2026-11-14, **READING §8 corrected**: its command counts were the totals with the loop's body (correction of record there).
- 2026-11-18, **two jobs lost when the VM stopped on 2026-11-14 at 23:55:43**: `cpp01-hchacha-diff` (no output) and `cpp01-mutants` (10
  of 98 mutants run). Both `.end` receipts written by hand; incident `I-0005`, which also records that the mutant job's old `.end`, from
  an earlier attempt that ended in 7 s, hid the second attempt from render-state.
- 2026-11-18, **step 5: 28 survivors, then none.** The first whole run (`cpp01-mutants2`): 98 mutants, 68 killed, 2 expected, **28
  survived**. Six were the macro pass's checks of a definition, each witnessed only by a text whose *call* was refused for a second
  reason; one was the cap's boundary (2048 tokens, not 2049); six were C's grouping, which no text used without parentheses; fifteen were
  the parser's and reader's checks, each witnessed by a text another rule also refused, or by none. One mutant of the list
  (`a helper may call`) opened only the `uint32_t` helper's path while its witness called from a `void` helper; it is now two mutants,
  one per path. Each new witness was chosen by running it against the original and the mutant first (a scratch probe), and is
  in `C32Wit.lean` under *One rule per text*: `grouping`, `parser_words`, `reader_bounds`, `reader_kinds`, `definitions_checked`, from 36
  new texts in the generator (two new bases, `miniNop` and `miniK`). `cpp01-mutants3`: **99 mutants, 97 killed, 2 expected (each with its
  reason), no survivor, no timeout**.
- 2026-11-18, **step 3's script, first whole run, found three faults in itself** (`cpp01-hchacha-diff2`, `-diff3`):
  - clang refused the pinned file under `-Werror`: `private/common.h` warns unless `CONFIGURED == 1`, which libsodium's `configure`
    defines. Every clang call on the pinned file now passes `-DCONFIGURED=1`.
  - the shape check wanted `mini`'s output on a channel named `o`; every `emitB` is on `out` (`Slots.runS`). So all 200 `mini` runs
    counted as malformed and as differing from clang, though their bytes were never compared.
  - `crypto_core_hchacha20` was not found in `clang -E` of the pinned file, because clang expands `NULL` to `((void*)0)`. That run of seven
    tokens is now put back as `NULL` in the pinned file's tokens, and only there.
  In `-diff3`, before the last two fixes, everything else held: the ten vectors from L and from clang, L against clang in four builds on
  212 runs with `c = NULL` and 110 with `c` an array (0 differ), the expansion's 1194 tokens and `mini`'s 212 against `clang -E`, and each
  vacuity check.
- 2026-11-18, **step 3 done** (`cpp01-hchacha-diff4`, 992 s): **0 of 19 checks failed.** The reader accepts the four programs and each
  of 522 runs ends `done` with one emit and `ret 0`; the pass's 1194 tokens (64 calls) and `mini`'s 212 equal `clang -E`'s, and each
  function of the excerpt is one run of tokens in `clang -E` of the pinned file; L and clang give libsodium's ten vectors; L equals
  clang at `-O0` and `-O2`, with and without `-DNATIVE_LITTLE_ENDIAN`, on 212 runs with `c = NULL` and 110 with `c` an array, and on
  200 `mini` runs at each level, 0 differing; a run's cost is one number per program (1159, 1191, 26, 30). Vacuity: the flag changes
  `load32_le` and `store32_le` and nothing else; one rotation changed fails every vector; `mini` with its rotation changed differs on 47
  of 100 runs with `p == NULL` and 100 of 100 with `p` an array. clang runs natively: nothing here is about riscv64 code or time.
- 2026-11-18, **step 6 done; CPP-01 done.** 503 rows in `tools/axioms.expected` for the new declarations, none with `Classical.choice`
  or `sorryAx` (`tools/axioms.sh --check` clean). CI: `cpp01-ci` failed three steps: "conf-typing builds" at 17 s of 15 (`CI-02`'s cause,
  recorded there), `check-claims` (`OCT-01` was filed with `status: open`, which is not a status; now `planned`), and `guard-selftest`,
  which needs `check-claims` clean. `cpp01-ci2`: **28 of 28 steps ok**; route 1 172 s of 216, route 2 295 s of 319. Every acceptance
  clause holds: the pinned text read by `decide +kernel` (`HChaCha.reads`), and the four refused witnesses (`recursion_refused`,
  `cap_refuses` and `budget_refuses`, `windows_refused` with `hchachaOffset`, `statements_refused` and `HChaCha.lean`'s missing statement).
  Next on track A: `RC-03`.
