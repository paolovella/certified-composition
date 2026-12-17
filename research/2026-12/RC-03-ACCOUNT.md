# RC-03: the account (2026-12-17)

The question came from `S-USABLE` §4: can L carry a program nobody would call a toy to its bytes? The program is libsodium 1.0.20's
`crypto_core_hchacha20`, the core of XChaCha20. **It is certified constant-time with its output, and with a constant budget, on its literal 6636-byte
RV64 image, by the kernel's transfers alone. Nothing in the kernel, the passes, the checkers or the front end changed for it.**

**The claim, exactly.** This C function, read into L with `c == NULL` and compiled by L's certified pipeline, is constant-time on the machine
model. On every two inputs that agree on what `out` holds on entry, whatever `in` and `k` hold, in every environment and at every fuel, its PCs,
addresses, instruction count, outcome and every event but the output and the result are equal. It runs at most 11595 instructions. It is
**not** a claim that libsodium is constant-time: the libsodium people ship is compiled by Clang or GCC, which nothing here checks. Nor is it one
about cycles, caches or speculation.

## 1. What now exists

| What | Where |
|---|---|
| The image as a literal, the transfer, the budget, the teeth | `l-core/LCore/Slice2/HChaChaBytes.lean` |
| QEMU, the model, libsodium's vectors and clang, on 212 inputs | `l-core/test/hchacha_image_diff.py`, receipt `rc03-imagediff` |

**The headline theorem, `hchachaC_ct_bytes`:** the program the front end reads from the pinned text compiles to exactly `hchachaImage`, which
has `Cert.relView (rvLang secIK) lowIn noOut`. `hchacha_bound_bytes` adds the 11595 instructions.

**What the tests add.** Under QEMU the image gives libsodium's ten HChaCha20 vectors, and the bytes of clang's build of the pinned file at `-O0` and
`-O2` on 212 inputs. On the model it runs 8060 instructions on every one. QEMU was logged instruction by instruction on 20 of them, and its PCs, addresses
and count equal the model's.

## 2. The leak a test of outputs cannot see

`leaky` is the same function with one more load, `k[x4 & 31]`, into a local that the next load overwrites. On all 212 inputs its output is the
original's, so every vector passes. `ctOutCheck` refuses it, and `leaky_not_ct` proves that its image does not have the certificate. Under QEMU its
trace differs between two keys in 1 observation of 11398: an address, 131120 against 131128. With the public index `4 & 31` in place of `x4 & 31`
the checker accepts the same program.

## 3. What went as it did

1. **The risk the plan named did not happen.** A literal 32 times `sodium_add`'s was expected to be slow in the kernel. The whole file checks in
   16 to 18 s.
2. **The budget for every input needed an argument.** Unfolding the program with a variable input timed out in the elaborator. `Budget.pot_agree`, proved for
   BOUND-01, gives it: the potential reads only the loop's counter, which a literal sets.
3. **One theorem took lean4lean past 21 GB, and Lean's own kernel gave no sign of it.** `leaky_not_ct` compared two runs by definitional unfolding, and
   lean4lean evaluated them. Stating the step for any two behaviours (`last_of_view`) removed the evaluation; the theorem's statement is the same. The
   certificate and the budget were never affected. **Lesson: run lean4lean on a new module, under a memory cap, before CI.**
4. **The size was overestimated.** `USABLE-L` expected about 10 KB of image. It is 6636 bytes.

## 4. The trust base, for a real run

RC-02's, with CPP-01's reading in place of `sodium_add`'s: the Lean kernels and the six that re-check them; `rvLang`, compared with QEMU and not linked to
Sail; the ELF wrapper and the loader; QEMU as the only machine; the kernel's definitions; the vendored text, pinned in an ordinary file until
`TP-01`; the reading of C (`CPP-01-READING`), with `out`, `in` and `k` not overlapping, believed by testing against clang and not proved.

## 5. CI, and what waits for the key

The CI runs and their receipts are in `backlog/RC-03.md`'s log. lean4lean's time on the whole export is close to route 2's budget of 319 s, which is
`ROUTE2-01`'s question and the user's decision.
