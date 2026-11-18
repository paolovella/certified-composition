# CPP-01: how macros, inline helpers and a pointer branch are read into L (2026-11-10)

Written before any code, against the pinned source. It extends [`RC-01-READING`](RC-01-READING.md), [`RC-02-READING`](RC-02-READING.md) and [`W32-01-READING`](W32-01-READING.md), whose platform (LP64, `int` is 32 bits) and whose reading of `uint32_t` stand.

Like every reading in this repository, it is a **trust assumption**. C and its preprocessor are not formalized here, so no theorem says this reading is their meaning. §7 says what tests it.

## 0. The pinned text

libsodium `1.0.20-RELEASE`. The release tarball `libsodium-1.0.20.tar.gz` was downloaded from `download.libsodium.org` on 2026-11-10; its sha256 is `ebb65ef6ca439333c2bb41a0c1990587288da07f6c7fd07cb3a18cc18d30ce19`. The three files already vendored that were compared (`verify.c`, `utils.c`, `LICENSE`) are byte for byte the tarball's. The signature of the tarball was not checked.

| File in the release | sha256 | Lines read |
|---|---|---|
| `src/libsodium/crypto_core/hchacha20/core_hchacha20.c` | `9c891c646f9e6ec20d0597464d5d987512697a3d5b00051ad9ed67501ebdecc9` | 8 to 14 (`QUARTERROUND`), 16 to 69 (the function) |
| `src/libsodium/include/sodium/private/common.h` | `3fdf08c849845319595e6e3964c9567d9b315ab4d293054b5b84b0415a0f2e56` | 33 to 38 (`ROTL32`, `rotl32`); 100 to 103, 109 to 113 and 115 (`LOAD32_LE`, `load32_le`); 117 to 120, 124 to 127 and 129 (`STORE32_LE`, `store32_le`) |
| `src/libsodium/include/sodium/crypto_core_hchacha20.h` | `d2a265946fab3fddb8ee4b7ee6b3fb34b6526efa6ba45c6609c7e395ed302fc1` | 11, 15, 19 and 23 (the four lengths) |
| `test/default/xchacha20.c` | `a35a93ad9c3691a5be6eb5a1a74b229ab5d8d40c804bae27c01738d295f5a96f` | 21 to 30 (ten HChaCha20 vectors: key, input, output); not read by the front end |

They are vendored flat in `third_party/libsodium-1.0.20/`, so `private/common.h` is `common.h` there and the test file is `xchacha20.c`.

The acceptance of `CPP-01` names lines 16 to 69. The function there calls `QUARTERROUND`, defined on lines 8 to 14 of the same file, so those are read too.

The text given to the front end is those lines, in that order: `common.h`'s first, then `core_hchacha20.c`'s. `CSrc` checks at compile time that it is exactly them, as it does for `verify.c`.

## 1. Which branches are read, and the one that matters

**`NATIVE_LITTLE_ENDIAN` is read as not defined.** `load32_le` and `store32_le` each have two bodies:

```c
#ifdef NATIVE_LITTLE_ENDIAN
    uint32_t w;
    memcpy(&w, src, sizeof w);
    return w;
#else
    uint32_t w = (uint32_t) src[0];
    w |= (uint32_t) src[1] <<  8;
    w |= (uint32_t) src[2] << 16;
    w |= (uint32_t) src[3] << 24;
    return w;
#endif
```

The lines read are the `#else` bodies. The `#ifdef`, `#else` and `#endif` lines and the `memcpy` bodies are left out by line number, as `RC-01-READING` §1 left out `verify.c`'s SSE2 branch. **The step that picks the branch is stated here, not checked by any theorem.**

**This is not the branch a configured build compiles.** `configure.ac` (line 679) and `build.zig` (line 28) both define `NATIVE_LITTLE_ENDIAN` on a little-endian target, and RV64 is one. So libsodium as built for RISC-V compiles the `memcpy` bodies. What the certificate is about is therefore stated in two parts:

- **Read and certified:** the portable bodies. They are valid C for every target, and they are what a build with no `NATIVE_LITTLE_ENDIAN` compiles (for instance, the file compiled on its own with `-I` and no `config.h`).
- **Tested, not proved:** that the two bodies are the same function on a little-endian machine. `memcpy` of four bytes into a `uint32_t` gives the value whose least significant byte is `src[0]`, which is what the shifts compute. The differential test (§7) compiles the original with clang both ways, with and without `-DNATIVE_LITTLE_ENDIAN`, and compares both with L.

Reading `memcpy` itself would need a model of object representation, which nothing here has. It is not attempted.

**`c` is read as stated: `NULL`, or an array of 16 bytes.** The function begins `if (c == NULL) { … } else { … }`.
- The front end takes, for each pointer parameter, a statement: `NULL`, or an array of a stated length. It reads the branch the statement selects and does not read the other.
- A pointer with no statement is refused, and so is any other condition in an `if`.
- **The reading that matters is `c = NULL`.** All nine calls of `crypto_core_hchacha20` in the release pass `NULL` (`stream_xchacha20.c` 34 and 51, `aead_xchacha20poly1305.c` 136 and 189, `secretbox_xchacha20poly1305.c` 32 and 101, `secretstream_xchacha20poly1305.c` 58 and 73, `box_curve25519xchacha20poly1305.c` 51), and the XChaCha draft's HChaCha20 vector uses the constants of that branch.
- **Correction of record.** `CPP-01`'s plan, filed 2026-11-10, said ~~`if (c == NULL)` is read with `c` stated non-null~~. That is the branch no caller in the release takes. Both statements are readable; `NULL` is the one `RC-03` certifies first.

**The lengths** are the header's: `out` 32 (`crypto_core_hchacha20_OUTPUTBYTES`), `in` 16 (`INPUTBYTES`), `k` 32 (`KEYBYTES`), `c` 16 (`CONSTBYTES`) when it is not `NULL`. The C signature has plain pointers, so the lengths are the caller's obligation, stated and not checked, as in `RC-01-READING` §2.

## 2. The preprocessor pass

The preprocessor is still not reimplemented. One bounded pass reads the four `#define` lines of the text, and refuses every other directive.

1. **Lines.** A backslash followed by a newline is removed (C11 5.1.1.2, phase 2). A backslash anywhere else is refused.
2. **Directives.** A line whose first character that is not a space is `#` must be `#define NAME(P1, …, Pn) body`, with `(` directly after the name and at least one parameter. Anything else is refused: `#if`, `#ifdef`, `#include`, `#undef`, an object-like `#define`, a variadic one. Lengths such as `crypto_core_hchacha20_KEYBYTES` are still stated, not read.
3. **Order.** The text is read top to bottom, and a macro is known from its `#define` line on (C11 6.10.3.5). Text before a definition is expanded without it.
4. **Expansion** (C11 6.10.3). At a macro's name followed by `(`:
   - the arguments are the token runs between commas outside parentheses, up to the matching `)`; their number must be the parameters' number, and none may be empty;
   - each argument is expanded first, then put in place of its parameter in the body (6.10.3.1);
   - the result is expanded again, with this macro's name not available (6.10.3.4).
5. **Where this reading says no and C does not.**
   - A macro's name met during its own expansion is **refused**. C leaves it unexpanded. No text read here does that.
   - A macro's name not followed by `(` is **refused**. C leaves it as an identifier.
   - A body containing `#` or `##` is refused.
   - After the pass, no macro's name is left in the tokens.
6. **Bounds.** The pass runs on fuel, which bounds how deep it recurses. Two more bounds make it refuse, where fuel alone would let it run:
   - **a cap on tokens** (2048), on each expanded argument, on each body after substitution and on the whole output. A chain of macros that multiplies its text is refused, not expanded;
   - **a budget on macro calls** (256) for the whole text. A chain whose innermost macro drops its argument does work that doubles per level and yields one token, so the cap never sees it. The budget refuses it.
   The pinned text makes 64 calls (16 `LOAD32_LE`, 8 `QUARTERROUND` with 4 `ROTL32` each, 8 `STORE32_LE`) and expands to 1194 tokens.

   **Correction of record (2026-11-11).** This section, as written on 2026-11-10 before the code, said ~~a cap on tokens (4096), on each expansion's result and on the whole output~~ and ~~a budget on macro calls (1024)~~. The code has 2048 and 256: the kernel evaluates every refused witness up to its bound, and the smaller bounds are still 1.7 times the pinned text's tokens and 4 times its calls. The cap is checked in three places, not two. An expansion's own result is not checked, because it always ends in an argument or in the output, and both are.

`QUARTERROUND`'s body is `do { … } while(0)`. After expansion the function has eight statements `do { … } while(0);` in its loop. A `do … while(0)` statement is read as its block, once: the condition is the literal `0`, and the subset has no `break` or `continue`.

## 3. Inline helpers

After expansion the text calls three `static inline` functions: `rotl32`, `load32_le` and `store32_le`.

- **Where a call may stand.** As a whole statement, `f(args);`, for a `void` helper, or as the whole right-hand side of an assignment, `x = f(args);`. A call inside a larger expression is refused, and so is a call inside a helper. So a helper cannot call itself, and inlining is one level deep.
- **How it is read** (C11 6.5.2.2p4: arguments are evaluated and assigned to the parameters; then the body runs):
  - a `uint32_t` parameter is a fresh local, assigned the argument once. `store32_le` writes its parameter `w`, and that write does not reach the caller's variable;
  - an `int` parameter must be given a literal, and is that constant. `rotl32`'s `32 - b` is then a constant too;
  - a pointer parameter is a **window** (below);
  - the body's locals are fresh locals;
  - `return e;` must be the last statement, and its value is assigned to the caller's variable.
- **Names.** Names the reading makes contain `#`, which no C identifier can: a helper's local `w` is `f#w`, and an array's words are `a#0`, `a#1`, …. So C's own names, digits included (`x0` to `x15`), are kept as they are.

**Windows.** `load32_le(const uint8_t src[4])` is called as `load32_le(k + 4)`.
- A parameter declared `T p[N]` is a pointer (C11 6.7.6.3p7), and the `4` promises nothing. The reading uses it as the window's length and checks it: the argument must be `a + n` or `a`, for a stated array `a` and a literal `n`, with `n + N` at most `a`'s length.
- Inside the helper, `p[j]` is allowed for a literal `j < N` only, and is byte `n + j` of `a`.
- A window into a `const` array cannot be written. A write through a `const` parameter is refused as well.
- **Refused:** an argument that is not a fixed offset into a stated array (`k + i`, a local pointer, `NULL`), a window past the array's end, an index that is not a literal or is `N` or more.

## 4. Types

W32-01's reading is applied by the front end, which now reads `uint32_t` declarations.

| C | Read as | Condition |
|---|---|---|
| `uint32_t x, y, z;` | locals | several declarators in one declaration |
| a literal, decimal or hexadecimal, below `2^32` | that value | assigned to a `uint32_t`, or a shift amount, or an `int` argument |
| `a[j]` on an array of `unsigned char` or `uint8_t` | a byte, below 256 | — |
| `(uint32_t) e` | `e` | `e` is a byte or a `uint32_t` |
| `(uint8_t) e` | `e & 0xff` | `e` is a `uint32_t` |
| `a + b` | `(a + b) & 0xffffffff` | both `uint32_t` |
| `a << k` | `(a << k) & 0xffffffff` | `a` is `uint32_t`, `k` a constant, `0 ≤ k < 32` |
| `a >> k` | `a >> k` | the same |
| `a ^ b`, `a \| b`, `a & b` | the same | both `uint32_t` |
| `x += e`, `x \|= e`, `x >>= k` | `x = x op e` | as the operator |
| `a[j] = e;` | a byte store | `e` is a byte |

- **Operands of mixed type are refused.** `src[1] << 8` without its cast is `int` arithmetic in C (the byte is promoted), and `<< 24` on it can overflow. The text casts first: `(uint32_t) src[1] << 8` is a cast applied to `src[1]`, then the shift (C11 6.5.4 binds tighter than 6.5.7). The front end reads it that way and refuses the uncast form.
- **A shift by a constant outside 0 to 31 is refused.** `rotl32(x, 0)` would shift right by 32, which is undefined (C11 6.5.7p3). The text calls it with 16, 12, 8 and 7.
- **A local read before it is assigned is refused.** Its value in C is indeterminate. The check is by position: an assignment earlier in the same straight-line text, or before the loop.
- `uint64_t`, `size_t` and the other word types are not read by this front end. `readC` and `readD` still read them, for `crypto_verify_n` and `sodium_add`.

## 5. The entry function

`int crypto_core_hchacha20(unsigned char *out, const unsigned char *in, const unsigned char *k, const unsigned char *c)`:
- the body's statements are declarations, assignments, the `if` on a stated pointer, counted `for` loops, `do … while(0)` blocks, helper calls, and a final `return 0;`;
- `for (i = 0; i < 10; i++)` is read as before (`RC-01-READING` §3): a counted loop, with `i` not written in its body;
- at the end each written array is emitted in parameter order, and the result is 0, as in `RC-02-READING` §6.

**Aliasing.** L's arrays are separate, so the reading assumes `out` does not overlap `in`, `k` or `c` in a way that matters. Here every load is before every store, so an overlap would change nothing in C either. That is a fact about this text, and is not checked.

## 6. What L gets

About 280 commands: 12 loads of 4 bytes each (16 with `c` given), a loop of 10 whose body is 8 quarter rounds of 12 commands, and 8 stores of 4 bytes. Each `+` and `<<` carries its mask.

## 7. What tests it

- **The expansion against clang's.** The pinned text is run through `clang -E`, and its tokens are compared with the pass's, one for one.
- **The program against libsodium's own vectors.** The L program, run by the source semantics, gives the outputs of the ten HChaCha20 vectors of the release's `test/default/xchacha20.c` (lines 21 to 30), which that test runs with `c = NULL`. The XChaCha draft's example (§2.2.1) is `RC-03`'s to add, from the draft's text.
- **The program against clang**, on many inputs, compiled with and without `-DNATIVE_LITTLE_ENDIAN`. That, on the image and under QEMU, is `RC-03`'s acceptance; `CPP-01` runs it at the source level only if it is cheap.
- **Refusals**, each a theorem: a macro that names itself, two that name each other, a chain past the token cap, a chain past the call budget (each with the next smaller chain accepted), a wrong number of arguments, an `#ifdef` in the text, a pointer with no statement, an `if` on anything else, a helper called with `k + i`, a window past the end, an uncast byte shift, a shift by 32, a read before assignment.
- **Mutants** of the new rules in `cfront_mut.py`, each killed by a witness.

**What they gave (2026-11-18).** `test/hchacha_diff.py` (receipt `cpp01-hchacha-diff4`): 0 of 19 checks failed. The expansion equals
`clang -E` token for token; L gives the ten vectors; L equals clang in four builds on 322 random runs of HChaCha20 under the two
statements of `c`, and on 200 of `mini`; each vacuity check fires. The mutants are in `research/2026-11/cfront32_mut.py`, not
`cfront_mut.py` (the plan's correction of 2026-11-14): 99, of which 97 are killed and 2 are listed as equivalent with their reasons
(`cpp01-mutants3`). The first whole run left 28 alive; what they showed and the witnesses added for them are in `backlog/CPP-01.md`.

## 8. What the code settled (2026-11-11)

Written after `Slice2/CPre.lean` and `Slice2/C32.lean`. Each line is a rule the sections above left open or stated loosely. Each has a refused witness beside an accepted one in `Slice2/C32Wit.lean`, on a small text (`mini`) that has every construct of the pinned one.

**The lexer.**
- `/` is refused, so the text has no comments and no division. The lines read have none. Quotes, `.`, `?`, `:`, `%`, `!`, `~` and `>` alone are refused too.
- A decimal literal with a leading zero is refused: C reads it as octal. `0` alone is read.
- A literal may end in `U`. No other suffix is read.

**The parser.**
- `NULL` is read as a reserved word that means the null pointer constant, in `p == NULL` only. `p == 0` is refused. C's `NULL` is a macro from a header this reading does not read.
- `uint8_t` and `unsigned char` are read as one type.
- `const` on a `uint32_t` or `int` parameter is dropped (`rotl32(const uint32_t x, const int b)`). A `const` local is refused. A cast names a base type only, `(uint32_t)` or `(uint8_t)`, and applies to a primary.
- Declarations stand at the top of a function's body. A declaration inside a block is refused.
- A name is declared once in a function, and is not one of the parser's reserved words. Two functions of one name are refused.
- A loop is `for (i = 0; i < N; i++)` exactly: the same name three times, from 0, by `<`, with `N` a literal below `2^31`. `do { … } while (0);` needs the literal `0`.

**The reader.**
- **The branch the statement does not select is parsed and not read.** So an error the reader would find there is not found: with `c` stated an array, a literal of `2^32` in the `NULL` branch is accepted (`literal_bound`). The parser's rules hold in both branches.
- A window into a pointer stated `NULL` is refused.
- One array read per expression: `a[0] | a[1]` is refused, and the text has one read per statement. Each read goes through the one temporary `#t`.
- A `uint32_t` and a literal are operands of mixed kinds for `+`, `^`, `|` and `&`, and are refused: `x += 1` is not read. A literal is read where it is assigned to a `uint32_t`, as a shift amount, as an index, as a loop bound and as an `int` argument.
- An `int` argument is a constant below `2^31`. `32 - b` is then computed by the reader, and a shift whose amount is not in 0 to 31 after that is refused: `rot(x, 0)` shifts right by 32, and `rot(x, 32)` left by 32.
- A byte store needs a byte: `q[0] = w` with `w` a `uint32_t` is refused, and `q[0] = (uint8_t) w` is read as `w & 255`.
- The loop index is not an L variable. It must be an `int` local, and it cannot be read or written in the body. The loop's counter is `#c`, and there is one, so a loop inside a loop is refused. A helper may hold a loop, and is then refused where it is called inside a loop.
- A `uint32_t` local is read only after an assignment earlier in the straight-line text. An assignment inside a loop counts inside that loop, after it in the body, and does not count after the loop.
- A helper that returns `uint32_t` must end in `return e;` and be called as `x = f(…);`. A `void` helper is called as `f(…);`. The entry is `int` and must end `return 0;`.
- The statements are given in parameter order, one per parameter, by name, and every parameter of the entry is a pointer. A missing one, an extra one, one out of order, and a length that is not 8, 16, 32 or 64 are each refused.

**Where a text stops** is a function, `C32.stage`: the macro pass, the parser, the reader, or accepted. Each refusal theorem names the stage.

**Names the reading makes.** `f#x` for helper `f`'s parameter or local `x` (`load32_le#w`, `store32_le#w`, `rotl32#x`); `a#0`, `a#1`, … for the words of array `a`; `#t` for the byte just loaded; `#c` for a loop's counter. C's names are kept: `x0` to `x15`.

**What L gets.** With `c == NULL`: 10 inputs (the words of `out`, `in`, `k`) and 276 commands, of which 179 stand outside the loop and 97 in its body. With `c` an array of 16: 12 inputs and 308 commands, 211 outside the loop and the same 97 in it. A command here is a leaf of the tree, every constructor but `seq`, with a loop or an `if` counted once and its body's commands apart; counted by `#eval` on the built library, 2026-11-14.

*Correction of record (2026-11-14).* From 2026-11-11 to 2026-11-14 this line said ~~276 commands outside the loop's own~~ and ~~12 inputs and 308~~. 276 and 308 are the totals: the count included the loop's body. The inputs were right.

## 9. Not claimed

- That this is the C preprocessor: it is four `#define` lines, checked against `clang -E` on this text.
- That the `memcpy` bodies are read. They are not.
- Anything about `c` other than the two statements.
- That the lengths are right at a call. They are the header's names for them.
