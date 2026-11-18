---
id: OCT-01
title: "The first C front end reads a leading-zero literal as decimal, where C reads it as octal"
ring: 1
tier: G-X
deps: []
closes: ['CPP-01 finding of 2026-11-14: `CFront.lex` reads `010` as 10']
acceptance: CFront's lexer refuses a decimal literal with a leading zero, as CPre's does; `0` alone is still read; a witness of each beside the existing literal witnesses; every existing text and image unchanged; a mutant that drops the check is killed; RC-01-READING states the rule
kill: if an existing text the first front end reads needs such a literal, stop and report, since the fix would then change a stated program
status: planned
---

## Finding

Found on 2026-11-14 while writing `CPP-01`'s mutants. `CFront.lexF` reads a run of digits with `CFront.digits`, in base 10, and has no
check for a leading zero, so `010` lexes as `Tok.num 10`. C11 6.4.4.1 reads it as octal, 8. Checked by `#eval` on the built library:
`CFront.lex` of `010` is `[num 10]`, and of `0` is `[num 0]`.

No text the first front end reads has such a literal: a scan of the 29 texts in `CSrc.lean` for a digit run that starts with `0` and has
another digit found none. So no program stated in `Add.lean`, `Verify.lean` or their witnesses is affected. What is wrong is the reading
of C on such a text: a text with `010` would be read and compiled with the wrong value, with no refusal.

The second front end (`CPre.lexNum`, `CPP-01`) refuses it, with the witness `lexer_refuses` (`lOctalC`).

## Plan

1. In `CFront.lexF`, refuse a digit run of length above one that starts with `0`, the same check as `CPre.lexNum`'s.
2. A witness in `CFront`'s witnesses: `010` refused, `0` and `10` read; generated texts in `test/cfront_gen.py` if a text is needed.
3. `lake build`: every existing theorem unchanged, every image unchanged.
4. A mutant in `research/2026-11/cfront_mut.py` that drops the check; it must be killed.
5. A sentence in `RC-01-READING.md`, as a correction of record: until this item, the reading did not say how a leading zero was read,
   and the code read it as decimal.

## Log
