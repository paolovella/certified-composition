#!/usr/bin/env python3
"""CPP-01 step 5: hand-written mutants of the second front end's rules, the macro pass (`CPre`) and the parser and reader (`C32`).

A mutant is killed when the witnesses fail to build against it. The witnesses are `C32Wit.lean` and `HChaCha.lean`, so one file holds
the four modules' bodies, `CPre`, `C32`, `C32Wit` and `HChaCha`, with one of the first two mutated.

Usage, from l-core/ after `lake build`:
    python3 ../research/2026-11/cfront32_mut.py <scratch directory> [jobs] [name substring]

Vacuity: the unmutated file must build clean first, or every mutant would count as killed for nothing. A mutant whose build does not
end within the time limit is reported as `TIMEOUT`, and is not counted as killed. `EXPECTED` marks the mutants listed below as
equivalent, each with its reason; any other survivor, or a timeout, makes the exit status 1.
"""
import os, signal, subprocess, sys
from concurrent.futures import ThreadPoolExecutor

MODS = ['CPre', 'C32', 'C32Wit', 'HChaCha']
SRC = {m: open(f'LCore/Slice2/{m}.lean').read() for m in MODS}
HEAD = 'import LCore.Slice2.CFront\nimport LCore.Slice2.CSrcH\nimport LCore.Slice2.CTOut\n\n'
LIMIT = 1200

def body(m, text):
    return 'namespace LCore.Slice2.' + m + '\n' + text.split('\nnamespace LCore.Slice2.' + m + '\n', 1)[1]

def combined(mod=None, text=None):
    return HEAD + '\n'.join(body(m, text if m == mod else SRC[m]) for m in MODS)

# (module, name, old, new). Each `old` occurs exactly once in its module.
M = [
 # The lexer.
 ('CPre', 'uppercase hex digits are not hex', ' || (65 ≤ c && c ≤ 70)', ''),
 ('CPre', 'an uppercase hex digit is off by one', 'else d - 55))', 'else d - 54))'),
 ('CPre', 'a lowercase hex digit is off by one', 'else if 97 ≤ d then d - 87', 'else if 97 ≤ d then d - 86'),
 ('CPre', '`0X` is not read', ' || r.head? == some 88)', ')'),
 ('CPre', '`0x` with no digit is read', 'if (spanW isHex r.tail).1.isEmpty || startsIdc', 'if startsIdc'),
 ('CPre', 'a letter after a hex literal is read', ' || startsIdc (dropU (spanW isHex r.tail).2) then none', ' then none'),
 ('CPre', 'a letter after a decimal literal is read', ' || startsIdc (dropU (spanW isDigit (c :: r)).2) then none', ' then none'),
 ('CPre', 'a leading zero is read', '(c == 48 && (spanW isDigit (c :: r)).1.length != 1) || ', ''),
 ('CPre', '`>>=` is not lexed', 'if c == 62 && d == 62 && e == 61 then (lexF f r\'\').map (Tok.sym .shrEq :: ·)\n        else ', ''),
 ('CPre', '`|=` is not lexed', 'if c == 124 && d == 61 then some .orEq else ', ''),
 ('CPre', '`++` is not lexed', 'if c == 43 && d == 43 then some .inc else ', ''),
 ('CPre', '`<<` is not lexed', 'else if c == 60 && d == 60 then some .shl\n', ''),
 ('CPre', '`==` is not lexed', 'else if c == 61 && d == 61 then some .eqEq else none', 'else none'),
 # Lines and directives.
 ('CPre', 'a backslash is removed before anything', 'if c == 92 && r.head? == some 10 then', 'if c == 92 then'),
 ('CPre', 'lines are not joined', '(run ((linesF (join cs) []).length + 1) [] BUDGET (linesF (join cs) []))',
  '(run ((linesF cs []).length + 1) [] BUDGET (linesF cs []))'),
 ('CPre', 'a directive starts in the first column only', 'def isDirective (l : List Nat) : Bool := (dropSp l).head? == some 35',
  'def isDirective (l : List Nat) : Bool := l.head? == some 35'),
 ('CPre', 'any directive name reads as `define`', '(spanW isIdc (dropSp r)).1 != kDefine', 'false'),
 ('CPre', 'no blank is needed after `define`', 'if !(s == 32 || s == 9) || !startsAlpha (dropSp r2) then none', 'if !startsAlpha (dropSp r2) then none'),
 ('CPre', 'a blank before the definition\'s `(` is read', '            if o != 40 then none\n            else (lex r3)',
  '            if o != 40 && o != 32 then none\n            else (lex (if o == 32 then r3.drop 1 else r3))'),
 ('CPre', 'a definition may have no parameter', '  | .id x :: .sym .rp :: r => some ([x], r)', '  | .sym .rp :: r => some ([], r)\n  | .id x :: .sym .rp :: r => some ([x], r)'),
 ('CPre', 'parameters need not be distinct', 'if !distinct q.1 || hasHash q.2 then none', 'if hasHash q.2 then none'),
 ('CPre', '`#` may stand in a body', 'if !distinct q.1 || hasHash q.2 then none', 'if !distinct q.1 then none'),
 # Expansion.
 ('CPre', 'a macro\'s name may stand without `(`', '      | _, _ => none\n  | f + 1, tab, act, b, t :: r =>',
  '      | _, _ => (expand f tab act b r).map fun q => (.id x :: q.1, q.2)\n  | f + 1, tab, act, b, t :: r =>'),
 ('CPre', 'a macro being expanded may be called', 'if act.contains x then none\n        else ', ''),
 ('CPre', 'arguments are expanded with the macro active', '(expandAll f tab act b\' q.1)', '(expandAll f tab (x :: act) b\' q.1)'),
 ('CPre', 'a call is not counted', '(expandAll f tab act b\' q.1)', '(expandAll f tab act (b\' + 1) q.1)'),
 ('CPre', 'the argument count is not checked', 'if q.1.length != m.params.length || q.1.any List.isEmpty then none', 'if q.1.any List.isEmpty then none'),
 ('CPre', 'an empty argument is read', 'if q.1.length != m.params.length || q.1.any List.isEmpty then none', 'if q.1.length != m.params.length then none'),
 ('CPre', 'a comma inside parentheses splits', '  | 0, cur, .sym .comma :: r =>', '  | _, cur, .sym .comma :: r =>'),
 ('CPre', 'a parameter is not replaced', '    | some a => a ++ subst ps as r', '    | some a => .id x :: subst ps as r'),
 ('CPre', 'a substituted body is not capped', 'if CAP < (subst m.params as.1 m.body).length then none\n            else ', ''),
 ('CPre', 'a substituted body of 2048 tokens is refused', 'if CAP < (subst m.params as.1 m.body).length then none',
  'if CAP ≤ (subst m.params as.1 m.body).length then none'),
 ('CPre', 'an argument is not capped', 'if CAP < ea.1.length then none\n      else ', ''),
 ('CPre', 'an argument of 2048 tokens is refused', 'if CAP < ea.1.length then none', 'if CAP ≤ ea.1.length then none'),
 ('CPre', 'the output is not capped', 'if CAP < o.1.length || !clean', 'if !clean'),
 ('CPre', 'an output of 2048 tokens is refused', 'if CAP < o.1.length || !clean', 'if CAP ≤ o.1.length || !clean'),
 ('CPre', 'the budget is 255', 'def BUDGET : Nat := 256', 'def BUDGET : Nat := 255'),
 ('CPre', 'the budget is 257', 'def BUDGET : Nat := 256', 'def BUDGET : Nat := 257'),
 # The pass.
 ('CPre', 'a macro may be defined twice', 'if (findMac tab m.name).isSome then none\n            else ', ''),
 ('CPre', '`#` may be left in the text', '  | .sym .hash :: _ => false\n  | .id x :: r => (findMac', '  | .id x :: r => (findMac'),
 ('CPre', 'a macro\'s name may be left in the text', '  | .id x :: r => (findMac tab x).isNone && clean tab r', '  | .id x :: r => clean tab r'),
 # The parser.
 ('C32', 'a reserved word may be a name', 'def reserved (x : List Nat) : Bool :=\n',
  'def reserved (_ : List Nat) : Bool := false\ndef reserved\' (x : List Nat) : Bool :=\n'),
 ('C32', '`|` binds tighter than `^`', '  | .sym .bar => if lvl == 0 then some .or else none\n  | .sym .caret => if lvl == 1 then some .xor else none',
  '  | .sym .bar => if lvl == 1 then some .or else none\n  | .sym .caret => if lvl == 0 then some .xor else none'),
 ('C32', '`^` binds tighter than `&`', '  | .sym .caret => if lvl == 1 then some .xor else none\n  | .sym .amp => if lvl == 2 then some .and else none',
  '  | .sym .caret => if lvl == 2 then some .xor else none\n  | .sym .amp => if lvl == 1 then some .and else none'),
 ('C32', '`|` binds tighter than `<<`', '  | .sym .bar => if lvl == 0 then some .or else none', '  | .sym .bar => if lvl == 4 then some .or else none'),
 ('C32', '`+` binds looser than `<<`', '  | .sym .plus => if lvl == 4 then some .add else none', '  | .sym .plus => if lvl == 2 then some .add else none'),
 ('C32', '`-` binds looser than `>>`', '  | .sym .minus => if lvl == 4 then some .sub else none', '  | .sym .minus => if lvl == 2 then some .sub else none'),
 ('C32', '`-` reads as `+`', '  | .sym .minus => if lvl == 4 then some .sub else none', '  | .sym .minus => if lvl == 4 then some .add else none'),
 ('C32', '`>>` reads as `<<`', '  | .sym .shr => if lvl == 3 then some .shr else none', '  | .sym .shr => if lvl == 3 then some .shl else none'),
 ('C32', 'a chain associates to the right', '    | some o => (pE f (lvl + 1) r).bind fun q => pL f lvl (.bin o a q.1) q.2',
  '    | some o => (pE f lvl r).bind fun q => some (.bin o a q.1, q.2)'),
 ('C32', 'a cast may name a qualified type', '    match pBase r with\n    | some (t, .sym .rp :: r\') =>',
  '    match (pQual r).map (fun q => (q.2.1, q.2.2)) with\n    | some (t, .sym .rp :: r\') =>'),
 ('C32', 'a local may be `const`', '    else match pBase (.id w :: r) with', '    else match (pQual (.id w :: r)).map (fun q => (q.2.1, q.2.2)) with'),
 ('C32', 'an `if` may compare with any name', 'if nl != kNULL then none', 'if false then none'),
 ('C32', '`else` is not checked', 'if e != kElse then none', 'if false then none'),
 ('C32', '`do … while (1)` is read', 'if wh == kWhile && z == 0 then', 'if wh == kWhile then'),
 ('C32', '`while` is not checked', 'if wh == kWhile && z == 0 then', 'if z == 0 then'),
 ('C32', 'parameters need not be distinct', 'if !distinct (q.1.map (·.name)) then none', 'if false then none'),
 ('C32', 'a helper need not be `static`', 'if s == kStatic && i == kInline && t == kU32 then', 'if i == kInline && t == kU32 then'),
 ('C32', 'the entry need not return `int`', '  | .id t :: .id nm :: .sym .lp :: r => if t == kInt then pRest f .entry nm r else none',
  '  | .id _ :: .id nm :: .sym .lp :: r => pRest f .entry nm r'),
 ('C32', 'two functions may share a name', 'if distinct (fs.map (·.name)) then some fs else none', 'some fs'),
 # Values.
 ('C32', '`+` is not masked', '| .add, .u32 a, .u32 b => some (.u32 (.bin .and (.add a b) M32))', '| .add, .u32 a, .u32 b => some (.u32 (.add a b))'),
 ('C32', '`<<` is not masked', 'if n < 32 then some (.u32 (.bin .and (.shl a n) M32))', 'if n < 32 then some (.u32 (.shl a n))'),
 ('C32', '`<<` may shift by 32', 'if n < 32 then some (.u32 (.bin .and (.shl a n) M32))', 'if n ≤ 32 then some (.u32 (.bin .and (.shl a n) M32))'),
 ('C32', '`>>` may shift by 32', 'if n < 32 then some (.u32 (.shr a n))', 'if n ≤ 32 then some (.u32 (.shr a n))'),
 ('C32', 'constants subtract below zero', '| .sub, .k a, .k b => if b ≤ a then', '| .sub, .k a, .k b => if true then'),
 ('C32', '`(uint8_t)` keeps the whole word', '| .u8, .u32 a => some (.u8 (.bin .and a (lit 255)))', '| .u8, .u32 a => some (.u8 a)'),
 ('C32', 'a byte is assigned without its cast', '  | .u8 _ => none\n', '  | .u8 e => some e\n'),
 ('C32', 'a literal of 2^32 or more is read', '  | .k n => if n < 2 ^ 32 then some (lit n) else none', '  | .k n => some (lit n)'),
 # Reading.
 ('C32', 'a local may be read before it is assigned', 'if asgd.contains nm then some', 'if true then some'),
 ('C32', 'two array reads in one expression', 'if !qa.1.isEmpty && !qb.1.isEmpty then none else ', ''),
 ('C32', 'a read may pass its window', 'if j < n then some ([.loadB', 'if true then some ([.loadB'),
 ('C32', 'a window argument may pass its array', 'if m ≤ n then some (base, len, off + m, n - m, wr)', 'if true then some (base, len, off + m, n - m, wr)'),
 ('C32', 'a window may be shorter than its parameter', 'if N ≤ w.2.2.2.1 && (cst || w.2.2.2.2) then', 'if (cst || w.2.2.2.2) then'),
 ('C32', 'a `const` array may be passed as writable', 'if N ≤ w.2.2.2.1 && (cst || w.2.2.2.2) then', 'if N ≤ w.2.2.2.1 then'),
 ('C32', 'an `int` argument of 2^31 or more is read', 'if n < 2 ^ 31 then some (r.1, (p.name, .k n)', 'if true then some (r.1, (p.name, .k n)'),
 ('C32', 'a call may have more arguments than parameters', '  | _, _ => none\n\n/-- Declared names', '  | _, _ => some ([], [], [])\n\n/-- Declared names'),
 ('C32', 'a declaration may stand in a block', '.decl t xs => if !cx.top then none else ', '.decl t xs => '),
 ('C32', 'a name may be declared twice', '    if (look env x).isSome then none\n    else match t with', '    match t with'),
 ('C32', 'a store may pass its window', '      if j < n then\n        match rdE env as e with', '      if true then\n        match rdE env as e with'),
 ('C32', 'a `const` window may be written', '    | some (.win base len off n true) =>\n      if j < n then', '    | some (.win base len off n _) =>\n      if j < n then'),
 ('C32', 'a `uint32_t` may be stored', '        | some (cs, .u8 v) => some (cs ++ [.storeB (words base len) (lit (off + j)) v], env, as)',
  '        | some (cs, .u8 v) => some (cs ++ [.storeB (words base len) (lit (off + j)) v], env, as)\n        | some (cs, .u32 v) => some (cs ++ [.storeB (words base len) (lit (off + j)) v], env, as)'),
 ('C32', 'a `uint32_t` helper may call', '(rdSs f ⟨[], G.name ++ [35], true, cx.inLoop⟩ b.2.1 b.2.2 G.body.dropLast)', '(rdSs f ⟨cx.fs, G.name ++ [35], true, cx.inLoop⟩ b.2.1 b.2.2 G.body.dropLast)'),
 ('C32', 'a `void` helper may call', '(rdSs f ⟨[], G.name ++ [35], true, cx.inLoop⟩ b.2.1 b.2.2 G.body).map', '(rdSs f ⟨cx.fs, G.name ++ [35], true, cx.inLoop⟩ b.2.1 b.2.2 G.body).map'),
 ('C32', 'a `void` helper forgets the loop it is called in', '(rdSs f ⟨[], G.name ++ [35], true, cx.inLoop⟩ b.2.1 b.2.2 G.body).map', '(rdSs f ⟨[], G.name ++ [35], true, false⟩ b.2.1 b.2.2 G.body).map'),
 ('C32', 'a `void` helper may give a value', '        | .helperVoid, none, _ =>', '        | .helperVoid, _, _ =>'),
 ('C32', 'an `if` may test any name that is not `NULL`', '    | some (.win _ _ _ _ _) => (rdSs f { cx with top := false } env as b)', '    | some _ => (rdSs f { cx with top := false } env as b)'),
 ('C32', 'a loop may start anywhere', 'if k != 0 || i2 != i', 'if i2 != i'),
 ('C32', 'a loop\'s test may name another variable', 'if k != 0 || i2 != i || i3 != i', 'if k != 0 || i3 != i'),
 ('C32', 'a loop\'s update may name another variable', 'i2 != i || i3 != i || cx.inLoop', 'i2 != i || cx.inLoop'),
 ('C32', 'a loop may stand in a loop', 'i3 != i || cx.inLoop || !(n < 2 ^ 31)', 'i3 != i || !(n < 2 ^ 31)'),
 ('C32', 'a loop\'s bound may be 2^31 or more', ' || !(n < 2 ^ 31) then none', ' then none'),
 ('C32', 'a loop index need not be an `int` local', '      | some .idx =>\n        (rdSs f { cx with top := false, inLoop := true }', '      | some _ =>\n        (rdSs f { cx with top := false, inLoop := true }'),
 ('C32', 'assignments in a loop count after it', '.map fun r => ([For.forN C (lit n) (seqAll r.1)], env, as)', '.map fun r => ([For.forN C (lit n) (seqAll r.1)], env, r.2.2)'),
 # The entry.
 ('C32', 'statements may be in another order', '    if x != p.name then none', '    if false then none'),
 ('C32', 'any stated length is read', 'if n == 8 || n == 16 || n == 32 || n == 64 then', 'if true then'),
 ('C32', 'a statement may be missing or extra', '  | _, _ => none\n\n/-- The input words', '  | _, _ => some []\n\n/-- The input words'),
 ('C32', 'a `const` pointer is writable', '.win p.name n 0 n (!cst)', '.win p.name n 0 n true'),
 ('C32', 'a `const` array is emitted', '  | (_, .win base len _ _ true) :: e => .emitB', '  | (_, .win base len _ _ _) :: e => .emitB'),
 ('C32', 'the entry may return anything', '        if z != 0 then none', '        if false then none'),
]

# Equivalent mutants: the text they would accept is refused elsewhere, so no witness can kill them. Each reason is checked by reading
# the code, not by a theorem.
EXPECTED = {
 'a macro being expanded may be called':
   'without the check, a recursive macro expands until the call budget runs out, and is refused there',
 'a macro\'s name may stand without `(`':
   'the name is then left in the output, and `clean` refuses a macro\'s name at the end',
}

def run(path):
    p = subprocess.Popen(['lake', 'env', 'lean', '-D', 'autoImplicit=false', path], stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                         text=True, start_new_session=True)
    try:
        out, _ = p.communicate(timeout=LIMIT)
    except subprocess.TimeoutExpired:
        os.killpg(p.pid, signal.SIGKILL)
        p.communicate()
        return None
    return [l for l in out.splitlines() if 'error' in l]

def one(k, mut):
    mod, name, old, new = mut
    path = f'{sys.argv[1]}/Mut{k}.lean'
    open(path, 'w').write(combined(mod, SRC[mod].replace(old, new)))
    errs = run(path)
    os.remove(path)
    if errs is None:
        return 'TIMEOUT ', mod, name, 'no end within %d s' % LIMIT
    if errs:
        return 'killed  ', mod, name, errs[0][errs[0].find('error'):][:100]
    return ('EXPECTED' if name in EXPECTED else 'SURVIVED'), mod, name, EXPECTED.get(name, '')

def main():
    jobs = int(sys.argv[2]) if len(sys.argv) > 2 else 4
    pick = sys.argv[3] if len(sys.argv) > 3 else ''
    for mod, name, old, new in M:
        assert SRC[mod].count(old) == 1, (mod, name, SRC[mod].count(old))
        assert old != new, name
    assert all(n in [m[1] for m in M] for n in EXPECTED)
    p0 = sys.argv[1] + '/Mut.lean'
    open(p0, 'w').write(combined())
    base = run(p0)
    print('baseline:', 'builds' if base == [] else ('TIMEOUT' if base is None else 'FAILS: ' + base[0][:200]), flush=True)
    if base != []:
        return 2
    todo = [m for m in M if pick in m[1]]
    bad = 0
    with ThreadPoolExecutor(jobs) as ex:
        for r in ex.map(lambda km: one(*km), enumerate(todo)):
            print(r[0], r[1], '|', r[2], '|', r[3], flush=True)
            bad += r[0] in ('SURVIVED', 'TIMEOUT ')
    print(f'mutants: {len(todo)}; survivors or timeouts outside the expected list: {bad}', flush=True)
    return 1 if bad else 0

sys.exit(main())
