/-
  CPP-01: the second C front end. `uint32_t` code with macros, `static inline` helpers and a branch on a stated pointer, read into L by
  functions the kernel evaluates. `CPP-01-READING` §3 to §5, as code; the macro pass before it is `CPre` (§2).

  Like `CFront`, it is a **trust assumption**, believed only by testing against clang, and it says no rather than guess: every stage
  returns `none` outside the subset. It is **not a C compiler and not a C type checker**: the text is assumed to be C that compiles. What
  it checks is what the reading needs.

  1. `parse`: the macro pass, then a recursive-descent parser into a small tree.
     - Functions: `static inline uint32_t f(…)`, `static inline void f(…)` (the helpers) and `int f(…)` (an entry).
     - Parameters: `[const] uint32_t x`, `[const] int b`, `[const] T *p` and `[const] T p[N]`, with `T` one of `unsigned char`, `uint8_t`.
       The two are read as one type. `const` on a `uint32_t` or an `int` is dropped.
     - Statements: `T x, y;`, `T x = e;`, `x = e;`, `x |= e;`, `x += e;`, `x >>= e;` (each `x = x op e`), `a[e] = e;`, `x = f(args);`,
       `f(args);`, `if (p == NULL) {…} else {…}`, `for (i = 0; i < N; i++) {…}`, `do {…} while (0);`, `return e;`.
     - Expressions: `| ^ & >> << + -` with C's precedence, literals, names, `a[e]`, parentheses, and a cast `(uint32_t)` or `(uint8_t)`
       applied to a primary. **No call inside an expression.**
  2. `read`: an entry function, with a statement for each pointer parameter (`none` for `NULL`, or a length), to an L program.
     - **Values** (`V`): a `uint32_t` is a word whose top 32 bits are zero (`W32-01-READING`), a byte is a word below 256, and a literal
       is a constant. `+` and `<<` are masked. Operands of mixed kinds are refused, so a byte must be cast before it is shifted.
     - **Windows**: a `T p[N]` parameter given `a` or `a + n` is bytes `n` to `n + N - 1` of the stated array `a`, checked to lie inside
       it. `p[j]` needs a literal `j < N`. A window into a `const` array, or through a `const` parameter, cannot be written.
     - **Calls** are read by substitution, one level deep: a helper is read with no helpers in scope, so a call inside one is refused.
       A `uint32_t` parameter is a fresh local assigned once, an `int` parameter must be given a constant, and `return e;` must be the
       helper's last statement.
     - **`if (p == NULL)`** reads the branch `p`'s statement selects, and not the other.
     - **`for`** is `forN`. The index must be an `int` local and cannot be read or written. A loop inside a loop is refused.
     - **A `uint32_t` local is read only after an assignment** earlier in the straight-line text. Assignments inside a loop do not count
       after it.
     - Declarations stand at the top of a function's body, not inside a block, and a name is declared once.
     - At the end each written array is emitted, in parameter order, and the result is 0.
  3. **Names.** A C local of the entry keeps its name. Every name the reading makes contains `#`, which no C identifier does: `f#x` for
     helper `f`'s `x`, `a#0 a#1 …` for an array's words, `#t` for the byte just loaded and `#c` for the loop counter.
-/
import LCore.Slice2.CPre

namespace LCore.Slice2.C32

open Slice (W64 Expr Op)
open Ops (lit)
open CFront (COp kw str seqAll kConst kStatic kInline kUnsigned kChar kInt kReturn kFor kVoid)
open CPre (P Tok distinct)

/-! ## Keywords -/

def kU32 := kw ['u','i','n','t','3','2','_','t']
def kU8 := kw ['u','i','n','t','8','_','t']
def kIf := kw ['i','f']
def kElse := kw ['e','l','s','e']
def kDo := kw ['d','o']
def kWhile := kw ['w','h','i','l','e']
def kNULL := kw ['N','U','L','L']

/-- The words this parser gives a meaning to. None of them can be the name of a variable, a parameter or a function. -/
def reserved (x : List Nat) : Bool :=
  [kConst, kStatic, kInline, kUnsigned, kChar, kInt, kReturn, kFor, kVoid, kU32, kU8, kIf, kElse, kDo, kWhile, kNULL].contains x

/-! ## The syntax tree -/

inductive Ty where
  | u32 | u8 | int
  /-- A pointer to bytes, and whether what it points to is `const`. -/
  | bytes : Bool → Ty
  deriving DecidableEq

structure Param where
  ty   : Ty
  name : List Nat
  /-- The `N` of `T p[N]`. -/
  win  : Option Nat

inductive CE where
  | num  : Nat → CE
  | var  : List Nat → CE
  | idx  : List Nat → CE → CE
  | bin  : COp → CE → CE → CE
  | cast : Ty → CE → CE

inductive CS where
  | decl   : Ty → List (List Nat) → CS
  | declI  : Ty → List Nat → CE → CS
  | asg    : List Nat → CE → CS
  | store  : List Nat → CE → CE → CS
  /-- `x = f(args);` or `f(args);`. -/
  | call   : Option (List Nat) → List Nat → List CE → CS
  /-- `if (p == NULL) { a } else { b }`. -/
  | ifNull : List Nat → List CS → List CS → CS
  /-- `for (i = k; i2 < n; i3++) { body }`. -/
  | forN   : List Nat → Nat → List Nat → Nat → List Nat → List CS → CS
  /-- `do { body } while (0);`. -/
  | doOnce : List CS → CS
  | ret    : CE → CS

inductive Kind where
  | helper32 | helperVoid | entry
  deriving DecidableEq

structure CFun where
  kind   : Kind
  name   : List Nat
  params : List Param
  body   : List CS

/-! ## The parser -/

/-- `uint32_t`, `uint8_t`, `int` or `unsigned char`. -/
def pBase : List Tok → Option (Ty × List Tok)
  | .id a :: r =>
    if a == kU32 then some (.u32, r) else if a == kU8 then some (.u8, r) else if a == kInt then some (.int, r)
    else if a == kUnsigned then
      match r with
      | .id b :: r' => if b == kChar then some (.u8, r') else none
      | _ => none
    else none
  | _ => none

/-- A base type with an optional `const` before it. -/
def pQual : List Tok → Option (Bool × Ty × List Tok)
  | .id a :: r => if a == kConst then (pBase r).map fun q => (true, q.1, q.2) else (pBase (.id a :: r)).map fun q => (false, q.1, q.2)
  | _ => none

/-- C's binary operators by level, loosest first: `|`, `^`, `&`, `>> <<`, `+ -`. -/
def opAt (lvl : Nat) (t : Tok) : Option COp :=
  match t with
  | .sym .bar => if lvl == 0 then some .or else none
  | .sym .caret => if lvl == 1 then some .xor else none
  | .sym .amp => if lvl == 2 then some .and else none
  | .sym .shr => if lvl == 3 then some .shr else none
  | .sym .shl => if lvl == 3 then some .shl else none
  | .sym .plus => if lvl == 4 then some .add else none
  | .sym .minus => if lvl == 4 then some .sub else none
  | _ => none

def closing (p : P) : List Tok → Option (List Tok)
  | .sym q :: r => if q == p then some r else none
  | _ => none

mutual
/-- An expression at level `lvl`; level 5 is a primary. -/
def pE : Nat → Nat → List Tok → Option (CE × List Tok)
  | 0, _, _ => none
  | f + 1, lvl, ts =>
    if lvl < 5 then (pE f (lvl + 1) ts).bind fun q => pL f lvl q.1 q.2 else pP f ts
/-- The rest of a left-associative chain at level `lvl`. -/
def pL : Nat → Nat → CE → List Tok → Option (CE × List Tok)
  | 0, _, _, _ => none
  | _ + 1, _, a, [] => some (a, [])
  | f + 1, lvl, a, t :: r =>
    match opAt lvl t with
    | some o => (pE f (lvl + 1) r).bind fun q => pL f lvl (.bin o a q.1) q.2
    | none => some (a, t :: r)
/-- A primary: a literal, a name, `a[e]`, `(e)`, or a cast applied to a primary. A name followed by `(` is left for the caller, which
    refuses it: there is no call here. -/
def pP : Nat → List Tok → Option (CE × List Tok)
  | 0, _ => none
  | _ + 1, .num k :: r => some (.num k, r)
  | f + 1, .id x :: .sym .lb :: r =>
    if reserved x then none else (pE f 0 r).bind fun q => (closing .rb q.2).map fun r' => (.idx x q.1, r')
  | _ + 1, .id x :: r => if reserved x then none else some (.var x, r)
  | f + 1, .sym .lp :: r =>
    match pBase r with
    | some (t, .sym .rp :: r') => (pP f r').map fun q => (.cast t q.1, q.2)
    | some _ => none
    | none => (pE f 0 r).bind fun q => (closing .rp q.2).map fun r' => (q.1, r')
  | _, _ => none
end

/-- A call's arguments, at least one, from just after its `(`. -/
def pArgs : Nat → List Tok → Option (List CE × List Tok)
  | 0, _ => none
  | f + 1, ts =>
    (pE f 0 ts).bind fun q =>
      match q.2 with
      | .sym .comma :: r => (pArgs f r).map fun q' => (q.1 :: q'.1, q'.2)
      | .sym .rp :: r => some ([q.1], r)
      | _ => none

/-- The names of a declaration, `x, y, z;`. -/
def pNames : List Tok → Option (List (List Nat) × List Tok)
  | .id x :: .sym .semi :: r => if reserved x then none else some ([x], r)
  | .id x :: .sym .comma :: r => if reserved x then none else (pNames r).map fun q => (x :: q.1, q.2)
  | _ => none

mutual
def pS : Nat → List Tok → Option (CS × List Tok)
  | 0, _ => none
  | f + 1, .id w :: r =>
    if w == kReturn then
      (pE f 0 r).bind fun q => (closing .semi q.2).map fun r' => (.ret q.1, r')
    else if w == kFor then
      match r with
      | .sym .lp :: .id i :: .sym .eq :: .num k :: .sym .semi :: .id i2 :: .sym .lt :: .num n :: .sym .semi :: .id i3 :: .sym .inc ::
          .sym .rp :: .sym .lc :: r' => (pSs f r').map fun q => (.forN i k i2 n i3 q.1, q.2)
      | _ => none
    else if w == kIf then
      match r with
      | .sym .lp :: .id p :: .sym .eqEq :: .id nl :: .sym .rp :: .sym .lc :: r' =>
        if nl != kNULL then none
        else (pSs f r').bind fun a =>
          match a.2 with
          | .id e :: .sym .lc :: r2 => if e != kElse then none else (pSs f r2).map fun b => (.ifNull p a.1 b.1, b.2)
          | _ => none
      | _ => none
    else if w == kDo then
      match r with
      | .sym .lc :: r' =>
        (pSs f r').bind fun a =>
          match a.2 with
          | .id wh :: .sym .lp :: .num z :: .sym .rp :: .sym .semi :: r2 => if wh == kWhile && z == 0 then some (.doOnce a.1, r2) else none
          | _ => none
      | _ => none
    else match pBase (.id w :: r) with
      | some (t, .id x :: .sym .eq :: r') =>
        if reserved x then none else (pE f 0 r').bind fun q => (closing .semi q.2).map fun r2 => (.declI t x q.1, r2)
      | some (t, r') => (pNames r').map fun q => (.decl t q.1, q.2)
      | none =>
        if reserved w then none
        else match r with
          | .sym .eq :: .id g :: .sym .lp :: r' =>
            if reserved g then none else (pArgs f r').bind fun q => (closing .semi q.2).map fun r2 => (.call (some w) g q.1, r2)
          | .sym .eq :: r' => (pE f 0 r').bind fun q => (closing .semi q.2).map fun r2 => (.asg w q.1, r2)
          | .sym .orEq :: r' => (pE f 0 r').bind fun q => (closing .semi q.2).map fun r2 => (.asg w (.bin .or (.var w) q.1), r2)
          | .sym .plusEq :: r' => (pE f 0 r').bind fun q => (closing .semi q.2).map fun r2 => (.asg w (.bin .add (.var w) q.1), r2)
          | .sym .shrEq :: r' => (pE f 0 r').bind fun q => (closing .semi q.2).map fun r2 => (.asg w (.bin .shr (.var w) q.1), r2)
          | .sym .lb :: r' =>
            (pE f 0 r').bind fun q =>
              match q.2 with
              | .sym .rb :: .sym .eq :: r2 => (pE f 0 r2).bind fun q2 => (closing .semi q2.2).map fun r3 => (.store w q.1 q2.1, r3)
              | _ => none
          | .sym .lp :: r' => (pArgs f r').bind fun q => (closing .semi q.2).map fun r2 => (.call none w q.1, r2)
          | _ => none
  | _, _ => none
/-- Statements up to and including the closing brace. -/
def pSs : Nat → List Tok → Option (List CS × List Tok)
  | 0, _ => none
  | _ + 1, .sym .rc :: r => some ([], r)
  | f + 1, ts => (pS f ts).bind fun q => (pSs f q.2).map fun q' => (q.1 :: q'.1, q'.2)
end

def pParam (ts : List Tok) : Option (Param × List Tok) :=
  (pQual ts).bind fun q =>
    match q.2.1, q.2.2 with
    | .u8, .sym .star :: .id x :: r => if reserved x then none else some (⟨.bytes q.1, x, none⟩, r)
    | .u8, .id x :: .sym .lb :: .num n :: .sym .rb :: r => if reserved x then none else some (⟨.bytes q.1, x, some n⟩, r)
    | .u32, .id x :: r => if reserved x then none else some (⟨.u32, x, none⟩, r)
    | .int, .id x :: r => if reserved x then none else some (⟨.int, x, none⟩, r)
    | _, _ => none

/-- Parameters, at least one, with distinct names, from just after the `(`. -/
def pParams : Nat → List Tok → Option (List Param × List Tok)
  | 0, _ => none
  | f + 1, ts =>
    (pParam ts).bind fun q =>
      match q.2 with
      | .sym .comma :: r => (pParams f r).map fun q' => (q.1 :: q'.1, q'.2)
      | .sym .rp :: r => some ([q.1], r)
      | _ => none

def pRest (f : Nat) (kind : Kind) (nm : List Nat) (r : List Tok) : Option (CFun × List Tok) :=
  if reserved nm then none
  else (pParams f r).bind fun q =>
    if !distinct (q.1.map (·.name)) then none
    else (closing .lc q.2).bind fun r' => (pSs f r').map fun q' => (⟨kind, nm, q.1, q'.1⟩, q'.2)

/-- `static inline uint32_t name(params) { body }`, `static inline void name(params) { body }`, or `int name(params) { body }`. -/
def pFun (f : Nat) : List Tok → Option (CFun × List Tok)
  | .id s :: .id i :: .id t :: .id nm :: .sym .lp :: r =>
    if s == kStatic && i == kInline && t == kU32 then pRest f .helper32 nm r
    else if s == kStatic && i == kInline && t == kVoid then pRest f .helperVoid nm r
    else none
  | .id t :: .id nm :: .sym .lp :: r => if t == kInt then pRest f .entry nm r else none
  | _ => none

def pFuns : Nat → Nat → List Tok → Option (List CFun)
  | 0, _, _ => none
  | _ + 1, _, [] => some []
  | g + 1, f, ts => (pFun f ts).bind fun q => (pFuns g f q.2).map (q.1 :: ·)

/-- The functions of a token list. The parser's fuel is 8 per token: a parenthesis costs 6 levels for 2 tokens. -/
def parseT (ts : List Tok) : Option (List CFun) :=
  (pFuns (ts.length + 1) (8 * (ts.length + 1)) ts).bind fun fs => if distinct (fs.map (·.name)) then some fs else none

/-- **The parser**: the macro pass, then the functions, whose names are distinct. -/
def parse (cs : List Nat) : Option (List CFun) := (CPre.pre cs).bind parseT

/-! ## Values -/

/-- What an expression is read as: a `uint32_t` (a word with its top 32 bits zero), a byte (a word below 256), or a constant. -/
inductive V where
  | u32 : Expr → V
  | u8  : Expr → V
  | k   : Nat → V

def M32 : Expr := lit 0xffffffff

/-- `W32-01-READING`: `+` and `<<` are masked to 32 bits and the others need no mask. A shift is by a constant from 0 to 31. Constants
    only subtract, and only downwards. Every other pair of kinds is refused. -/
def binV : COp → V → V → Option V
  | .or, .u32 a, .u32 b => some (.u32 (.bin .or a b))
  | .xor, .u32 a, .u32 b => some (.u32 (.bin .xor a b))
  | .and, .u32 a, .u32 b => some (.u32 (.bin .and a b))
  | .add, .u32 a, .u32 b => some (.u32 (.bin .and (.add a b) M32))
  | .sub, .k a, .k b => if b ≤ a then some (.k (a - b)) else none
  | .shl, .u32 a, .k n => if n < 32 then some (.u32 (.bin .and (.shl a n) M32)) else none
  | .shr, .u32 a, .k n => if n < 32 then some (.u32 (.shr a n)) else none
  | _, _, _ => none

/-- `(uint32_t)` of a byte or a `uint32_t` is the same word, and `(uint8_t)` of a `uint32_t` is its low byte. -/
def castV : Ty → V → Option V
  | .u32, .u32 a => some (.u32 a)
  | .u32, .u8 a => some (.u32 a)
  | .u8, .u32 a => some (.u8 (.bin .and a (lit 255)))
  | _, _ => none

/-- A value assigned to a `uint32_t`: a `uint32_t`, or a constant below `2^32`. A byte needs its cast. -/
def toU32 : V → Option Expr
  | .u32 e => some e
  | .k n => if n < 2 ^ 32 then some (lit n) else none
  | .u8 _ => none

/-! ## The reading -/

/-- What a C name is bound to. -/
inductive Bd where
  /-- Bytes `off` to `off + n - 1` of the stated array `base`, of `len` bytes; and whether they may be written. -/
  | win  : List Nat → Nat → Nat → Nat → Bool → Bd
  /-- A pointer stated to be `NULL`. -/
  | null : Bd
  /-- A `uint32_t` local, and its name in L. -/
  | u32  : List Nat → Bd
  /-- An `int` parameter, given a constant. -/
  | k    : Nat → Bd
  /-- An `int` local: a loop index, neither read nor written. -/
  | idx  : Bd

abbrev Env := List (List Nat × Bd)

def look : Env → List Nat → Option Bd
  | [], _ => none
  | (y, b) :: e, x => if x == y then some b else look e x

/-- The words of an array: `a#0 a#1 …`, one per 8 bytes. -/
def words (base : List Nat) (len : Nat) : List String := (List.range (len / 8)).map fun j => str (base ++ [35, 48 + j])

/-- The byte just loaded. -/
def T : String := "#t"
/-- The loop counter. -/
def C : String := "#c"

/-- An expression: the load it needs, hoisted before the statement, and its value. One array read per statement, since there is one
    `#t`. `asgd` is the L names of the `uint32_t` locals assigned so far. -/
def rdE (env : Env) (asgd : List (List Nat)) : CE → Option (List Cmd × V)
  | .num n => some ([], .k n)
  | .var x =>
    match look env x with
    | some (.u32 nm) => if asgd.contains nm then some ([], .u32 (.var (str nm))) else none
    | some (.k n) => some ([], .k n)
    | _ => none
  | .idx a (.num j) =>
    match look env a with
    | some (.win base len off n _) => if j < n then some ([.loadB T (words base len) (lit (off + j))], .u8 (.var T)) else none
    | _ => none
  | .idx _ _ => none
  | .bin o a b =>
    (rdE env asgd a).bind fun qa => (rdE env asgd b).bind fun qb =>
      if !qa.1.isEmpty && !qb.1.isEmpty then none else (binV o qa.2 qb.2).map fun v => (qa.1 ++ qb.1, v)
  | .cast t e => (rdE env asgd e).bind fun q => (castV t q.2).map fun v => (q.1, v)

/-- A window argument, `a` or `a + m`: the array, its length, and what is left of the window `a` is bound to from `m` on. -/
def window (env : Env) : CE → Option (List Nat × Nat × Nat × Nat × Bool)
  | .var a =>
    match look env a with
    | some (.win base len off n wr) => some (base, len, off, n, wr)
    | _ => none
  | .bin .add (.var a) (.num m) =>
    match look env a with
    | some (.win base len off n wr) => if m ≤ n then some (base, len, off + m, n - m, wr) else none
    | _ => none
  | _ => none

/-- A call's arguments, bound to the helper's parameters: the assignments, the helper's environment, and its assigned locals.
    Arguments are read in the caller's environment, whose L names are not the helper's. -/
def bindArgs (env : Env) (asgd : List (List Nat)) (pfx : List Nat) : List Param → List CE → Option (List Cmd × Env × List (List Nat))
  | [], [] => some ([], [], [])
  | p :: ps, a :: as =>
    (bindArgs env asgd pfx ps as).bind fun r =>
      match p.ty, p.win with
      | .u32, none =>
        (rdE env asgd a).bind fun q => (toU32 q.2).map fun e =>
          (q.1 ++ [.assign (str (pfx ++ p.name)) e] ++ r.1, (p.name, .u32 (pfx ++ p.name)) :: r.2.1, (pfx ++ p.name) :: r.2.2)
      | .int, none =>
        match rdE env asgd a with
        | some ([], .k n) => if n < 2 ^ 31 then some (r.1, (p.name, .k n) :: r.2.1, r.2.2) else none
        | _ => none
      | .bytes cst, some N =>
        (window env a).bind fun w =>
          if N ≤ w.2.2.2.1 && (cst || w.2.2.2.2) then
            some (r.1, (p.name, .win w.1 w.2.1 w.2.2.1 N (w.2.2.2.2 && !cst)) :: r.2.1, r.2.2)
          else none
      | _, _ => none
  | _, _ => none

/-- Declared names: each new, a `uint32_t` as a local of its own and an `int` as an index. -/
def declAll (pfx : List Nat) (t : Ty) : Env → List (List Nat) → Option Env
  | env, [] => some env
  | env, x :: xs =>
    if (look env x).isSome then none
    else match t with
      | .u32 => declAll pfx t ((x, .u32 (pfx ++ x)) :: env) xs
      | .int => declAll pfx t ((x, .idx) :: env) xs
      | _ => none

def findFun : List CFun → List Nat → Option CFun
  | [], _ => none
  | g :: r, x => if g.name == x then some g else findFun r x

/-- Where a statement stands. -/
structure Ctx where
  /-- The helpers a call may name: none, inside a helper. -/
  fs     : List CFun
  /-- What the L name of a local starts with: nothing in the entry, `f#` in helper `f`. -/
  pfx    : List Nat
  /-- At the top of a function's body, where declarations may stand. -/
  top    : Bool
  inLoop : Bool

mutual
/-- A statement: its commands, the environment and the assigned locals after it. -/
def rdS : Nat → Ctx → Env → List (List Nat) → CS → Option (List Cmd × Env × List (List Nat))
  | 0, _, _, _, _ => none
  | _ + 1, cx, env, as, .decl t xs => if !cx.top then none else (declAll cx.pfx t env xs).map fun env' => ([], env', as)
  | _ + 1, cx, env, as, .declI .u32 x e =>
    if !cx.top || (look env x).isSome then none
    else (rdE env as e).bind fun q => (toU32 q.2).map fun v =>
      (q.1 ++ [.assign (str (cx.pfx ++ x)) v], (x, .u32 (cx.pfx ++ x)) :: env, (cx.pfx ++ x) :: as)
  | _ + 1, _, env, as, .asg x e =>
    match look env x with
    | some (.u32 nm) => (rdE env as e).bind fun q => (toU32 q.2).map fun v => (q.1 ++ [.assign (str nm) v], env, nm :: as)
    | _ => none
  | _ + 1, _, env, as, .store a (.num j) e =>
    match look env a with
    | some (.win base len off n true) =>
      if j < n then
        match rdE env as e with
        | some (cs, .u8 v) => some (cs ++ [.storeB (words base len) (lit (off + j)) v], env, as)
        | _ => none
      else none
    | _ => none
  | f + 1, cx, env, as, .call dst g args =>
    (findFun cx.fs g).bind fun G =>
      (bindArgs env as (G.name ++ [35]) G.params args).bind fun b =>
        match G.kind, dst, G.body.getLast? with
        | .helper32, some x, some (.ret e) =>
          match look env x with
          | some (.u32 nm) =>
            (rdSs f ⟨[], G.name ++ [35], true, cx.inLoop⟩ b.2.1 b.2.2 G.body.dropLast).bind fun r =>
              (rdE r.2.1 r.2.2 e).bind fun q => (toU32 q.2).map fun v =>
                (b.1 ++ r.1 ++ q.1 ++ [.assign (str nm) v], env, nm :: as)
          | _ => none
        | .helperVoid, none, _ =>
          (rdSs f ⟨[], G.name ++ [35], true, cx.inLoop⟩ b.2.1 b.2.2 G.body).map fun r => (b.1 ++ r.1, env, as)
        | _, _, _ => none
  | f + 1, cx, env, as, .ifNull p a b =>
    match look env p with
    | some .null => (rdSs f { cx with top := false } env as a).map fun r => (r.1, env, r.2.2)
    | some (.win _ _ _ _ _) => (rdSs f { cx with top := false } env as b).map fun r => (r.1, env, r.2.2)
    | _ => none
  | f + 1, cx, env, as, .forN i k i2 n i3 body =>
    if k != 0 || i2 != i || i3 != i || cx.inLoop || !(n < 2 ^ 31) then none
    else match look env i with
      | some .idx =>
        (rdSs f { cx with top := false, inLoop := true } env as body).map fun r => ([For.forN C (lit n) (seqAll r.1)], env, as)
      | _ => none
  | f + 1, cx, env, as, .doOnce body => (rdSs f { cx with top := false } env as body).map fun r => (r.1, env, r.2.2)
  | _, _, _, _, _ => none
def rdSs : Nat → Ctx → Env → List (List Nat) → List CS → Option (List Cmd × Env × List (List Nat))
  | 0, _, _, _, _ => none
  | _ + 1, _, env, as, [] => some ([], env, as)
  | f + 1, cx, env, as, s :: r =>
    (rdS f cx env as s).bind fun q => (rdSs f cx q.2.1 q.2.2 r).map fun q' => (q.1 ++ q'.1, q'.2.1, q'.2.2)
end

/-- The entry's parameters, each a pointer with its statement, in order: `none` for `NULL`, or a length of 8, 16, 32 or 64 bytes. -/
def bindEntry : List Param → List (List Nat × Option Nat) → Option Env
  | [], [] => some []
  | p :: ps, (x, s) :: st =>
    if x != p.name then none
    else match p.ty, p.win, s with
      | .bytes _, none, none => (bindEntry ps st).map ((p.name, .null) :: ·)
      | .bytes cst, none, some n =>
        if n == 8 || n == 16 || n == 32 || n == 64 then (bindEntry ps st).map ((p.name, .win p.name n 0 n (!cst)) :: ·) else none
      | _, _, _ => none
  | _, _ => none

/-- The input words: every stated array's, in parameter order. -/
def inWords : Env → List String
  | [] => []
  | (_, .win base len _ _ _) :: e => words base len ++ inWords e
  | _ :: e => inWords e

/-- Each array the entry may write, emitted. -/
def outCmds : Env → List Cmd
  | [] => []
  | (_, .win base len _ _ true) :: e => .emitB "out" (words base len) :: outCmds e
  | _ :: e => outCmds e

/-- The tokens' functions and an entry, with a statement for each of its pointers, to an L program. The body must end `return 0;`. -/
def readT (fuel : Nat) (fs : List CFun) (entry : List Nat) (st : List (List Nat × Option Nat)) : Option Prog :=
  (findFun fs entry).bind fun F =>
    if F.kind != .entry then none
    else (bindEntry F.params st).bind fun env =>
      match F.body.getLast? with
      | some (.ret (.num z)) =>
        if z != 0 then none
        else (rdSs fuel ⟨fs.filter (·.kind != .entry), [], true, false⟩ env [] F.body.dropLast).map fun r =>
          { inputs := inWords env, body := seqAll (r.1 ++ outCmds env), ret := lit 0 }
      | _ => none

/-- **The second front end**: the C text, the entry function, and for each of its pointer parameters, in order, `none` (it is `NULL`) or
    its length. The reader's fuel is two per character: a statement costs one, and a helper's body is read inside a call. -/
def read (src : List Nat) (entry : List Nat) (st : List (List Nat × Option Nat)) : Option Prog :=
  (parse src).bind fun fs => readT (2 * (src.length + 1)) fs entry st

/-! ## Where a text stops -/

/-- The reader's fuel on a text, as `read` sets it. -/
def fuelOf (src : List Nat) : Nat := 2 * (src.length + 1)

/-- `read`, with the macro pass and the parser apart, so that one evaluation of them can serve several readings. -/
theorem read_eq (src entry : List Nat) (st : List (List Nat × Option Nat)) :
    read src entry st = ((CPre.preN src).bind fun q => parseT q.1).bind fun fs => readT (fuelOf src) fs entry st := by
  unfold read parse CPre.pre fuelOf
  cases CPre.preN src <;> rfl

/-- The first stage that says no, or `accepted`. -/
inductive Stage where
  | macros | parser | reader | accepted
  deriving DecidableEq

/-- **Which stage refuses a text**: the macro pass, the parser on its tokens, or the reader on its functions. -/
def stage (src entry : List Nat) (st : List (List Nat × Option Nat)) : Stage :=
  match CPre.preN src with
  | none => .macros
  | some q =>
    match parseT q.1 with
    | none => .parser
    | some fs => if (readT (fuelOf src) fs entry st).isSome then .accepted else .reader

/-- `accepted` is `read` giving a program, and every other stage is `read` giving none. -/
theorem stage_accepted (src entry : List Nat) (st : List (List Nat × Option Nat)) :
    stage src entry st = .accepted ↔ (read src entry st).isSome = true := by
  rw [read_eq]
  unfold stage
  cases CPre.preN src with
  | none => simp
  | some q =>
    cases hf : parseT q.1 with
    | none => simp [hf]
    | some fs => cases hr : readT (fuelOf src) fs entry st <;> simp [hf, hr]

theorem stage_macros (src entry : List Nat) (st : List (List Nat × Option Nat)) :
    stage src entry st = .macros ↔ CPre.pre src = none := by
  unfold stage CPre.pre
  cases CPre.preN src with
  | none => simp
  | some q =>
    cases hf : parseT q.1 with
    | none => simp [hf]
    | some fs => cases hr : readT (fuelOf src) fs entry st <;> simp [hf, hr]

/-- At `parser` the macro pass gave tokens and the parser refused them; at `reader` and at `accepted` the text parses. -/
theorem stage_parser (src entry : List Nat) (st : List (List Nat × Option Nat)) :
    stage src entry st = .parser ↔ (CPre.pre src).isSome = true ∧ parse src = none := by
  unfold stage parse CPre.pre
  cases CPre.preN src with
  | none => simp
  | some q =>
    cases hf : parseT q.1 with
    | none => simp [hf]
    | some fs => cases hr : readT (fuelOf src) fs entry st <;> simp [hf, hr]

theorem stage_reader (src entry : List Nat) (st : List (List Nat × Option Nat)) :
    stage src entry st = .reader ↔ (parse src).isSome = true ∧ read src entry st = none := by
  rw [read_eq]
  unfold stage parse CPre.pre
  cases CPre.preN src with
  | none => simp
  | some q =>
    cases hf : parseT q.1 with
    | none => simp [hf]
    | some fs => cases hr : readT (fuelOf src) fs entry st <;> simp [hf, hr]

end LCore.Slice2.C32
