/-
  CPP-01: a bounded macro pass, by functions the kernel evaluates. `CPP-01-READING` §2, as code.

  It is **not the C preprocessor**. It reads `#define NAME(P1, …, Pn) body` lines and expands calls of those macros, and it says no to every
  other directive and to several things C allows:
  1. `join`: a backslash followed by a newline is removed. The lexer refuses a backslash anywhere else.
  2. `lexF`: characters to tokens, one line at a time. Decimal and hexadecimal literals, with an optional `U`. A decimal literal with a
     leading zero is refused (C reads it as octal). `/` is refused, so the text has no comments and no division; so are quotes, `.`, `?`,
     `:`, `%`, `!`, `>` alone and `~`.
  3. `pDefine`: a directive must be a function-like `#define` with at least one parameter, distinct parameters, and no `#` in its body.
  4. `expand`: at a macro's name followed by `(`, the arguments are split at commas outside parentheses, each is expanded, they are put in
     place of the parameters, and the result is expanded again with this macro's name **refused** if met. A macro's name not followed by
     `(` is refused as well.
  5. `pre`: the text top to bottom. A macro is known from its `#define` line on, and redefining one is refused. At the end no macro's name
     and no `#` may be left.

  **Three bounds.** Fuel bounds the depth of the recursion. `CAP` bounds the tokens of every expanded argument, of every body after
  substitution and of the whole output. An expansion is not checked on its own: it ends in an argument or in the output, and so within
  the cap as well. `BUDGET` bounds the macro calls of the whole text. The cap alone does not bound the work: a chain whose innermost macro
  drops its argument does work that doubles per level and yields one token (`CPP-01`'s plan).
-/
import LCore.Slice2.CFront

namespace LCore.Slice2.CPre

open CFront (isAlpha isDigit isIdc isSpace spanW digits dropU startsIdc kw)

/-! ## Tokens -/

inductive P where
  | lp | rp | lb | rb | lc | rc | semi | comma | star | eq | eqEq | orEq | caret | amp | bar | minus | plus | lt | inc | shr | shl
  | plusEq | shrEq
  /-- `#`: lexed so that the pass can refuse it wherever it stands. -/
  | hash
  deriving DecidableEq

inductive Tok where
  | id  : List Nat → Tok
  | num : Nat → Tok
  | sym : P → Tok
  deriving DecidableEq

def sym1 (c : Nat) : Option P :=
  if c == 40 then some .lp else if c == 41 then some .rp else if c == 91 then some .lb else if c == 93 then some .rb
  else if c == 123 then some .lc else if c == 125 then some .rc else if c == 59 then some .semi else if c == 44 then some .comma
  else if c == 42 then some .star else if c == 61 then some .eq else if c == 94 then some .caret else if c == 38 then some .amp
  else if c == 124 then some .bar else if c == 45 then some .minus else if c == 43 then some .plus else if c == 60 then some .lt
  else if c == 35 then some .hash
  else none

def sym2 (c d : Nat) : Option P :=
  if c == 124 && d == 61 then some .orEq else if c == 43 && d == 43 then some .inc else if c == 43 && d == 61 then some .plusEq
  else if c == 62 && d == 62 then some .shr
  else if c == 60 && d == 60 then some .shl
  else if c == 61 && d == 61 then some .eqEq else none

def isHex (c : Nat) : Bool := isDigit c || (97 ≤ c && c ≤ 102) || (65 ≤ c && c ≤ 70)

def hexVal : List Nat → Nat → Nat
  | [], n => n
  | d :: r, n => hexVal r (16 * n + (if isDigit d then d - 48 else if 97 ≤ d then d - 87 else d - 55))

/-- A literal that starts with the digit `c`: its value and the rest. `0x` or `0X` and hex digits, or decimal digits with no leading
    zero, then an optional `U`, and then no identifier character. -/
def lexNum (c : Nat) (r : List Nat) : Option (Nat × List Nat) :=
  if c == 48 && (r.head? == some 120 || r.head? == some 88) then
    if (spanW isHex r.tail).1.isEmpty || startsIdc (dropU (spanW isHex r.tail).2) then none
    else some (hexVal (spanW isHex r.tail).1 0, dropU (spanW isHex r.tail).2)
  else
    if (c == 48 && (spanW isDigit (c :: r)).1.length != 1) || startsIdc (dropU (spanW isDigit (c :: r)).2) then none
    else some (digits (spanW isDigit (c :: r)).1 0, dropU (spanW isDigit (c :: r)).2)

def lexF : Nat → List Nat → Option (List Tok)
  | 0, _ => none
  | _ + 1, [] => some []
  | f + 1, c :: r =>
    if isSpace c then lexF f r
    else if isAlpha c then
      (lexF f (spanW isIdc (c :: r)).2).map (Tok.id (spanW isIdc (c :: r)).1 :: ·)
    else if isDigit c then
      (lexNum c r).bind fun q => (lexF f q.2).map (Tok.num q.1 :: ·)
    else match r with
      | d :: e :: r'' =>
        if c == 62 && d == 62 && e == 61 then (lexF f r'').map (Tok.sym .shrEq :: ·)
        else match sym2 c d with
          | some p => (lexF f (e :: r'')).map (Tok.sym p :: ·)
          | none => (sym1 c).bind fun p => (lexF f r).map (Tok.sym p :: ·)
      | d :: r' => match sym2 c d with
        | some p => (lexF f r').map (Tok.sym p :: ·)
        | none => (sym1 c).bind fun p => (lexF f r).map (Tok.sym p :: ·)
      | [] => (sym1 c).bind fun p => (lexF f r).map (Tok.sym p :: ·)

def lex (cs : List Nat) : Option (List Tok) := lexF (cs.length + 1) cs

/-! ## Lines and directives -/

/-- C11 5.1.1.2, phase 2: a backslash directly before a newline, and that newline, are removed. -/
def join : List Nat → List Nat
  | [] => []
  | c :: r =>
    if c == 92 && r.head? == some 10 then
      match r with
      | _ :: r' => join r'
      | [] => []
    else c :: join r

def linesF : List Nat → List Nat → List (List Nat)
  | [], cur => [cur.reverse]
  | c :: r, cur => if c == 10 then cur.reverse :: linesF r [] else linesF r (c :: cur)

def dropSp : List Nat → List Nat
  | [] => []
  | c :: r => if c == 32 || c == 9 then dropSp r else c :: r

/-- A line whose first character that is not a blank is `#`. -/
def isDirective (l : List Nat) : Bool := (dropSp l).head? == some 35

structure Mac where
  name : List Nat
  params : List (List Nat)
  body : List Tok

def kDefine := kw ['d','e','f','i','n','e']

/-- After the `(` of a definition: `P1, …, Pn)` with `n ≥ 1`, and the body after it. -/
def pNames : List Tok → Option (List (List Nat) × List Tok)
  | .id x :: .sym .rp :: r => some ([x], r)
  | .id x :: .sym .comma :: r => (pNames r).map fun q => (x :: q.1, q.2)
  | _ => none

def distinct : List (List Nat) → Bool
  | [] => true
  | x :: r => !r.contains x && distinct r

def hasHash : List Tok → Bool
  | [] => false
  | .sym .hash :: _ => true
  | _ :: r => hasHash r

/-- `#define NAME(P1, …, Pn) body`, with `(` directly after the name. Every other directive is `none`. -/
def pDefine (l : List Nat) : Option Mac :=
  match dropSp l with
  | [] => none
  | h :: r =>
    if h != 35 || (spanW isIdc (dropSp r)).1 != kDefine then none
    else match (spanW isIdc (dropSp r)).2 with
      | [] => none
      | s :: r2 =>
        if !(s == 32 || s == 9) || !startsAlpha (dropSp r2) then none
        else match (spanW isIdc (dropSp r2)).2 with
          | [] => none
          | o :: r3 =>
            if o != 40 then none
            else (lex r3).bind fun ts => (pNames ts).bind fun q =>
              if !distinct q.1 || hasHash q.2 then none
              else some { name := (spanW isIdc (dropSp r2)).1, params := q.1, body := q.2 }
where
  startsAlpha : List Nat → Bool
    | c :: _ => isAlpha c
    | [] => false

/-! ## Expansion -/

/-- The most tokens an argument, a substituted body, an expansion or the whole output may have. -/
def CAP : Nat := 2048
/-- The most macro calls one text may make. -/
def BUDGET : Nat := 256
/-- More than any text within `CAP` and `BUDGET` can need: the recursion nests at most once per call, on at most `CAP` tokens each. -/
def FUEL : Nat := 1000000

def findMac : List Mac → List Nat → Option Mac
  | [], _ => none
  | m :: r, x => if m.name == x then some m else findMac r x

/-- The arguments of a call, from just after its `(`: split at commas outside parentheses, up to the matching `)`; and the rest. -/
def splitArgs : Nat → List Tok → List Tok → Option (List (List Tok) × List Tok)
  | _, _, [] => none
  | 0, cur, .sym .rp :: r => some ([cur.reverse], r)
  | d + 1, cur, .sym .rp :: r => splitArgs d (.sym .rp :: cur) r
  | d, cur, .sym .lp :: r => splitArgs (d + 1) (.sym .lp :: cur) r
  | 0, cur, .sym .comma :: r => (splitArgs 0 [] r).map fun q => (cur.reverse :: q.1, q.2)
  | d, cur, t :: r => splitArgs d (t :: cur) r

def lookArg : List (List Nat) → List (List Tok) → List Nat → Option (List Tok)
  | p :: ps, a :: as, x => if p == x then some a else lookArg ps as x
  | _, _, _ => none

def subst (ps : List (List Nat)) (as : List (List Tok)) : List Tok → List Tok
  | [] => []
  | .id x :: r =>
    match lookArg ps as x with
    | some a => a ++ subst ps as r
    | none => .id x :: subst ps as r
  | t :: r => t :: subst ps as r

mutual
/-- Expand a run of tokens: fuel, the macros known, the macros being expanded, the calls left; gives the tokens and the calls left. -/
def expand : Nat → List Mac → List (List Nat) → Nat → List Tok → Option (List Tok × Nat)
  | 0, _, _, _, _ => none
  | _ + 1, _, _, b, [] => some ([], b)
  | f + 1, tab, act, b, .id x :: r =>
    match findMac tab x with
    | none => (expand f tab act b r).map fun q => (.id x :: q.1, q.2)
    | some m =>
      match b, r with
      | b' + 1, .sym .lp :: r' =>
        if act.contains x then none
        else (splitArgs 0 [] r').bind fun q =>
          if q.1.length != m.params.length || q.1.any List.isEmpty then none
          else (expandAll f tab act b' q.1).bind fun as =>
            if CAP < (subst m.params as.1 m.body).length then none
            else (expand f tab (x :: act) as.2 (subst m.params as.1 m.body)).bind fun eb =>
              (expand f tab act eb.2 q.2).map fun rest => (eb.1 ++ rest.1, rest.2)
      | _, _ => none
  | f + 1, tab, act, b, t :: r => (expand f tab act b r).map fun q => (t :: q.1, q.2)
/-- Each argument, expanded on its own, and within the cap. -/
def expandAll : Nat → List Mac → List (List Nat) → Nat → List (List Tok) → Option (List (List Tok) × Nat)
  | 0, _, _, _, _ => none
  | _ + 1, _, _, b, [] => some ([], b)
  | f + 1, tab, act, b, a :: as =>
    (expand f tab act b a).bind fun ea =>
      if CAP < ea.1.length then none
      else (expandAll f tab act ea.2 as).map fun q => (ea.1 :: q.1, q.2)
end

/-! ## The pass -/

/-- The tokens of the lines up to the next directive, and the lines from it on. -/
def segment : List (List Nat) → Option (List Tok × List (List Nat))
  | [] => some ([], [])
  | l :: ls =>
    if isDirective l then some ([], l :: ls)
    else (lex l).bind fun ts => (segment ls).map fun q => (ts ++ q.1, q.2)

/-- Segment by segment: expand with the macros known so far, then read the directive that ends the segment. Gives the tokens, the
    table at the end and the calls left. -/
def run : Nat → List Mac → Nat → List (List Nat) → Option (List Tok × List Mac × Nat)
  | 0, _, _, _ => none
  | f + 1, tab, b, ls =>
    (segment ls).bind fun q =>
      (expand FUEL tab [] b q.1).bind fun e =>
        match q.2 with
        | [] => some (e.1, tab, e.2)
        | d :: rest =>
          (pDefine d).bind fun m =>
            if (findMac tab m.name).isSome then none
            else (run f (tab ++ [m]) e.2 rest).map fun o => (e.1 ++ o.1, o.2)

/-- No `#`, and no identifier that is a macro's name (one used before its definition). -/
def clean (tab : List Mac) : List Tok → Bool
  | [] => true
  | .sym .hash :: _ => false
  | .id x :: r => (findMac tab x).isNone && clean tab r
  | _ :: r => clean tab r

/-- The pass with its counts: the tokens, and the macro calls made. -/
def preN (cs : List Nat) : Option (List Tok × Nat) :=
  (run ((linesF (join cs) []).length + 1) [] BUDGET (linesF (join cs) [])).bind fun o =>
    if CAP < o.1.length || !clean o.2.1 o.1 then none else some (o.1, BUDGET - o.2.2)

/-- **The macro pass**: the text's tokens with every macro call expanded, or `none`. -/
def pre (cs : List Nat) : Option (List Tok) := (preN cs).map (·.1)

end LCore.Slice2.CPre
