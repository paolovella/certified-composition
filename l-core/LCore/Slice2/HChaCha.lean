/-
  CPP-01: libsodium's `crypto_core_hchacha20`, read from its pinned text by the second front end, is this L program.

  `hchacha` and `hchachaWithC` are written by hand, from `CPP-01-READING` §3 to §6, out of four pieces: a load of four bytes, a rotation,
  a quarter round and a store of four bytes. `reads` checks by `decide` that the front end's reading of the pinned lines (`CSrcH`) is
  exactly them: the first when `c` is stated `NULL`, the second when `c` is stated an array of 16 bytes. The reading itself is a trust
  assumption, tested against clang and libsodium's vectors (`test/hchacha_diff.py`).

  One evaluation is shared. `reads` runs the macro pass and the parser once and the reader several times on the result, because every
  second the kernel spends here is spent again by routes 1 and 2 (`ROUTE2-01`). `read_null` and `read_c` follow from it without evaluation.

  What is **not** here: the image, `ctCheck` on bytes, the budget and QEMU. Those are `RC-03`'s. Whether the slots pass and the lowering
  accept the program is `RC-03`'s as well, and is not stated here.
-/
import LCore.Slice2.C32
import LCore.Slice2.CSrcH
import LCore.Slice2.CTOut

namespace LCore.Slice2.HChaCha

open Slice (W64 Expr Op)
open Ops (lit)
open CFront (seqAll kw)
open C32 (M32 fuelOf read_eq)

set_option maxRecDepth 100000

/-! ## The program, by hand -/

def outW : List String := ["out#0", "out#1", "out#2", "out#3"]
def inW : List String := ["in#0", "in#1"]
def kW : List String := ["k#0", "k#1", "k#2", "k#3"]
def cW : List String := ["c#0", "c#1"]

/-- `load32_le`'s local. -/
def LW : String := "load32_le#w"
/-- `store32_le`'s parameter. -/
def SW : String := "store32_le#w"
/-- `rotl32`'s parameter. -/
def RX : String := "rotl32#x"

/-- `x = LOAD32_LE(a + off);`: four bytes, least significant first. `w = (uint32_t) src[0]; w |= (uint32_t) src[j] << 8j; x = w`. -/
def load (x : String) (a : List String) (off : Nat) : List Cmd :=
  [.loadB "#t" a (lit off), .assign LW (.var "#t"),
   .loadB "#t" a (lit (off + 1)), .assign LW (.bin .or (.var LW) (.bin .and (.shl (.var "#t") 8) M32)),
   .loadB "#t" a (lit (off + 2)), .assign LW (.bin .or (.var LW) (.bin .and (.shl (.var "#t") 16) M32)),
   .loadB "#t" a (lit (off + 3)), .assign LW (.bin .or (.var LW) (.bin .and (.shl (.var "#t") 24) M32)),
   .assign x (.var LW)]

/-- `x = ROTL32(x ^ y, n);`: the argument is assigned to `rotl32`'s parameter, and `(x << n) | (x >> (32 - n))` to `x`. -/
def rotl (x y : String) (n : Nat) : List Cmd :=
  [.assign RX (.bin .xor (.var x) (.var y)),
   .assign x (.bin .or (.bin .and (.shl (.var RX) n) M32) (.shr (.var RX) (32 - n)))]

/-- `a += b;`, masked to 32 bits. -/
def addTo (a b : String) : Cmd := .assign a (.bin .and (.add (.var a) (.var b)) M32)

/-- `QUARTERROUND(a, b, c, d)`. -/
def qr (a b c d : String) : List Cmd :=
  [addTo a b] ++ rotl d a 16 ++ [addTo c d] ++ rotl b c 12 ++ [addTo a b] ++ rotl d a 8 ++ [addTo c d] ++ rotl b c 7

/-- `STORE32_LE(a + off, x);`: `w = x; dst[0] = (uint8_t) w; w >>= 8; …` -/
def store (a : List String) (off : Nat) (x : String) : List Cmd :=
  [.assign SW (.var x),
   .storeB a (lit off) (.bin .and (.var SW) (lit 255)), .assign SW (.shr (.var SW) 8),
   .storeB a (lit (off + 1)) (.bin .and (.var SW) (lit 255)), .assign SW (.shr (.var SW) 8),
   .storeB a (lit (off + 2)) (.bin .and (.var SW) (lit 255)), .assign SW (.shr (.var SW) 8),
   .storeB a (lit (off + 3)) (.bin .and (.var SW) (lit 255))]

/-- `x4` to `x11` from the key and `x12` to `x15` from the input: lines 38 to 49. -/
def loads : List Cmd :=
  load "x4" kW 0 ++ load "x5" kW 4 ++ load "x6" kW 8 ++ load "x7" kW 12 ++ load "x8" kW 16 ++ load "x9" kW 20 ++ load "x10" kW 24 ++
  load "x11" kW 28 ++ load "x12" inW 0 ++ load "x13" inW 4 ++ load "x14" inW 8 ++ load "x15" inW 12

/-- Ten double rounds, four columns and four diagonals each: lines 51 to 60. -/
def rounds : Cmd :=
  For.forN "#c" (lit 10) (seqAll (
    qr "x0" "x4" "x8" "x12" ++ qr "x1" "x5" "x9" "x13" ++ qr "x2" "x6" "x10" "x14" ++ qr "x3" "x7" "x11" "x15" ++
    qr "x0" "x5" "x10" "x15" ++ qr "x1" "x6" "x11" "x12" ++ qr "x2" "x7" "x8" "x13" ++ qr "x3" "x4" "x9" "x14"))

/-- The first and the last four words, to `out`: lines 62 to 69. Then `out` is written out. -/
def stores : List Cmd :=
  store outW 0 "x0" ++ store outW 4 "x1" ++ store outW 8 "x2" ++ store outW 12 "x3" ++ store outW 16 "x12" ++ store outW 20 "x13" ++
  store outW 24 "x14" ++ store outW 28 "x15" ++ [.emitB "out" outW]

/-- **`crypto_core_hchacha20` with `c == NULL`, in L**: the four constants of "expand 32-byte k", twelve loads, the rounds and eight
    stores. The inputs are the words of `out`, `in` and `k`, in parameter order. -/
def hchacha : Prog where
  inputs := outW ++ inW ++ kW
  body := seqAll ([.assign "x0" (lit 0x61707865), .assign "x1" (lit 0x3320646e), .assign "x2" (lit 0x79622d32),
    .assign "x3" (lit 0x6b206574)] ++ loads ++ [rounds] ++ stores)
  ret := lit 0

/-- **The same with `c` an array of 16 bytes**: the constants are loaded from it. -/
def hchachaWithC : Prog where
  inputs := outW ++ inW ++ kW ++ cW
  body := seqAll (load "x0" cW 0 ++ load "x1" cW 4 ++ load "x2" cW 8 ++ load "x3" cW 12 ++ loads ++ [rounds] ++ stores)
  ret := lit 0

/-! ## The reading -/

def kHChaCha : List Nat := kw ['c','r','y','p','t','o','_','c','o','r','e','_','h','c','h','a','c','h','a','2','0']
def kOut : List Nat := kw ['o','u','t']
def kIn : List Nat := kw ['i','n']
def kK : List Nat := kw ['k']
def kC : List Nat := kw ['c']

/-- The header's lengths, and `c == NULL`: what all nine callers in the release pass. -/
def stNull : List (List Nat × Option Nat) := [(kOut, some 32), (kIn, some 16), (kK, some 32), (kC, none)]
/-- The same with `c` an array of `crypto_core_hchacha20_CONSTBYTES`. -/
def stC : List (List Nat × Option Nat) := [(kOut, some 32), (kIn, some 16), (kK, some 32), (kC, some 16)]
/-- No statement for `c`. -/
def stNoC : List (List Nat × Option Nat) := [(kOut, some 32), (kIn, some 16), (kK, some 32)]
/-- `k` stated 16 bytes long, so `LOAD32_LE(k + 16)` is past its end. -/
def stShortK : List (List Nat × Option Nat) := [(kOut, some 32), (kIn, some 16), (kK, some 16), (kC, none)]
/-- A length that is not 8, 16, 32 or 64. -/
def stOddIn : List (List Nat × Option Nat) := [(kOut, some 32), (kIn, some 12), (kK, some 32), (kC, none)]
/-- The statements of `in` and `k` in the wrong order. -/
def stSwapped : List (List Nat × Option Nat) := [(kOut, some 32), (kK, some 32), (kIn, some 16), (kC, none)]

/-- **The pinned text, parsed once and read under six statements.** The first two are the programs above. The other four are refused by
    the reader, on a text the parser accepts: a pointer with no statement, a window past the end of a shorter `k`, a length that is not a
    whole number of words up to 64, and statements in the wrong order. The macro pass makes 64 calls and gives 1194 tokens. -/
theorem reads :
    (CPre.preN CSrcH.hchachaC).map (fun q => (q.1.length, q.2, (C32.parseT q.1).map fun fs =>
      [stNull, stC, stNoC, stShortK, stOddIn, stSwapped].map (C32.readT (fuelOf CSrcH.hchachaC) fs kHChaCha))) =
      some (1194, 64, some [some hchacha, some hchachaWithC, none, none, none, none]) := by decide +kernel

/-- What `reads` says of one statement, as a fact about `C32.read`. -/
theorem read_of {src entry : List Nat} {sts : List (List (List Nat × Option Nat))} {n m : Nat} {rs : List (Option Prog)}
    (h : (CPre.preN src).map (fun q => (q.1.length, q.2, (C32.parseT q.1).map fun fs => sts.map (C32.readT (fuelOf src) fs entry))) =
      some (n, m, some rs)) (j : Nat) (hj : j < sts.length) (hr : j < rs.length) : C32.read src entry sts[j] = rs[j] := by
  rw [read_eq]
  cases hp : CPre.preN src with
  | none => rw [hp] at h; cases h
  | some q =>
    rw [hp] at h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    cases hf : C32.parseT q.1 with
    | none => rw [hf] at h; cases h.2.2
    | some fs =>
      rw [hf] at h
      simp only [Option.map_some, Option.some.injEq] at h
      have h3 := h.2.2
      subst h3
      simp [hf]

/-- **The program is the one read from the C text**, with `c == NULL`. -/
theorem read_null : C32.read CSrcH.hchachaC kHChaCha stNull = some hchacha := read_of reads 0 (by decide) (by decide)

/-- And with `c` an array of 16 bytes. -/
theorem read_c : C32.read CSrcH.hchachaC kHChaCha stC = some hchachaWithC := read_of reads 1 (by decide) (by decide)

/-- **A pointer with no stated value is refused**: the entry has four pointers and three statements. -/
theorem no_statement_refused : C32.read CSrcH.hchachaC kHChaCha stNoC = none := read_of reads 2 (by decide) (by decide)

/-- **A window past the end is refused**: `k` stated 16 bytes long. -/
theorem short_key_refused : C32.read CSrcH.hchachaC kHChaCha stShortK = none := read_of reads 3 (by decide) (by decide)

theorem odd_length_refused : C32.read CSrcH.hchachaC kHChaCha stOddIn = none := read_of reads 4 (by decide) (by decide)

theorem swapped_refused : C32.read CSrcH.hchachaC kHChaCha stSwapped = none := read_of reads 5 (by decide) (by decide)

/-- **A helper called with an offset that is not a constant is refused, by the reader**: the pinned text with line 35 changed to
    `LOAD32_LE(k + i)`, `i` a loop index. The macro pass and the parser accept it. -/
theorem offset_refused : C32.stage CSrcH.hchachaOffsetC kHChaCha stNull = .reader := by decide +kernel

/-! ## What the program computes, and what the source checker says of it -/

/-- `in` and `k` are secret: words 4 to 9. `out`, words 0 to 3, is public. -/
def secIK (k : Nat) : Bool := decide (4 ≤ k)

/-- libsodium's first HChaCha20 vector (`test/default/xchacha20.c`, line 21), as ten little-endian words: `out` zero, then `in`
    `d9660c5900ae19ddad28d6e06e45fe5e`, then `k` `24f11cce8a1b3d61e441561a696c1c1b7e173d084fd4812425435a8896a013dc`. -/
def vec1 : Nat → W64 := fun k =>
  ([0, 0, 0, 0, 0xdd19ae00590c66d9, 0x5efe456ee0d628ad, 0x613d1b8ace1cf124, 0x1b1c6c691a5641e4, 0x2481d44f083d177e,
    0xdc13a096885a4325].map W64.ofNat).getD k (W64.ofNat 0)

/-- **It computes the vector's output**, `5966b3eec3bff1189f831f06afe4d4e3be97fa9235ec8c20d08acfbbb4e851e3`, and returns 0. The other
    nine vectors are run outside the kernel (`test/hchacha_diff.py`). -/
theorem vector1 :
    ((sliceLang Unit secIK).run 3000 hchacha (vec1, ())).ev =
      [.emit "out" [0x59, 0x66, 0xb3, 0xee, 0xc3, 0xbf, 0xf1, 0x18, 0x9f, 0x83, 0x1f, 0x06, 0xaf, 0xe4, 0xd4, 0xe3,
                    0xbe, 0x97, 0xfa, 0x92, 0x35, 0xec, 0x8c, 0x20, 0xd0, 0x8a, 0xcf, 0xbb, 0xb4, 0xe8, 0x51, 0xe3],
       Slice.retEv (W64.ofNat 0)] := by
  decide +kernel

/-- **Constant time with its output, on the source**, and refused by `ctCheck`, whose observer reads the output. -/
theorem checks : CT.ctOutCheck secIK hchacha = true ∧ CT.ctCheck secIK hchacha = false := by decide +kernel

theorem hchacha_ct (E : Type) : Cert.relView (sliceLang E secIK) (sliceLang E secIK).lowIn CT.noOut hchacha :=
  CT.ctOutCheck_relView checks.1

/-- **So `crypto_core_hchacha20`, as read from its pinned text with `c == NULL`, is constant time on the source with its output.** On the
    source only: the image is `RC-03`'s. -/
theorem hchachaC_ct (E : Type) :
    ∃ p, C32.read CSrcH.hchachaC kHChaCha stNull = some p ∧ Cert.relView (sliceLang E secIK) (sliceLang E secIK).lowIn CT.noOut p :=
  ⟨_, read_null, hchacha_ct E⟩

end LCore.Slice2.HChaCha
