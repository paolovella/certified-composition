/-
  CPP-01 step 3: the second front end's side of `hchacha_diff.py`. Not part of the library.

  Into the directory given as the first argument it writes
    `hch.c`, `mini.c`     the texts the front end reads, from their character codes in `CSrcH.lean`;
    `toks_hch.txt`, `toks_mini.txt`   the macro pass's tokens for each, one per line, a number as `N` and its value;
    `progs.txt`           for each program read, its name, whether the reader accepted it, and its inputs in order;
    `pred.txt`            for each line on stdin, a program's name then its input words in decimal: the events of the program's run by
                          the source semantics, its outcome and its cost.
  The programs are what `C32.read` returns here, at run time, and not the definitions `HChaCha.lean` states them equal to.
-/
import LCore.Slice2.HChaCha
import LCore.Slice2.C32Wit

open LCore LCore.Slice2
open LCore.Slice (W64)

def symS : CPre.P → String
  | .lp => "(" | .rp => ")" | .lb => "[" | .rb => "]" | .lc => "{" | .rc => "}" | .semi => ";" | .comma => "," | .star => "*"
  | .eq => "=" | .eqEq => "==" | .orEq => "|=" | .caret => "^" | .amp => "&" | .bar => "|" | .minus => "-" | .plus => "+"
  | .lt => "<" | .inc => "++" | .shr => ">>" | .shl => "<<" | .plusEq => "+=" | .shrEq => ">>=" | .hash => "#"

def text (cs : List Nat) : String := String.ofList (cs.map Char.ofNat)

def tokS : CPre.Tok → String
  | .id cs => text cs
  | .num n => s!"N{n}"
  | .sym p => symS p

def toks (cs : List Nat) : String :=
  match CPre.preN cs with
  | some (ts, calls) => s!"CALLS {calls}\n" ++ "\n".intercalate (ts.map tokS) ++ "\n"
  | none => "REFUSED\n"

def progs : List (String × Option Prog) :=
  [("hch", C32.read CSrcH.hchachaC HChaCha.kHChaCha HChaCha.stNull),
   ("hchc", C32.read CSrcH.hchachaC HChaCha.kHChaCha HChaCha.stC),
   ("minin", C32.read CSrcH.miniC C32Wit.kMini C32Wit.stNull),
   ("minip", C32.read CSrcH.miniC C32Wit.kMini C32Wit.stP)]

def evS : Ev → String
  | .emit s bs => s!"emit {s} {" ".intercalate (bs.map toString)}"
  | .ext n as => s!"ext {n} {" ".intercalate (as.map toString)}"
  | .check r => s!"check {r}"
  | .read r => s!"read {r}"
  | .release t => s!"release {t}"

def main (args : List String) : IO Unit := do
  let dir := args.headD "."
  IO.FS.writeFile s!"{dir}/hch.c" (text CSrcH.hchachaC)
  IO.FS.writeFile s!"{dir}/mini.c" (text CSrcH.miniC)
  IO.FS.writeFile s!"{dir}/toks_hch.txt" (toks CSrcH.hchachaC)
  IO.FS.writeFile s!"{dir}/toks_mini.txt" (toks CSrcH.miniC)
  let ps := progs
  IO.FS.writeFile s!"{dir}/progs.txt" ("".intercalate (ps.map fun (n, p) =>
    match p with
    | some q => s!"{n} read {" ".intercalate q.inputs}\n"
    | none => s!"{n} refused\n"))
  let lines := (← (← IO.getStdin).readToEnd).splitOn "\n"
  let mut out := ""
  for line in lines do
    match (line.splitOn " ").filter (· ≠ "") with
    | [] => pure ()
    | n :: ws =>
      match (ps.find? (·.1 == n)).bind (·.2) with
      | none => out := out ++ s!"{n} | no program\n"
      | some p =>
        let vs := ws.filterMap String.toNat?
        let w : Nat → W64 := fun k => W64.ofNat (vs.getD k 0)
        let r := (sliceLang Unit (fun _ => false)).run 20000 p (w, ())
        let o := match r.out with | .done => "done" | .abort => "abort" | .fuel => "fuel"
        out := out ++ s!"{n} | {" ; ".intercalate (r.ev.map evS)} | {o} {r.cost}\n"
  IO.FS.writeFile s!"{dir}/pred.txt" out
