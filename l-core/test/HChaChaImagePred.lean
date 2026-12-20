/-
  RC-03 step 4: the model's side of `hchacha_image_diff.py`. Not part of the library. Compiled, not interpreted.

  Into the directory given as the first argument it writes
    `hch.bin`, `leaky.bin`   the two images, from the definitions the theorems are about;
    `trace_hch.txt`, `trace_leaky.txt`   the model's whole leakage on the first line's input, `P` and a PC or `A` and an address a line;
    `pred.txt`               for each line on stdin, an image's name then ten input words in decimal: the bytes written to `out`, the
                             result, the outcome, the cost, and whether the leakage equals that of the image's first line.
-/
import LCore.Slice2.HChaChaBytes

open LCore LCore.Slice.Rv LCore.Slice2.HChaChaBytes
open LCore.Slice (W64)

def lkS : Lk → String
  | .step ps => s!"P {" ".intercalate (ps.map toString)}"
  | .addr a => s!"A {a}"
  | .branch b => s!"B {b}"
  | .vtime v => s!"V {v}"
  | .ext n v => s!"X {n} {v}"

def main (args : List String) : IO Unit := do
  let dir := args.headD "."
  let images := [("hch", hchachaImage), ("leaky", leakyImage)]
  for (n, c) in images do
    IO.FS.writeBinFile s!"{dir}/{n}.bin" (ByteArray.mk (c.map fun (b : Byte) => b.val.toUInt8).toArray)
  let lines := (← (← IO.getStdin).readToEnd).splitOn "\n"
  let mut out := ""
  let mut firsts : List (String × List String) := []
  for line in lines do
    match (line.splitOn " ").filter (· ≠ "") with
    | [] => pure ()
    | n :: ws =>
      match images.find? (·.1 == n) with
      | none => out := out ++ s!"{n} | no image\n"
      | some (_, c) =>
        let vs := ws.filterMap String.toNat?
        let w : Nat → W64 := fun k => W64.ofNat (vs.getD k 0)
        let r := Slice.Rv.run c env0 20000 (init c (Slice.Slots.encBytes w) env0)
        let tr := r.lk.map lkS
        if (firsts.find? (·.1 == n)).isNone then
          firsts := (n, tr) :: firsts
          IO.FS.writeFile s!"{dir}/trace_{n}.txt" ("\n".intercalate tr ++ "\n")
        let same := (firsts.find? (·.1 == n)).map (·.2) == some tr
        let so := r.ev.flatMap fun (e : Ev) => match e with | .emit "out" bs => bs | _ => []
        let rt := r.ev.flatMap fun (e : Ev) => match e with | .ext "ret" vs => vs | _ => []
        let o := match r.out with | .done => "done" | .abort => "abort" | .fuel => "fuel"
        out := out ++ s!"{n} | {" ".intercalate (so.map toString)} | {" ".intercalate (rt.map toString)} | {o} {r.cost} {same}\n"
  IO.FS.writeFile s!"{dir}/pred.txt" out
