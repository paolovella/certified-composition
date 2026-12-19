/-
  L-IO step 3a: named sinks. `emitB k names` emits the bytes of the words `names` as `.emit k`. The lowering accepts the sinks `out`,
  `log`, `sql` and `fs` (`Lower.sinkOk`), and writes to descriptors 1, 2, 4 and 5 (`Lower.fdOf`), which the machine reads back as the same
  sinks (`Slice.Rv.sinkOf`). Any other name is refused by the lowering. The design is `research/2026-12/L-IO-DESIGN.md`.

  The witnesses are small on purpose: route 2's six kernels check every kernel-evaluated proof again.
-/
import LCore.Slice2.CTOut

namespace LCore.Slice2.Sinks

open Slice (W64 Expr)
open Slice.Rv
open Slots (compile)
open Lower (genP okP)
open Ops (lit)
open Bytes (words4 src)

set_option maxRecDepth 100000

/-- One output to each sink, each a different word or pair of words, returning 0. -/
def sinks : Prog where
  inputs := ["x0", "x1"]
  body := .seq (.emitB "out" ["x0"]) (.seq (.emitB "log" ["x1"]) (.seq (.emitB "sql" ["x0", "x1"]) (.emitB "fs" ["x1"])))
  ret := lit 0

/-- The words `0x0807060504030201` and `0x1817161514131211`, little-endian. -/
def b0 : List Nat := [1, 2, 3, 4, 5, 6, 7, 8]
def b1 : List Nat := [0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17, 0x18]

/-- **On the source**: four outputs, one per sink, in order, then the result. -/
theorem sinks_src :
    (src sinks 20 (words4 0x0807060504030201 0x1817161514131211 0 0)).ev =
      [.emit "out" b0, .emit "log" b1, .emit "sql" (b0 ++ b1), .emit "fs" b1, Slice.retEv (W64.ofNat 0)] := by decide

/-- **On the machine, the compiled bytes emit the same**: four `write`s, to descriptors 1, 2, 4 and 5. -/
theorem sinks_on_machine :
    (Slice.Rv.run (code (genP (compile sinks))) env0 100
      (init (code (genP (compile sinks))) (Slice.Slots.encBytes (words4 0x0807060504030201 0x1817161514131211 0 0)) env0)).ev =
      [.emit "out" b0, .emit "log" b1, .emit "sql" (b0 ++ b1), .emit "fs" b1, Slice.retEv (W64.ofNat 0)] := by
  decide +kernel

/-! ## The lowering's rule, both ways -/

def one (k : String) : Prog := { inputs := ["x0"], body := .emitB k ["x0"], ret := lit 0 }

/-- **Accepted**: the four sinks. **Refused**: a name the machine has no descriptor for, a sink's name in capitals, the empty name, and the
    monitor's, which is not a sink. -/
theorem sink_rules :
    okP (compile (one "out")) = true ∧ okP (compile (one "log")) = true ∧ okP (compile (one "sql")) = true ∧
    okP (compile (one "fs")) = true ∧ okP (compile sinks) = true ∧
    okP (compile (one "err")) = false ∧ okP (compile (one "OUT")) = false ∧ okP (compile (one "")) = false ∧
    okP (compile (one "monitor")) = false := by
  decide

/-! ## Constant time: only `out` is erased -/

/-- Only input 0 is secret. -/
def sec0 (k : Nat) : Bool := decide (k = 0)

/-- **`ctOutCheck` erases the output to `out` and no other**: the secret word written to `out` is accepted, as RC-02's `put1` is; written to
    `log`, `sql` or `fs` it is refused, because an observer of constant time with an output (`noOut`) still reads those sinks. -/
theorem ctOut_only_out :
    CT.ctOutCheck sec0 (one "out") = true ∧ CT.ctOutCheck sec0 (one "log") = false ∧
    CT.ctOutCheck sec0 (one "sql") = false ∧ CT.ctOutCheck sec0 (one "fs") = false := by
  decide

end LCore.Slice2.Sinks
