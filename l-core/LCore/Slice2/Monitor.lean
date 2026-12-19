/-
  L-IO step 3b: the monitor's events from the language. `mon rec` is one step that emits `Slice.Rv.monEv rec`: the event the machine
  reads when these bytes are written to the monitor's descriptor, 3. `check r`, `read r` and `release r` are records of kind 1, 2 and 3.

  On the machine the record is stored past the 256 slots (`Lower.recBase`, the data segment's byte 2048), a byte at a time, then written
  with one `write(3, recBase, |rec|)` (`Lower.exec_mon`). No slot is touched. The lowering refuses a record the monitor would not read
  (`Lower.okC`), so the compiled program never aborts on one. At the source such a record emits nothing.

  The monitor permits every check (`research/2026-12/L-IO-DESIGN.md`). How a refusal enters the run is MED-01's.
-/
import LCore.Slice2.Sinks

namespace LCore.Slice2.Monitor

open Slice (W64 Expr)
open Slice.Rv
open Slots (compile)
open Lower (genP okP)
open Ops (lit)
open Bytes (words4 src)

set_option maxRecDepth 100000

/-- A record: the kind byte, then the name's characters. -/
def recOf (k : Nat) (name : String) : List Nat := k :: name.toList.map Char.toNat

def check (r : String) : Cmd := .mon (recOf 1 r)
def read (r : String) : Cmd := .mon (recOf 2 r)
def release (r : String) : Cmd := .mon (recOf 3 r)

/-- **A guarded access**: check `db`, mark the read, write a query to `sql`, release `db`, and log. -/
def guarded : Prog where
  inputs := ["x0", "x1"]
  body := .seq (check "db") (.seq (read "db") (.seq (.emitB "sql" ["x0"]) (.seq (release "db") (.emitB "log" ["x1"]))))
  ret := lit 0

def b0 : List Nat := [1, 2, 3, 4, 5, 6, 7, 8]
def b1 : List Nat := [0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17, 0x18]

/-- **On the source**: the monitor's three events around the query, in order, then the log and the result. -/
theorem guarded_src :
    (src guarded 20 (words4 0x0807060504030201 0x1817161514131211 0 0)).ev =
      [.check "db", .read "db", .emit "sql" b0, .release "db", .emit "log" b1, Slice.retEv (W64.ofNat 0)] := by decide

/-- **On the machine, the compiled bytes show the same events**: three records written to descriptor 3 and two outputs. -/
theorem guarded_on_machine :
    (Slice.Rv.run (code (genP (compile guarded))) env0 200
      (init (code (genP (compile guarded))) (Slice.Slots.encBytes (words4 0x0807060504030201 0x1817161514131211 0 0)) env0)).ev =
      [.check "db", .read "db", .emit "sql" b0, .release "db", .emit "log" b1, Slice.retEv (W64.ofNat 0)] := by
  decide +kernel

/-! ## The lowering's rule, both ways -/

def one (c : Cmd) : Prog := { inputs := ["x0"], body := c, ret := lit 0 }

/-- A name of 32 bytes, the longest the monitor reads, and one of 33. -/
def n32 : String := "abcdefghijklmnopqrstuvwxyz012345"
def n33 : String := n32 ++ "6"

/-- **Accepted**: each kind, the one-byte name `!` and the last printable `~`, a name of 32 bytes. **Refused**: kinds 0 and 4, an empty
    name, a space, a name of 33 bytes, an empty record. -/
theorem mon_rules :
    okP (compile (one (check "db"))) = true ∧ okP (compile (one (read "db"))) = true ∧
    okP (compile (one (release "db"))) = true ∧ okP (compile (one (check "!"))) = true ∧ okP (compile (one (check "~"))) = true ∧
    okP (compile (one (check n32))) = true ∧ okP (compile guarded) = true ∧
    okP (compile (one (.mon (recOf 0 "db")))) = false ∧ okP (compile (one (.mon (recOf 4 "db")))) = false ∧
    okP (compile (one (check ""))) = false ∧ okP (compile (one (check "d b"))) = false ∧
    okP (compile (one (check n33))) = false ∧ okP (compile (one (.mon []))) = false := by
  decide

/-- **The longest name, on the machine**: 33 bytes stored past the slots and written as one record. -/
theorem n32_on_machine :
    (Slice.Rv.run (code (genP (compile (one (check n32))))) env0 200
      (init (code (genP (compile (one (check n32))))) (Slice.Slots.encBytes (words4 0 0 0 0)) env0)).ev =
      [.check n32, Slice.retEv (W64.ofNat 0)] := by
  decide +kernel

/-- **A record the monitor does not read emits nothing at the source**, and the lowering refuses it (`mon_rules`). -/
theorem junk_src : (src (one (.mon (recOf 4 "db"))) 10 (words4 0 0 0 0)).ev = [Slice.retEv (W64.ofNat 0)] := by decide

/-! ## The checkers: a monitor event shows nothing secret -/

/-- Only input 0 is secret. -/
def sec0 (k : Nat) : Bool := decide (k = 0)

/-- **The records are constants**: `sliceCheck` and `ctCheck` accept `guarded` with `x0` secret only where `x0` is not written out, and the
    monitor's steps change nothing about that. -/
theorem guarded_rules :
    sliceCheck (fun _ => false) guarded = true ∧ sliceCheck sec0 guarded = false ∧
    sliceCheck sec0 { guarded with body := .seq (check "db") (.seq (read "db") (release "db")) } = true ∧
    CT.ctCheck sec0 { guarded with body := .seq (check "db") (.seq (read "db") (release "db")) } = true := by
  decide

end LCore.Slice2.Monitor
