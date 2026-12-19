# L-IO: how the machine shows named sinks and the monitor's events

*2026-12-19, `L-IO` step 1, written before any Lean. The plan named `research/2026-11/`; it is filed under the month it was written.*

Today `rvLang` produces one kind of event: `write(1, buf, len)` is `.emit "out" bytes` (RC-02). Rows 3, 4, 7 and 14 observe `Ev.check`,
`Ev.read`, `Ev.release` and `Ev.emit` at sinks other than `"out"`. `Kernel/Obs.lean` already has all four constructors, so nothing here
changes the kernel: the kill rule's first half is not reached.

## 1. Every event is a `write`

One system call, with the descriptor saying what the bytes are. No new instruction and no new step outcome: `Step.out` already carries any
`Ev`, and `run` already puts it in order. The proofs that case on a step's outcome (`run_ext`, `run_diverge`) are unchanged.

| Descriptor | What `write(fd, buf, len)` is | Event |
|---|---|---|
| 1 | the program's output | `.emit "out" bytes` (unchanged) |
| 2 | the log | `.emit "log" bytes` |
| 3 | **the monitor**, one record per call | `.check r`, `.read r` or `.release t` |
| 4 | the query sink | `.emit "sql" bytes` |
| 5 | the path sink | `.emit "fs" bytes` |

The names are the ones the `UCmd` witnesses use (`"db"`, `"fs"` and `"log"` appear in `AllFive`, `BigHandler` and `Attack`). The table is a
definition in `Rv.lean`, so it is in the trusted model, and a sink is added by adding a row.

**A monitor record** is `len` bytes: a kind byte, then the name.
- The kind is 1 (`check`), 2 (`read`) or 3 (`release`).
- The name is 1 to 32 bytes, each printable ASCII without a space (`0x21` to `0x7e`), read as a `String` by `Char.ofNat`.
- Anything else, a record of length 1, 34 bytes or more, an unknown kind or another byte, aborts in the model.

Why bytes rather than a number per resource: the record says its name, so what QEMU's run wrote can be compared with the model's event
byte for byte, and no table of resources sits in the trusted model.

**What a `write` leaks** is unchanged: each address it reads, as `ld` does. The descriptor is a register value, so it is not leaked by
itself. A program whose descriptor depends on a secret is refused by the checkers before it reaches the machine.

## 2. Where a resource's bytes come from

`read r` marks an access, as `UCmd`'s `access` does: its event is `.read r`, and the bytes the program then uses are a stated region of
its input. The machine does not fetch them. That keeps reading a resource apart from the input's labelling, which the certificates already
cover, and keeps `read(2)` out of the model.

## 3. The monitor, and what is assumed of it

- **It is an oracle**, as PLAN-2026-11 §2 states. It reads descriptor 3, and nothing in the model or the tests checks what it does with a record.
- **In this item it permits every check.** `UCmd`'s monitor can refuse, and a refused check ends the run (`UTrace`, "abort halts"). How a
  refusal enters `rvLang`, by the monitor's answer or by its killing the process, is `MED-01`'s, which is the row that needs it. Until then a
  certificate about checks on `rvLang` is about runs in which every check was permitted, and says so.
- **On a real system** descriptors 2 to 5 must be open when the program starts. The model does not check that: it assumes it, as `CLAIM.md`
  in Rattle's model assumes 0 to 2. A closed descriptor makes Linux return `-EBADF` where the model emits the event.

## 4. How QEMU is compared

`rv_diff.py` runs each case with descriptors 3, 4 and 5 open on files of their own, as well as stdout and stderr, and compares each
descriptor's bytes with what the model's events say it should hold: the emitted bytes for a sink, the records re-encoded for the monitor.
The comparison of one run at a time is unchanged, and so is its limit: it checks the model's events against QEMU's bytes on these cases.

Broken models, one at least per new rule: a sink at the wrong descriptor, a dropped event, a record read one byte short, a kind read as
another, a name check that accepts a space.

## 5. What does not change

- Descriptor 1 keeps its event, so the seven literal images and their certificates are untouched. Step 2 checks that each still builds and
  each QEMU comparison still passes.
- Another descriptor than 1 to 5 still aborts, and stays an expected deviation.
- ~~No command in the language and no certificate yet: those are steps 3 and 4 of the item.~~ True when written (2026-12-19, step 2).
  Step 3 added the commands the same day: `emitB k names` for the four sinks (`Slice2/Sinks.lean`) and `mon rec` for monitor records
  (`Slice2/Monitor.lean`), through the slots pass and the lowering, whose certificate carries them. The C reading is step 4.

## 6. How the language writes a record (step 3b)

The source command carries the record's bytes, and its event is `Slice.Rv.monEv rec`, the machine's own reading, so the source and the
machine agree on what a record means by definition, with no second decoder. A record the monitor would not read emits nothing at the
source, and the lowering refuses it. On the machine the record is stored a byte at a time at the data segment's byte 2048, past the 256
slots that the lowering's invariant constrains, and written with one `write(3, …)`. No slot is touched, so the slots pass is unchanged.
