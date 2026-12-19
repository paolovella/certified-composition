---
id: L-IO
title: "Named sinks and the monitor's events on the machine: emit to more than one sink, and check, read and release as events of rvLang, compared with QEMU"
ring: 1
tier: G-X
milestone: M3 (2027-01-08)
deps: [RC-03]
closes: ['VULN-COVERAGE §3.0: rows 3, 4, 7 and 14 observe Ev.check, Ev.read, Ev.release and Ev.emit at named sinks, and the machine produces only Ev.emit "out"']
acceptance: a run of rvLang produces Ev.emit at two sinks or more and Ev.check, Ev.read and Ev.release; the source language has a command for each, carried by both passes with no kernel change; QEMU agrees with the model on each new behaviour, with a broken model for each; every existing literal image is byte-for-byte unchanged, and every existing certificate still transfers
kill: if an event cannot be produced without a change to Kernel/Obs.lean, or the passes' cover and low_cover fail on the new commands, stop and report
status: in-progress
---

## Plan

From [`PLAN-2026-11`](../PLAN-2026-11.md) §3, Track A, 2026-11-30 to 2026-12-11. Every row that is not about secrets or cost observes an event the machine cannot yet produce. This item adds the events and no certificate.

Today `sysWriteStep` (`Slice/Rv.lean`) accepts descriptor 1 only and produces `Ev.emit "out"`. Any other descriptor faults.

1. **A design note first**, `research/2026-11/L-IO-DESIGN.md`, which settles three things before any Lean:
   - which descriptors are sinks, and their names (the starting proposal: 1 `out`, 2 `log`, and one each for `sql` and `fs`);
   - how `check r`, `read r` and `release tag` appear on a real machine. The starting proposal is a fixed record written to a monitor descriptor, which the model reads as `Ev.check`, `Ev.read` or `Ev.release`. Then QEMU's run shows each event in a file, and the comparison is byte for byte;
   - where a resource's bytes come from. The starting proposal is a stated region of the input, with `read r` marking the access, as `UCmd` does.
   The note states the trust assumption: the monitor reads its descriptor, and is an oracle.
2. **The machine.** The model accepts the stated descriptors and maps each to its event. QEMU comparison in `rv_diff.py`, and a broken model for each: a wrong sink, a dropped event, a record one byte short.
3. **The language.** `emitTo sink`, `check r`, `read r` and `release tag` in `Slice2/Source.lean`, through `Slots.lean` and `Lower.lean`. Mutants in `slice2_low_mut.py`.
4. **The C reading.** How the front end reads a call to a stated monitor function, in a READING note, tested against clang.
5. **Unchanged:** the seven literal images and their QEMU comparisons, rerun.

## Log

- 2026-12-19, **started**, on the user's "keep working on the project", as Track A's next item after RC-03. On branch `claude/nifty-maxwell-5s28l9`,
  which stacks on `rc-03/image`, as RC-03 stacked on `cpp-01/front`.
- 2026-12-19, **step 1 done: the design** ([`L-IO-DESIGN`](../research/2026-12/L-IO-DESIGN.md), filed under the month it was written).
  - Every event is a `write`, and the descriptor says what it is: 1 `out`, 2 `log`, 4 `sql`, 5 `fs`, and 3 the monitor.
  - A monitor record is a kind byte (1 `check`, 2 `read`, 3 `release`) and a name of 1 to 32 printable bytes without a space.
  - `read r` marks an access; the resource's bytes are a stated region of the input.
  - **The monitor permits every check in this item.** `UCmd`'s can refuse, and a refusal ends the run. How a refusal enters `rvLang` is `MED-01`'s.
  - **Kill rule, first half, not reached:** `Kernel/Obs.lean` already has `check`, `read`, `emit` and `release`, and `Step.out` already carries any event.
- 2026-12-19, **step 2 done: the machine** (`Slice/Rv.lean`).
  - `sinkOf`, `monFd`, `nameOk`, `monEv` and `writeEv` are new. `sysWriteStep` asks `writeEv` for the event, and aborts where it has none.
    Descriptor 1 gives `.emit "out"` as before.
  - **One proof changed**, in `Slice2/Lower.lean`'s `emitB` step: the descriptor is now read through `writeEv`, so the condition loses its
    `fd = 1` conjunct and the rewrite gains `(m₄.get 10).val = 1`. No statement changed.
  - **Every existing literal image and certificate builds unchanged** (`lake build` of `l-core`, 45 jobs).
  - **Witnesses, by `decide`:** `ioProbe_events`, one run of `rvLang` that shows `check`, `read`, `release`, `emit "sql"` and `emit "fs"` in order,
    then the result; and `ioProbe_bad_kind`, refused: the same program with a record of kind 4 shows no event and aborts.
  - **lean4lean accepts the module** (`LCore.Slice.Rv`, 348 MB export) in 90 s under a 6 GB cap, before CI, as RC-03's lesson says.
  - **QEMU** (receipt `lio-step2-rvdiff`): **73 cases, 671 steps, 0 failed**, 16 new.
    - `rv_diff.py` now runs each case with descriptors 3, 4 and 5 open on files, and compares stderr and those files with what the model's events
      say each descriptor holds. A monitor event is written back as its record, so a misread record cannot match.
    - New exact cases: each sink, all four sinks in one run, each monitor kind, three records in sequence, a 32-byte name, the name's edge bytes.
    - New stated deviations, each the model aborting where Linux writes: a 33-byte name, an empty name, a space, kinds 0 and 4, an empty record,
      and descriptor 6. Descriptor 2's old deviation case became the exact case `write_log`.
    - Checked by eye that the comparison is not empty: `write_every_sink` holds `ABB`, `CD`, `EF` and `GH` on 1, 2, 4 and 5, and `mon_sequence`
      `\x01db\x02db\x03db` on 3, equal under QEMU.
  - **Broken models** (receipt `lio-step2-rvmut2`): **67, all caught**, 12 new: any descriptor taken as `out`, the log emitted as `out`, `sql` at
    descriptor 6, the `fs` sink dropped, the monitor at descriptor 6, records taken as bytes, `read` taken as `check`, `release` as `read`, a name one
    byte short, a name that accepts a space, a cap of 33, an empty name.
    - The first run stopped at its uniqueness assert: RC-02's "bytes reversed" mutant named the `.emit "out" (…)` text this step removed. Retargeted
      to `writeEv`'s argument; the assert is what kept it from silently testing nothing.
  - **The thirteen image comparisons, rerun** (receipt `lio-step2-images`, 1291 s): all 0 failed, each with its vacuity line.
  - **For the user, a question of ring.** PLAN-2026-10 §1 puts "the RISC-V model" in Ring 0. `ring0.lock` does not cover `Slice/Rv.lean`, and
    PLAN-2026-11 §7 makes an edit to it the standard pattern for an item, as RC-02 and W32-01 did. This item follows PLAN-2026-11. Nothing merges
    without the user while `AUTONOMY` is `off`.
  - **Lowering mutants** (receipt `lio-step2-lowmut`): running when this entry was committed; the result is the next entry.
- 2026-12-19, **step 2's lowering mutants: 80 of 86 run, all killed, then cut off.** The container restarted at 21:40 and the job ended on
  `signal TERM` (its end receipt says so). The six not run are covered by step 3a's run of the whole list, 93 mutants, on the 3a tree,
  which changes the same lowering.
- 2026-12-19, **step 3's plan, in two parts** (written before its code).
  - **3a, sinks.** `emitB` gains its sink: `emitB k names`, `k` one of `out`, `log`, `sql` and `fs`, in `Source`, `Slots`, `Lower` and
    every proof that matches on it. The lowering is the same five instructions with `a0 := fdOf k`. The checker refuses any other `k`.
    Every existing program becomes `emitB "out"`, with the same image byte for byte (the seven literal comparisons, rerun). Mutants: the
    lowering sends `log` to descriptor 1, `sql` to 5; the checker accepts an unknown sink.
  - **3b, the monitor.** `check r`, `read r` and `release r` lower to constant stores of the record into reserved slots past the program's
    variables, then one `write(3, …, 1 + |r|)`. That needs `emitB`'s length in bytes rather than words, and a proof that the reserved slots
    are outside `Rel`. Mutants: a wrong kind byte, a record one byte short, a reserved slot that overlaps a variable.
- 2026-12-19, **3b's plan changed before its code: a scratch record, not reserved slots.** `Lower.Inv` constrains slots 0 to 255 only, the
  first 2048 bytes of the 4096-byte data region. The record goes past them, at `dataBase + 2048`: `addi x9, x7, 2047`, then per byte
  `addi x8, x0, b` and `sb x8, (1 + i)(x9)`, then the five-instruction `write(3, x9 + 1, 1 + |r|)`. No slot is touched, so `Rel` and the
  slot allocation stay as they are, and `Inv` holds by `load8` of a slot address being blind to a byte store past slot 255.
  - Source and slots: one command `mon kind r`, `kind` one of `check`, `read`, `release`, emitting `.check r`, `.read r` or `.release r`
    and leaking nothing at the source. The lowering's check refuses a name `Slice.Rv.nameOk` refuses.
  - Mutants: a wrong kind byte, a record one byte short, the record written over slot 255, the name check dropped, `read` emitted as
    `check` at the source.
- 2026-12-19, **step 3a done: named sinks.**
  - `emitB k names` in `Source`, `Slots`, `Lower` and `Chunk`: `.emit k`, lowered with `a0 := fdOf k` (`out` 1, `log` 2, `sql` 4, `fs` 5).
    The lowering's `okC` refuses a sink unless `Slice.Rv.sinkOf (fdOf k) = some k` (`sinkOk`). `exec_emitB` takes that as a hypothesis and
    reads the event back through `writeEv`. Every existing program is `emitB "out"`; the literal images build unchanged (`lake build`, 46 jobs).
  - **A decision in `CTOut`**: `eraseC` erases `emitB "out"` only. An output to `log`, `sql` or `fs` stays, and `ctCheck` judges it, so
    a secret written there is refused. `noOut` hides `out` and the result, as before, and nothing else.
  - **Witnesses** (`Slice2/Sinks.lean`): `sinks_src` and `sinks_on_machine`, one output to each sink in order, by `decide` and
    `decide +kernel`; `sink_rules`, the four sinks accepted and `err`, `OUT`, the empty name and `monitor` refused; `ctOut_only_out`. A
    planted wrong byte breaks both run theorems. lean4lean accepts the module's export (388 MB) in 148 s under a 6 GB cap.
  - **QEMU** (receipt `lio-3a-outdiff`): `out_diff.py` now opens descriptors 4 and 5 on files and compares stderr, `sql` and `fs` with the
    model's sinks on every run. 9 runs, 0 failed, two of them `sinks`, with a vacuity line that each writes to all four.
  - **Mutants**: lowering, 93 of 93 killed (receipt `lio-3a-lowmut`, 1532 s), 7 new: every sink to stderr, `log` to descriptor 1, `sql` to
    5, `fs` to the monitor, every name a sink, a name a sink if it has a descriptor, the frame or the source emitting every output as `out`.
    `ctOutCheck`, 5 of 5 (`lio-3a-ctoutmut`), one new: `eraseC` erases every sink. The source checker, 26 of 26 (`lio-3a-slice2mut`).
    The anchors of `cfront_mut.py` and `slice2_mut.py` moved with the constructor; each still occurs once.
  - `tools/axioms.expected` regenerated: 24 new declarations (step 2's and 3a's), no footprint changed. It is a Ring 0 file, regenerated
    by `tools/axioms.sh`; the user's key merges it with the rest.
  - **CI** (receipt `lio-3a-ci`, 1369 s): exit 0, every step that ran passed; route 2's six kernels accept the export in 411 s. Verus is
    absent on this host, a reported status.
- 2026-12-19, **step 3b done: the monitor's events from the language.**
  - **A change from the plan, made while building**: the source command is `mon rec`, carrying the record's bytes, and its event is
    `Slice.Rv.monEv rec`, the machine's own reading. Source and machine agree on a record by definition, and no second decoder or string
    round trip is trusted. `check r`, `read r` and `release r` are records of kind 1, 2 and 3 (`Monitor.recOf`). A record the monitor
    would not read emits nothing at the source (`junk_src`), and the lowering refuses it (`okC`: `(monEv rec).isSome`).
  - **The lowering** (`Lower.lean`): `x9 := x7 + 2047`; per byte `addi x8, x0, b` and `sb x8, (1 + i)(x9)` (`genRec`); then
    `write(3, recBase, |rec|)`. `recBase` is the data segment's byte 2048. `inv_store_past`: a byte store at or past it leaves every slot's
    `load8` alone, so `Inv` holds and the slots pass is unchanged. `exec_genRec` stores the bytes by induction on the record;
    `exec_mon` runs the command and emits `monEv rec`. `monEv_bounds`: an accepted record has at most 33 bytes, each below 128.
  - Every proof that matches on a command gained its case: `Source` (`monTick`, its `ext`, `out`, `cost` and `lk` lemmas), `Slots`,
    `Chunk`, `Pass`, `Budget`, `CT` (`monTick_view_congr`) and `CTOut` (a record is not erased; it shows nothing secret).
  - **Witnesses** (`Slice2/Monitor.lean`): `guarded_src` and `guarded_on_machine`, check, read, a query to `sql`, release and a log line
    in order; `n32_on_machine`, the longest name; `mon_rules`, each kind, `!`, `~` and a 32-byte name accepted, kinds 0 and 4, the
    empty name, a space, 33 bytes and the empty record refused; `guarded_rules`, the checkers as before with records in the program. A
    planted wrong event breaks all three run theorems. lean4lean accepts the module's export (389 MB) in 161 s under a 6 GB cap.
  - **QEMU** (receipt `lio-3b-outdiff`): `out_diff.py` opens descriptor 3 on a file and compares it with the model's monitor events
    written back as records. 11 runs, 0 failed; `guarded` wrote `01 64 62 02 64 62 03 64 62` and `n32` its 33 bytes, equal to the model,
    each with a vacuity line that the records are not empty.
  - **Mutants**: lowering, 102 of 102 killed (`lio-3b-lowmut`, 1548 s), 9 new: a record byte stored plus one, written one byte short,
    over slot 255, to stdout; any record accepted; the stores leaking no address; the frame showing no event; the source dropping the
    events; the model reading kind 2 as `check`. Source checker, 27 of 27 (`lio-3b-slice2mut`), one new: the taint rule forgetting every
    secret at a record. `ctOutCheck`, 5 of 5 (`lio-3b-ctoutmut`).
  - `Rv.lean`'s header, a **correction of record**: from step 2 (2026-12-19) until this entry it said ~~a `write` to another descriptor
    [than 1] … writes or returns an error~~ on the real machine while the model aborts. Descriptors 2 to 5 have been modelled since step 2;
    it now names descriptors other than 1 to 5 and unread monitor records.
  - `tools/axioms.expected` regenerated: 43 new declarations; `genC_length` and `genP_length` now also use `Quot.sound`. No claim names
    either footprint (check-claims clean).
  - **CI** (receipt `lio-3b-ci`, 1226 s): exit 0, every step that ran passed; route 2's six kernels accept the export in 388 s. Verus is
    absent on this host, a reported status. **Next: step 4**, the C reading of a call to a stated monitor function, tested against clang.
