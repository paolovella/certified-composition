#!/usr/bin/env python3
"""RC-02 step 3: compiled outputs under QEMU, against the model.

For `put1` (one byte stored, then the word written) and `addOne` (16 bytes each plus one, then written), on several inputs: the image the
model compiles is run under qemu-riscv64, and its stdout and exit status must equal the model's emitted bytes and result. L-IO: `sinks`
writes to each sink, and the run's stderr and descriptors 4 and 5, opened on files, must equal the model's `log`, `sql` and `fs` bytes; every
run's other sinks must be empty, as the model's are. `guarded` and `n32` write monitor records: descriptor 3, opened on a file, must hold the
model's `check`, `read` and `release` events written back as records. Vacuity: a harness that flips one byte of the model's expected output is seen to
disagree, the outputs differ between inputs, and `sinks` writes bytes to all four.

Usage, from l-core/: python3 test/out_diff.py <scratch directory>
"""
import os
import struct
import subprocess
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from image2_diff import elf  # noqa: E402

CASES = [("put1", 0x1122334455667788, 0), ("put1", 0, 0), ("put1", 2 ** 64 - 1, 0),
         ("addOne", 0, 0), ("addOne", 0x0102030405060708, 0xfffefdfcfbfaf9f8), ("addOne", 2 ** 64 - 1, 2 ** 64 - 1),
         ("addOne", 0x00ff00ff00ff00ff, 0x7f807f807f807f80),
         ("sinks", 0x0807060504030201, 0x1817161514131211), ("sinks", 0, 2 ** 64 - 1),
         ("guarded", 0x0807060504030201, 0x1817161514131211), ("n32", 0, 0)]


def main():
    d = os.path.abspath(sys.argv[1])
    os.makedirs(d, exist_ok=True)
    g = subprocess.run(["lake", "env", "lean", "--run", "test/OutPred.lean", d],
                       input="".join(f"{n} {a} {b}\n" for n, a, b in CASES), capture_output=True, text=True)
    if g.returncode != 0:
        sys.exit(f"prediction failed: {g.stdout[-1500:]} {g.stderr[-800:]}")
    preds, cur = [], None
    for line in open(f"{d}/pred.txt"):
        t = line.split()
        if t[0] == "CASE":
            cur = {"name": t[1], "a": int(t[2]), "b": int(t[3])}
            preds.append(cur)
        elif t[0] == "IMG":
            cur["img"] = bytes(int(v) for v in t[1:])
        elif t[0] in ("OUT", "LOG", "SQL", "FS", "MON"):
            cur[t[0].lower()] = bytes(int(v) for v in t[1:])
        elif t[0] == "RET":
            cur["ret"], cur["outcome"] = int(t[1]), t[2]
    bad = 0
    outs = set()
    for k, c in enumerate(preds):
        p = f"{d}/o{k}"
        with open(p, "wb") as f:
            f.write(elf(c["img"], struct.pack("<QQ", c["a"], c["b"])))
        os.chmod(p, 0o700)
        q3, q4, q5 = f"{d}/o{k}.fd3", f"{d}/o{k}.fd4", f"{d}/o{k}.fd5"
        r = subprocess.run(["bash", "-c", 'exec "$@" 3>"$Q3" 4>"$Q4" 5>"$Q5"', "_", "qemu-riscv64", p], capture_output=True,
                           timeout=60, env={**os.environ, "Q3": q3, "Q4": q4, "Q5": q5})
        mon, sql, fs = open(q3, "rb").read(), open(q4, "rb").read(), open(q5, "rb").read()
        ok = (c["outcome"].endswith("done") and r.stdout == c["out"] and r.returncode == c["ret"] % 256 and r.stderr == c["log"]
              and sql == c["sql"] and fs == c["fs"] and mon == c["mon"])
        if c["name"] == "sinks":
            full = all(len(c[s]) > 0 for s in ("out", "log", "sql", "fs"))
            print(f"{'ok  ' if full else 'FAIL'} vacuity: sinks writes to all four sinks")
            bad += not full
            print(f"     log {r.stderr.hex()} model {c['log'].hex()}; sql {sql.hex()} model {c['sql'].hex()}; fs {fs.hex()} model {c['fs'].hex()}")
        if c["name"] in ("guarded", "n32"):
            nonempty = len(c["mon"]) > 0
            print(f"{'ok  ' if nonempty else 'FAIL'} vacuity: {c['name']} writes monitor records")
            bad += not nonempty
            print(f"     monitor {mon.hex()} model {c['mon'].hex()}")
        bad += not ok
        outs.add((c["name"], c["out"]))
        print(f"{'ok  ' if ok else 'FAIL'} {c['name']:7} {c['a']:#018x} {c['b']:#018x}: stdout {r.stdout.hex()} model {c['out'].hex()}, "
              f"rc {r.returncode} model {c['ret']}")
        if k == 0:
            flipped = bytes([c["out"][0] ^ 1]) + c["out"][1:]
            seen = r.stdout != flipped
            print(f"{'ok  ' if seen else 'FAIL'} vacuity: a flipped expected byte disagrees")
            bad += not seen
    distinct = len({o for n, o in outs if n == "addOne"}) == 4
    print(f"{'ok  ' if distinct else 'FAIL'} vacuity: addOne's four inputs give four outputs")
    bad += not distinct
    print(f"out-diff: {len(preds)} runs, {bad} failed")
    return 1 if bad else 0


sys.exit(main())
