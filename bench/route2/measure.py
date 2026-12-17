#!/usr/bin/env python3
"""ROUTE2-01 step 1: route 2's kernels on one export, each alone, then all side by side.

    python3 bench/route2/measure.py EXPORT.ndjson OUT.tsv [alone|together|both]

The commands are export-check.sh's, copied here (it is Ring 0 and prints no times). Each row is
one kernel run: mode, kernel, exit code, wall seconds, peak resident MB (ru_maxrss of that child).
A nonzero exit is recorded, not hidden: a measurement of a refusal is still a measurement.
"""
import json, os, resource, subprocess, sys, tempfile, time

exp, out = sys.argv[1], sys.argv[2]
mode = sys.argv[3] if len(sys.argv) > 3 else "both"  # alone | together | both | scheduled | lean4lean
lean = subprocess.check_output(["elan", "which", "lean"], text=True).strip()
b = os.path.dirname(lean)
tmp = tempfile.mkdtemp()
cfg = os.path.join(tmp, "nanoda.json")
json.dump({"export_file_path": exp, "use_stdin": False,
           "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
           "unpermitted_axiom_hard_error": False, "num_threads": 1,
           "nat_extension": True, "string_extension": True, "print_success_message": True},
          open(cfg, "w"))
root = subprocess.check_output(["git", "rev-parse", "--show-toplevel"], text=True).strip()
K = [("axioms", ["python3", f"{root}/tools/gate/export-axioms.py", exp]),
     ("lean", [f"{b}/leanchecker", "--silent", "--from-export", exp]),
     ("paranoid", [f"{b}/leanchecker-paranoid", "--silent", "--from-export", exp]),
     ("lean4lean", [f"{b}/lean4lean", "--import", exp]),
     ("nanoda", ["bash", "-c", 'ulimit -s unlimited && exec "$0" "$1"', f"{b}/nanoda_bin", cfg]),
     ("con-leche", [f"{b}/con-leche", exp]),
     ("con-ron", [f"{b}/con-ron", exp])]

def start(cmd):
    return subprocess.Popen(cmd, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)

def reap(p):
    _, status, ru = os.wait4(p.pid, 0)
    return os.waitstatus_to_exitcode(status), ru.ru_maxrss // 1024

rows = []
if mode in ("alone", "both"):
    for name, cmd in K:
        t = time.time(); p = start(cmd); rc, mb = reap(p)
        rows.append(("alone", name, rc, round(time.time() - t, 1), mb)); print(rows[-1], flush=True)
if mode in ("together", "both"):
    t0 = time.time(); ps = {start(cmd).pid: name for name, cmd in K}
    while ps:
        pid, status, ru = os.wait4(-1, 0)
        rows.append(("together", ps.pop(pid), os.waitstatus_to_exitcode(status),
                     round(time.time() - t0, 1), ru.ru_maxrss // 1024)); print(rows[-1], flush=True)
    rows.append(("together", "ALL", 0, round(time.time() - t0, 1), 0))
if mode == "scheduled":
    # At most one kernel per CPU, longest first (the order of the alone times on this host),
    # the next starting as one finishes: the same six checks, less contention.
    order = ["lean4lean", "paranoid", "nanoda", "lean", "con-leche", "con-ron", "axioms"]
    queue = [k for n in order for k in K if k[0] == n]
    t0 = time.time(); ps = {}
    while queue or ps:
        while queue and len(ps) < (os.cpu_count() or 1):
            name, cmd = queue.pop(0); ps[start(cmd).pid] = name
        pid, status, ru = os.wait4(-1, 0)
        rows.append(("scheduled", ps.pop(pid), os.waitstatus_to_exitcode(status),
                     round(time.time() - t0, 1), ru.ru_maxrss // 1024)); print(rows[-1], flush=True)
    rows.append(("scheduled", "ALL", 0, round(time.time() - t0, 1), 0))
if mode == "lean4lean":
    t = time.time(); rc, mb = reap(start(dict(K)["lean4lean"]))
    rows.append(("alone", "lean4lean", rc, round(time.time() - t, 1), mb)); print(rows[-1], flush=True)
with open(out, "w") as f:
    f.write(f"# host: {os.cpu_count()} cpus; export: {os.path.basename(exp)} {os.path.getsize(exp) // 2**20} MB\n")
    f.write("mode\tkernel\texit\tseconds\tpeak_mb\n")
    for r in rows: f.write("\t".join(map(str, r)) + "\n")
