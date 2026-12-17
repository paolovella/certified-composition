#!/usr/bin/env python3
"""ROUTE2-01 step 3: which declarations an export holds, and whether parts cover a whole.

    python3 bench/route2/decls.py WHOLE.ndjson PART.ndjson...

Reads lean4export 3.1 NDJSON. A declaration is a line whose key is one of DECL_KINDS; its name is
the name index it carries, resolved through the "in" lines. Inductives count their types,
constructors and recursors. Prints, per file, its size and declaration count, then the
declarations of WHOLE in no part. Exit 1 if there are any, so it can be a gate's rule.
"""
import json, os, sys

DECL_KINDS = {"thm", "def", "opaque", "axiom", "quot", "inductive"}

def names_of(path):
    names = {0: ""}
    out = set()
    def nm(i):
        return names[i]
    def collect(o):
        # any dict with a "name" field that is an int index, inside a declaration
        if isinstance(o, dict):
            if isinstance(o.get("name"), int) and ("type" in o or "levelParams" in o):
                out.add(nm(o["name"]))
            for v in o.values(): collect(v)
        elif isinstance(o, list):
            for v in o: collect(v)
    with open(path) as f:
        for line in f:
            d = json.loads(line)
            if "in" in d:
                if "str" in d:
                    p = d["str"]; names[d["in"]] = (nm(p["pre"]) + "." if p["pre"] else "") + p["str"]
                elif "num" in d:
                    p = d["num"]; names[d["in"]] = (nm(p["pre"]) + "." if p["pre"] else "") + str(p["i"])
                continue
            k = next(iter(d))
            if k in DECL_KINDS:
                collect(d[k])
    return out

whole, parts = sys.argv[1], sys.argv[2:]
W = names_of(whole)
print(f"{os.path.basename(whole)}\t{os.path.getsize(whole) // 2**20} MB\t{len(W)} declarations")
U = set()
for p in parts:
    P = names_of(p); U |= P
    print(f"{os.path.basename(p)}\t{os.path.getsize(p) // 2**20} MB\t{len(P)} declarations")
missing = sorted(W - U)
print(f"in the whole and in no part: {len(missing)}")
for n in missing[:20]: print("  " + n)
extra = len(U - W)
print(f"in a part and not in the whole: {extra}")
sys.exit(1 if missing else 0)
