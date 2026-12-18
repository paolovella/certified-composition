#!/usr/bin/env bash
# Witnesses for route 2's scheduling and cache (ROUTE2-01 (d), (e)), each accepted and refused.
#
#   tools/gate/export-cache-witness.sh     (prints one line per case, then a count; exit 1 on any failure)
#
# On a small real export (tools/gate/witness/'s package with one ordinary theorem, so the axiom scan
# runs for real) and stand-in kernels (EXPORT_CHECK_BIN): scripts that log when they start and stop,
# sleep, and accept unless FAKE_REFUSE names them. A temporary EXPORT_CHECK_CACHE, so no real entry is
# touched. Seconds, not minutes.
set -uo pipefail
cd "$(git rev-parse --show-toplevel)"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
pass=0; failn=0
ok()  { echo "  ok    $1"; pass=$((pass + 1)); }
bad() { echo "  FAIL  $1"; failn=$((failn + 1)); }

pkg="$tmp/pkg"
mkdir -p "$pkg" && cp tools/gate/witness/lakefile.toml tools/gate/witness/lean-toolchain \
  tools/gate/witness/lake-manifest.json "$pkg/"
echo "theorem gate_witness_ok : (1 : Nat) + 1 = 2 := rfl" > "$pkg/GateWitness.lean"
( cd "$pkg" && lake build >/dev/null 2>&1 && lake env leanexport GateWitness > "$tmp/e.ndjson" ) ||
  { echo "export-cache witness: the witness package does not build or export"; exit 1; }

fb="$tmp/bin"; mkdir -p "$fb"
for f in leanchecker leanchecker-paranoid lean4lean nanoda_bin con-leche con-ron; do
  cat > "$fb/$f" <<EOF
#!/usr/bin/env bash
echo "start \$(date +%s.%N) $f" >> "\$FAKE_LOG"
sleep "\${FAKE_SLEEP:-0.3}"
echo "end \$(date +%s.%N) $f" >> "\$FAKE_LOG"
[ "\${FAKE_REFUSE:-}" = "$f" ] && { echo "$f refuses"; exit 1; }
exit 0
EOF
  chmod +x "$fb/$f"
done
export EXPORT_CHECK_BIN="$fb" EXPORT_CHECK_CACHE="$tmp/cache" FAKE_LOG="$tmp/fake.log"
run() {  # run EXPORT [VAR=VALUE...]: one gate run; output in $tmp/out, rc in $rc, kernels started in $starts
  local e="$1"; shift
  : > "$FAKE_LOG"
  env "$@" bash tools/gate/export-check.sh "$e" > "$tmp/out" 2>&1; rc=$?
  starts=$(grep -c '^start' "$FAKE_LOG")
}
overlap() {  # the largest number of stand-ins running at once, from the log
  sort -k2,2n "$FAKE_LOG" | awk '$1=="start"{n++; if(n>m)m=n} $1=="end"{n--} END{print m+0}'
}

# The cache, accepted.
run "$tmp/e.ndjson"
[ "$rc" = 0 ] && [ "$starts" = 6 ] && grep -q '^export-check: cached as ' "$tmp/out" &&
  ok "a first run misses, runs all six and writes an entry" || bad "first run (rc $rc, $starts started)"
run "$tmp/e.ndjson"
[ "$rc" = 0 ] && [ "$starts" = 0 ] && grep -q '^export-check: cache hit ' "$tmp/out" &&
  ok "the same export hits and runs none" || bad "second run (rc $rc, $starts started)"
run "$tmp/e.ndjson" EXPORT_CHECK_NOCACHE=1
[ "$rc" = 0 ] && [ "$starts" = 6 ] && ! grep -q 'cache hit\|cached as' "$tmp/out" &&
  ok "NOCACHE runs all six and writes nothing" || bad "NOCACHE (rc $rc, $starts started)"
run "$tmp/e.ndjson" EXPORT_CHECK_ONLY="axioms nanoda"
[ "$starts" = 1 ] && ! grep -q 'cache hit\|cached as' "$tmp/out" &&
  ok "a restricted run neither hits nor writes" || bad "ONLY (rc $rc, $starts started)"

# The cache, refused.
cp "$tmp/e.ndjson" "$tmp/e2.ndjson" && tail -n 1 "$tmp/e.ndjson" >> "$tmp/e2.ndjson"
run "$tmp/e2.ndjson"
[ "$starts" = 6 ] && ! grep -q 'cache hit' "$tmp/out" &&
  ok "one line added to the export misses" || bad "changed export (rc $rc, $starts started)"
echo "# changed" >> "$fb/con-ron"
run "$tmp/e.ndjson"
[ "$starts" = 6 ] && ! grep -q 'cache hit' "$tmp/out" &&
  ok "one checker binary changed misses" || bad "changed checker (rc $rc, $starts started)"
cp "$tmp/e.ndjson" "$tmp/e3.ndjson" && head -n 1 "$tmp/e.ndjson" >> "$tmp/e3.ndjson"
n0=$(ls "$tmp/cache" | wc -l)
run "$tmp/e3.ndjson" FAKE_REFUSE=lean4lean
[ "$rc" = 1 ] && grep -q '^export-check: lean4lean REJECTS' "$tmp/out" && ! grep -q 'cached as' "$tmp/out" &&
  [ "$(ls "$tmp/cache" | wc -l)" = "$n0" ] &&
  ok "a refusing kernel fails the step and writes no entry" || bad "refusal (rc $rc)"
run "$tmp/e3.ndjson" FAKE_REFUSE=lean4lean
[ "$rc" = 1 ] && [ "$starts" = 6 ] && ok "after a refusal the next run checks again" || bad "refusal rerun (rc $rc, $starts started)"
run "$tmp/e3.ndjson"                       # accepted now: an entry for e3
entry=$(grep '^export-check: cached as ' "$tmp/out" | awk '{print $4}')
if [ -n "$entry" ] && [ -f "$tmp/cache/$entry" ]; then
  sed -i '$d' "$tmp/cache/$entry"         # the last "accepts" line dropped
  run "$tmp/e3.ndjson"
  [ "$starts" = 6 ] && ! grep -q 'cache hit' "$tmp/out" &&
    ok "an entry with one check missing is a miss" || bad "partial entry (rc $rc, $starts started)"
else bad "partial entry: no entry was written to edit"; fi
run "$tmp/e.ndjson"
! grep -qx 'export-check: all kernels accept' "$tmp/out" && grep -qx 'export-check: all stand-in kernels accept' "$tmp/out" &&
  ok "stand-ins never print the line the ci step requires" || bad "stand-in line"

# Scheduling.
run "$tmp/e.ndjson" EXPORT_CHECK_NOCACHE=1 EXPORT_CHECK_JOBS=2 FAKE_SLEEP=1
m=$(overlap)
[ "$rc" = 0 ] && [ "$starts" = 6 ] && [ "$m" = 2 ] &&
  ok "with 2 jobs, two run at once and never three" || bad "jobs 2 (rc $rc, $starts started, overlap $m)"
run "$tmp/e.ndjson" EXPORT_CHECK_NOCACHE=1 EXPORT_CHECK_JOBS=7 FAKE_SLEEP=1
m=$(overlap)
[ "$m" -ge 3 ] && ok "with 7 jobs, more than two run at once (the meter sees overlap)" || bad "jobs 7 (overlap $m)"
run "$tmp/e.ndjson" EXPORT_CHECK_NOCACHE=1 EXPORT_CHECK_JOBS=2 FAKE_REFUSE=con-ron
[ "$rc" = 1 ] && grep -q '^export-check: con-ron REJECTS' "$tmp/out" &&
  ok "scheduled, the last kernel's refusal still fails the step" || bad "scheduled refusal (rc $rc)"
run "$tmp/e.ndjson" EXPORT_CHECK_NOCACHE=1 EXPORT_CHECK_JOBS=0
[ "$rc" = 2 ] && [ "$starts" = 0 ] && ok "0 jobs is refused" || bad "jobs 0 (rc $rc)"

echo "export-cache witnesses: $pass passed, $failn failed"
[ "$failn" = 0 ]
