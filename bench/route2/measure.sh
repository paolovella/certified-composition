#!/usr/bin/env bash
# ROUTE2-01 step 1: where route 2's time goes. Measures; gates nothing.
#
#   bash bench/route2/measure.sh OUT.tsv [MODE...]   (through tools/run-job.sh, on an idle machine)
#
# One export of the root workspace, then each MODE in turn (default: alone together). Every mode runs
# all seven checks of tools/gate/export-check.sh, with the gate's commands and settings:
#   alone      one check at a time
#   together   all side by side, as the gate runs them
#   lane       the four one-thread kernels side by side; con-leche then con-ron beside them, on 4 cpus
#   staggered  the four one-thread kernels side by side; con-leche then con-ron once one has finished
# Columns:
# mode, check, exit code, wall seconds, user+system seconds, peak memory in MB.
set -uo pipefail
cd "$(git rev-parse --show-toplevel)"
out=$(realpath -m "${1:?usage: measure.sh OUT.tsv [MODE...]}"); shift
modes=("$@"); [ $# -gt 0 ] || modes=(alone together)
bin="$(lake env printenv LEAN_SYSROOT 2>/dev/null || dirname "$(dirname "$(elan which lean)")")/bin"
[ -x "$bin/leanchecker-paranoid" ] || { echo "measure: ABSENT: bundled checkers not found in $bin"; exit 2; }
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
exp="$tmp/export.ndjson"
fail=0
T=(/usr/bin/time -f '%e\t%U\t%S\t%M')
record() {  # record MODE NAME RC
  local w u s m; IFS=$'\t' read -r w u s m < <(tail -1 "$tmp/$1.$2.time")
  awk -v a="$1" -v b="$2" -v c="$3" -v w="$w" -v u="$u" -v s="$s" -v m="$m" \
    'BEGIN { printf "%s\t%s\t%s\t%.1f\t%.1f\t%d\n", a, b, c, w, u+s, m/1024 }' | tee -a "$out"
  [ "$3" = 0 ] || { echo "measure: $2 ($1) exit $3: $(tail -1 "$tmp/$1.$2.log")"; fail=1; }
}
lake build >/dev/null 2>&1 || { echo "measure: root workspace does not build"; exit 1; }
printf 'mode\tcheck\texit\twall_s\tcpu_s\tpeak_mb\n' > "$out"
"${T[@]}" -o "$tmp/once.export.time" lake env leanexport CertifiedComposition > "$exp" 2> "$tmp/once.export.log"
record once export $?
echo "export: $(stat -c %s "$exp") bytes, $(nproc) cpus"
cat > "$tmp/nanoda.json" <<JSON
{"export_file_path": "$exp", "use_stdin": false,
 "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
 "unpermitted_axiom_hard_error": false, "num_threads": 1,
 "nat_extension": true, "string_extension": true, "print_success_message": true}
JSON
names=(axioms lean paranoid lean4lean nanoda con-leche con-ron)
check() {  # check MODE NAME: run one check, its exit code is the verdict
  local c
  case "$2" in
    axioms)    c=(python3 tools/gate/export-axioms.py "$exp") ;;
    lean)      c=("$bin/leanchecker" --silent --from-export "$exp") ;;
    paranoid)  c=("$bin/leanchecker-paranoid" --silent --from-export "$exp") ;;
    lean4lean) c=("$bin/lean4lean" --import "$exp") ;;
    nanoda)    c=(bash -c 'ulimit -s unlimited && exec "$0" "$1"' "$bin/nanoda_bin" "$tmp/nanoda.json") ;;
    con-leche) c=("$bin/con-leche" "$exp") ;;
    con-ron)   c=("$bin/con-ron" "$exp") ;;
  esac
  "${T[@]}" -o "$tmp/$1.$2.time" "${c[@]}" > "$tmp/$1.$2.log" 2>&1
}
bg() { check "$mode" "$1"; echo $? > "$tmp/$mode.$1.rc"; }
for mode in "${modes[@]}"; do
  t0=$(date +%s)
  case "$mode" in
    alone)    for n in "${names[@]}"; do bg "$n"; done ;;
    together) for n in "${names[@]}"; do bg "$n" & done; wait ;;
    lane)
      for n in axioms lean paranoid lean4lean nanoda; do bg "$n" & done
      ( taskset -cp 0-3 "$BASHPID" >/dev/null && bg con-leche && bg con-ron ) &
      wait ;;
    staggered)
      bg axioms
      for n in lean paranoid lean4lean nanoda; do bg "$n" & done
      wait -n; bg con-leche; bg con-ron; wait ;;
    *) echo "measure: unknown mode $mode"; exit 2 ;;
  esac
  dt=$(( $(date +%s) - t0 ))
  for n in "${names[@]}"; do record "$mode" "$n" "$(cat "$tmp/$mode.$n.rc" 2>/dev/null || echo none)"; done
  printf '%s\tTOTAL\t-\t%s\t-\t-\n' "$mode" "$dt" | tee -a "$out"
done
exit "$fail"
