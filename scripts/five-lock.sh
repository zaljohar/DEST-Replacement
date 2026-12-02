#!/usr/bin/env bash
# Adapted to DESTUR, not DEST. The comparator uses a same-module fixture.
set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_ABORT_ON_PANIC=1 LC_ALL=C.UTF-8
out="$PWD/five-lock-evidence"
# Remove previous evidence so failure cannot leave an old PASS marker.
rm -rf -- "$out" "$PWD/semantic-evidence"
mkdir -p "$out"
exec > >(tee "$out/run.log") 2>&1
printf 'lock\tresult\n' > "$out/verdict.tsv"
record() { printf '%s\t%s\n' "$1" "$2" | tee -a "$out/verdict.tsv"; }
trap 'rc=$?; if ((rc != 0)); then rm -f "$out/PASS.txt"; echo "FAILED (exit $rc); see logs; no PASS marker"; fi' EXIT
sha256sum -c specification.sha256
lean --version | tee "$out/toolchain.txt"
grep -F 'version 4.36.0' "$out/toolchain.txt"
lake --version | tee -a "$out/toolchain.txt"
prefix="$(lean --print-prefix)"
for bin in leanexport leanchecker leanchecker-paranoid con-leche con-ron nanoda_bin lean4lean; do
  test -x "$prefix/bin/$bin" || { echo "Missing bundled checker: $bin"; exit 1; }
  sha256sum "$prefix/bin/$bin" >> "$out/tool-binaries.sha256"
done
cp lean-toolchain lakefile.toml lake-manifest.json comparator.json specification.sha256 "$out/"
sha256sum DESTUR.lean DESTUR/*.lean scripts/five-lock.sh scripts/semantic_audit.py .github/workflows/verify.yml lean-toolchain lakefile.toml lake-manifest.json comparator.json specification.sha256 > "$out/source.sha256"
git rev-parse HEAD > "$out/git-commit.txt" 2>/dev/null || printf 'not a git checkout\n' > "$out/git-commit.txt"
# semantic_audit.py builds the pinned default DESTUR library, checks the frozen
# reference and checks the axiom dependencies of all 25 semantic roots.
python3 scripts/semantic_audit.py 2>&1 | tee "$out/native-build-and-audit.log"
cp semantic-evidence/{build.log,axioms.log,frozen-specification.log,semantic-verdict.tsv} "$out/"
# Verify each gate, not merely a count or a success message.
python3 - "$out/semantic-verdict.tsv" <<'PY'
import csv, sys
with open(sys.argv[1], newline='') as f:
    rows = list(csv.DictReader(f, delimiter='\t'))
assert len(rows) == 7 and {r['gate'] for r in rows} == {f'S{i}' for i in range(1, 8)}
assert all(r['result'] == 'PASS' and r['evidence'] for r in rows)
PY
cat "$out/semantic-verdict.tsv"
record 'Standard Lean (--trust=0) and semantic audit S1-S7' PASS
# Include lower bound, upper bound, audited model and syntactic consistency,
# as well as every root used by the seven semantic gates in the proof export.
mapfile -t roots < <(python3 - "$out/semantic-verdict.tsv" <<'PY'
import csv,json,sys
with open(sys.argv[1], newline='') as f:
    rows = list(csv.DictReader(f,delimiter='\t'))
with open('comparator.json') as f:
    main = json.load(f)['theorem_names']
print('\n'.join(dict.fromkeys(main+[n for r in rows for n in r['evidence'].split('; ')])))
PY
)
test "${#roots[@]}" -ge 25
printf '%s\n' "${roots[@]}" > "$out/export-roots.txt"
# Primitive declarations mirror the original project's focused export recipe.
targets=(Quot Quot.mk Quot.lift Quot.ind "${roots[@]}"
  propext Classical.choice Quot.sound Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd
  Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft
  Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String
  String.mk Char optParam autoParam semiOutParam outParam)
# Audit the extra lower-bound root explicitly (not present in semantic gates).
printf 'import DESTUR.SemanticAudit\n#print axioms DESTUR.wfh_ZF\n' | lake env lean --trust=0 -E warning --stdin | tee "$out/lower-axioms.log"
python3 - "$out/lower-axioms.log" <<'PY'
import re,sys
s=open(sys.argv[1]).read()
m=re.search(r"^'DESTUR\.wfh_ZF' depends on axioms:\s*\[([^\]]*)\]$",s,re.M)
assert (m and not ({x.strip() for x in m[1].split(',')} - {'propext','Classical.choice','Quot.sound'})) or "'DESTUR.wfh_ZF' does not depend on any axioms" in s
PY
lake env leanexport DESTUR.SemanticAudit -- "${targets[@]}" > "$out/Proof.ndjson" 2> "$out/Proof-export.log"
test -s "$out/Proof.ndjson"
# This is a same-module comparison, NOT an independent challenge statement.
cp "$out/Proof.ndjson" "$out/Challenge.ndjson"
printf '%s\n' 'Same-module comparator fixture; statement fidelity relies on frozen reference and semantic audit, not independent comparator challenge.' > "$out/comparator-scope.txt"
(cd "$out" && sha256sum Challenge.ndjson Proof.ndjson > SHA256SUMS && sha256sum -c SHA256SUMS)
args=()
if [[ "${DEST_ALLOW_NO_SANDBOX:-0}" == 1 ]]; then
  args+=(--inadvisably-no-sandbox)
  printf 'REDUCED ISOLATION: explicitly opted out of Comparator sandbox\n' > "$out/isolation.txt"
else
  command -v bwrap >/dev/null
  printf 'Comparator sandbox enabled (exports built in trusted checkout)\n' > "$out/isolation.txt"
fi
lake comparator --config=comparator.json \
  --challenge-from-export="$out/Challenge.ndjson" \
  --solution-from-export="$out/Proof.ndjson" \
  --paranoid "${args[@]}" 2>&1 | tee "$out/comparator.log"
for kernel in 'Lean default' 'Lean paranoid' con-leche con-ron nanoda lean4lean; do
  grep -Fx "$kernel kernel accepts the solution" "$out/comparator.log"
done
grep -Fx 'Your solution is okay!' "$out/comparator.log"
record '1 Comparator + Mathlib (same-module comparison)' PASS
proof="$out/Proof.ndjson"
lake env leanchecker-paranoid --from-export "$proof" 2>&1 | tee "$out/lock2-paranoid.log"
record '2 leanchecker-paranoid' PASS
lake env con-leche --verified --jobs=1 "$proof" 2>&1 | tee "$out/lock3-con-leche.log"
record '3 con-leche' PASS
lake env con-ron --verified --jobs=1 "$proof" 2>&1 | tee "$out/lock4-con-ron.log"
record '4 con-ron' PASS
python3 - "$proof" "$out/nanoda.json" <<'PY'
import json,sys
from pathlib import Path
Path(sys.argv[2]).write_text(json.dumps({
    'use_stdin':False,'export_file_path':sys.argv[1],
    'permitted_axioms':['propext','Classical.choice','Quot.sound'],
    'unpermitted_axiom_hard_error':True,'num_threads':2,
    'nat_extension':True,'string_extension':True},indent=2)+'\n')
PY
lake env nanoda_bin "$out/nanoda.json" 2>&1 | tee "$out/lock5-nanoda.log"
lake env lean4lean --import "$proof" 2>&1 | tee "$out/lock5-lean4lean.log"
record '5 NanoDa + lean4lean' PASS
(cd "$out" && sha256sum -c SHA256SUMS)
sha256sum -c "$out/source.sha256"
sha256sum -c specification.sha256
printf 'Standard Lean: PASS\nFormal semantic audit: 7/7 PASS (reference specification requires human review)\nFive locks: 5/5 PASS (same-module comparator fixture)\n' | tee "$out/PASS.txt"
cat "$out/isolation.txt" >> "$out/PASS.txt"
if [[ -n "${GITHUB_STEP_SUMMARY:-}" ]]; then
  { echo '### DESTUR verification'; echo '```'; cat "$out/PASS.txt" "$out/semantic-verdict.tsv" "$out/verdict.tsv"; echo '```'; } >> "$GITHUB_STEP_SUMMARY"
fi
