#!/usr/bin/env bash
set -euo pipefail
ulimit -c 0
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "${1:?supply the path to the extracted r24.3 directory}" && pwd)
tools=$(cd "${2:?supply a build directory}" && pwd)
mkdir -p "${3:?supply a directory for outputs}"
result=$(cd "$3" && pwd)
exporter="$tools/lean4export/.lake/build/bin/lean4export"
ron="$tools/con-ron/target/release/con-ron"
nano="$tools/nanoda_lib/target/release/nanoda_bin"
cd "$root"
echo "dd97607e1e6a7884d9e53d4d45d1a4c8a20343be138333a40db7e5b6189c594c  SHA256SUMS" | sha256sum -c -
sha256sum -c SHA256SUMS > "$result/source-check.log"
cd lean
lean --version | grep -F 'version 4.34.1'
lake build > "$result/build.log" 2>&1
tail -1 "$result/build.log"
lake env lean -DautoImplicit=false -DwarningAsError=true Checks.lean
lake env lean -DautoImplicit=false -DwarningAsError=true FlagExamples.lean
lake env lean -DautoImplicit=false -DwarningAsError=true Statements.lean > "$result/statements.txt"
awk '$1=="#print" && $2=="axioms" && $3!~/^Verification\./ {print $3}' Checks.lean > "$result/targets.txt"
cmp "$result/targets.txt" "$here/targets.txt"
mapfile -t targets < "$result/targets.txt"
mapfile -t flags < <(sed 's/^/--constant=/' "$result/targets.txt")
lake env "$exporter" Thresholds -- "${targets[@]}" > "$result/r24.3.ndjson"
lake env "$exporter" Thresholds -- Thresholds.Paper.extension_size > "$result/control.ndjson"
"$ron" --verified --jobs=4 --olean --search-path="$(lake env printenv LEAN_PATH)" \
    "${flags[@]}" Thresholds 2>&1 | tee "$result/olean.log"
cd "$result"
python3 -B "$here/coverage.py" r24.3.ndjson targets.txt | tee coverage.log
"$ron" --verified --jobs=4 r24.3.ndjson 2>&1 | tee con-ron.log
"$nano" "$here/nanoda.json" 2>&1 | tee nanoda.log
grep -Eq '^Checked [0-9]+ declarations with no errors$' nanoda.log
python3 -B "$here/negative.py" "$ron" "$nano" "$here/nanoda.json" | tee control.log

