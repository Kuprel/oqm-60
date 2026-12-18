#!/bin/sh
set -eu
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
unset PYTHONOPTIMIZE
python3 check.py
python3 crosscheck.py
lake env lean --version
lake build A60
echo 'Checking Statement.lean'
statement=$(lake env lean Statement.lean) || { printf '%s\n' "$statement" >&2; exit 1; }
printf '%s\n' "$statement"
echo 'Checking Audit.lean'
report=$(lake env lean Audit.lean) || { printf '%s\n' "$report" >&2; exit 1; }
printf '%s\n' "$report"
printf '%s\n' "$statement" "$report" | python3 -c '
import re, sys
from pathlib import Path
want = re.findall(r"^#print axioms (\S+)", Path("Audit.lean").read_text(), re.M)
report = sys.stdin.read().splitlines()
allowed = {"propext", "Classical.choice", "Quot.sound"}
expected = {"A60"} | {"A60." + f.stem for f in Path("A60").glob("*.lean")}
audited = [s.split()[1] for s in report if s.startswith("auditing ")]
if set(audited) != expected or len(audited) != len(expected):
    sys.exit(f"Incomplete audit. Expected {len(expected)} modules, saw {len(audited)}.")
if not want or len(want) != len(set(want)):
    sys.exit("Expected a nonempty list of distinct audit targets")
want.append("checked_path_statement")
for name in want:
    prefix = repr(name)
    if prefix + " does not depend on any axioms" in report:
        continue
    start = prefix + " depends on axioms: ["
    hits = [s[len(start):-1] for s in report if s.startswith(start) and s.endswith("]")]
    if len(hits) != 1 or not set(hits[0].split(", ")) <= allowed:
        sys.exit("Unexpected dependency report for " + name)
print(f"Permitted axioms only for all {len(want)} audited results.")
'
replay=$(lake env leanchecker -v A60 2>&1) || { printf '%s\n' "$replay" >&2; exit 1; }
printf '%s\n' "$replay"
printf '%s\n' "$replay" | python3 -c '
import re, sys
from pathlib import Path
expected = {"A60"} | {"A60." + f.stem for f in Path("A60").glob("*.lean")}
actual = set(re.findall(r"^replaying (\S+)", sys.stdin.read(), re.M))
if expected != actual:
    sys.exit(f"Missing replay {sorted(expected - actual)}. Unexpected replay {sorted(actual - expected)}.")
print(f"Kernel replay covered all {len(expected)} project modules.")
'
echo 'All checks passed for both path proofs.'
