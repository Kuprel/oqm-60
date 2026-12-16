#!/bin/sh
set -eu
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-3}"
lake env lean --version
lake build A60
audit=$(lake env lean Audit.lean)
printf '%s\n' "$audit"
for name in relations signed_mean signed_cross imag_diag imag_cross stretch compatible stretched zero_interior obtain_times expand_moments uniform_average_mixing_of_moments four_prime path67; do
    line="'A60.$name' depends on axioms: [propext, Classical.choice, Quot.sound]"
    if ! printf '%s\n' "$audit" | grep -Fx "$line" >/dev/null; then
        echo "Unexpected dependency report for A60.$name" >&2
        exit 1
    fi
done
lake env leanchecker -v A60
echo 'All fourteen dependency checks and the A60 kernel replay passed.'
