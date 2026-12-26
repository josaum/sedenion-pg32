#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2}
unset LEAN_PATH LEAN_SRC_PATH LEAN COMPARATOR_LEAN4EXPORT COMPARATOR_LANDRUN
lean --version | grep -F 'version 4.34.1,'
landrun --version
# Challenge and solution are built in separate Lean environments.
lake env comparator ComparatorChallenges/Tower.json
lake env comparator ComparatorChallenges/Adaptive.json
lake env comparator ComparatorChallenges/Ratio.json
lake env comparator ComparatorChallenges/Slim.json
lake env comparator ComparatorChallenges/Wire.json
lake env comparator ComparatorChallenges/Probe.json
lake build SedenionPG32
python3 verify.py
python3 scripts/regression.py
