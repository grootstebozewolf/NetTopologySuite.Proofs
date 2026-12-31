#!/usr/bin/env bash
# Run rocqchk over every compiled module of a project file (after `make full`).
# Usage: scripts/rocqchk_corpus.sh [project-file]
# License: BSD-3-Clause (see LICENSE)
# AI assistance disclosure: AI-drafted; human review pending.
set -euo pipefail
cd "$(dirname "$0")/.."
sed -n 's/^\(theories.*\)\.v[[:space:]]*$/\1.vo/p' "${1:-_CoqProject.full}" |
  # The VM is off by default in rocqchk; without it every `vm_compute` proof is
  # re-run with the much slower ordinary conversion.
  xargs -x -s 1000000 rocqchk -bytecode-compiler yes -silent -o \
    -Q theories NTS.Proofs -Q theories-flocq NTS.Proofs.Flocq
