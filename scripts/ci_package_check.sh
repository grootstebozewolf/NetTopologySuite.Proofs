#!/usr/bin/env bash
# Build, kernel-check and install one opam package on the prover in $PATH.
# Runs inside an official coqorg/coq or rocq/rocq-prover container; the
# version matrix is in .github/workflows/package-matrix.yml.
#
# Usage: scripts/ci_package_check.sh <package-name> [corpus-root]
#
# Works on a private copy, so the mounted checkout is never written to.
# License: BSD-3-Clause (see LICENSE)
# AI assistance disclosure: AI-drafted; human review pending.
set -euo pipefail

PKG="${1:?usage: $0 <package-name> [corpus-root]}"
ROOT="$(cd "${2:-$(dirname "$0")/..}" && pwd)"
WORK="$(mktemp -d)"
trap 'rm -rf "$WORK"' EXIT

prover_version() {
  if command -v rocq >/dev/null; then rocq --print-version; else coqc --print-version; fi | cut -d' ' -f1
}

cp -r "$ROOT/packaging/$PKG" "$WORK/pkg"
cd "$WORK/pkg"
make distclean >/dev/null
./assemble.sh "$ROOT"
opam lint "./$PKG.opam"

# The declared bounds must accept this prover as it is: if opam has to move
# it to satisfy them, the matrix would test some other version.
before="$(prover_version)"
opam install --confirm-level=unsafe-yes --deps-only "./$PKG.opam"
eval "$(opam env)"
after="$(prover_version)"
if [ "$before" != "$after" ]; then
  echo "::error::$PKG.opam rejects $before (opam installed $after)"
  exit 1
fi

make -k -j"$(nproc)"   # -k: report every file that fails, not just the first

# Older coqchk prints its summary on stderr.
make check 2>&1 | tee "$WORK/check.log"
"$ROOT/scripts/check_rocqchk_log.py" "$WORK/check.log" "$PKG"

# Load the installed copy from an unrelated directory, as a dependent would.
make install
mkdir "$WORK/consumer"
cd "$WORK/consumer"
sed -n 's,^theories/\(.*\)\.v$,Require NTS.Proofs.\1.,p; s,^theories-flocq/\(.*\)\.v$,Require NTS.Proofs.Flocq.\1.,p' \
  "$ROOT/packaging/$PKG/MANIFEST" > Consumer.v
if command -v rocq >/dev/null; then rocq c Consumer.v; else coqc Consumer.v; fi

echo "OK: $PKG on $after: built, kernel-checked, installed, loaded."
