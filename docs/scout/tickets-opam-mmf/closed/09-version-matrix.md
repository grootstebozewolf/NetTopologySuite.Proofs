<!-- doc-kind: finding
date: 2026-12-30
Provenance: 39025c0f9ca4b483a92fa9cdc9d43370e4973aad
Theorems: `B64_bridge.v : b64_minus_self_R`, `B64_bridge.v : b64_minus_self_finite`, `QedInterval.v : isign_mul_neg`
Supersedes: docs/scout/tickets-opam-mmf/closed/03-rocq-version-constraint.md
-->
# One package version, every Coq/Rocq version CI builds

Ticket 03 tied each package to the one Rocq version CI built and planned a
separate `+rocqX.Y` release per Rocq version. The maintainer decided on
2026-12-30 to support Coq 8.x and Rocq up to 9.3.x instead. What ticket 03 was
protecting still holds: a bound is declared only when CI builds it.

- **Range:** Coq 8.15 to 8.20 and Rocq 9.0 to 9.3, the same for all three
  packages. The floor is Flocq 4.2.2, which requires Coq 8.15.
- **Evidence:** `.github/workflows/package-matrix.yml` builds, rocqchk's,
  installs and loads each package on every version. `publish` needs it.
- **Gate:** `scripts/check_package_matrix.py` (in `make ci-guards`) fails when
  an opam bound and the matrix differ.
- **Coq 8.x:** the `Stdlib` path does not exist there, so the package Makefile
  rewrites `From Stdlib` to `From Coq` in the vendored copies.
- **Proofs:** the three theorems above used `Rminus_diag` or `Rmult_pos_neg`,
  which Coq 8.15 lacks. Only their proofs changed.

A new Rocq minor version means a new matrix line and a wider bound in one PR.

OUTCOME: policy and gate in place; the matrix run on the PR decides whether the
range stands or is narrowed.
