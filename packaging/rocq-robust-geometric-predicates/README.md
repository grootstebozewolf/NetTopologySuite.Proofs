<!-- doc-kind: guide -->
# rocq-robust-geometric-predicates

Machine-checked **robust geometric predicates for binary64 (IEEE-754 double)
coordinates**, with `Qed`-closed soundness against exact arithmetic — extracted
as a small, self-contained Rocq library from
[NetTopologySuite.Proofs](https://github.com/MerkatorBV/NetTopologySuite.Proofs).

Every theorem ends in `Qed`. The only axioms are the standard classical-reals
decidability, functional extensionality and, through Flocq, `Classical_Prop.classic`
(visible in the `Print Assumptions` lines printed at build time).

## What it provides

| Area | Headline result | File |
|---|---|---|
| **2D orientation, exact sign** | `b64_orient2d_exact_sound` — for all finite inputs, the sign of the scaled integer determinant matches the sign of the real determinant `cross_R_BP` | `Orient_b64_exact_full.v` |
| **Adaptive float filter** | `b64_orient_sign_filtered_sound_small_int` — fast floating-point filter is sound vs. `cross_R_BP` in the integer-safe regime | `Orient_b64_exact.v` |
| **Error-free transforms** | `sign_of_expansion_correct` — sign of a nonoverlapping expansion (built from TwoSum / Dekker / fast-expansion-sum) equals the sign of its real value | `B64_Expansion.v` |
| **Segment intersection** | `intersect_*_R_eq_strict_point`, denominator-safety + finiteness lemmas for the binary64 intersection point vs. its real value | `Intersect_b64_exact.v` |
| **Integer overflow bounds** | determinant magnitude bounds for the int-safe regime (0 axioms) | `Orientation.v` (base) |

The library sits **on top of Flocq** (the IEEE-754 substrate) and complements
rather than competes with existing ecosystem packages: GeoCoq is
synthetic/axiomatic (no coordinates or floats), so this is the analytic +
floating-point-robustness layer it does not address. There is currently no
other Rocq/opam package providing verified Shewchuk-style robust predicates
(only unverified C, e.g. Shewchuk's `predicates.c` and `libigl-predicates`).

### Honesty note (Shewchuk Theorem 13)

The textbook *strong*-nonoverlap postcondition of Shewchuk's Theorem 13 is
**false as stated** under this corpus's half-ulp `nonoverlap_strict` predicate
(machine-checked counterexample in the parent corpus). Consequently the
unconditional results shipped here are the ones that do **not** depend on it
(such as exact orientation for all finite inputs). The *adaptive Stage-D
decoder* and its soundness theorem — which do require the general headline —
live in the parent corpus, where that headline is carried as an **explicit,
type-visible hypothesis** rather than a hidden `Admitted`. This package
therefore exposes only fully unconditional `Qed`s.

## Build & install

This package vendors its `.v` files from the corpus via a manifest (so they
never silently drift from the source of record). First assemble them (the
release tarball is already assembled, so this step is only for an in-repo
build):

```sh
cd packaging/rocq-robust-geometric-predicates
./assemble.sh            # copy the 21 source files from the corpus
```

Then build with **any** of the three supported toolchains (inspired by the
[rocq-community/templates](https://github.com/coq-community/templates) layout):

```sh
# opam / coq_makefile (`make check` rechecks the proofs with rocqchk)
make && make install

# dune
dune build && dune install

# nix (self-contained nixpkgs)
nix-build
```

Requirements: Rocq 9.0 to 9.3 or Coq 8.15 to 8.20, and `coq-flocq` 4.2.2. CI builds and kernel-checks each of these. The dune build needs Rocq 9.

> **dune + Flocq:** the dune build resolves Flocq via `(theories Flocq)` in
> `theories-flocq/dune`, which requires Flocq to be a dune-discoverable theory
> (it is in nixpkgs `coqPackages.flocq` and in dune-built opam Flocq). The
> Flocq-free base layer (`theories/`, namespace `NTS.Proofs`) builds with dune
> unconditionally; the `make`/opam path has no such requirement.

To produce a standalone opam source tarball (self-contained, no corpus needed
— bundles the opam, dune, and nix files):

```sh
make package             # -> dist/rocq-robust-geometric-predicates.tar.gz
```

## Namespace

Modules keep their provenance namespaces, `NTS.Proofs.*` (exact-real / integer
spec base) and `NTS.Proofs.Flocq.*` (binary64 layer), e.g.:

```coq
From NTS.Proofs.Flocq Require Import Orient_b64_exact_full.
Check b64_orient2d_exact_sound.
```

## Contents (21 files)

Source-of-record paths are listed in [`MANIFEST`](./MANIFEST): 4 exact-real
spec files (`Orientation`, `Segment`, `Distance`, `Intersect`) and 17 files
under `theories-flocq/` (`Validate_binary64`, `Orientation_b64`, `B64_bridge`,
`B64_lib`, `Orient_b64_R`, `Orient_b64_sound`, `Orient_b64_exact`,
`Orient_b64_exact_full`, `B64_Expansion`, `Intersect_b64`, the six
`Intersect_b64_exact_*` layered modules — `_refs` (pure-R, no Flocq import),
`_core`, `_round_chain`, `_forward_error`, `_bridge`, `_tight` — and their
`Intersect_b64_exact` Require Export umbrella). The set is closed under
intra-corpus imports; the only external dependencies are Rocq's Stdlib and
Flocq.

## License

BSD-3-Clause (see [`LICENSE`](./LICENSE)), same as the parent corpus.
