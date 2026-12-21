# Container for building NetTopologySuite.Proofs under Rocq 9.3.1 + Flocq.
# Reproducible toolchain so the corpus is not pinned to a specific developer
# laptop's opam state.
#
# Two stages:
#   - `toolchain`: base image + apt tooling + Flocq.  Contains NO corpus
#     sources, so its content is fully determined by this Dockerfile.  CI
#     builds it with `--target toolchain`, publishes it to GHCR under a tag
#     derived from this file's hash, and mounts the live checkout over
#     /workspace at run time.
#   - `full` (default): toolchain + a baked copy of the repo + the
#     clean-and-build CMD.  This is the local-developer and oracle-workflow
#     path; `docker build` with no --target produces it, same as before.

FROM rocq/rocq-prover:9.3.1-ocaml-4.14.2-flambda AS toolchain

# System tooling we want for ergonomic edits inside the container.
USER root
RUN apt-get update && apt-get install -y --no-install-recommends \
        make git curl vim ca-certificates \
    && rm -rf /var/lib/apt/lists/*

# Install Flocq from the EXISTING opam package coq-flocq.4.2.2, via a small
# in-repo overlay (toolchain/opam-overlay) that keeps the upstream package
# name, version and source tarball (flocq-4.2.2.tar.gz, upstream checksum)
# and changes only two things, as suggested by the opam maintainers on
# rocq-prover/opam#3968 instead of publishing unofficial new releases:
#   - depends: `rocq-core {>= 9.3 & < 9.4~}` + `rocq-stdlib` instead of the
#     `coq` / `coq-core` alternatives, so no coq-core is pulled in;
#   - build: `./configure COQC="rocq c" COQDEP="rocq dep"`, because upstream
#     ./configure looks for `coqc`, which only the coq-core compatibility
#     package installs.
# No Flocq source patch is needed: upstream 4.2.2 builds unchanged on
# Rocq 9.3.1.  The overlay is copied before WORKDIR and removed after the
# install, so the image stays free of corpus sources.  ocamlfind is baked
# in for oracle/Makefile (the RocqRefRunner link step), so workflows never
# re-install it at run time.
USER rocq
COPY --chown=rocq:rocq toolchain/opam-overlay /tmp/opam-overlay
RUN opam update -y \
    && opam install --confirm-level=unsafe-yes ocamlfind \
    && opam repository add nts-flocq-overlay /tmp/opam-overlay --rank 1 \
    && opam install --confirm-level=unsafe-yes coq-flocq.4.2.2 \
    && opam repository remove nts-flocq-overlay \
    && rm -rf /tmp/opam-overlay \
    && opam clean -a -c -s --logs

WORKDIR /workspace

FROM toolchain AS full
COPY --chown=rocq:rocq . /workspace

# Default action: clean host-leaked build artefacts, regenerate the makefile
# from `_CoqProject.full` (which includes Flocq-dependent modules when those
# are uncommented), then build the entire corpus.  The clean step is
# essential -- copying the host workspace pulls in Makefile.gen.conf with
# macOS-Homebrew paths baked in, which `rocq makefile` re-uses on regeneration
# and which then fail inside the container's Linux filesystem.
CMD ["bash", "-lc", "rm -f Makefile.gen Makefile.gen.conf .Makefile.d .Makefile.gen.d .nra.cache theories/*.vo* theories/*.glob theories/.*.aux theories-flocq/*.vo* theories-flocq/*.glob theories-flocq/.*.aux && rocq makefile -f _CoqProject.full -o Makefile.gen && make -f Makefile.gen -j\"$(nproc)\""]
