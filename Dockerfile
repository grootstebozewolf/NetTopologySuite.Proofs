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

# Install Flocq 4.2.3 from the release tarball of the unofficial
# MerkatorBV/rocq-flocq.4.2.3 packaging (pure-Rocq, no coq-core dependency).
# It is not in the opam repository (rocq-prover/opam#3968 was closed
# unmerged), so the tarball is fetched directly and checked against its
# published SHA-512 before building.  The tarball ships ./configure, so no
# autoconf is needed.  ocamlfind is baked in for oracle/Makefile (the
# RocqRefRunner link step), so workflows never re-install it at run time.
USER rocq
RUN opam update -y \
    && opam install --confirm-level=unsafe-yes ocamlfind
RUN cd /tmp \
    && curl -fsSL -o rocq-flocq-4.2.3.tar.gz \
        https://github.com/MerkatorBV/rocq-flocq.4.2.3/releases/download/v4.2.3/rocq-flocq-4.2.3.tar.gz \
    && echo "7498fda1b5688b048370e06b84f1b32c08668849d3bd53c43f80c0405c036cd76d862ebd5bee7cfa4270625affb93525166efae1be21cc8c66f342d4abbe34da  rocq-flocq-4.2.3.tar.gz" | sha512sum -c - \
    && tar xzf rocq-flocq-4.2.3.tar.gz \
    && cd rocq-flocq-4.2.3 \
    && COQC="rocq c" COQDEP="rocq dep" ./configure \
    && ./remake -j"$(nproc)" \
    && ./remake install \
    && cd /tmp && rm -rf rocq-flocq-4.2.3 rocq-flocq-4.2.3.tar.gz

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
