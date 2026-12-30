# =============================================================================
# NetTopologySuite.Proofs — Root convenience Makefile
# -----------------------------------------------------------------------------
# This Makefile is SAFE TO COMMIT. It contains only documentation and
# lightweight convenience targets.
#
# It NEVER conflicts with the generated Makefiles produced by
# `rocq makefile` (`Makefile.gen`, `Makefile`, etc.). Those are gitignored.
#
# Philosophy:
#   - `make` or `make help` should be the single best "what do I do now?"
#     experience after a fresh clone, even with zero Rocq installed.
#   - It is persona-aware (see the project's docs/HELP.md and
#     docs/READING-GUIDE.md for the full role cards).
#   - When Rocq *is* present it can delegate; otherwise it prints beautiful,
#     copy-pasteable instructions.
#
# Usage (no Rocq required for the friendly path):
#   make
#   make help
#   make status
#
# Real build targets (require Rocq on $PATH):
#   make host          # build the easy Stdlib-only layer (_CoqProject)
#   make full          # build everything (_CoqProject.full) — needs Flocq
#   make check         # run the CI guardrail scripts
#
# See docs/HELP.md for the role-based "pick your path" cards.
# See docs/READING-GUIDE.md for the complete actor/role navigation.
# =============================================================================

SHELL := /bin/bash

# Detect whether a usable `rocq` (or legacy `coqc`) is on PATH.
# We prefer the modern `rocq` driver.
ROCQ := $(shell command -v rocq 2>/dev/null || command -v coqc 2>/dev/null || echo "")

# Phony targets only — this file never produces real build artefacts.
.PHONY: help status host full check claim-elab doc-kinds ledger-assumptions ci-guards ci-pr ci-full theories-changed oracle oracle-ffi clean-env env-info hunt-probes host-probes cad-dxf

# Base ref for `make theories-changed` (override: make theories-changed BASE=main).
BASE ?= origin/main

# -----------------------------------------------------------------------------
# Default target — the most important UX surface after `git clone`
# -----------------------------------------------------------------------------
help: status
	@echo ""
	@echo "NetTopologySuite.Proofs — Quick Start"
	@echo "======================================"
	@echo ""
	@echo "First time here?  →  Open one of these (60-second actions):"
	@echo ""
	@echo "  make help          # (you are here) — role-based guidance"
	@echo "  cat docs/HELP.md   # Beautiful card deck: \"pick your path\""
	@echo "  cat docs/READING-GUIDE.md   # Full role navigation (collapsed from 17 for overlap) with start docs"
	@echo ""
	@echo "Common first actions by role (see docs/HELP.md for the full cards):"
	@echo ""
	@echo "  Newbie Nate (Plain Reader Pete / 🧮 Rocq Rookie Ray)"
	@echo "      →  docs/pythagoras-for-beginners.v (zero prior Coq/Rocq)"
	@echo ""
	@echo "  GIS Gus / NTS-Upstream Norm"
	@echo "      →  Read docs/phase0-completion.md through docs/audit-phase4-curves.md"
	@echo ""
	@echo "  BIM Bea (CIRCULARSTRING / COMPOUNDCURVE / CURVEPOLYGON, SQL/MM ISO/IEC 13249-3)"
	@echo "      →  Read docs/audit-phase4-curves.md"
	@echo ""
	@echo "  Maintainer Max / Reviewer Ruby / Auditor Avery"
	@echo "      →  Inspect the four registries in docs/ + run the check scripts"
	@echo ""
	@echo "  AI agents / Tech-Lead Tess / Scrum-Master Sara"
	@echo "      →  AGENTS.md (baseline) + docs/FOR-AI-AGENTS.md"
	@echo "         (session workflow) + .claude/startup-rocq.sh"
	@echo ""
	@echo "------------------------------------------------------------"
	@echo "Build targets (require Rocq on your PATH)"
	@echo "------------------------------------------------------------"
	@echo ""
	@echo "  make host          Build the easy foundational layer (theories/)"
	@echo "                     Uses _CoqProject. Works with stock Rocq"
	@echo "                     (CI currently runs 9.2.0). No Flocq required."
	@echo ""
	@echo "  make full          Build the complete corpus (theories-flocq/ too)"
	@echo "                     Requires Flocq 4.2.2. Usually done inside the"
	@echo "                     pinned container (see Dockerfile and"
	@echo "                     docs/development-environment.md)."
	@echo ""
	@echo "  make cad-dxf       Run the DXF carrier extractor tests (tools/cad)."
	@echo "                     Needs the dev pins in tools/cad/requirements.txt."
	@echo "                     CI: cad-carrier (path-filtered; not a Rocq job)."
	@echo ""
	@echo "  make check         Run the three main CI guardrails locally:"
	@echo "                       scripts/check_admitted.sh"
	@echo "                       scripts/check_readme_axioms.sh"
	@echo "                       (the axiom audit needs a sequential build log)"
	@echo ""
	@echo "  make oracle        Build the standalone RocqRefRunner binary"
	@echo "                     (after extraction). See oracle/Makefile."
	@echo ""
	@echo "  make oracle-ffi    Build libntsrocq (the in-process C ABI over the"
	@echo "                     same extracted kernel) and run the FFI<->oracle"
	@echo "                     bit-parity gate. See docs/phase5-ffi-abi.md."
	@echo ""
	@echo "  make env-info      Show detected Rocq / Flocq versions (best effort)"
	@echo ""
	@echo "  make clean-env     Remove common generated artefacts (safe)"
	@echo ""
	@echo "------------------------------------------------------------"
	@echo "Oracle differential-testing (RocqRefRunner) — JTS/NTS hardening"
	@echo "------------------------------------------------------------"
	@echo ""
	@echo "  make oracle  builds oracle/oracle_bin; feed it a mode name on the"
	@echo "  first stdin line, then the inputs.  Numbers accept decimal or hex"
	@echo "  float ('0x1.8p-3').  EXACT modes are exact (dyadic/rational) ground"
	@echo "  truth — the references a JTS/NTS implementation is diffed against:"
	@echo ""
	@echo "    ORIENT_EXACT / INCIRCLE_EXACT        exact orientation / in-circle sign"
	@echo "    PASSES_THROUGH_EXACT / _HALFOPEN_EXACT   exact hot-pixel passes-through"
	@echo ""
	@echo "  Precision / hole-count (JTS#979 'buffer with fixed precision removes"
	@echo "  a hole' — a TOPOLOGICAL bug, independent of buffer distance d: a hole"
	@echo "  smaller than the precision grid cell collapses to zero area):"
	@echo ""
	@echo "    HOLE_PRECISION_AUDIT       scale, n, n verts  -> '<exact> <precise>' area signs"
	@echo "    HOLES_SURVIVE_PRECISION    scale, k, k rings  -> 'survived s of k' hole count"
	@echo ""
	@echo "  Hunters / adversarial generators (regenerate their .txt artefacts):"
	@echo ""
	@echo "    bash   oracle/gen_adversarial_tests.sh   # orient/incircle/passes-through vs EXACT"
	@echo "    bash   oracle/gen_hole979_hunt.sh        # precision-induced hole removal (#979)"
	@echo "    python3 oracle/buffer_hole_count.py      # heuristic buffer hole-COUNT (C-shape test)"
	@echo ""
	@echo "Full documentation: README.md + docs/HELP.md + docs/READING-GUIDE.md"
	@echo "Canonical container: see the Dockerfile (Rocq 9.2.0 + Flocq 4.2.2)"
	@echo ""
	@echo "The project rule: every theorem ends with Qed. (or Defined.)."
	@echo "No Axiom, no Parameter, no bare admit. in the .v files."
	@echo ""

# -----------------------------------------------------------------------------
# Status / environment report — always safe and informative
# -----------------------------------------------------------------------------
status:
	@echo "NetTopologySuite.Proofs — Environment Status"
	@echo "============================================="
	@echo ""
	@if [ -n "$(ROCQ)" ]; then \
		echo "Rocq found: $(ROCQ)"; \
		"$(ROCQ)" -v 2>/dev/null | head -1 || echo "  (version query failed)"; \
	else \
		echo "Rocq: NOT FOUND on PATH"; \
		echo ""; \
		echo "You can still do almost everything useful:"; \
		echo "  - Read the proofs and status docs"; \
		echo "  - Use the role cards in docs/HELP.md"; \
		echo "  - Follow the container instructions (Dockerfile)"; \
		echo "  - Read the host-install fallback in docs/development-environment.md"; \
	fi
	@echo ""
	@echo "Project invariants (enforced by CI):"
	@echo "  - Every theorem ends with Qed. (or Defined.)"
	@echo "  - Only three classical-reals axioms allowed (see axiom-allowlist.txt)"
	@echo "  - Admitted theorems must be registered (see admitted-*.txt)"
	@echo "  - Axiom/Parameter/admit. are hard failures"
	@echo ""
	@echo "Next step for most new users:  make help   (or cat docs/HELP.md)"

# -----------------------------------------------------------------------------
# Real build targets (only meaningful when Rocq is present)
# -----------------------------------------------------------------------------
host:
	@if [ -z "$(ROCQ)" ]; then \
		echo "Rocq not found on PATH. Cannot build."; \
		echo "See 'make help' or docs/development-environment.md for options."; \
		exit 1; \
	fi
	@echo "Building the host (Stdlib-only) layer with _CoqProject ..."
	rocq makefile -f _CoqProject -o Makefile.gen
	$(MAKE) -f Makefile.gen -j"$(shell nproc 2>/dev/null || sysctl -n hw.ncpu 2>/dev/null || echo 4)"

full:
	@if [ -z "$(ROCQ)" ]; then \
		echo "Rocq not found on PATH. Cannot build the full corpus."; \
		echo "The full corpus (with Flocq) is normally built inside the container."; \
		echo "See Dockerfile and docs/development-environment.md."; \
		exit 1; \
	fi
	@echo "Building the full corpus (_CoqProject.full — requires Flocq) ..."
	rocq makefile -f _CoqProject.full -o Makefile.gen
	$(MAKE) -f Makefile.gen -j"$(shell nproc 2>/dev/null || sysctl -n hw.ncpu 2>/dev/null || echo 4)"

check: ci-guards doc-kinds

# claim-elab — the build-dependent half of check_claim_statements.py: probes
# the built .vo files (exact elaborated type, Print Assumptions, elaborated
# statement pin).  Needs `make full` first.  CI runs it in the rocq-flocq job.
claim-elab:
	python3 scripts/check_claim_statements.py --elaborate

# doc-kinds — typed-doc ratchet (scripts/check_doc_kinds.py): doc-kind
# headers, anchors, finding immutability / supersession, guide budget. Runs
# in its own required workflow (.github/workflows/doc-kinds.yml) so a
# `ratchet-override` label or PR-body edit re-runs it; not part of ci-guards.
doc-kinds:
	python3 scripts/check_doc_kinds.py

# ledger-assumptions — build-dependent: verified-claims.md Ax / [cond] per
# row against `Print Assumptions`. Needs `make full`; CI: rocq-flocq job.
ledger-assumptions:
	python3 scripts/check_ledger_assumptions.py

# ci-guards — the complete set of build-INDEPENDENT corpus guardrails.
# These are pure grep/perl/python (no .vo, no `rocq`), so they run in
# seconds and give fast fail-feedback decoupled from the proof build.
# CI runs exactly this set in a dedicated parallel `guards` job (see
# .github/workflows/ci.yml); `make ci-guards` reproduces it locally.
ci-guards:
	@echo "Running corpus guardrails (build-independent) ..."
	bash scripts/check_admitted.sh
	bash scripts/check_readme_axioms.sh
	python3 scripts/check_readme_counts.py
	python3 scripts/check_readme_claims.py
	bash scripts/check_deferred_registry_sync.sh
	bash scripts/validate-claims.sh
	bash scripts/check_oracle_handrolled.sh
	python3 scripts/check_cite_or_cut.py
	python3 oracle/rocqref/check_jts_nts_equiv.py
	python3 scripts/check_module_split.py
	python3 scripts/check_constructor_gate.py
	python3 scripts/check_name_shape.py
	python3 scripts/exception_budget.py --check
	python3 scripts/check_claim_statements.py
	python3 scripts/check_adr_status.py
	python3 scripts/check_sqlmm_named_fields.py
	python3 tests/GeosOracleBugHunt/hunt.py --selfcheck
	python3 tests/B64SinConformance/gen_constants.py --check
	python3 scripts/b64gen/check.py
	python3 scripts/check_consumer_tolerances.py
	python3 scripts/check_hypothesis_ledger.py
	python3 scripts/check_package_matrix.py
	@echo ""
	@echo "All guardrails passed (or see output above)."

# CAD carrier extractor. Dev/test pins only. CI is the path-filtered
# cad-carrier job, separate from the Rocq jobs.
cad-dxf:
	python3 -m pytest tools/cad -q
	out=$$(mktemp -d); \
	python3 tools/cad/export_fixture_json.py "$$out"; \
	python3 -m check_jsonschema --schemafile tools/cad/carrier.schema.json "$$out"/*.json; \
	python3 -m check_jsonschema --schemafile tools/cad/carrier.schema.json tools/cad/fixtures/truetype_e.json; \
	python3 -m check_jsonschema --schemafile tools/cad/tolerance.schema.json tools/cad/tolerance.json

# ci-pr — the fast local PR pre-flight: guardrails + the Stdlib-only
# `theories/` build (the same lane as CI's macOS `rocq` job).  Mirrors
# what a typical proof/doc PR must satisfy without paying for the Flocq
# lane or the oracle link.
ci-pr: ci-guards doc-kinds host

# ci-full — the full local gate: guardrails + the whole corpus
# (`_CoqProject.full`, needs Flocq) + the oracle binary.  Matches what
# `main` re-validates end to end on every merge.
ci-full: ci-guards full oracle oracle-ffi
	@echo ""
	@echo "Full local gate complete."

# hunt-probes — compile Qed-claiming hunt probes under docs/h1-vacuity/
# that are off the product _CoqProject.full graph.  Run after `make
# full` (needs HobbyCounterexample_b64.vo).  CI's flocq job runs the
# same script after the corpus compile; this target is not on ci-full
# (no dependency edge; `make -j ci-full` would race).
hunt-probes:
	bash scripts/hunt_probe_smoke.sh

# host-probes — host-lane (Stdlib-only) hunt probes in docs/h1-vacuity/
# (the qedanalytic chain).  Self-contained: builds the theories/ closure
# they import, compiles them in order under `-Q docs/h1-vacuity QedProbe`
# and gates Print Assumptions.  CI's `host-probes` job runs it.
host-probes:
	bash scripts/host_probe_smoke.sh

# theories-changed — incremental local rebuild: only the theories/ files
# changed vs BASE (default origin/main) plus their transitive reverse-
# dependents (coqdep-exact), via scripts/theories_changed.sh.  A developer
# convenience for fast "did I break anything downstream?" checks; CI still
# compiles the whole lane, so this can never under-check on merge.
#   make theories-changed              # vs origin/main
#   make theories-changed BASE=main    # vs a different base
#   DRY_RUN=1 make theories-changed    # list targets, don't build
theories-changed:
	bash scripts/theories_changed.sh "$(BASE)"

oracle:
	@echo "Building the oracle binary (RocqRefRunner) ..."
	@echo "This usually follows extraction from Validate_binary64_extract.v."
	$(MAKE) -C oracle

# oracle-ffi — Phase 5: the in-process C ABI (libntsrocq) over the SAME
# extracted kernel the oracle binary uses, plus the parity gate that holds the
# two boundaries bit-identical.  See docs/phase5-ffi-abi.md.
oracle-ffi: oracle
	@echo "Building libntsrocq (Phase 5 in-process C ABI) ..."
	$(MAKE) -C oracle ffi
	$(MAKE) -C oracle ffi-parity

env-info:
	@echo "Rocq / environment information (best effort)"
	@echo "--------------------------------------------"
	@command -v rocq  >/dev/null && rocq -v || echo "rocq: not found"
	@command -v coqc  >/dev/null && coqc -v || true
	@command -v ocaml >/dev/null && ocaml -version || echo "ocaml: not found"
	@command -v opam  >/dev/null && opam --version || echo "opam: not found"
	@echo ""
	@echo "For the exact pinned environment see:"
	@echo "  docs/development-environment.md"
	@echo "  Dockerfile"
	@echo "  .claude/startup-rocq.sh"

clean-env:
	@echo "Removing common generated artefacts (safe operation) ..."
	rm -f Makefile.gen Makefile.gen.conf .Makefile.d .Makefile.gen.d .nra.cache
	rm -f theories/*.vo theories/*.glob theories/.*.aux
	rm -f theories-flocq/*.vo theories-flocq/*.glob theories-flocq/.*.aux
	rm -rf oracle/extracted.ml oracle/extracted.mli oracle/oracle_bin oracle/*.cm*
	rm -f oracle/libntsrocq.so oracle/libntsrocq.dylib oracle/ffi_probe oracle/*.o
	@echo "Clean done."

# -----------------------------------------------------------------------------
# Gentle hint for people who type `make` expecting the old generated behaviour
# -----------------------------------------------------------------------------
.DEFAULT_GOAL := help
