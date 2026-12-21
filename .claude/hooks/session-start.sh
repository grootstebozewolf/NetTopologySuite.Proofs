#!/usr/bin/env bash
# =============================================================================
# .claude/hooks/session-start.sh
# -----------------------------------------------------------------------------
# SessionStart hook for Claude Code on the web.  Provisions the pinned Rocq
# + rocq-stdlib + Flocq 4.2.2 toolchain so the agent can build and verify the
# corpus immediately — without re-discovering the host-install fallback by
# hand every session.
#
# ROCQ VERSION (2026-12 upgrade to 9.3.1): the shipping toolchain (Dockerfile,
# CI) is Rocq 9.3.1.  The `rocq/rocq-prover:9.3.1` image bundles a matching
# rocq-stdlib, but the DEFAULT opam repo used by this host-install fallback may
# not yet carry `rocq-stdlib` for 9.2 (rocq-core and rocq-stdlib are published
# independently, and stdlib can lag).  So we TRY 9.3.1 (letting opam resolve the
# matching stdlib) and fall back to the previous known-good pin (9.2.0 +
# rocq-stdlib 9.1.0) when 9.3 is not yet resolvable — the dev env never breaks
# and auto-adopts 9.3 the moment opam can satisfy it.
#
# This mirrors docs/development-environment.md (the proven restricted-network
# recipe) and only the reachable hosts it documents are used:
#   archive.ubuntu.com (opam) · opam.ocaml.org (rocq) · gitlab.inria.fr (Flocq)
#
# Properties: idempotent (safe to re-run), non-interactive, remote-only.  The
# heavy compile happens once; the resulting ~/.opam switch is captured in the
# cached container state for subsequent sessions.
# =============================================================================
set -euo pipefail

# Only provision in the remote (Claude Code on the web) environment.  Local
# developers use the Dockerfile or docs/development-environment.md directly.
if [ "${CLAUDE_CODE_REMOTE:-}" != "true" ]; then
  exit 0
fi

SWITCH="nts-flocq"
ROCQ_VER="9.3.1"                    # shipping target (Dockerfile / CI)
FALLBACK_ROCQ_VER="9.2.0"          # known-good pin while 9.3 stdlib lags in opam
FALLBACK_STDLIB_VER="9.1.0"
FLOCQ_TAG="coq-flocq.4.2.2"

log() { echo "[session-start] $*"; }

# --- 0. mattpocock-skills plugin ---------------------------------------------
# .claude/settings.json declares the mattpocock marketplace and enables
# mattpocock-skills@mattpocock, but remote sessions don't auto-register
# project-declared marketplaces, so /setup-matt-pocock-skills, /wayfinder etc.
# come up as unknown commands.  Install at user scope (part of the cached
# container state) so the plugin loads from the next session onward.
# Best-effort: a failure here must not sink the Rocq provisioning below.
if command -v claude >/dev/null 2>&1; then
  if ! claude plugin list 2>/dev/null | grep -q 'mattpocock-skills@mattpocock'; then
    log "installing mattpocock-skills plugin"
    claude plugin marketplace add mattpocock/skills >/dev/null 2>&1 || true
    claude plugin install mattpocock-skills@mattpocock \
      || log "WARN: mattpocock-skills install failed (skills unavailable until retried)"
  fi
fi

SUDO=""; [ "$(id -u)" != "0" ] && SUDO="sudo"
SANDBOX=""; [ "$(id -u)" = "0" ] && SANDBOX="--disable-sandboxing"

# --- 1. opam + base OCaml (from Ubuntu apt) ---------------------------------
if ! command -v opam >/dev/null 2>&1; then
  # Stale third-party PPAs (deadsnakes/ondrej) can 403 and fail apt outright.
  $SUDO rm -f /etc/apt/sources.list.d/*deadsnakes* \
              /etc/apt/sources.list.d/*ondrej* 2>/dev/null || true
  log "installing opam + ocaml from apt"
  $SUDO apt-get update -q
  $SUDO apt-get install -y -q opam autoconf build-essential
fi

# --- 2. opam init + the nts-flocq switch (idempotent) -----------------------
if ! opam switch list >/dev/null 2>&1; then
  log "opam init"
  opam init --bare --no-setup $SANDBOX -y
fi
if ! opam switch list --short 2>/dev/null | grep -qx "$SWITCH"; then
  log "creating switch $SWITCH (ocaml-system.4.14.1)"
  opam switch create "$SWITCH" ocaml-system.4.14.1 -y
fi
eval "$(opam env --switch="$SWITCH")"

# --- 3. Rocq (rocq-core + rocq-stdlib) from the default opam repo ------------
# Prefer the shipping target (9.3.1, matching stdlib resolved by opam); fall
# back to the known-good pin if the default opam repo can't yet satisfy 9.3.
# Only the shipping version counts as provisioned, so a switch left on the
# fallback (or on the previous shipping 9.2.0) is upgraded to $ROCQ_VER.
if ! rocq --version 2>/dev/null | grep -qE "$ROCQ_VER"; then
  log "installing rocq-core.$ROCQ_VER (+ matching rocq-stdlib; source build, slow first run)"
  if ! opam install --confirm-level=unsafe-yes "rocq-core.$ROCQ_VER" rocq-stdlib 2>/dev/null; then
    log "rocq $ROCQ_VER not resolvable in this opam repo yet — falling back to $FALLBACK_ROCQ_VER"
    opam install --confirm-level=unsafe-yes \
      "rocq-core.$FALLBACK_ROCQ_VER" "rocq-stdlib.$FALLBACK_STDLIB_VER"
  fi
  eval "$(opam env --switch="$SWITCH")"
fi

# --- 4. Flocq (binary64 layer): upstream coq-flocq.4.2.2 via in-repo overlay --
# Same recipe as the Dockerfile: the in-repo overlay toolchain/opam-overlay
# carries the EXISTING opam package coq-flocq.4.2.2 with its upstream source
# tarball, with only the dependencies moved to rocq-core/rocq-stdlib and
# ./configure told to use `rocq c`.  If opam cannot use the overlay (for
# example coq-released or the Flocq download host is unreachable), fall back
# to building the same upstream flocq-4.2.2 release from its gitlab tag, as
# docs/development-environment.md describes.  Either way Flocq installs into
# Rocq's user-contrib (NOT as an opam/ocamlfind package), so detect it there.
# A Flocq already present from another pin (for example 4.2.3) is replaced.
REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
flocq_installed_ok() {
  [ -d "$(rocq -where)/user-contrib/Flocq" ] || return 1
  printf 'From Flocq Require Import Version.\nFrom Stdlib Require Import BinNat.\nGoal (Flocq_version =? 40202)%%N = true. reflexivity. Qed.\n' \
    | rocq top -quiet 2>&1 | { ! grep -q "Error"; }
}
if ! flocq_installed_ok; then
  log "installing Flocq $FLOCQ_TAG via the in-repo opam overlay"
  if ! (
    opam repository add nts-flocq-overlay "$REPO_ROOT/toolchain/opam-overlay" --rank 1 -y
    trap 'opam repository remove nts-flocq-overlay -y >/dev/null 2>&1 || true' EXIT
    opam install --confirm-level=unsafe-yes coq-flocq.4.2.2
  ); then
    log "opam overlay install failed; building upstream flocq-4.2.2 from gitlab source"
    tmp="$(mktemp -d)"
    git clone --depth 1 --branch flocq-4.2.2 \
      https://gitlab.inria.fr/flocq/flocq.git "$tmp/flocq"
    (
      cd "$tmp/flocq"
      autoconf
      ./configure COQC="rocq c" COQDEP="rocq dep"
      ./remake --jobs="$(nproc)"
      ./remake install
    )
    rm -rf "$tmp"
  fi
  opam repository remove nts-flocq-overlay -y >/dev/null 2>&1 || true
fi

# --- 5. Persist the opam environment for the whole session ------------------
# Convert `VAR='val'; export VAR;` lines into `export VAR='val'` for the
# session env file the agent's shell sources.
if [ -n "${CLAUDE_ENV_FILE:-}" ]; then
  opam env --switch="$SWITCH" --shell=sh \
    | sed -E "s/^([A-Za-z_][A-Za-z0-9_]*)='(.*)';[[:space:]]*export[[:space:]]+\1;?$/export \1='\2'/" \
    >> "$CLAUDE_ENV_FILE"
fi

# --- 6. Regenerate the build Makefile so on-demand `.vo` builds work ---------
# (We intentionally do NOT build the whole corpus here — the agent builds the
#  targets it needs; a fresh checkout would discard pre-built .vo anyway.)
cd "${CLAUDE_PROJECT_DIR:-$(pwd)}"
if command -v rocq >/dev/null 2>&1 && [ -f _CoqProject.full ]; then
  if [ ! -f Makefile.gen ] || [ _CoqProject.full -nt Makefile.gen ]; then
    rocq makefile -f _CoqProject.full -o Makefile.gen
  fi
fi

flocq_ok="missing"; [ -d "$(rocq -where)/user-contrib/Flocq" ] && flocq_ok="$FLOCQ_TAG"
log "ready: $(rocq --version 2>/dev/null | head -1) · Flocq $flocq_ok"
echo "Build a target with:  eval \$(opam env --switch=$SWITCH); make -f Makefile.gen theories/<File>.vo"
