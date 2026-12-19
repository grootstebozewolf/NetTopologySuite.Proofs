#!/usr/bin/env bash
# =============================================================================
# scripts/host_probe_smoke.sh
# -----------------------------------------------------------------------------
# Compile host-lane (Stdlib-only) Qed-claiming hunt probes under
# docs/h1-vacuity/ that are NOT in _CoqProject / _CoqProject.full, and gate
# their Print Assumptions output.
#
# Sibling of scripts/hunt_probe_smoke.sh (Flocq lane, runs after the full
# corpus compile).  This script is self-contained: it builds the theories/
# closure the probes import (some modules are only in _CoqProject.full,
# e.g. ExpSeriesClean / TaggedIntegral), so it needs no prior `make`.
#
# Probes import each other under the logical path `QedProbe`
# (`-Q docs/h1-vacuity QedProbe`); PROBES below is in dependency order.
#
# Gate, per probe:
#   1. `rocq c` succeeds.
#   2. One assumption block (`Axioms:` / `Closed under the global context`)
#      per `Print Assumptions` command in the source -- so a probe cannot lose
#      its audit by dropping output.
#   3. Every axiom line names one of ALLOWED_AXIOMS (the Stdlib-Reals
#      pair + functional_extensionality_dep).  An Admitted lemma, a
#      (Local) Axiom or Classical_Prop.classic shows up here and fails.
#   4. Belt and braces: no `classic` anywhere in the output.
#   5. Source (comments stripped) has no `Admitted`, `admit`, `Abort`,
#      `Axiom`, `Parameter`, `Conjecture`: an Admitted lemma that no Print
#      Assumptions reaches would pass gates 1-4.
#
# Usage:
#   scripts/host_probe_smoke.sh            # build deps + compile + gate
#   scripts/host_probe_smoke.sh --list     # print the probe list and exit
#
# Env: HOST_PROBE_LOG_DIR -- keep per-probe logs here (default: a temp dir).
#
# Exit codes:
#   0  -- every probe compiled and its assumptions are within the allowlist.
#   1  -- a probe failed to compile, or an assumption check failed.
#   2  -- toolchain / usage error, or a theories/ dependency failed to build.
# =============================================================================

set -u

REPO_ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$REPO_ROOT"

# --- what to compile ---------------------------------------------------------

# theories/ modules the probes import.  make (from _CoqProject.full) builds
# their own closure; list only what the probes Require directly.
DEPS=(
  QedPoly
  QedInterval
  ExpSeriesClean
  TaggedIntegral
  TaggedIntegralChange
  LipInt
  LipIntFTC
)

# Dependency order (later probes `From QedProbe Require` earlier ones).
# QedAnalyticQ is a shared helper with no Print Assumptions of its own; its
# lemmas are audited through the downstream probes that re-export it.
PROBES=(
  docs/h1-vacuity/QedAnalyticQ.v
  docs/h1-vacuity/QedAnalyticBoxMap.v
  docs/h1-vacuity/QedAnalyticPi.v
  docs/h1-vacuity/QedAnalyticExp.v
  docs/h1-vacuity/QedAnalyticTail.v
  docs/h1-vacuity/QedAnalyticPhi.v
  docs/h1-vacuity/QedAnalyticLocalInt.v
  docs/h1-vacuity/QedAnalyticMoment.v
  docs/h1-vacuity/QedAnalyticExport.v
)

ALLOWED_AXIOMS=(
  ClassicalDedekindReals.sig_not_dec
  ClassicalDedekindReals.sig_forall_dec
  FunctionalExtensionality.functional_extensionality_dep
)

if [ "${1:-}" = "--list" ]; then
  printf '%s\n' "${PROBES[@]}"
  exit 0
elif [ $# -gt 0 ]; then
  echo "usage: $0 [--list]" >&2
  exit 2
fi

# --- toolchain ---------------------------------------------------------------

if ! command -v rocq >/dev/null 2>&1; then
  if command -v opam >/dev/null 2>&1; then
    eval "$(opam env --switch=nts-flocq 2>/dev/null)" || true
  fi
fi
if ! command -v rocq >/dev/null 2>&1; then
  echo "[host-probes] no 'rocq' on PATH" >&2
  exit 2
fi

for p in "${PROBES[@]}"; do
  if [ ! -f "$p" ]; then
    echo "[host-probes] missing probe $p (update PROBES in $0)" >&2
    exit 2
  fi
done

# --- build the theories/ closure ---------------------------------------------

# Own makefile name so a developer's Makefile.gen (often from _CoqProject,
# which lacks ExpSeriesClean & co.) is left alone.  rocq makefile insists on
# writing into the current directory; the names are gitignored.
MK=Makefile.hostprobes
rocq makefile -f _CoqProject.full -o "$MK" >/dev/null || {
  echo "[host-probes] rocq makefile failed" >&2
  exit 2
}
targets=()
for d in "${DEPS[@]}"; do targets+=("theories/$d.vo"); done
echo "[host-probes] building theories/ closure: ${DEPS[*]}"
if ! make -f "$MK" -j"$(nproc 2>/dev/null || echo 2)" "${targets[@]}" >/dev/null; then
  echo "[host-probes] theories/ dependency build failed" >&2
  exit 2
fi

# --- compile + gate ----------------------------------------------------------

LOG_DIR="${HOST_PROBE_LOG_DIR:-}"
if [ -z "$LOG_DIR" ]; then
  LOG_DIR="$(mktemp -d)"
  trap 'rm -rf "$LOG_DIR"' EXIT
fi
mkdir -p "$LOG_DIR"

allowed_re="^($(IFS='|'; echo "${ALLOWED_AXIOMS[*]//./\\.}")) :"
# A column-0 `qualified.name :` line inside Print Assumptions output.
axiom_re="^[A-Za-z_][A-Za-z0-9_.']* :"

# Probe source with (nested) comments and string literals blanked; newlines
# are kept so grep -n line numbers match the file.
strip_comments() {
  perl -0777 -ne '
    my ($d, $out, $in_str) = (0, "", 0);
    for (my $i = 0; $i < length; $i++) {
      my $c = substr($_, $i, 1); my $two = substr($_, $i, 2);
      $out .= "\n" if $c eq "\n" && ($in_str || $d);
      if ($in_str) { $in_str = 0 if $c eq q{"}; next; }
      if ($two eq "(*") { $d++; $i++; next; }
      if ($d && $two eq "*)") { $d--; $i++; next; }
      next if $d;
      if ($c eq q{"}) { $in_str = 1; next; }
      $out .= $c;
    }
    print $out;' "$1"
}
cheat_re='\b(Admitted|admit|give_up|Abort|Axiom|Axioms|Parameter|Parameters|Conjecture)\b'

fail=0
for probe in "${PROBES[@]}"; do
  name="$(basename "$probe" .v)"
  log="$LOG_DIR/$name.log"
  echo "[host-probes] rocq c $probe"
  # Marker so scripts/audit_axioms.sh can attribute the PA blocks if this
  # log is ever fed to it.
  echo "ROCQ compile $probe"
  start=$SECONDS
  rocq c -Q theories NTS.Proofs -Q docs/h1-vacuity QedProbe "$probe" >"$log" 2>&1
  rc=$?
  cat "$log"
  echo "[host-probes]   ${name}: rc=$rc, $((SECONDS - start)) s"
  if [ "$rc" -ne 0 ]; then
    echo "[host-probes] FAIL: $probe did not compile" >&2
    fail=1
    # Later probes import this one; their errors would only be noise.
    break
  fi

  src="$(strip_comments "$probe")"
  cheats="$(printf '%s\n' "$src" | grep -nwE "$cheat_re" || true)"
  if [ -n "$cheats" ]; then
    echo "[host-probes] FAIL: $probe uses an unproved-assumption command:" >&2
    echo "$cheats" >&2
    fail=1
  fi

  want="$(printf '%s\n' "$src" | grep -oE '\bPrint Assumptions\b' | wc -l)"
  got="$(grep -cE '^(Axioms:|Closed under the global context)' "$log")"
  if [ "$got" -ne "$want" ]; then
    echo "[host-probes] FAIL: $probe has $want Print Assumptions line(s), output has $got assumption block(s)" >&2
    fail=1
  fi

  bad="$(grep -E "$axiom_re" "$log" | grep -vE "$allowed_re" || true)"
  if [ -n "$bad" ]; then
    echo "[host-probes] FAIL: $probe rests on assumptions outside the allowlist:" >&2
    echo "$bad" >&2
    fail=1
  fi
  if grep -q 'classic' "$log"; then
    echo "[host-probes] FAIL: $probe output mentions 'classic':" >&2
    grep -n 'classic' "$log" >&2
    fail=1
  fi
done

if [ "$fail" -ne 0 ]; then
  echo "[host-probes] one or more probes failed." >&2
  exit 1
fi
echo "[host-probes] OK: ${#PROBES[@]} probe(s) compiled; assumptions within {${ALLOWED_AXIOMS[*]}}."
exit 0
