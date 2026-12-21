#!/usr/bin/env bash
# =============================================================================
# scripts/hunt_probe_smoke.sh
# -----------------------------------------------------------------------------
# Compile Qed-claiming hunt probes under docs/h1-vacuity/ that are NOT in
# _CoqProject / _CoqProject.full (evidence, not product headlines).
#
# Flocq-lane probes need HobbyCounterexample_b64.vo and B64_CarryCleanCascade.vo (and their closures)
# already built — after `make full` or the CI flocq corpus compile.
#
# Usage:
#   scripts/hunt_probe_smoke.sh
#
# Exit codes:
#   0  -- every listed probe compiled (theorems end Qed; Print Assumptions emitted).
#   1  -- a probe failed to compile.
#   2  -- toolchain / usage error.
# =============================================================================

set -u

REPO_ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$REPO_ROOT"

if ! command -v rocq >/dev/null 2>&1; then
  if command -v opam >/dev/null 2>&1; then
    eval "$(opam env --switch=nts-flocq 2>/dev/null)" || true
  fi
fi
if ! command -v rocq >/dev/null 2>&1; then
  echo "[hunt-probes] no 'rocq' on PATH (need the flocq toolchain)" >&2
  exit 2
fi

# HobbyCounterexample_b64 is the classic proxy for "make full ran";
# PendingTwinWitness also needs the carry_clean cascade (not in its closure).
for vo in theories-flocq/HobbyCounterexample_b64.vo theories-flocq/B64_CarryCleanCascade.vo; do
  if [ ! -f "$vo" ]; then
    echo "[hunt-probes] missing $vo" >&2
    echo "  build the flocq corpus first (make full / CI rocq-flocq job)." >&2
    exit 2
  fi
done

# Flocq-lane hunt probes (plus some host-lane probes listed here
# historically).  Host-lane probes that need `theories/` modules or import
# each other (the `QedProbe` qedanalytic chain) are compiled by
# scripts/host_probe_smoke.sh (CI job `host-probes`), not here.
PROBES=(
  docs/h1-vacuity/HobbyHlemma43Check.v
  docs/h1-vacuity/CarryCleanPure.v
  docs/h1-vacuity/LookaheadQEX.v
  docs/h1-vacuity/LatticeRouteQEX.v
  docs/h1-vacuity/PendingTwinWitness.v
  docs/h1-vacuity/OverlayH1ContQEX.v
  docs/h1-vacuity/OverlayGuardedVacuityQEX.v
  docs/h1-vacuity/ArcOverlayBridgeQEX.v
  docs/h1-vacuity/CurveRegionModelQEX.v
  docs/h1-vacuity/SphereNoRelQED.v
  docs/h1-vacuity/TowerOrderLawQED.v
  docs/h1-vacuity/LeanSkeletonRebuild.v
  docs/h1-vacuity/MarkushevichBoundQEX.v
  docs/h1-vacuity/MasulloRepairCondition.v
  docs/h1-vacuity/LandauWindowCore.v
  docs/h1-vacuity/LandauDichotomyQED.v
  docs/h1-vacuity/LandauWindowRebuilt.v
  docs/h1-vacuity/FormBRebuilt.v
  docs/h1-vacuity/WinSeamRebuilt.v
  docs/h1-vacuity/LandauKeyRebuilt.v
  docs/h1-vacuity/CoreSliceQED.v
  docs/h1-vacuity/AlpogeRefineBatch.v
  docs/h1-vacuity/AlpogeRealsQED.v
  docs/h1-vacuity/AlpogeRealsQED2.v
  docs/h1-vacuity/AlpogeDeepStatements.v
  docs/h1-vacuity/AlpogeRealsQED3.v
  docs/h1-vacuity/CleanIntegralQED.v
  docs/h1-vacuity/AlpogeIntegralQED.v
  docs/h1-vacuity/AlpogeFifthBatch.v
  docs/h1-vacuity/AlpogeSixthBatch.v
  docs/h1-vacuity/AlpogeSixthCH.v
  docs/h1-vacuity/AlpogeSixthCHReals.v
  docs/h1-vacuity/AlpogeSixthLandau.v
  docs/h1-vacuity/AlpogePoleDataChar.v
  docs/h1-vacuity/AlpogeTopShape.v
  docs/h1-vacuity/AlpogeAskExp.v
  docs/h1-vacuity/AlpogeTransportSizes.v
  docs/h1-vacuity/AlpogeBrestDivin.v
  docs/h1-vacuity/AlpogeRankZero.v
  docs/h1-vacuity/AlpogeLinkIrr.v
  docs/h1-vacuity/AlpogeDegeneration.v
  docs/h1-vacuity/AlpogeSkeleton.v
)

fail=0
for probe in "${PROBES[@]}"; do
  echo "[hunt-probes] rocq c $probe"
  # Marker so scripts/audit_axioms.sh attributes the following PA blocks.
  echo "ROCQ compile $probe"
  if ! rocq c -Q theories NTS.Proofs -Q theories-flocq NTS.Proofs.Flocq -Q docs/h1-vacuity NTS.Proofs.Probes "$probe"
  then
    echo "[hunt-probes] FAIL: $probe" >&2
    fail=1
  fi
done

if [ "$fail" -ne 0 ]; then
  echo "[hunt-probes] one or more probes failed to compile." >&2
  exit 1
fi
echo "[hunt-probes] OK: ${#PROBES[@]} probe(s) compiled."
exit 0
