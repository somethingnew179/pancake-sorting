#!/usr/bin/env bash
# Run with Lean 4.19.0 (Std only). Set LEAN to an explicit executable if needed.
set -euo pipefail
cd "$(dirname "$0")"
lean_bin="$(command -v "${LEAN:-lean}")"
build="$(mktemp -d)"
trap 'rm -rf "$build"' EXIT
export LEAN_PATH="$build"
for module in Core Adjacency Fee FeePartition Witness ReducedGaps Baseline Assembly MarkerTally Excursion Erasure MergePlans PlanBottom ScanErase ReducedHistory Stitches Weak WeakProjection WeakShape WeakCount WeakDisjoint WeakWitness WeakClassifier WeakSegments WeakJointSegments WeakPlan WeakMarkerShape JointCount WeakUnion WeakGlobalErasure WeakFlags WeakReduced WeakVisitHistory WeakStitchGeometry WeakMarkerOwnership Strong StrongProjection StrongEnumeration StrongPackets WeakNoCut WeakFeeTransport WeakSourceEdges ReducedLedger WeakDamageLedger WeakFeeLift WeakStrongPartition FullAssembly TraceNormalization GhostBudget GhostTransport StrongPhysicalEdit StrongPhysicalBudget StrongPhysicalVisit StrongPhysicalEnds StrongRankClassification StrongPhysicalInduction StrongPhysicalCompleteness StrongMarkerPart PancakeLowerBound ReleaseAudit; do
  "$lean_bin" -o "$build/$module.olean" "$module.lean"
done
