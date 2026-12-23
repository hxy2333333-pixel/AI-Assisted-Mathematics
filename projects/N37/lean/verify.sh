#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
if [[ -d .lake/build ]]; then
  echo "Use a fresh extraction or move only the project's .lake/build out of the way first." >&2
  exit 1
fi
logdir="$(mktemp -d n37_rerun_XXXXXX)"
echo "Build and audit logs: $logdir"
lean --version | tee "$logdir/versions.log"
lake --version | tee -a "$logdir/versions.log"
if ! grep -Fq 'version 4.36.0' "$logdir/versions.log"; then
  echo "The pinned Lean version is 4.36.0." >&2
  exit 1
fi
lake build 2>&1 | tee "$logdir/build.log"
lake env lean AxiomAudit.lean 2>&1 | tee "$logdir/axioms.log"
python3 audit_evidence.py "$logdir/axioms.log" | tee "$logdir/audit_summary.log"

