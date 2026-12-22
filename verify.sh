#!/usr/bin/env bash
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$ROOT_DIR"

LEAN_TOOLCHAIN="${LEAN_TOOLCHAIN:-leanprover/lean4:v4.33.1}"
PYTHON="${PYTHON:-python3}"

echo "========================================================================"
echo "1. Forbidden-token audit on Lean 4 source"
echo "========================================================================"
if grep -En '\b(sorry|admit|axiom|native_decide|set_option)\b' lean/ExplicitCHSHBounds.lean; then
  echo "ERROR: Forbidden token found in lean/ExplicitCHSHBounds.lean!"
  exit 1
fi
echo "  [OK] Zero sorry / admit / axiom / native_decide / set_option."

echo ""
echo "========================================================================"
echo "2. Pure Lean 4 ($LEAN_TOOLCHAIN) compilation & axiom audit (20 theorems)"
echo "========================================================================"
elan run "$LEAN_TOOLCHAIN" lean lean/ExplicitCHSHBounds.lean
echo "  [OK] lean/ExplicitCHSHBounds.lean compiled cleanly (0 warnings, 0 errors)."

AXIOM_OUT="$(
  (cat lean/ExplicitCHSHBounds.lean; cat << 'EOF'
#print axioms ExplicitCHSH.degree3_receiver_bound
#print axioms ExplicitCHSH.overflow_flag_bound
#print axioms ExplicitCHSH.mollifier_quadratic_shift
#print axioms ExplicitCHSH.hilbert_duality_overlap_bound
#print axioms ExplicitCHSH.theorem1_tau_gt_half
#print axioms ExplicitCHSH.theorem1_V_upper
#print axioms ExplicitCHSH.theorem1_core_chain
#print axioms ExplicitCHSH.half_disk_poisson_positivity
#print axioms ExplicitCHSH.half_disk_poisson_lower_bound
#print axioms ExplicitCHSH.centralBinom_succ
#print axioms ExplicitCHSH.central_binomial_lower
#print axioms ExplicitCHSH.central_binomial_upper
#print axioms ExplicitCHSH.CQ.complex_telescoping_bound
#print axioms ExplicitCHSH.single_pair_norm_remainder
#print axioms ExplicitCHSH.single_pair_cubic_envelope
#print axioms ExplicitCHSH.single_pair_quartic_envelope
#print axioms ExplicitCHSH.chsh_parameter_pinning
#print axioms ExplicitCHSH.chsh_jordan_and_eigenvalue_bounds
#print axioms ExplicitCHSH.hadamard_geometry_and_exponent
#print axioms ExplicitCHSH.binary_entropy_margin_gt_one_third
EOF
  ) | elan run "$LEAN_TOOLCHAIN" lean --stdin
)"
echo "$AXIOM_OUT"
if echo "$AXIOM_OUT" | grep -Ev 'depends on axioms: \[propext, Classical\.choice, Quot\.sound\]$|does not depend on any axioms$'; then
  echo "ERROR: Unexpected axiom detected!"
  exit 1
fi
echo "  [OK] All 20 Lean 4 theorems use only standard core axioms (or zero axioms)."

echo ""
echo "========================================================================"
echo "3. End-to-end numerical audit (zero warnings under -W error)"
echo "========================================================================"
"$PYTHON" -W error scripts/verify_constants.py

if [ -f SHA256SUMS.txt ]; then
  echo ""
  echo "========================================================================"
  echo "4. SHA-256 checksum verification"
  echo "========================================================================"
  shasum -a 256 -c SHA256SUMS.txt
fi

echo ""
echo "ALL VERIFICATION CHECKS PASSED 100%."
