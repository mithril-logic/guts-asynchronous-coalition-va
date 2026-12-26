#!/usr/bin/env sh
set -eu
PKG_DIR="$(cd "$(dirname "$0")/.." && pwd)"
export PATH="$HOME/.elan/bin:$PATH"
SRC_DIR="$PKG_DIR/object/guts_va"

echo "=== 1. Checking for sorry / admit / custom axiom ==="
if grep -rnE '\b(sorry|admit)\b|^axiom\b' "$SRC_DIR/GutsVa.lean" "$SRC_DIR/GutsVa/"; then
  echo "FAIL: forbidden token found"
  exit 1
fi
echo "OK: zero sorry/admit/custom axiom"

echo "=== 2. Building Lean 4 project in clean temporary copy ==="
WORK_DIR="$(mktemp -d)"
trap 'rm -rf "$WORK_DIR"' EXIT
cp -r "$SRC_DIR" "$WORK_DIR/guts_va"
cd "$WORK_DIR/guts_va"
lake exe cache get
lake build

echo "=== 3. Axiom audit ==="
AUDIT_OUT="$(lake env lean --stdin << 'EOF'
import GutsVa
#print axioms GutsVa.VA_eq_zero_ge_four
#print axioms GutsVa.VA_eq_zero
#print axioms GutsVa.calibration_n3_case1
#print axioms GutsVa.calibration_n3_case2
#print axioms GutsVa.calibration_n3_case3
#print axioms GutsVa.calibration_prop33_sym_nash
EOF
)"
echo "$AUDIT_OUT"
if echo "$AUDIT_OUT" | grep -qE 'sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler|unknown|error'; then
  echo "FAIL: unexpected axiom or error"
  exit 1
fi
echo "PASS"
