# Verification Receipts

- **Toolchain**: `leanprover/lean4:v4.38.0-rc2` + `mathlib4` (commit `fdeb93c1dc8f70bbe8a2aec134896d56e6af739e`).
- **Clean build**: `lake build` succeeded (0 errors, 0 `sorry`, 0 `admit`, 0 custom `axiom`).
- **Axiom audit**:
  - `GutsVa.VA_eq_zero_ge_four`: `[propext, Classical.choice, Quot.sound]`
  - `GutsVa.VA_eq_zero`: `[propext, Classical.choice, Quot.sound]`
  - `GutsVa.calibration_n3_case1`: `[propext, Classical.choice, Quot.sound]`
  - `GutsVa.calibration_n3_case2`: `[propext, Classical.choice, Quot.sound]`
  - `GutsVa.calibration_n3_case3`: `[propext, Classical.choice, Quot.sound]`
  - `GutsVa.calibration_prop33_sym_nash`: `[propext, Classical.choice, Quot.sound]`
