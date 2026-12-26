# Run It Yourself

From the root of this package directory:

```sh
sh verify-it-yourself/run_checks.sh
```

This checks all Lean source files in `object/guts_va/` for `sorry`/`admit`/custom `axiom`, copies `object/guts_va` to a fresh temporary directory, fetches precompiled Mathlib4 oleans via `lake exe cache get`, runs `lake build`, and runs `#print axioms` on `GutsVa.VA_eq_zero_ge_four`, `GutsVa.VA_eq_zero`, `GutsVa.calibration_n3_case1`, `GutsVa.calibration_n3_case2`, `GutsVa.calibration_n3_case3`, and `GutsVa.calibration_prop33_sym_nash`.
