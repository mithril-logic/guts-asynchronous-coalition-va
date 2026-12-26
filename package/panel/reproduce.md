# REPRODUCER Skeptic Report

context: subagent (fresh isolated executor session)

**Run**: `2026-12-26-0919`  
**Target**: `guts-n-player-asynchronous-coalition`  
**Date**: 2026-12-26 (America/New_York, UTC-5)  
**Toolchain**: `leanprover/lean4:v4.38.0-rc2` (with pinned `mathlib4` revision `fdeb93c1dc8f70bbe8a2aec134896d56e6af739e` in `lake-manifest.json`)

---

## 1. Source & Pre-built Artifact Inspection

Inspected `claim/verify.sh` and `claim/object/guts_va/`.

**Command**:
```bash
ls -la claim/object/guts_va claim/object/guts_va/GutsVa
```
**Exit code**: `0`  
**Finding**: Clean source tree only — no `.lake/` directory or pre-built `.olean` artifacts exist in `object/guts_va/`. Files present:
- `GutsVa.lean`
- `GutsVa/Basic.lean`
- `GutsVa/GameDef.lean`
- `GutsVa/Main.lean`
- `GutsVa/PureBound.lean`
- `lakefile.toml`
- `lake-manifest.json`
- `lean-toolchain`

### Extended Forbidden-Token Scan
Searched all `*.lean` files in `object/guts_va` for:
`\b(sorry|admit|axiom|native_decide|implemented_by|extern|unsafe|opaque|partial|sorryAx|trustCompiler|ofReduceBool)\b`

**Result**: `0` matches.

---

## 2. Running `claim/verify.sh`

**Command**:
```bash
bash claim/verify.sh
```
**Exit code**: `0`

**Key Output**:
```text
=== 1. Checking for sorry / admit / custom axiom ===
OK: zero sorry/admit/custom axiom
=== 2. Building Lean 4 project in clean temporary copy ===
Current branch: HEAD
Using cache from origin: (some leanprover-community/mathlib4)
Decompressing 9219 already-cached file(s) (1 already decompressed)
No files to download
Decompressed 9219 already-cached file(s)
Completed successfully in 13225 ms!
⚠ [5799/5807] Built GutsVa.PureBound (3.9s)
⚠ [5801/5807] Built GutsVa.GameDef (2.3s)
⚠ [5803/5807] Built GutsVa.Main (8.7s)
info: GutsVa/Main.lean:480:0: 'GutsVa.VA_eq_zero_ge_four' depends on axioms: [propext, Classical.choice, Quot.sound]
info: GutsVa/Main.lean:481:0: 'GutsVa.VA_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
info: GutsVa/Main.lean:482:0: 'GutsVa.calibration_n3_case1' depends on axioms: [propext, Classical.choice, Quot.sound]
info: GutsVa/Main.lean:483:0: 'GutsVa.calibration_prop33_sym_nash' depends on axioms: [propext, Classical.choice, Quot.sound]
✔ [5805/5807] Built GutsVa (883ms)
Build completed successfully (5807 jobs).
=== 3. Axiom audit ===
'GutsVa.VA_eq_zero_ge_four' depends on axioms: [propext, Classical.choice, Quot.sound]
'GutsVa.VA_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'GutsVa.calibration_n3_case1' depends on axioms: [propext, Classical.choice, Quot.sound]
'GutsVa.calibration_n3_case2' depends on axioms: [propext, Classical.choice, Quot.sound]
'GutsVa.calibration_n3_case3' depends on axioms: [propext, Classical.choice, Quot.sound]
'GutsVa.calibration_prop33_sym_nash' depends on axioms: [propext, Classical.choice, Quot.sound]
PASS
```

*Minor note (non-blocking)*: `REPRODUCE.md` says `lake build` exits 0 with zero warnings/errors; in practice `lake build` exits 0 with zero errors and emits benign Lean 4.38 warnings (module-system import hints, deprecated `push_neg`/`if_pos`/`if_neg`/`Set.mem_setOf_eq`, and one `unusedSimpArgs` on `GameDef.lean:93`). None affect kernel soundness.

---

## 3. Independent Clean-Directory Reproduction & Type / Axiom Audit

Copied `object/guts_va` into a fresh `mktemp -d` directory, fetched Mathlib cache, ran `lake build`, and queried the Lean kernel directly via `lake env lean --stdin`.

**Command**:
```bash
set -euo pipefail
export PATH="$HOME/.elan/bin:$PATH"
WORK_DIR="$(mktemp -d)"
trap 'rm -rf "$WORK_DIR"' EXIT
cp -r claim/object/guts_va "$WORK_DIR/guts_va"
cd "$WORK_DIR/guts_va"
lake exe cache get >/dev/null
lake build >/dev/null
lake env lean --stdin << 'EOF'
import GutsVa

#check @GutsVa.VA_eq_zero_ge_four
#check @GutsVa.VA_eq_zero
#check @GutsVa.VA
#check @GutsVa.expectedAlpha
#check @GutsVa.alphaPure
#check @GutsVa.calibration_n3_case1
#check @GutsVa.calibration_n3_case2
#check @GutsVa.calibration_n3_case3
#check @GutsVa.calibration_prop33_sym_nash

#print GutsVa.VA
#print GutsVa.expectedAlpha
#print GutsVa.alphaPure
#print GutsVa.payoff
#print GutsVa.unitUniform
#print GutsVa.uniformMeasure

#print axioms GutsVa.VA_eq_zero_ge_four
#print axioms GutsVa.VA_eq_zero
#print axioms GutsVa.calibration_n3_case1
#print axioms GutsVa.calibration_n3_case2
#print axioms GutsVa.calibration_n3_case3
#print axioms GutsVa.calibration_prop33_sym_nash
#print axioms GutsVa.alphaPure_eq_closed
#print axioms GutsVa.expectedAlpha_ge_pure_mean
#print axioms GutsVa.pure_mean_bound
EOF
```
**Exit code**: `0`

### `#check` Output
```lean
@GutsVa.VA_eq_zero_ge_four : ∀ {n : ℕ}, 4 ≤ n → GutsVa.VA n = 0
@GutsVa.VA_eq_zero : ∀ {n : ℕ}, 2 ≤ n → GutsVa.VA n = 0
GutsVa.VA : ℕ → ℝ
GutsVa.expectedAlpha : (n : ℕ) → ℝ → (Fin (n - 1) → MeasureTheory.Measure ℝ) → ℝ
GutsVa.alphaPure : (n : ℕ) → (Fin n → ℝ) → ℝ
@GutsVa.calibration_n3_case1 : ∀ {t1 t2 t3 : ℝ},
  0 ≤ t1 →
    t1 ≤ t2 →
      t2 ≤ t3 →
        t3 ≤ 1 → GutsVa.alphaPure 3 ![t1, t2, t3] = 2 * t1 - t2 - t3 + t3 ^ 3 + 3 * t2 ^ 2 * t3 - 4 * t1 * t2 * t3
@GutsVa.calibration_n3_case2 : ∀ {t1 t2 t3 : ℝ},
  0 ≤ t2 →
    t2 ≤ t1 →
      t1 ≤ t3 →
        t3 ≤ 1 → GutsVa.alphaPure 3 ![t1, t2, t3] = 2 * t1 - t2 - t3 + t3 ^ 3 - 3 * t1 ^ 2 * t3 + 2 * t1 * t2 * t3
@GutsVa.calibration_n3_case3 : ∀ {t1 t2 t3 : ℝ},
  0 ≤ t2 →
    t2 ≤ t3 → t3 ≤ t1 → t1 ≤ 1 → GutsVa.alphaPure 3 ![t1, t2, t3] = 2 * t1 - t2 - t3 - 2 * t1 ^ 3 + 2 * t1 * t2 * t3
@GutsVa.calibration_prop33_sym_nash : ∀ {m : ℕ},
  1 ≤ m →
    (∀ t1 ∈ Set.Icc 0 1, GutsVa.alphaPure (m + 1) (Fin.cons t1 fun x => GutsVa.symNashThreshold m) ≤ 0) ∧
      (GutsVa.alphaPure (m + 1) fun x => GutsVa.symNashThreshold m) = 0
```

### `#print` Definitions Verified
```lean
def GutsVa.VA : ℕ → ℝ :=
fun n =>
  sInf
    {v |
      ∃ μ,
        (∀ (j : Fin (n - 1)), MeasureTheory.IsProbabilityMeasure (μ j)) ∧
          (∀ (j : Fin (n - 1)), (μ j) (Set.Icc 0 1)ᶜ = 0) ∧
            v = sSup {x | ∃ t1 ∈ Set.Icc 0 1, GutsVa.expectedAlpha n t1 μ = x}}
def GutsVa.expectedAlpha : (n : ℕ) → ℝ → (Fin (n - 1) → MeasureTheory.Measure ℝ) → ℝ :=
fun x x_1 x_2 =>
  match x, x_1, x_2 with
  | 0, x, x_3 => 0
  | m.succ, t1, μ => ∫ (T : Fin (m + 1 - 1) → ℝ), GutsVa.alphaPure (m + 1) (Fin.cons t1 T) ∂MeasureTheory.Measure.pi μ
def GutsVa.alphaPure : (n : ℕ) → (Fin n → ℝ) → ℝ :=
fun n t => ∫ (x : Fin n → ℝ), GutsVa.payoff n t x ∂GutsVa.uniformMeasure n
def GutsVa.payoff : (n : ℕ) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ :=
fun x x_1 x_2 =>
  match x, x_1, x_2 with
  | 0, x, x_3 => 0
  | m.succ, t, x =>
    have H := GutsVa.holders t x;
    have h := H.card;
    if h = 0 then 0 else ↑h - 2 + if 0 ∈ H then if ∀ j ∈ H, j ≠ 0 → x j < x 0 then ↑(m + 1) else -↑(m + 1) else 0
def GutsVa.unitUniform : MeasureTheory.Measure ℝ :=
MeasureTheory.volume.restrict (Set.Icc 0 1)
def GutsVa.uniformMeasure : (n : ℕ) → MeasureTheory.Measure (Fin n → ℝ) :=
fun n => MeasureTheory.Measure.pi fun x => GutsVa.unitUniform
```

### `#print axioms` Output
```text
'GutsVa.VA_eq_zero_ge_four' depends on axioms: [propext, Classical.choice, Quot.sound]
'GutsVa.VA_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'GutsVa.calibration_n3_case1' depends on axioms: [propext, Classical.choice, Quot.sound]
'GutsVa.calibration_n3_case2' depends on axioms: [propext, Classical.choice, Quot.sound]
'GutsVa.calibration_n3_case3' depends on axioms: [propext, Classical.choice, Quot.sound]
'GutsVa.calibration_prop33_sym_nash' depends on axioms: [propext, Classical.choice, Quot.sound]
'GutsVa.alphaPure_eq_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
'GutsVa.expectedAlpha_ge_pure_mean' depends on axioms: [propext, Classical.choice, Quot.sound]
'GutsVa.pure_mean_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
```

No `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, or custom axioms appear in any theorem.

---

## Conclusion

The formal proof reproduces cleanly from scratch in a fresh temporary directory with no pre-built artifacts, matches the claimed theorem types and definitions, and passes the kernel axiom audit with only the three standard Lean axioms `[propext, Classical.choice, Quot.sound]`.

verdict: PASS

pass: true
