# Criterion Skeptic Review — `guts-n-player-asynchronous-coalition`

context: subagent (fresh isolated executor session)

## Summary
Audited the bank target `guts-n-player-asynchronous-coalition` in `repo/bank/targets.json`, `CLAIM.md`, and all Lean 4 source files (`GutsVa.lean`, `GutsVa/GameDef.lean`, `GutsVa/PureBound.lean`, `GutsVa/Main.lean`), cross-checking definitions and calibration formulas directly against Buck–Lee–Platnick–Wheeler–Zumbrun (arXiv:2208.02788, Section 3, Propositions 3.2–3.3) and Buck–Babyak–Dichter–Jiang–Zumbrun (arXiv:2412.19855, Eq. (1.5), Proposition 5.1, Remark 5.9).

No definitional mismatch, hidden quantifier, weakened hypothesis, vacuous `sInf`/`sSup` or Bochner-integral degeneracy, or stretched criterion was found.

---

## 1. Audit of `payoff`, `holders`, `uniformMeasure`, and `alphaPure` (`GutsVa/GameDef.lean`)

- **Hand distribution (`unitUniform`, `uniformMeasure`)**:
  - `unitUniform := volume.restrict (Set.Icc (0 : ℝ) 1)`, proved to be a probability measure (`unitUniform_univ : unitUniform Set.univ = 1`).
  - `uniformMeasure n := Measure.pi (fun (_ : Fin n) => unitUniform)`, which is literally the i.i.d. $\mathrm{Uniform}([0,1]^n)$ probability measure on player hands.
- **Player indexing**:
  - Players are indexed by `Fin n` (`0, 1, ..., n - 1`) rather than `1, ..., n`, with player `0` playing the role of player 1 and opponents `j.succ` (`j : Fin (n - 1)`) playing players $2, \dots, n$. Because the game is symmetric across players, 0-based indexing is exact.
- **Holding rule (`holders`)**:
  - `holders t x := Finset.univ.filter (fun i => t i ≤ x i)`. Using `≤` vs `<` differs only on the boundary hyperplanes $\{x_i = t_i\}$, which have `uniformMeasure n`-measure zero, so `alphaPure` is unchanged.
- **Single-hand accounting (`payoff`)**:
  - For `n = m + 1`, let $H = \text{holders } t\ x$ and $h = |H|$:
    - If $h = 0$: returns `0`. Matches "if nobody holds, $\alpha = 0$".
    - If $h \ge 1$: returns $(h - 2)$ plus:
      - `+(m + 1)` ($+n$) if `0 ∈ H` and `∀ j ∈ H, j ≠ 0 → x j < x 0` (player 0 is the unique highest holder);
      - `-(m + 1)` ($-n$) if `0 ∈ H` and that condition fails;
      - `0` if `0 ∉ H`.
    - Checked explicitly against Section 3 of arXiv:2208.02788:
      - $h = 1$ (only player 0 holds): vacuously highest holder, receives $(1 - 2) + n = n - 1$; each folder receives $-1$; zero-sum.
      - $h = 2$: winner $+n$, losing holder $-n$, folders $0$.
      - $h = 3$: winner $n + 1$, losing holders $-(n - 1)$, folders $+1$.
      - General $h \ge 1$: total across all $n$ players is $n(h - 2) + n - (h - 1)n = 0$.
- **Ties**:
  - On a tie ($x_j = x_0 \ge \max(t_0, t_j)$ for some $j \ne 0$), `payoff` assigns `-n` to player 0 because of strict `x j < x 0`. However, $\bigcup_{j \ne 0} \{x : x_j = x_0\}$ has Lebesgue measure $0$ under `uniformMeasure n`, so `alphaPure n t` is completely invariant to tie-breaking.
- **Non-vacuous Bochner integration**:
  - `alphaPure_eq_closed` decomposes `payoff` pointwise into measurable bounded indicator terms, proves `Integrable` for every term under `uniformMeasure (m + 1)`, and evaluates the integral to the exact closed form. The Bochner integral never falls back to a default `0`.

---

## 2. Audit of `expectedAlpha` and `VA` (`GutsVa/Main.lean`)

- **Definition of `expectedAlpha`**:
  - For `n = m + 1`, `expectedAlpha (m + 1) t1 μ := ∫ T, alphaPure (m + 1) (Fin.cons t1 T) ∂(Measure.pi μ)`.
  - `Measure.pi μ` is the exact product measure $\mu_2 \otimes \dots \otimes \mu_n$ of independent opponent laws on $\mathbb{R}^{n-1}$.
  - `expectedAlpha_eq_closed` proves a.e. equality with a sum of explicitly `Integrable` terms under `Measure.pi μ` (using product-measure Fubini `integral_integral_swap hH_int`), ensuring the Bochner integral is genuinely integrable and non-vacuous.
- **Definition of `VA`**:
  ```lean
  noncomputable def VA (n : ℕ) : ℝ :=
    sInf { v : ℝ | ∃ μ : Fin (n - 1) → Measure ℝ,
      (∀ j, IsProbabilityMeasure (μ j)) ∧
      (∀ j, μ j (Set.Icc (0 : ℝ) 1)ᶜ = 0) ∧
      v = sSup { expectedAlpha n t1 μ | t1 ∈ Set.Icc (0 : ℝ) 1 } }
  ```
  - **Quantifier order**: Outer `sInf` over independent opponent product measures $\mu_2, \dots, \mu_n$, inner `sSup` over player 0's threshold $t_1 \in [0, 1]$. Matches both `targets.json` and Eq. (1.5) of arXiv:2412.19855.
  - **Generality of opponent measures**: `IsProbabilityMeasure (μ j)` and `μ j (Set.Icc (0 : ℝ) 1)ᶜ = 0` quantifies over all arbitrary Borel probability measures supported on $[0, 1]$ — no restriction to finite support, discrete measures, densities, or symmetric/bloc strategies.
  - **Non-vacuity of `sSup` and `sInf`** (guarding against Mathlib's junk-value `0` for empty/unbounded sets):
    - Inner `sSup`: for every valid `μ`, `{ expectedAlpha (m + 1) t1 μ | t1 ∈ Set.Icc 0 1 }` is nonempty (witnessed by `pbar ∈ [0, 1]` in `hlower` and `a ∈ [0, 1]` in `hzero_mem`) and explicitly proved `BddAbove` by `expectedAlpha_bddAbove μ hsupp` (with uniform upper bound $m + 2 + 2(m+1)$).
    - Outer `sInf`: the set `S` is explicitly proved nonempty (`hzero_mem : (0 : ℝ) ∈ S`, witnessed by `μ_sym := fun _ => Measure.dirac (symNashThreshold m)` with `sSup = 0`) and explicitly proved `BddBelow` (`⟨0, hlower⟩`, since every `v ∈ S` satisfies `0 ≤ v`).
    - Thus neither `sSup` nor `sInf` ever returns a vacuous `0`.

---

## 3. Audit of Calibration Theorems (`GutsVa/GameDef.lean`)

Verified verbatim against the HTML of arXiv:2208.02788 (Propositions 3.2 and 3.3) and arXiv:2412.19855 (Proposition 5.1):
- `calibration_n3_case1` ($0 \le t_1 \le t_2 \le t_3 \le 1$):
  `2 * t1 - t2 - t3 + t3 ^ 3 + 3 * t2 ^ 2 * t3 - 4 * t1 * t2 * t3` — exact match with Prop 3.2 / Prop 5.1 case $p_1^* < p_2^* < p_3^*$.
- `calibration_n3_case2` ($0 \le t_2 \le t_1 \le t_3 \le 1$):
  `2 * t1 - t2 - t3 + t3 ^ 3 - 3 * t1 ^ 2 * t3 + 2 * t1 * t2 * t3` — exact match with Prop 3.2 / Prop 5.1 case $p_2^* < p_1^* < p_3^*$.
- `calibration_n3_case3` ($0 \le t_2 \le t_3 \le t_1 \le 1$):
  `2 * t1 - t2 - t3 - 2 * t1 ^ 3 + 2 * t1 * t2 * t3` — exact match with Prop 3.2 / Prop 5.1 case $p_2^* < p_3^* < p_1^*$.
  (The remaining three chambers in Prop 3.2 / Prop 5.1 are identical up to swapping $t_2 \leftrightarrow t_3$.)
- `calibration_prop33_sym_nash` ($m \ge 1$, i.e. $n = m + 1 \ge 2$):
  For `symNashThreshold m = 2 ^ (-1 / m)` ($= 2^{-1/(n-1)}$), proves both best-response optimality `∀ t1 ∈ [0, 1], alphaPure (m + 1) (Fin.cons t1 (fun _ => a)) ≤ 0` and value `alphaPure (m + 1) (fun _ => a) = 0`. Exact match with Proposition 3.3 of arXiv:2208.02788.

---

## 4. Audit of Main Theorem and Target Criterion

- `VA_eq_zero_ge_four {n : ℕ} (hn : 4 ≤ n) : VA n = 0` (derived from `VA_eq_zero {n : ℕ} (hn : 2 ≤ n) : VA n = 0`) has **no hidden or extra hypotheses**.
- No `sorry`, `admit`, or custom `axiom` declarations appear anywhere in `GutsVa/`.
- `CLAIM.md` strictly scopes the result to the one-shot continuous Guts $\alpha$ payoff and does not overclaim anything about the infinite recursive game or synchronous coalitions, respecting all pitfalls listed in `targets.json`.
- Satisfies branch (b) of the bank `success_criterion` verbatim (pending kernel/build verification by the build/proof skeptics on the panel).

verdict: PASS
confirmed_scope: For every integer n >= 4 (and in fact every n >= 2), the one-shot n-player continuous Guts asynchronous coalition value VA(n) = inf_{mu_2,...,mu_n} sup_{t_1 in [0,1]} E[alpha(t_1, T_2, ..., T_n)] over arbitrary independent Borel probability measures mu_2,...,mu_n supported on [0,1] equals 0, with literal Section 3 payoff accounting and non-vacuous sInf/sSup and Bochner integrals.

pass: true
