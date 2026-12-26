# Continuous Guts: Kernel-Checked Proof that V_A(n) = 0 for Every n >= 4

## What
For every integer n >= 4 (and in fact every n >= 2), the one-shot n-player continuous Guts asynchronous coalition value VA(n) = inf_{mu_2,...,mu_n} sup_{t_1 in [0,1]} E[alpha(t_1, T_2, ..., T_n)] over arbitrary independent Borel probability measures mu_2,...,mu_n supported on [0,1] equals 0, with literal Section 3 payoff accounting and non-vacuous sInf/sSup and Bochner integrals.

## Check it yourself
Run from this package folder (requires `elan` / Lean 4; fetches precompiled Mathlib4 cache automatically):

```sh
sh verify-it-yourself/run_checks.sh
```

Expected last line: `PASS`.

## Compared to
- **Status source**: Kevin Buck, Jessica Babyak, Leah Dichter, David Jiang, and Kevin Zumbrun, *Synchronous vs. asynchronous coalitions in multiplayer games, with applications to guts poker*, arXiv:2412.19855v1 (2024), Remark 5.9 and Section 9.1.
- **Cell**: `VA(n) = 0 for every n >= 4` (proved only for `n = 3` in Section 5 of arXiv:2412.19855v1; conjectured for general `n >= 4`).
- **URL**: `https://arxiv.org/abs/2412.19855`
- **Fetch time (UTC)**: `2026-12-26T09:42:50Z`
- **Claimed result**: Complete Lean 4 (Mathlib4) kernel-checked formal proof (`GutsVa.VA_eq_zero_ge_four` and `GutsVa.VA_eq_zero`), zero `sorry`, zero `admit`, only standard axioms `[propext, Classical.choice, Quot.sound]`, satisfying full criterion (b).

## Not claimed
- Nothing is claimed about the infinite-play recursive asynchronous game beyond the one-shot `alpha` payoff function.
- Nothing is claimed about correlated (synchronous) coalitions, where `V_S(n) < 0` is already known.

## Credits
- Kevin Buck, Jessica Babyak, Leah Dichter, David Jiang, and Kevin Zumbrun, [arXiv:2412.19855](https://arxiv.org/abs/2412.19855).
- Kevin Buck, Jae Hwan Lee, Jacob Platnick, Aric Wheeler, and Kevin Zumbrun, [arXiv:2208.02788](https://arxiv.org/abs/2208.02788).
