# Continuous Guts: kernel-checked proof that V_A(n) = 0 for every n >= 4

**Author:** lordmaster (mithril-logic)

## Result

For every integer n >= 4, and in fact for every n >= 2, the one-shot n-player continuous Guts asynchronous coalition value

> VA(n) = inf over mu2, ..., mun of sup over t1 in [0, 1] of E[alpha(t1, T2, ..., Tn)]

equals 0, over arbitrary independent Borel probability measures supported on [0, 1]. The formalization uses the literal Section 3 payoff accounting, with non-vacuous sInf/sSup and Bochner integrals.

Buck, Babyak, Dichter, Jiang and Zumbrun, *Synchronous vs. asynchronous coalitions in multiplayer games, with applications to guts poker*, [arXiv:2412.19855v1](https://arxiv.org/abs/2412.19855), proved the case n = 3 and left VA(n) = 0 open for n >= 4 (Remark 5.9 and Section 9.1).

The Lean 4 / Mathlib4 development proves `GutsVa.VA_eq_zero_ge_four` and `GutsVa.VA_eq_zero`, with zero `sorry`, zero `admit`, and only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`. Calibration theorems match Propositions 3.2 and 3.3 of arXiv:2208.02788 and Proposition 5.1 of arXiv:2412.19855.

Three fresh-context reviews passed, and the honesty gate recorded `CONFIRMED_SOLUTION`.

## Check it yourself

Requires `elan` / Lean 4. The script fetches the precompiled Mathlib4 cache.

```sh
git clone https://github.com/mithril-logic/guts-asynchronous-coalition-va
cd guts-asynchronous-coalition-va/package
sh verify-it-yourself/run_checks.sh
```

Expected last line: `PASS`.

The Lean sources are under [`package/object/guts_va/`](package/object/guts_va/).

## Not claimed

- Nothing is claimed about the infinite-play recursive asynchronous game beyond the one-shot alpha payoff function.
- Nothing is claimed about correlated (synchronous) coalitions, where VS(n) < 0 is already known.

## Credits

- Kevin Buck, Jessica Babyak, Leah Dichter, David Jiang, and Kevin Zumbrun, [arXiv:2412.19855](https://arxiv.org/abs/2412.19855).
- Kevin Buck, Jae Hwan Lee, Jacob Platnick, Aric Wheeler, and Kevin Zumbrun, [arXiv:2208.02788](https://arxiv.org/abs/2208.02788).

## Layout

`package/` is the verified submission package, including the Lean project, probe code, panel notes, and `SHA256SUMS`.

## License

Code is MIT. Text and data are CC BY 4.0. See `LICENSE` and `LICENSE-CC-BY-4.0.txt`.
