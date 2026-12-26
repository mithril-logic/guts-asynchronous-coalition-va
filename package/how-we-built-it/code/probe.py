import numpy as np
from fractions import Fraction
from itertools import product
from scipy.optimize import differential_evolution

# 1. Literal cell-by-cell exact Fraction integration for pure thresholds
def exact_alpha_literal(n, t1, opp):
    bps = sorted(set([Fraction(0), Fraction(1), t1] + list(opp)))
    m = len(bps) - 1
    L = [bps[i+1] - bps[i] for i in range(m)]
    tidx = [bps.index(t1)] + [bps.index(t) for t in opp]
    total = Fraction(0)
    for cell in product(range(m), repeat=n):
        vol = Fraction(1)
        for c in cell:
            vol *= L[c]
        holders = [i for i in range(n) if cell[i] >= tidx[i]]
        h = len(holders)
        if h >= 1:
            pay = Fraction(h - 2)
            if 0 in holders:
                mc = max(cell[i] for i in holders)
                tied = [i for i in holders if cell[i] == mc]
                if 0 in tied:
                    pw = Fraction(1, len(tied))
                    pay += n * pw - n * (1 - pw)
                else:
                    pay -= n
            total += vol * pay
    return total

# 2. Closed-form exact Fraction formula for pure thresholds
def exact_alpha_closed(n, t1, opp):
    bps = sorted(set([t1, Fraction(1)] + [t for t in opp if t > t1]))
    integral = Fraction(0)
    for i in range(len(bps) - 1):
        a, b = bps[i], bps[i+1]
        k = sum(1 for t in opp if t <= a)
        const = Fraction(1)
        for t in opp:
            if t >= b:
                const *= t
        integral += const * (b**(k+1) - a**(k+1)) / (k + 1)
    prod_p = Fraction(1)
    for t in opp:
        prod_p *= t
    return sum(1 - t for t in opp) - 2 - (n - 1)*(1 - t1) + 2*t1*prod_p + 2*n*integral

print("=== CALIBRATION ===")
for n, t1, opp in [
    (3, Fraction(1, 3), [Fraction(1, 2), Fraction(2, 3)]),
    (3, Fraction(3, 4), [Fraction(1, 5), Fraction(4, 5)]),
    (4, Fraction(2, 5), [Fraction(1, 4), Fraction(1, 2), Fraction(3, 4)]),
    (4, Fraction(0), [Fraction(1, 3), Fraction(1, 2), Fraction(2, 3)]),
]:
    v1 = exact_alpha_literal(n, t1, opp)
    v2 = exact_alpha_closed(n, t1, opp)
    assert v1 == v2, f"MISMATCH {v1} != {v2}"
    print(f"n={n} t1={t1} opp={opp}: literal == closed == {v1} ({float(v1):.8f})")

for n in [3, 4, 5, 6]:
    a = 2.0 ** (-1.0 / (n - 1))
    prod_p = a ** (n - 1)
    integ = (1.0 - a**n) / n
    val = (n-1)*(1-a) - 2 - (n-1)*(1-a) + 2*a*prod_p + 2*n*integ
    print(f"Prop 3.3 n={n} a=2^(-1/{n-1})={a:.8f}: alpha={val:.2e}")

def eval_sup_alpha(n, laws):
    p = [float(np.dot(pts, wts)) for pts, wts in laws]
    prod_p = float(np.prod(p))
    all_pts = sorted(set([0.0, 1.0] + [float(x) for pts, _ in laws for x in pts]))
    gl_x, gl_w = np.polynomial.legendre.leggauss(max(n, 6))
    m = len(all_pts) - 1
    seg_int = np.zeros(m)
    for idx in range(m):
        a, b = all_pts[idx], all_pts[idx+1]
        if b <= a:
            continue
        xs = 0.5*(b-a)*gl_x + 0.5*(b+a)
        ws = 0.5*(b-a)*gl_w
        prod_G = np.ones_like(xs)
        for pts, wts in laws:
            Gj = np.sum(wts[:, None] * np.maximum(xs[None, :], pts[:, None]), axis=0)
            prod_G *= Gj
        seg_int[idx] = float(np.dot(ws, prod_G))
    target = (n - 1 + 2 * prod_p) / (2 * n)
    if prod_p >= 0.5:
        t1_star = 0.0
        integ = float(np.sum(seg_int))
    else:
        lo, hi = 0.0, 1.0
        for _ in range(50):
            mid = 0.5 * (lo + hi)
            pg = 1.0
            for pts, wts in laws:
                pg *= float(np.dot(wts, np.maximum(mid, pts)))
            if pg < target:
                lo = mid
            else:
                hi = mid
        t1_star = 0.5 * (lo + hi)
        integ = 0.0
        for idx in range(m):
            a, b = all_pts[idx], all_pts[idx+1]
            if b <= t1_star:
                continue
            if a >= t1_star:
                integ += seg_int[idx]
            else:
                xs = 0.5*(b-t1_star)*gl_x + 0.5*(b+t1_star)
                ws = 0.5*(b-t1_star)*gl_w
                prod_G = np.ones_like(xs)
                for pts, wts in laws:
                    Gj = np.sum(wts[:, None] * np.maximum(xs[None, :], pts[:, None]), axis=0)
                    prod_G *= Gj
                integ += float(np.dot(ws, prod_G))
    val = sum(1.0 - pj for pj in p) - 2.0 - (n - 1)*(1.0 - t1_star) + 2.0*t1_star*prod_p + 2.0*n*integ
    return val, t1_star

print()
print("=== ADVERSARY PROBE: PURE THRESHOLDS ===")
for n in [4, 5, 6, 8, 10]:
    def obj_pure(x):
        laws = [(np.array([xi]), np.array([1.0])) for xi in x]
        return eval_sup_alpha(n, laws)[0]
    res = differential_evolution(obj_pure, [(0.0, 1.0)]*(n-1), seed=42, maxiter=80, popsize=10, tol=1e-7)
    print(f"PURE n={n}: min sup alpha = {res.fun:+.10f} at {np.round(np.sort(res.x), 4)}")

print()
print("=== ADVERSARY PROBE: 2-POINT INDEPENDENT MIXED STRATEGIES ===")
for n in [4, 5, 6, 8]:
    def obj_sym2(x):
        pts = np.array([x[0], x[1]])
        wts = np.array([x[2], 1.0 - x[2]])
        laws = [(pts, wts)] * (n - 1)
        return eval_sup_alpha(n, laws)[0]
    res_s = differential_evolution(obj_sym2, [(0,1),(0,1),(0,1)], seed=42, maxiter=100, popsize=15, tol=1e-8)
    print(f"SYM-2PT n={n}: min sup alpha = {res_s.fun:+.10f} at pts=({res_s.x[0]:.4f},{res_s.x[1]:.4f}) w={res_s.x[2]:.4f}")

    def obj_asym2(x):
        laws = []
        for j in range(n - 1):
            pts = np.array([x[3*j], x[3*j+1]])
            wts = np.array([x[3*j+2], 1.0 - x[3*j+2]])
            laws.append((pts, wts))
        return eval_sup_alpha(n, laws)[0]
    res_a = differential_evolution(obj_asym2, [(0,1)]*(3*(n-1)), seed=42, maxiter=120, popsize=10, tol=1e-7)
    print(f"ASYM-2PT n={n}: min sup alpha = {res_a.fun:+.10f}")
