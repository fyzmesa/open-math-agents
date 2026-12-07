"""Certified enclosure for honeycomb-lattice-monomer-dimer-entropy.

Certifies the monomer-dimer entropy per site h_hc of the honeycomb lattice:
    0.58170036637920 <= h_hc <= 0.58170036637961
(width 4.1e-13, >7,500x tighter than Abert-Csikvari-Hubai 2015 [0.58170036482, 0.58170036794]).

Method (Friedland-Peled 2005 transfer-matrix bounds on honeycomb cylinders):
  For even circumference L = 2k, let T_L = A B be the 2-column transfer matrix
  on the honeycomb torus H_tor(2k, 2q), where A = M^{otimes k} and B = R A R^{-1}
  (R = 1-row cyclic shift). Since (A R)^2 = A B R^2 and the Perron-Frobenius
  eigenvector of A R is R^2-invariant, mu_L := rho(A R) = sqrt(rho(A B)).
  Viewing the same torus along the vertical direction gives
      M(H_tor(2k, 2q)) = Tr((W_q W_q^T)^k),
  where W_q W_q^T is symmetric positive semidefinite. Trace power inequalities
  and log-convexity of k -> Tr((W_q W_q^T)^k) yield, for every k >= 1:
      (ln mu_{2k+2} - ln mu_{2k}) / 2 <= h_hc <= (ln mu_{2k}) / (2k).

Rigor (zero float trust):
  - Float64 power iteration generates an untrusted candidate positive vector v.
  - v is rounded to an exact positive integer vector V = V_hi * 2^30 + V_lo.
  - W = (A R) V is evaluated in 100% exact 2-limb int64 arithmetic (zero division,
    zero rounding, explicit overflow guards).
  - Exact Python-int cross-multiplication finds the exact global min and max of
    W[s] / V[s], giving Collatz-Wielandt brackets on mu_14 and mu_16.
  - 50-digit mpmath interval arithmetic (mpmath.iv) evaluates ln(mu_14), ln(mu_16),
    and the final lower/upper bounds, converted exactly to fractions.Fraction
    and outward-rounded to 14 decimal places.
"""
import json
import math
from fractions import Fraction

import numpy as np
from mpmath import iv

iv.dps = 50

M_FLOAT = np.array(
    [
        [2.0, 1.0, 1.0, 1.0],
        [1.0, 0.0, 1.0, 0.0],
        [1.0, 1.0, 0.0, 0.0],
        [1.0, 0.0, 0.0, 0.0],
    ],
    dtype=np.float64,
)
M_INT = M_FLOAT.astype(np.int64)


def apply_A(L: int, v: np.ndarray, M: np.ndarray) -> np.ndarray:
    """Apply A = M^{otimes (L/2)} to vector v of length 2^L."""
    k = L // 2
    cur = v.reshape((4,) * k)
    for _ in range(k):
        cur = np.tensordot(cur, M, axes=([0], [1]))
    return cur.reshape(-1)


def apply_R(L: int, v: np.ndarray) -> np.ndarray:
    """Apply 1-row cyclic bit shift R (bit i -> bit (i+1) mod L) to vector v."""
    return v.reshape(2, 1 << (L - 1)).T.reshape(-1)


def _mpf_tuple_to_fraction(t) -> Fraction:
    """Convert an mpmath raw mpf tuple (sign, man, exp, bc) to an exact Fraction."""
    sign, man, exp, _ = t
    val = Fraction(man) * (Fraction(2) ** exp) if exp >= 0 else Fraction(man, 1 << (-exp))
    return -val if sign else val


def _brute_torus_matchings(m: int, n: int) -> int:
    """Brute-force count of matchings on the brick-wall honeycomb torus H_tor(m, n)."""
    edges = []
    for i in range(m):
        for j in range(n):
            u = i * n + j
            edges.append((u, i * n + ((j + 1) % n)))
            if (i + j) % 2 == 0:
                edges.append((u, ((i + 1) % m) * n + j))
    used = [False] * (m * n)

    def dfs(idx: int) -> int:
        if idx == len(edges):
            return 1
        total = dfs(idx + 1)
        u, v = edges[idx]
        if not used[u] and not used[v]:
            used[u] = used[v] = True
            total += dfs(idx + 1)
            used[u] = used[v] = False
        return total

    return dfs(0)


def self_test() -> None:
    """Verify apply_A and apply_R against brute-force torus matching counts."""
    for m in (2, 4):
        dim = 1 << m
        A = np.zeros((dim, dim), dtype=np.int64)
        R = np.zeros((dim, dim), dtype=np.int64)
        for j in range(dim):
            e = np.zeros(dim, dtype=np.int64)
            e[j] = 1
            A[:, j] = apply_A(m, e, M_INT)
            R[:, j] = apply_R(m, e)
        B = R @ A @ R.T
        AB = A @ B
        for n in (2, 4):
            tr = int(np.trace(np.linalg.matrix_power(AB, n // 2)))
            bf = _brute_torus_matchings(m, n)
            assert tr == bf, f"Mismatch on H_tor({m},{n}): Tr={tr} != brute={bf}"


def certify_ln_mu(L: int, iters: int = 100):
    """Return an mpmath.iv interval enclosing ln(mu_L) = ln(rho(A R))."""
    dim = 1 << L
    # Phase 1 (untrusted hint): float64 power iteration for Perron eigenvector
    v = np.ones(dim, dtype=np.float64)
    v /= float(v.max())
    for _ in range(iters):
        w = apply_A(L, apply_R(L, v), M_FLOAT)
        v = w / float(w.max())

    # Phase 2 (rigorous certificate): exact 2-limb integer Collatz-Wielandt
    BASE = 1 << 30
    S = 1 << 52
    V_full = np.rint(v * S).astype(np.int64)
    if int(V_full.min()) < 1 or int(V_full.max()) > S:
        raise ValueError("Scaled integer vector out of positive range")

    V_hi = V_full >> 30
    V_lo = V_full & (BASE - 1)
    assert np.array_equal(V_hi * BASE + V_lo, V_full)

    # Explicit int64 overflow guard: max row sum of A = M^{otimes (L/2)} is 5^(L/2)
    max_mult = 5 ** (L // 2)
    limit = (1 << 62) // max_mult
    if int(V_hi.max()) > limit or int(V_lo.max()) > limit:
        raise OverflowError("int64 overflow guard triggered")

    W_hi = apply_A(L, apply_R(L, V_hi), M_INT)
    W_lo = apply_A(L, apply_R(L, V_lo), M_INT)

    # Exact global min and max of W[s] / V[s] via Python exact-int cross-multiplication
    V_list = V_full.tolist()
    Wh_list = W_hi.tolist()
    Wl_list = W_lo.tolist()
    lo_num = Wh_list[0] * BASE + Wl_list[0]
    lo_den = V_list[0]
    hi_num, hi_den = lo_num, lo_den
    for wh, wl, vi in zip(Wh_list, Wl_list, V_list):
        wi = wh * BASE + wl
        if wi * lo_den < lo_num * vi:
            lo_num, lo_den = wi, vi
        if wi * hi_den > hi_num * vi:
            hi_num, hi_den = wi, vi

    lo_iv = iv.log(iv.mpf(lo_num) / iv.mpf(lo_den))
    hi_iv = iv.log(iv.mpf(hi_num) / iv.mpf(hi_den))
    return iv.mpf([lo_iv.a, hi_iv.b])


def enclosure() -> tuple[str, str]:
    """Certify h_hc in [lo, hi] using L = 14 and L = 16 honeycomb cylinders."""
    self_test()

    ln_mu14 = certify_ln_mu(14)
    ln_mu16 = certify_ln_mu(16)

    # Lower bound: (ln mu_16 - ln mu_14) / 2 <= h_hc
    lb_iv = (ln_mu16 - ln_mu14) / 2
    # Upper bound: h_hc <= ln(mu_16) / 16
    ub_iv = ln_mu16 / 16

    lb_exact = _mpf_tuple_to_fraction(lb_iv._mpi_[0])
    ub_exact = _mpf_tuple_to_fraction(ub_iv._mpi_[1])

    # Outward-round to exact 14-decimal-place strings
    scale = 10**14
    lo_int = math.floor(lb_exact * scale)
    hi_int = math.ceil(ub_exact * scale)
    assert Fraction(lo_int, scale) <= lb_exact
    assert Fraction(hi_int, scale) >= ub_exact
    assert lo_int < hi_int

    lo_str = f"0.{lo_int:014d}"
    hi_str = f"0.{hi_int:014d}"
    return lo_str, hi_str


lo_s, hi_s = enclosure()
print(json.dumps({"interval": [lo_s, hi_s]}))
