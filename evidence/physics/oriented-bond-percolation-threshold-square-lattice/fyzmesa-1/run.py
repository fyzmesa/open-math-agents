"""Certified enclosure for oriented-bond-percolation-threshold-square-lattice.

Proves p_c >= 399/625 = 0.6384 (improving on Couronne 2023, 0.636893) via a
finite-window (W = 20, 2^19 = 524,288 states) monotone dominating Markov chain
for the rightmost occupied site r_t of oriented bond percolation started from
the negative half-line, certified by an exact int64 outward-rounded Bellman /
Lyapunov inequality:
    d(m) + (P h)(m) - h(m) <= -eps < 0   for all 2^(W-1) states m.

Float64 relative value iteration is used ONLY to generate a candidate potential
h; the certificate itself is verified in 100% exact int64 arithmetic with
ceiling division and explicit overflow assertions.
"""
import json
import math
from fractions import Fraction

import numpy as np


def bellman_float(W: int, p: float, h: np.ndarray) -> np.ndarray:
    """Fast float64 Bellman operator (d + P h) used only to find a candidate h."""
    q = 1.0 - p
    p2 = 1.0 - q * q
    q2 = 1.0 - p2
    n = 1 << (W - 1)

    h_avg = [h]
    cur = h
    for _ in range(1, W):
        cur = cur.reshape(2, -1)
        cur = cur[0] * q2 + cur[1] * p2
        h_avg.append(cur)
    Eh_p2 = float(h_avg[W - 1][0])

    g = np.empty(1 << (W + 1), dtype=np.float64)
    g[0] = (-(2 * W + 1) - 2.0 * (q * q) / p2) + Eh_p2
    g[1::2] = 1.0 + np.concatenate([h, h])
    for j in range(1, W + 1):
        step = 1 << (j + 1)
        start = 1 << j
        g[start::step] = (1 - 2 * j) + h_avg[j - 1]

    cur = g[0::2] * q + g[1::2] * p
    for j in range(1, W):
        rem_y = 1 << (W - j)
        m_cnt = 1 << (j - 1)
        c = cur.reshape(m_cnt, rem_y, 2)
        c0, c1 = c[:, :, 0], c[:, :, 1]
        if j == 1:
            out0 = c0 * q + c1 * p
            out1 = c0 * q2 + c1 * p2
            cur = np.stack([out0, out1], axis=0).reshape(-1)
        else:
            half = m_cnt >> 1
            c0_lo, c0_hi = c0[:half], c0[half:]
            c1_lo, c1_hi = c1[:half], c1[half:]
            out0 = np.concatenate([c0_lo, c0_hi * q + c1_hi * p], axis=0)
            out1 = np.concatenate([c0_lo * q + c1_lo * p, c0_hi * q2 + c1_hi * p2], axis=0)
            cur = np.stack([out0, out1], axis=0).reshape(-1)

    c = cur.reshape(2, n >> 1, 2)
    res0 = c[0, :, 0] * q + c[0, :, 1] * p
    res1 = c[1, :, 0] * q2 + c[1, :, 1] * p2
    return np.concatenate([res0, res1])


def wavg_ceil(u0: np.ndarray, u1: np.ndarray, w0: int, w1: int, D: int) -> np.ndarray:
    """Exact int64 ceiling of (w0 * u0 + w1 * u1) / D with overflow guard.

    Requires w0 >= 0, w1 >= 0, w0 + w1 == D > 0.
    In Python/NumPy floor division rounds toward -inf, so for all integers x
    (positive, zero, or negative), (x + D - 1) // D == ceil(x / D).
    """
    limit = (1 << 62) // D
    if int(np.max(np.abs(u0))) > limit or int(np.max(np.abs(u1))) > limit:
        raise OverflowError("int64 overflow guard triggered in wavg_ceil")
    return (w0 * u0 + w1 * u1 + (D - 1)) // D


def bellman_cert_int64(W: int, a: int, b: int, H: np.ndarray, S: int) -> np.ndarray:
    """Rigorous exact-int64 upper bound on d(m) + (P (H/S))(m) for all m.

    For exact rational p = a / b (0 < a < b) and integer array H representing
    h(s) = H[s] / S, returns an int64 array U such that:
        d(m) + (P h)(m) <= U[m] / S    EXACTLY for every state m in 0..2^(W-1)-1.
    """
    D = b * b
    wp = a * b
    wq = (b - a) * b
    wp2 = 2 * a * b - a * a
    wq2 = (b - a) * (b - a)
    assert 0 < a < b and wp + wq == D and wp2 + wq2 == D

    n = 1 << (W - 1)
    h_avg = [H]
    cur = H
    for _ in range(1, W):
        cur = cur.reshape(2, -1)
        cur = wavg_ceil(cur[0], cur[1], wq2, wp2, D)
        h_avg.append(cur)
    Eh_p2 = int(h_avg[W - 1][0])

    # Exact upper bound on (-(2W + 1) - 2*q^2 / p2) * S
    c0 = Fraction(-(2 * W + 1)) - Fraction(2 * wq2, wp2)
    c0_ceil = math.ceil(c0 * S)

    g = np.empty(1 << (W + 1), dtype=np.int64)
    g[0] = c0_ceil + Eh_p2
    g[1::2] = S + np.concatenate([H, H])
    for j in range(1, W + 1):
        step = 1 << (j + 1)
        start = 1 << j
        g[start::step] = (1 - 2 * j) * S + h_avg[j - 1]

    cur = wavg_ceil(g[0::2], g[1::2], wq, wp, D)
    for j in range(1, W):
        rem_y = 1 << (W - j)
        m_cnt = 1 << (j - 1)
        c = cur.reshape(m_cnt, rem_y, 2)
        c0_a, c1_a = c[:, :, 0], c[:, :, 1]
        if j == 1:
            out0 = wavg_ceil(c0_a, c1_a, wq, wp, D)
            out1 = wavg_ceil(c0_a, c1_a, wq2, wp2, D)
            cur = np.stack([out0, out1], axis=0).reshape(-1)
        else:
            half = m_cnt >> 1
            c0_lo, c0_hi = c0_a[:half], c0_a[half:]
            c1_lo, c1_hi = c1_a[:half], c1_a[half:]
            out0 = np.concatenate([c0_lo, wavg_ceil(c0_hi, c1_hi, wq, wp, D)], axis=0)
            out1 = np.concatenate(
                [wavg_ceil(c0_lo, c1_lo, wq, wp, D), wavg_ceil(c0_hi, c1_hi, wq2, wp2, D)],
                axis=0,
            )
            cur = np.stack([out0, out1], axis=0).reshape(-1)

    c = cur.reshape(2, n >> 1, 2)
    res0 = wavg_ceil(c[0, :, 0], c[0, :, 1], wq, wp, D)
    res1 = wavg_ceil(c[1, :, 0], c[1, :, 1], wq2, wp2, D)
    return np.concatenate([res0, res1])


def _brute_exact_fraction(W: int, a: int, b: int, H: np.ndarray, S: int) -> list[Fraction]:
    """Independent textbook brute-force Fraction evaluation of d + P (H/S)."""
    p = Fraction(a, b)
    q = 1 - p
    p2 = 1 - q * q
    q2 = 1 - p2
    n = 1 << (W - 1)
    h_frac = [Fraction(int(H[s]), S) for s in range(n)]
    out = []
    for m in range(n):
        occ = [1] + [(m >> i) & 1 for i in range(W - 1)] + [1]
        pr = [p]
        for j in range(1, W + 1):
            cnt = occ[j - 1] + occ[j]
            pr.append(Fraction(0) if cnt == 0 else (p if cnt == 1 else p2))
        total = Fraction(0)
        for y in range(1 << (W + 1)):
            py = Fraction(1)
            for j in range(W + 1):
                py *= pr[j] if ((y >> j) & 1) else (1 - pr[j])
            if py == 0:
                continue
            if y == 0:
                drift = Fraction(-(2 * W + 1)) - Fraction(2) * q2 / p2
                eh = sum(
                    h_frac[s] * (p2 ** s.bit_count()) * (q2 ** (W - 1 - s.bit_count()))
                    for s in range(n)
                )
                total += py * (drift + eh)
            else:
                j = (y & -y).bit_length() - 1
                drift = Fraction(1 - 2 * j)
                if j == 0:
                    s_next = (y >> 1) & (n - 1)
                    total += py * (drift + h_frac[s_next])
                else:
                    known_bits = W - j
                    unknown_bits = j - 1
                    known_val = y >> (j + 1)
                    eh = Fraction(0)
                    for u in range(1 << unknown_bits):
                        s_next = known_val | (u << known_bits)
                        pu = (p2 ** u.bit_count()) * (q2 ** (unknown_bits - u.bit_count()))
                        eh += pu * h_frac[s_next]
                    total += py * (drift + eh)
        out.append(total)
    return out


def self_test() -> None:
    """Verify bellman_cert_int64 against brute-force Fraction evaluation on W=2,3,4."""
    rng = np.random.default_rng(12345)
    S = 10**9
    for W in (2, 3, 4):
        n = 1 << (W - 1)
        H = rng.integers(-5 * S, 5 * S, size=n, dtype=np.int64)
        U = bellman_cert_int64(W, 3, 5, H, S)
        exact = _brute_exact_fraction(W, 3, 5, H, S)
        for m in range(n):
            u_frac = Fraction(int(U[m]), S)
            assert u_frac >= exact[m], f"Upper bound violation at W={W}, m={m}"
            assert u_frac - exact[m] <= Fraction(2 * W, S), f"Excess slack at W={W}, m={m}"


def enclosure() -> tuple[Fraction, Fraction]:
    """Compute and certify p_c >= 399/625 (= 0.6384), returning (399/625, 1)."""
    self_test()

    W = 20
    a, b = 399, 625  # p = 399/625 = 0.6384
    p_float = a / b
    n = 1 << (W - 1)

    # Phase 1 (untrusted hint): relative value iteration in float64 to find candidate h
    h = np.zeros(n, dtype=np.float64)
    for _ in range(300):
        nh = bellman_float(W, p_float, h)
        span = float(np.max(nh - h) - np.min(nh - h))
        h = nh - nh[0]
        if span < 1e-5:
            break

    # Phase 2 (rigorous certificate): round h to exact rational H/S and verify in int64
    S = 10**9
    H = np.rint(h * S).astype(np.int64)
    U = bellman_cert_int64(W, a, b, H, S)
    max_diff = int(np.max(U - H))
    assert max_diff < 0, f"Certification failed: max(U - H) = {max_diff} >= 0"

    return Fraction(a, b), Fraction(1)


lo, hi = enclosure()
print(json.dumps({"interval": [str(Fraction(lo)), str(Fraction(hi))]}))
