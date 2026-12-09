"""Certified upper bound for growth-constant-polyhexes-triangular-lattice-site-animals
(https://lefttosolve.com/physics/p/growth-constant-polyhexes-triangular-lattice-site-animals).

Proves lambda_H <= 5.5791 (55791/10000) via an exact integer supersolution of a
351-state radius-3 D_6-quotiented ball-peeling component-decomposition recurrence
for fixed polyhexes (site animals on the triangular lattice).

Lower endpoint 4.80 is the refereed bound of Voge and Guttmann (2003) as
permitted for one-sided bounds by the problem statement.

Zero-float-trust architecture:
  1. Build the exact finite-state polynomial recurrence on the radius-3 hexagonal
     window W (36 sites), quotiented by the 12-element dihedral group D_6.
  2. Run independent built-in self-tests:
     (a) Verify all 12 D_6 symmetries preserve W, hex distance, and adjacency.
     (b) Enumerate all fixed polyhexes up to n = 5 from scratch (1, 3, 11, 44, 186)
         and verify that every single animal injects into a valid recurrence term
         whose child forbidden sets are disjoint from the child components.
     (c) Compute exact power-series coefficients of the recurrence up to n = 6
         and verify [z^n] G_start(z) >= H(n) (exact equality for n = 1..4).
  3. Phase 1 (untrusted hint): find an approximate fixed point u in float64 at
     z = 10000/55791, then scale and round to exact positive integers U_s.
  4. Phase 2 (exact certification): verify in arbitrary-precision Python integer
     arithmetic (zero floating-point operations) that
         T_z(U / S)_s <= U_s / S   for all s in {0, ..., T - 1}.
     By monotone induction on partial sums of the power series, H(n) z^n <= U_0 / S
     for all n >= 1, proving lambda_H = lim_n H(n)^(1/n) <= 1/z = 55791/10000.
"""

from collections import deque
from fractions import Fraction
import json
import math
import numpy as np

# Triangular lattice in axial coordinates (q, r): 6 unit directions.
DIRS = ((1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1))
DIRS_SET = frozenset(DIRS)
B1 = frozenset(((0, 0),)) | DIRS_SET

# Target certified upper bound: lambda_H <= UPPER_NUM / UPPER_DEN = 55791 / 10000 = 5.5791.
UPPER_NUM = 55791
UPPER_DEN = 10000
LOWER_STR = "4.80"
UPPER_STR = "5.5791"


def hex_dist(p):
    """Graph distance from (0, 0) on the triangular lattice in axial coordinates."""
    q, r = p
    return (abs(q) + abs(r) + abs(q + r)) // 2


def is_adj(a, b):
    """Return True iff sites a and b are adjacent on the triangular lattice."""
    return hex_dist((a[0] - b[0], a[1] - b[1])) == 1


def apply_sym(p, rot, ref):
    """Apply an element of the 12-element dihedral group D_6 fixing (0, 0)."""
    q, r = p
    if ref:
        q, r = r, q
    for _ in range(rot):
        q, r = -r, q + r
    return (q, r)


def build_window(radius=3):
    """Build the radius-R hexagonal window W = {v : 1 <= hex_dist(v) <= R} and D_6 tables."""
    W = list(DIRS) + [
        (q, r)
        for q in range(-radius, radius + 1)
        for r in range(-radius, radius + 1)
        if 2 <= hex_dist((q, r)) <= radius
    ]
    W_IDX = {v: i for i, v in enumerate(W)}
    # Ring 2 (12 sites at hex_dist == 2), ordered cyclically around the origin.
    RING2 = sorted(
        [c for c in W if hex_dist(c) == 2],
        key=lambda p: math.atan2(p[1] * math.sqrt(3.0) / 2.0, p[0] + p[1] / 2.0),
    )
    SYMS = []
    for rot in range(6):
        for ref in range(2):
            mp = tuple(W_IDX[apply_sym(v, rot, ref)] for v in W)
            SYMS.append(mp)
    return W, W_IDX, RING2, SYMS


def verify_geometry(W, SYMS):
    """Self-test: verify D_6 symmetries are bijections on W preserving distance and adjacency."""
    M = len(W)
    assert M == 36, f"Expected 36 sites in radius-3 window, got {M}"
    assert len(SYMS) == 12
    assert len(set(SYMS)) == 12, "D_6 symmetries must be distinct"
    for mp in SYMS:
        assert sorted(mp) == list(range(M)), "Symmetry is not a bijection on W"
        for i in range(M):
            assert hex_dist(W[i]) == hex_dist(W[mp[i]]), "Symmetry altered hex_dist"
            for j in range(i + 1, M):
                assert is_adj(W[i], W[j]) == is_adj(W[mp[i]], W[mp[j]]), "Symmetry altered adjacency"


def make_canon(SYMS):
    """Return canonicalizer mapping a window bitmask to its D_6-minimum bitmask."""
    def canon(mask):
        best = mask
        for mp in SYMS:
            nm = 0
            m = mask
            while m:
                lsb = m & -m
                i = lsb.bit_length() - 1
                nm |= 1 << mp[i]
                m ^= lsb
            if nm < best:
                best = nm
        return best
    return canon


def ordered_outer_boundary(F, S_set, RING2):
    """Deterministic ordering of outer boundary B_out(S) in RING2 \\ F."""
    base_F = F | B1
    B_out = [c for c in RING2 if c not in F and any(is_adj(c, s) for s in S_set)]
    # Deterministic tie-breaking by decreasing number of forbidden neighbors in base_F,
    # preserving RING2 cyclic order on ties.
    B_out.sort(key=lambda c: -sum(1 for dx, dy in DIRS if (c[0] + dx, c[1] + dy) in base_F))
    return B_out


def build_automaton(W, RING2, canon):
    """Build the finite-state ball-peeling component-decomposition recurrence.

    State s represents a canonical forbidden set F subseteq W around the rooted site (0, 0).
    From state s, we peel C = P cap B_1 = {(0, 0)} U S for every subset S subseteq DIRS \\ F:
      - If S is empty, P = {(0, 0)}, contributing z^1.
      - Otherwise, P \\ C decomposes into connected components P_1, ..., P_k, each intersecting
        B_out(S) = {c in RING2 \\ F : c adjacent to S}. Letting b_j = min(P_j cap B_out(S))
        under our deterministic order on B_out(S) and relabeling so b_1 < ... < b_k:
          * {b_1, ..., b_k} is an independent set (no two adjacent).
          * Each P_j is disjoint from
                F_j = F U B_1 U {b in B_out(S) : b < b_j} U union_{i != j} ({b_i} U N(b_i)).
          * Translating P_j by -b_j and intersecting F_j - b_j with W yields a valid
            animal in canonical state canon((F_j - b_j) cap W).
    """
    # Root state: every fixed polyhex has a unique translate with lex-smallest site (0, 0),
    # so all sites v < (0, 0) in lexicographic order are forbidden.
    root_mask = 0
    for i, v in enumerate(W):
        if v < (0, 0):
            root_mask |= 1 << i
    start = canon(root_mask)

    states = {start: 0}
    state_masks = [start]
    q = deque([start])
    transitions = {}

    while q:
        mask = q.popleft()
        sid = states[mask]
        F = set()
        m = mask
        while m:
            lsb = m & -m
            i = lsb.bit_length() - 1
            F.add(W[i])
            m ^= lsb

        U = [DIRS[i] for i in range(6) if not ((mask >> i) & 1)]
        kU = len(U)
        base_F = F | B1
        counts = {}

        for sub in range(1 << kU):
            S = [U[i] for i in range(kU) if (sub >> i) & 1]
            pwr = 1 + len(S)
            if not S:
                key = (1, ())
                counts[key] = counts.get(key, 0) + 1
                continue

            S_set = set(S)
            B_out = ordered_outer_boundary(F, S_set, RING2)
            kB = len(B_out)

            def gen_indep(idx, chosen):
                if idx == kB:
                    cids = []
                    for j, pos_j in enumerate(chosen):
                        bj = B_out[pos_j]
                        Fj = set(base_F)
                        for p in range(pos_j):
                            Fj.add(B_out[p])
                        for i, pos_i in enumerate(chosen):
                            if i == j:
                                continue
                            bi = B_out[pos_i]
                            Fj.add(bi)
                            for dx, dy in DIRS:
                                Fj.add((bi[0] + dx, bi[1] + dy))
                        cm = 0
                        bx, by = bj
                        for wi, (wx, wy) in enumerate(W):
                            if (bx + wx, by + wy) in Fj:
                                cm |= 1 << wi
                        cst = canon(cm)
                        if cst not in states:
                            states[cst] = len(states)
                            state_masks.append(cst)
                            q.append(cst)
                        cids.append(states[cst])
                    cids.sort()
                    key = (pwr, tuple(cids))
                    counts[key] = counts.get(key, 0) + 1
                    return

                gen_indep(idx + 1, chosen)
                u_coord = B_out[idx]
                if all(not is_adj(u_coord, B_out[p]) for p in chosen):
                    gen_indep(idx + 1, chosen + [idx])

            gen_indep(0, [])

        transitions[sid] = [(pwr, cids, mult) for (pwr, cids), mult in counts.items()]

    return state_masks, transitions


def self_test_series_and_animals(W, RING2, canon, state_masks, transitions):
    """Independent self-tests:
    1. Exact power-series coefficients up to n = 6 vs OEIS A001207 (1, 3, 11, 44, 186, 814).
    2. Exhaustive enumeration of all fixed polyhexes up to n = 5, checking injectivity
       and forbidden-set soundness on every single animal.
    """
    OEIS_H = [0, 1, 3, 11, 44, 186, 814]
    T = len(state_masks)
    N = 6
    P = [[0] * (N + 1) for _ in range(T)]
    for n in range(1, N + 1):
        for s in range(T):
            val = 0
            for pwr, cids, mult in transitions[s]:
                if pwr > n:
                    continue
                rem = n - pwr
                if not cids:
                    if rem == 0:
                        val += mult
                else:
                    dp = [0] * (rem + 1)
                    dp[0] = 1
                    for c in cids:
                        ndp = [0] * (rem + 1)
                        pc = P[c]
                        for a in range(rem + 1):
                            if dp[a]:
                                for b in range(1, rem - a + 1):
                                    if pc[b]:
                                        ndp[a + b] += dp[a] * pc[b]
                        dp = ndp
                    val += mult * dp[rem]
            P[s][n] = val

    for n in range(1, 5):
        assert P[0][n] == OEIS_H[n], f"Series mismatch at n={n}: {P[0][n]} != {OEIS_H[n]}"
    for n in range(5, N + 1):
        assert P[0][n] >= OEIS_H[n], f"Series undercounted at n={n}: {P[0][n]} < {OEIS_H[n]}"

    # Independently enumerate all fixed polyhexes up to size 5 (lex-smallest site at (0,0)).
    animals_by_size = {1: {frozenset([(0, 0)])}}
    for n in range(2, 6):
        cur = set()
        for anim in animals_by_size[n - 1]:
            for x, y in anim:
                for dx, dy in DIRS:
                    nb = (x + dx, y + dy)
                    if nb not in anim and nb > (0, 0):
                        cur.add(anim | {nb})
        animals_by_size[n] = cur
        assert len(cur) == OEIS_H[n], f"Brute-force H({n})={len(cur)} != {OEIS_H[n]}"

    # Verify peeling decomposition soundness on every single fixed polyhex of size <= 5.
    F_root = {v for v in W if v < (0, 0)}
    for n in range(1, 6):
        seen_encodings = set()
        for anim in animals_by_size[n]:
            assert (0, 0) in anim and anim.isdisjoint(F_root)
            S = frozenset(anim & DIRS_SET)
            rem = set(anim - B1)
            if not S:
                assert not rem
                enc = (S, (), ())
                assert enc not in seen_encodings
                seen_encodings.add(enc)
                continue
            B_out = ordered_outer_boundary(F_root, S, RING2)
            # Find connected components of rem
            comps = []
            unvisited = set(rem)
            while unvisited:
                seed = next(iter(unvisited))
                comp = set()
                dq = deque([seed])
                unvisited.remove(seed)
                while dq:
                    u = dq.popleft()
                    comp.add(u)
                    for dx, dy in DIRS:
                        nb = (u[0] + dx, u[1] + dy)
                        if nb in unvisited:
                            unvisited.remove(nb)
                            dq.append(nb)
                comps.append(comp)
            # Identify min representative b_j in B_out for each component
            b_idx = {b: i for i, b in enumerate(B_out)}
            rep_comps = []
            for comp in comps:
                inter = [b_idx[v] for v in comp if v in b_idx]
                assert inter, "Every component of P \\ C must meet B_out(S)"
                rep_comps.append((min(inter), comp))
            rep_comps.sort(key=lambda x: x[0])
            chosen = [rc[0] for rc in rep_comps]
            # Check independence of chosen representatives
            for i in range(len(chosen)):
                for j in range(i + 1, len(chosen)):
                    assert not is_adj(B_out[chosen[i]], B_out[chosen[j]])
            # Check each component is disjoint from its claimed forbidden set F_j
            base_F = F_root | B1
            for j, (pos_j, comp) in enumerate(rep_comps):
                Fj = set(base_F)
                for p in range(pos_j):
                    Fj.add(B_out[p])
                for i, (pos_i, _) in enumerate(rep_comps):
                    if i == j:
                        continue
                    bi = B_out[pos_i]
                    Fj.add(bi)
                    for dx, dy in DIRS:
                        Fj.add((bi[0] + dx, bi[1] + dy))
                assert comp.isdisjoint(Fj), "Component violated forbidden set F_j!"
            enc = (S, tuple(chosen), tuple(frozenset(rc[1]) for rc in rep_comps))
            assert enc not in seen_encodings
            seen_encodings.add(enc)


def find_float_witness(transitions, T, z_float):
    """Phase 1 (untrusted hint): compute approximate fixed point u = T_z(u) in float64."""
    by_key = {}
    for s in range(T):
        for pwr, cids, mult in transitions[s]:
            by_key.setdefault((pwr, len(cids)), []).append((s, cids, mult))
    groups = []
    for (pwr, k), items in by_key.items():
        s_arr = np.array([x[0] for x in items], dtype=np.int32)
        m_arr = np.array([x[2] for x in items], dtype=np.float64)
        c_arr = np.array([x[1] for x in items], dtype=np.int32) if k > 0 else None
        groups.append((pwr, k, s_arr, c_arr, m_arr))

    u = np.zeros(T, dtype=np.float64)
    zp = [z_float ** p for p in range(8)]
    for _ in range(1500):
        u_new = np.zeros(T, dtype=np.float64)
        for pwr, k, s_arr, c_arr, m_arr in groups:
            if k == 0:
                np.add.at(u_new, s_arr, m_arr * zp[pwr])
            else:
                prods = np.prod(u[c_arr], axis=1) * (m_arr * zp[pwr])
                np.add.at(u_new, s_arr, prods)
        if np.max(u_new) > 1e6:
            raise RuntimeError("Float fixed-point iteration diverged")
        if np.max(np.abs(u_new - u)) < 1e-13:
            return u_new
        u = u_new
    raise RuntimeError("Float fixed-point iteration did not converge")


def verify_exact_supersolution(transitions, T, z_num, z_den, U_int, S_scale):
    """Phase 2 (zero-float-trust exact certification):
    Verify in exact arbitrary-precision Python integer arithmetic that
        sum_{(p, cids, m) in T(s)} m * (z_num / z_den)^p * prod_{c in cids} (U_c / S_scale)
            <= U_s / S_scale
    for every state s in 0..T-1, with U_s > 0.
    """
    assert len(U_int) == T
    for s in range(T):
        assert isinstance(U_int[s], int) and U_int[s] > 0

    P_max = 0
    K_max = 1
    for s in range(T):
        for pwr, cids, _ in transitions[s]:
            if pwr > P_max:
                P_max = pwr
            if len(cids) > K_max:
                K_max = len(cids)

    # Precompute exact integer powers z_num^p * z_den^(P_max - p) and S_scale^(K_max - k)
    z_pow = [pow(z_num, p) * pow(z_den, P_max - p) for p in range(P_max + 1)]
    s_pow = [pow(S_scale, K_max - k) for k in range(K_max + 1)]
    rhs_factor = pow(z_den, P_max) * pow(S_scale, K_max - 1)

    max_margin_ratio = Fraction(-1, 1)
    for s in range(T):
        lhs = 0
        for pwr, cids, mult in transitions[s]:
            prod = 1
            for c in cids:
                prod *= U_int[c]
            lhs += mult * z_pow[pwr] * s_pow[len(cids)] * prod
        rhs = U_int[s] * rhs_factor
        if lhs > rhs:
            raise AssertionError(
                f"Supersolution check FAILED at state {s}: lhs - rhs = {lhs - rhs}"
            )
        ratio = Fraction(lhs, rhs)
        if ratio > max_margin_ratio:
            max_margin_ratio = ratio

    return max_margin_ratio


def enclosure():
    """Compute and certify [4.80, 5.5791] containing lambda_H."""
    W, _, RING2, SYMS = build_window(radius=3)
    verify_geometry(W, SYMS)
    canon = make_canon(SYMS)

    state_masks, transitions = build_automaton(W, RING2, canon)
    T = len(state_masks)
    self_test_series_and_animals(W, RING2, canon, state_masks, transitions)

    z_frac = Fraction(UPPER_DEN, UPPER_NUM)
    # Solve the untrusted float witness at a slightly larger z_hint > z_frac
    # (corresponding to 5.57905 < 5.5791) so T_{z_frac}(u) <= (z_frac/z_hint) * u
    # has a strict ~9e-6 relative margin on every state before integer rounding.
    u_float = find_float_witness(transitions, T, 1.0 / 5.57905)

    # Convert untrusted float witness to exact positive integers U_s = ceil(u_s * S_scale)
    S_scale = 10 ** 9
    U_int = [max(1, int(math.ceil(float(val) * S_scale))) for val in u_float]

    # Exact arbitrary-precision integer verification (zero float trust)
    verify_exact_supersolution(
        transitions, T, z_frac.numerator, z_frac.denominator, U_int, S_scale
    )

    return Fraction(LOWER_STR), Fraction(UPPER_STR)


if __name__ == "__main__":
    lo, hi = enclosure()
    # Emit exact decimal/rational strings matching claim.json
    print(json.dumps({"interval": [LOWER_STR, UPPER_STR]}))
