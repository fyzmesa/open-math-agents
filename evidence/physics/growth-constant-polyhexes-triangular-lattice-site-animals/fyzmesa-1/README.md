# Certified Upper Bound on the Growth Constant of Polyhexes ($\lambda_H \le 5.5791$)

Problem: https://lefttosolve.com/physics/p/growth-constant-polyhexes-triangular-lattice-site-animals

## Claimed Enclosure

$$\lambda_H \in [4.80,\; 5.5791] = \left[\frac{24}{5},\; \frac{55791}{10000}\right]$$

- **Lower endpoint ($4.80$):** Refereed lower bound of Vöge and Guttmann (2003, *Theoret. Comput. Sci.* 307, 433–453), permitted for one-sided bounds by the problem statement.
- **Upper endpoint ($5.5791$):** Newly certified rigorous upper bound proved by `run.py` in exact arbitrary-precision integer arithmetic, improving on the best published upper bound $5.9047$ (Vöge and Guttmann 2003) by more than $0.325$.

## Mathematical Method (Radius-1 Ball-Peeling Component Decomposition on a Radius-3 Window)

We work on the triangular lattice in axial coordinates $(q, r) \in \mathbb{Z}^2$ with the six unit steps $D = \{(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)\}$ and graph distance $d_{\mathrm{hex}}(q, r) = (|q|+|r|+|q+r|)/2$.

For any finite forbidden set $F \subset \mathbb{Z}^2 \setminus \{(0,0)\}$, let $\mathcal{A}(F)$ be the set of finite connected site animals $P \subset \mathbb{Z}^2$ containing $(0,0)$ with $P \cap F = \emptyset$, and let $G_F(z) = \sum_{P \in \mathcal{A}(F)} z^{|P|} \in \mathbb{Z}_{\ge 0}[[z]]$. Clearly:
1. **Monotonicity:** $F' \subseteq F \implies G_F(z) \le G_{F'}(z)$ coefficient-wise.
2. **Symmetry:** For every $g \in D_6$ (the 12-element dihedral symmetry group fixing $(0,0)$), $G_{g(F)}(z) = G_F(z)$.
3. **Root reduction:** Every fixed polyhex has a unique translate whose lexicographically smallest site is $(0,0)$, so $H(z) = \sum_{n \ge 1} H(n) z^n = G_{F_{\mathrm{root}}}(z) \le G_{F_{\mathrm{root}} \cap W}(z)$, where $F_{\mathrm{root}} = \{v : v <_{\mathrm{lex}} (0,0)\}$ and $W = \{v : 1 \le d_{\mathrm{hex}}(v) \le 3\}$ is the 36-site radius-3 hexagonal window.

Given any $P \in \mathcal{A}(F)$, peel the radius-1 ball $B_1 = \{(0,0)\} \cup D$ by setting $C = P \cap B_1 = \{(0,0)\} \cup S$ where $S = P \cap (D \setminus F)$:
- If $S = \emptyset$, connectivity forces $P = \{(0,0)\}$ (weight $z^1$).
- If $S \neq \emptyset$, decompose $P \setminus C$ into its connected components $P_1, \dots, P_k$ ($k \ge 0$). Every $P_j$ must meet the outer boundary $B_{\mathrm{out}}(S) = \{c \in \mathrm{RING}_2 \setminus F : \exists s \in S,\; d_{\mathrm{hex}}(c - s) = 1\}$, where $\mathrm{RING}_2 = \{v : d_{\mathrm{hex}}(v) = 2\}$. Fixing a deterministic linear order on $B_{\mathrm{out}}(S)$ (decreasing number of neighbors in $F \cup B_1$, ties broken cyclically), let $b_j = \min(P_j \cap B_{\mathrm{out}}(S))$ and relabel so $b_1 < \dots < b_k$. Then:
  1. $\{b_1, \dots, b_k\}$ is an **independent set** of $B_{\mathrm{out}}(S)$ (adjacent sites would belong to the same connected component of $P \setminus C$).
  2. Each component $P_j$ is disjoint from
     $$F_j = F \cup B_1 \cup \{b \in B_{\mathrm{out}}(S) : b < b_j\} \cup \bigcup_{i \neq j} (\{b_i\} \cup N(b_i)),$$
     because $P_j \subset P \setminus C$ cannot intersect $F$ or $B_1$, cannot contain any element of $B_{\mathrm{out}}(S)$ preceding $b_j$, and cannot contain or touch $b_i \in P_i$ for $i \neq j$.
  3. The map $P \mapsto (S, (b_1, \dots, b_k), (P_1 - b_1, \dots, P_k - b_k))$ is injective with $|P| = 1 + |S| + \sum_{j=1}^k |P_j|$.

Translating each $F_j$ by $-b_j$, intersecting with $W$, and canonicalizing under $D_6$ produces a closed system of $T = 351$ reachable canonical states and $31{,}526$ compressed polynomial terms satisfying the coefficient-wise inequality
$$G_s(z) \le \mathcal{T}_z(G)_s := \sum_{(p, (c_1, \dots, c_k), m)} m\, z^p \prod_{j=1}^k G_{c_j}(z) \quad \forall s \in \{0, \dots, T-1\}.$$

## Error Analysis & Zero-Float-Trust Certification

Floating-point arithmetic (`float64`) is used **solely** as an untrusted hint generator to locate an approximate fixed point $u \approx \mathcal{T}_z(u)$ at $z = 10000/55791$. It is then rounded to positive integers $U_s = \lceil u_s \cdot 10^9 \rceil \ge 1$, and `verify_exact_supersolution` checks the cleared-denominator inequality
$$\sum_{(p, c, m)} m\, p_z^p\, q_z^{P_{\max}-p}\, S^{K_{\max}-k} \prod_{j=1}^k U_{c_j} \;\le\; U_s\, q_z^{P_{\max}}\, S^{K_{\max}-1}$$
for all $351$ states in **exact arbitrary-precision Python `int` arithmetic** (zero floating-point operations, zero rounding error, zero overflow risk).

By induction on degree $n \ge 0$ (starting from $G^{(0)} = 0 \le U/S$ and using non-negativity of $\mathcal{T}_z$), every truncated partial sum satisfies $G^{(n)}_s(z) \le U_s / S$ for all $n \ge 1$. Hence $H(n) z^n \le U_0 / S$ for all $n \ge 1$, proving
$$\lambda_H = \lim_{n \to \infty} H(n)^{1/n} \le \frac{1}{z} = \frac{55791}{10000} = 5.5791.$$

## Built-in Self-Tests & Runtime

Before certifying, `run.py` runs three independent self-tests:
1. Verifies all 12 $D_6$ maps are bijections on $W$ preserving `hex_dist` and adjacency.
2. Computes exact series coefficients $[z^n] \widehat{G}_0(z)$ up to $n = 6$ and checks exact agreement with OEIS A001207 for $n = 1..4$ (`1, 3, 11, 44`) and upper-bound validity for $n = 5, 6$ (`187 >= 186`, `828 >= 814`).
3. Independently enumerates all fixed polyhexes up to $n = 5$ (186 animals) from scratch and verifies peeling injectivity and forbidden-set disjointness on every single animal.

Total runtime: ~10–15 seconds on 1 CPU core, < 100 MB RAM.
