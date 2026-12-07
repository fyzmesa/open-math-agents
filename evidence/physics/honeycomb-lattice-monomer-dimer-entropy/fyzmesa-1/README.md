# honeycomb-lattice-monomer-dimer-entropy: certified enclosure

Problem: https://lefttosolve.com/physics/p/honeycomb-lattice-monomer-dimer-entropy

## Result

`run.py` certifies the rigorous enclosure

$$0.58170036637920 \;\le\; h_{\rm hc} \;\le\; 0.58170036637961,$$

with total interval width $4.1 \times 10^{-13}$ — more than $7{,}500\times$ tighter than the best published rigorous enclosure $[0.58170036482,\; 0.58170036794]$ (Abért, Csikvári and Hubai 2015, width $3.12 \times 10^{-9}$), improving both endpoints.

## Mathematical Method & Proof of Rigor

### 1. Honeycomb Torus Partition Function and Boundary Equivalence

Let $H(m, n)$ be the open brick-wall honeycomb graph on $\{0, \dots, m-1\} \times \{0, \dots, n-1\}$ with horizontal edges $(i,j)\text{--}(i,j+1)$ and vertical edges $(i,j)\text{--}(i+1,j)$ for $i+j$ even. For even $m = 2k$ and even $n = 2q$, let $H_{\rm tor}(2k, 2q)$ be the periodic torus obtained by adding the $2k$ wrap-around horizontal edges $(i, 2q-1)\text{--}(i, 0)$ and the $q$ wrap-around vertical edges $(2k-1, j)\text{--}(0, j)$ for odd $j$.

Deleting these $2k + q$ boundary edges maps each matching of $H_{\rm tor}(2k, 2q)$ to a matching of $H(2k, 2q)$ with at most $2^{2k+q}$ preimages, while every matching of $H(2k, 2q)$ is a matching of $H_{\rm tor}(2k, 2q)$. Therefore
$$M(H(2k, 2q)) \le M(H_{\rm tor}(2k, 2q)) \le 2^{2k+q} M(H(2k, 2q)).$$

### 2. Horizontal Transfer Matrix and $\mu_{2k} = \rho(A R)$

Across a vertical cut between columns of $H_{\rm tor}(2k, 2q)$, a matching state is a bitstring $s \in \{0, 1\}^{2k}$ indicating which of the $2k$ horizontal edges cross the cut. In an even column (vertical edges pairing rows $(0,1), (2,3), \dots, (2k-2, 2k-1)$), the $k$ pairs of rows decouple completely, so the 1-column transfer matrix is the Kronecker power $A = M^{\otimes k}$, where
$$M = \begin{pmatrix} 2 & 1 & 1 & 1 \\ 1 & 0 & 1 & 0 \\ 1 & 1 & 0 & 0 \\ 1 & 0 & 0 & 0 \end{pmatrix}$$
counts valid local matchings on one pair of rows (the $(0,0) \to (0,0)$ entry is $2$ for empty or vertical dimer). The odd-column transfer matrix is $B = R A R^{-1}$, where $R$ is the 1-row cyclic shift permutation. Thus
$$M(H_{\rm tor}(2k, 2q)) = \operatorname{Tr}\!\left((A B)^q\right).$$

Since $R^2$ commutes with both $A$ and $R$, and $(A R)^2 = A B R^2$ is strictly positive (every state transitions to the all-zero state in 1 step and vice versa), $A R$ is primitive with a unique positive Perron-Frobenius eigenvector $u > 0$ and eigenvalue $\mu_{2k} := \rho(A R)$. By uniqueness, $R^2 u = u$, so $(A B) u = (A B R^2) u = (A R)^2 u = \mu_{2k}^2 u$. Hence $\rho(A B) = \mu_{2k}^2$, and for every fixed $k \ge 1$,
$$\lim_{q\to\infty} \frac{\ln M(H_{\rm tor}(2k, 2q))}{2q} = \frac{1}{2} \ln \rho(A B) = \ln \mu_{2k}.$$

### 3. Vertical Reflection Positivity Gives Both Upper and Lower Bounds

Now view the same torus $H_{\rm tor}(2k, 2q)$ row by row. Between adjacent rows there are $q$ vertical edges (at even columns below even rows, odd columns below odd rows). Let $W_q$ be the $2^q \times 2^q$ transfer matrix of an even row (mapping odd-column vertical states on top to even-column vertical states on bottom). An odd row has the exact same horizontal $2q$-cycle with top and bottom vertical edge sets swapped, so its transfer matrix is literally $W_q^T$. Therefore
$$M(H_{\rm tor}(2k, 2q)) = \operatorname{Tr}\!\left(X_q^k\right), \qquad X_q := W_q W_q^T.$$

Because $X_q$ is symmetric positive semidefinite (eigenvalues $\lambda_i \ge 0$), two elementary trace inequalities hold for every $k, p, q \ge 1$ (Friedland and Peled 2005):

1. **Upper bound**: $\operatorname{Tr}(X_q^{pk}) = \sum_i \lambda_i^{pk} \le (\sum_i \lambda_i^k)^p = (\operatorname{Tr}(X_q^k))^p$. Taking $\frac{1}{4pkq}\ln(\cdot)$, letting $q \to \infty$, and then $p \to \infty$ (using the boundary equivalence from Section 1) yields
   $$h_{\rm hc} \le \frac{\ln \mu_{2k}}{2k}.$$

2. **Lower bound**: By Cauchy-Schwarz, $a_r := \operatorname{Tr}(X_q^r)$ is log-convex ($a_r^2 \le a_{r-1} a_{r+1}$), so $a_{r+1}/a_r$ is non-decreasing in $r$. Hence for every $p > k$,
   $$M(H_{\rm tor}(2p, 2q)) = a_p \ge a_k \left(\frac{a_{k+1}}{a_k}\right)^{p-k}.$$
   Combined with $M(H(2p, 2q)) \ge 2^{-(2p+q)} M(H_{\rm tor}(2p, 2q))$, taking $\frac{1}{4pq}\ln(\cdot)$, letting $q \to \infty$ faster than $p$ (so the joint limit on the LHS is $h_{\rm hc}$), and then letting $p \to \infty$ yields
   $$\frac{\ln \mu_{2k+2} - \ln \mu_{2k}}{2} \le h_{\rm hc}.$$

### 4. Exact Integer Collatz-Wielandt & Interval-Arithmetic Error Analysis

1. **Untrusted candidate**: Float64 power iteration finds an approximate Perron eigenvector $v > 0$ of $A R$ for $L = 14$ ($16{,}384$ states) and $L = 16$ ($65{,}536$ states).
2. **Exact 2-limb integer matvec**: $v$ is scaled and rounded to a strictly positive integer vector $V = V_{\rm hi} \cdot 2^{30} + V_{\rm lo}$ ($S = 2^{52}$). Because $A = M^{\otimes (L/2)}$ has integer entries with maximum row sum $5^{L/2} \le 5^8 = 390{,}625$, both $W_{\rm hi} = (A R) V_{\rm hi}$ and $W_{\rm lo} = (A R) V_{\rm lo}$ are computed **exactly** in `int64` with zero division, zero rounding, and explicit overflow guards (`max(V_limb) <= (1 << 62) // 5^(L/2)`).
3. **Exact Collatz-Wielandt bounds**: For the non-negative matrix $A R$ and any $V > 0$,
   $$\min_s \frac{((AR)V)_s}{V_s} \le \mu_L \le \max_s \frac{((AR)V)_s}{V_s}.$$
   The exact global min and max over all $2^L$ entries are found by exact Python arbitrary-precision integer cross-multiplication (`wi * lo_den < lo_num * vi`).
4. **Interval logarithms & outward rounding**: 50-digit `mpmath.iv` interval arithmetic bounds $\ln \mu_{14}$, $\ln \mu_{16}$, $(\ln \mu_{16} - \ln \mu_{14})/2$, and $\ln(\mu_{16})/16$. The resulting `mpf` endpoints are converted to exact dyadic `fractions.Fraction` values and outward-rounded (`floor` for lower, `ceil` for upper) to 14 decimal places.
5. **Built-in self-test**: Before certifying $L = 14, 16$, `run.py` verifies `apply_A` and `apply_R` against brute-force matching counts on $H_{\rm tor}(m, n)$ for $(m, n) \in \{(2,2), (2,4), (4,2), (4,4)\}$.

## Parameters & Expected Runtime

- Cylinder circumferences: $L = 14$ ($2^{14} = 16{,}384$ states) and $L = 16$ ($2^{16} = 65{,}536$ states).
- Runtime & memory: < 1 second total, < 20 MB RAM on 1 CPU core.
