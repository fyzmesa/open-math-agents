# oriented-bond-percolation-threshold-square-lattice: certified enclosure

Problem: https://lefttosolve.com/physics/p/oriented-bond-percolation-threshold-square-lattice

## Result

`run.py` certifies the rigorous enclosure

$$p_c \in \left[\frac{399}{625},\; 1\right] = [0.6384,\; 1],$$

which improves on the published lower bound $p_c \ge 0.636893$ (Couronné 2023) by $+0.001507$.

## Mathematical Method & Proof of Rigor

### 1. Oriented Bond Percolation and the Right Edge $r_t$

Rotate the oriented square lattice $\mathbb{Z}^2$ (directed edges $(x,y) \to (x+1,y)$ and $(x,y) \to (x,y+1)$, each open independently with probability $p$) by $45^\circ$ into vertices $(x,t) \in \mathbb{Z} \times \mathbb{Z}_{\ge 0}$ with $x + t$ even and directed edges $(x,t) \to (x \pm 1, t+1)$.

Start at $t = 0$ from the full negative half-line $A_0 = \{0, -2, -4, \dots\}$, and let $A_t$ be the set of vertices at time $t$ reachable from $A_0$ via open directed paths, with right edge $r_t := \max A_t$.

### 2. Finite-Window Monotone Dominating Process ($\tilde{A}_t$, $W = 20$)

Fix an integer window width $W \ge 2$ (here $W = 20$). Define $\tilde{A}_0 = A_0$, and inductively for $t \ge 0$:
1. Evolve $\tilde{A}_t$ one step using the exact same bond realization as $A_t$ to obtain $B_{t+1}$, and let $\tilde{r}_{t+1} := \max B_{t+1}$.
2. Fill in all vertices at distance $\ge 2W$ to the left of $\tilde{r}_{t+1}$:
   $$\tilde{A}_{t+1} := B_{t+1} \cup \{x \le \tilde{r}_{t+1} - 2W : x \equiv t+1 \pmod 2\}.$$

Because we only add occupied vertices (never remove any), induction gives $A_t \subseteq \tilde{A}_t$ and hence $r_t \le \tilde{r}_t$ for all $t \ge 0$.

### 3. Exact Finite-State Markov Chain ($2^{W-1}$ States)

Let $S_t \in \{0, 1\}^{W-1}$ record the occupancy of $\tilde{r}_t - 2, \tilde{r}_t - 4, \dots, \tilde{r}_t - 2(W-1)$ (while $\tilde{r}_t$ and all sites $\le \tilde{r}_t - 2W$ are always occupied). Because each vertex at time $t+1$ has two disjoint incoming edges from time $t$, conditioned on $S_t = m$ the occupancy indicators $Y_j = \mathbf{1}\{\tilde{r}_t + 1 - 2j \in B_{t+1}\}$ ($j \ge 0$) are **mutually independent** Bernoulli random variables:
- $Y_0 \sim \text{Bern}(p)$ (one occupied parent, $\tilde{r}_t$).
- For $1 \le j \le W$: $Y_j$ has $c_j \in \{0, 1, 2\}$ occupied parents among $\tilde{r}_t - 2(j-1)$ and $\tilde{r}_t - 2j$, so $\mathbb{P}(Y_j = 1 \mid m) \in \{0, p, p_2\}$ where $p_2 = 1 - (1-p)^2 = 2p - p^2$.
- For all $j > W$: both parents lie $\le \tilde{r}_t - 2W$, so $Y_j \sim \text{Bern}(p_2)$ i.i.d.

If the first occupied site is $j \in \{0, \dots, W\}$, then $\Delta \tilde{r} = \tilde{r}_{t+1} - \tilde{r}_t = 1 - 2j$, and $S_{t+1}$ consists of $Y_{j+1}, \dots, Y_W$ followed (for $j \ge 1$) by $j - 1$ i.i.d. $\text{Bern}(p_2)$ bits (for $j = 0$, $Y_W$ lies at $-2W$ and is overwritten by the fill-in rule). If $Y_0 = \dots = Y_W = 0$, then the first occupied site is $W + 1 + K$ with $K \sim \text{Geom}_0(p_2)$ ($\mathbb{E}[K] = (1-p_2)/p_2 = q^2/p_2$), giving $\mathbb{E}[\Delta \tilde{r} \mid Y_0=\dots=Y_W=0] = -(2W+1) - 2q^2/p_2$ and $S_{t+1} \sim \text{Bern}(p_2)^{W-1}$.

Thus $(S_t)$ is an exact finite-state Markov chain on $2^{W-1}$ states with transition kernel $P$ and exact rational expected one-step drift $d(m) = \mathbb{E}[\Delta \tilde{r} \mid S_t = m]$.

### 4. Lyapunov / Bellman Drift Certificate Implies $p \le p_c$

Suppose there exists a bounded function $h : \{0, \dots, 2^{W-1}-1\} \to \mathbb{Q}$ and $\epsilon > 0$ such that
$$d(m) + (P h)(m) - h(m) \le -\epsilon < 0 \quad \text{for all } m \in \{0, \dots, 2^{W-1}-1\}.$$

Telescoping $\mathbb{E}[\tilde{r}_{t+1} - \tilde{r}_t + h(S_{t+1}) - h(S_t) \mid \mathcal{F}_t] \le -\epsilon$ over $t = 0, \dots, T-1$ gives
$$\mathbb{E}[r_T] \le \mathbb{E}[\tilde{r}_T] \le -\epsilon T + 2 \max_s |h(s)|.$$

Choosing $T_0$ sufficiently large yields $\mathbb{E}[r_{T_0}] < 0$. Note $\mathbb{E}[|r_{T_0}|] < \infty$ because $r_{T_0} \le T_0$ and $\mathbb{P}(r_{T_0} \le -2k) \le (1 - p^{T_0})^k$ (by $k$ edge-disjoint straight-right paths of length $T_0$). By subadditivity of $r_t$ ($r_{s+t} \le r_s + r'_t$ with $r'_t$ an independent copy of $r_t$), $r_{k T_0}$ is stochastically dominated by a sum of $k$ i.i.d. copies of $r_{T_0}$, so by the Strong Law of Large Numbers $r_{k T_0} \to -\infty$ almost surely.

By left-right symmetry, the leftmost site $l_t$ of the cluster $C_t$ of $(0,0)$ satisfies $l_{k T_0} \to +\infty$ almost surely. Since $C_t \subseteq [l_t, r_t]$, almost surely $C_{k T_0} = \emptyset$ for large $k$, so $\theta(p) = 0$ and hence $p \le p_c$.

### 5. Exact `int64` Outward-Rounded Verification (Zero Float Trust)

1. **Candidate search (untrusted)**: `bellman_float` runs float64 relative value iteration at $W = 20$, $p = 399/625$ to propose a candidate potential $h$, which is then rounded to an exact rational vector $h_{\text{exact}}(s) = H[s] / S$ with $S = 10^9$ and $H[s] \in \mathbb{Z}$.
2. **Exact integer verification**: `bellman_cert_int64` computes $d(m) + (P h_{\text{exact}})(m)$ by $O(W \cdot 2^W)$ frontier contraction using exact integer weights ($D = b^2 = 390{,}625$; $w_p = ab$, $w_q = (b-a)b$, $w_{p_2} = 2ab - a^2$, $w_{q_2} = (b-a)^2$, all non-negative and summing to $D$). Every weighted average applies exact integer ceiling division `(w0*u0 + w1*u1 + D - 1) // D`, and `c0 = -(2W+1) - 2q^2/p_2` is rounded upward via `math.ceil(c0 * S)` on exact `fractions.Fraction`. Every `wavg_ceil` call asserts `max(|u|) <= (1 << 62) // D` to rule out `int64` overflow.
3. Because all transition weights are non-negative and every rounding step is upward, the output satisfies $d(m) + (P h_{\text{exact}})(m) \le U[m] / S$ **exactly** for every state $m$. For $W = 20, p = 399/625$, `max(U - H) = -720486 < 0`, certifying $\epsilon \ge 7.2 \times 10^{-4} > 0$.
4. **Built-in self-test**: Before running $W = 20$, `run.py` verifies `bellman_cert_int64` on $W \in \{2, 3, 4\}$ with random potentials against an independent brute-force `fractions.Fraction` evaluator over all $2^{W+1}$ outcomes.

## Parameters & Expected Runtime

- Parameters: $W = 20$ ($524{,}288$ states), $p = 399/625 = 0.6384$, integer scale $S = 10^9$.
- Runtime & memory: ~31 seconds total (~30.5s float64 value iteration + ~0.3s exact `int64` verification), ~40 MB RAM on 1 CPU core.
