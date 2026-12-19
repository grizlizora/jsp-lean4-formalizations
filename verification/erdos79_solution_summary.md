# Mathematical Solution Summary — `JSP-000096` (Erdős Problem #79)

## Problem Statement

A finite graph $G$ is **Ramsey size linear** (`SimpleGraph.IsRamseySizeLinear`) if there exists $c > 0$ such that for every finite graph $H$ with $m$ edges and no isolated vertices, the two-color Ramsey number satisfies $R(G, H) \le c \cdot m$.

Erdős, Faudree, Rousseau, and Schelp (`[EFRS93]`) asked whether there exist infinitely many graphs $G$ that are **not** Ramsey size linear while every proper subgraph $H < G$ **is** Ramsey size linear (for decades, $K_4$ was the only known example). Yuval Wigderson (`[Wi24]`, *Infinitely many minimally non-Ramsey size linear graphs*, `arXiv:2409.05931`, 2024) answered this affirmatively with a remarkably short existence proof.

Exact Lean 4 theorem (`JspPilot/Erdos79.lean`, matching `FormalConjectures/ErdosProblems/79.lean` 1:1):
```lean
theorem erdos_79 :
    ∀ (N : ℕ), ∃ (n : ℕ) (_ : N ≤ n) (G : SimpleGraph (Fin n)),
      ¬ G.IsRamseySizeLinear ∧
      ∀ H : G.Subgraph, H < ⊤ → H.coe.IsRamseySizeLinear
```

---

## Elementary 4-Lemma Proof Architecture (Zero LLL, Zero Measure Theory)

Rather than invoking the Lovász Local Lemma or measure-theoretic probability spaces, our formalization implements Wigderson's argument using a completely elementary, self-contained **finite Bernoulli product weight**
$$w_p(S) = p^{|S|}(1-p)^{|E|-|S|} \qquad (S \subseteq E = \binom{[M]}{2})$$
over `Finset.powerset`, combined with Chvátal's tree/forest Ramsey bound and Erdős's 1959 high-girth deletion method:

1. **Lemma 1 (`JspPilot/Erdos79Forest.lean`, Chvátal 1977):** Every finite acyclic graph (forest) $F$ on $t$ vertices is Ramsey size linear.
   - By induction on $t + m$, we prove directly for any finite forest $F$ that $R(F, K_m) \le (t - 1)(m - 1) + 1$ (`chvatal_forest`): either every vertex of a 2-coloring $C$ of $K_M$ has red degree $\ge t - 1$ (in which case removing a vertex $u$ of degree $\le 1$ in $F$, embedding $F - u$ by IH, and greedily extending $u$ gives a red copy of $F$), or some vertex $x$ has at least $(t - 1)(m - 2) + 1$ blue neighbors (whose induced coloring contains either a red $F$ or a blue $K_{m-1}$ extending with $x$ to a blue $K_m$).
   - Every graph $H$ on $n$ vertices with no isolated vertices satisfies $n \le 2 e(H)$ by the handshaking lemma and embeds into $K_n$, yielding $R(F, H) \le \max(1, 2t) \cdot e(H)$ (`isRamseySizeLinear_of_isAcyclic`).

2. **Lemma 2 (`JspPilot/Erdos79Prob.lean`, Elementary First-Moment Bound):** Every finite graph $G$ with $v = |V(G)| \ge 1$ and $e = |E(G)| \ge 4v$ is **not** Ramsey size linear (`not_isRamseySizeLinear_of_four_mul_le`).
   - Assuming $G$ is Ramsey size linear with constant $c > 0$, choose $t = \max(256, \lceil c \rceil + 4)$, $m = t^8$, $M = m^3$, and $p = \frac{8 \ln m}{m} \in (0, 1]$.
   - Using $\ln m = 8 \ln t \le 8 t$ (from $\ln t \le t - 1$), the Bernoulli-weighted expected count of red copies of $G$ in $G(M, p)$ satisfies
     $$\mathbb{E}[\#\text{red } G] \le M^v p^e \le (m^3 p^4)^v \le \left(\frac{64^4}{t^4}\right)^v \le \frac{1}{256} < \frac{1}{2}.$$
   - Using $1 - p \le e^{-p}$, the expected count of blue $K_m$ satisfies
     $$\mathbb{E}[\#\text{blue } K_m] \le M^m (1 - p)^{\binom{m}{2}} \le \exp\bigl((3m - 4(m - 1))\ln m\bigr) \le m^{-1} < \frac{1}{2}.$$
   - Hence there exists a graph $C$ on $\text{Fin } M$ with no red $G$ and no blue $K_m$, giving $m^3 < R(G, K_m) \le c \binom{m}{2} \le c m^2$, contradicting $m = t^8 \ge t \ge c + 3$.

3. **Lemma 3 (`JspPilot/Erdos79Prob.lean`, Erdős 1959):** For every $g \ge 3$, there exists a finite graph $G_0$ on $M \ge 1$ vertices with $|E(G_0)| \ge 4M$ and girth strictly greater than $g$ (`exists_high_girth_dense_graph`).
   - Take $k = 4g + 20$, $M = k^{2g}$, and purely rational $p = k / M \in (0, 1)$.
   - Under the same finite Bernoulli weight on $\binom{[M]}{2}$, $\mathbb{E}[|S|] = k(M - 1)/2$ while the expected number $Y(S)$ of injective cycle tuples of length $3 \le \ell \le g$ is at most $\sum_{\ell=3}^g M^\ell p^\ell \le g k^g \le M$.
   - Since $k \ge 32$, $\mathbb{E}[|S| - Y(S)] \ge 4M$. Picking $S$ with $|S| - Y(S) \ge 4M$ and deleting the first edge $s(f(0), f(1))$ of every short cycle tuple in $S$ yields $G_0$ with $|E(G_0)| \ge 4M$ and no cycle of length $\le g$.

4. **Main Assembly (`JspPilot/Erdos79.lean`, `Erdos79.erdos_79`):**
   - Given $N$, set $g = \max(N, 3)$ and apply Lemma 3 to obtain $G_0$ with girth $> g$ and $|E(G_0)| \ge 4|V(G_0)|$.
   - By Lemma 2, $G_0$ is not Ramsey size linear. By strong induction on $|V(H)| + |E(H)|$, choose an inclusion-minimal subgraph $H_{\min} \le G_0$ that is not Ramsey size linear.
   - By Lemma 1, $H_{\min}$ cannot be acyclic, so it contains a cycle $c$. Mapping $c$ into $G_0$ gives $N \le g < \text{length}(c) \le |V(H_{\min})|$.
   - Transporting $H_{\min}$ along `Fintype.equivFin` to `G : SimpleGraph (Fin n)` with $n = |V(H_{\min})| \ge N$ preserves non-Ramsey-size-linearity and strict-subgraph minimality (`∀ H < ⊤, H.coe.IsRamseySizeLinear`).

---

## Verification Status

- **Build & kernel replay:** `lake build` (1945 jobs), `lake env leanchecker JspPilot.Erdos79`, and `lake env leanchecker JspPilot.ComparatorCheck79` all exit `0`.
- **Axioms:** `[propext, Classical.choice, Quot.sound]` (`audit_out_79/result.json`, `exit_code = 0`, `inputs_stable = true`, zero `sorryAx`, zero `native_decide`).
- **References:**
  - `[EFRS93]` P. Erdős, R. J. Faudree, C. C. Rousseau, and R. H. Schelp, *Ramsey size linear graphs*, Combin. Probab. Comput. **2** (1993), 389–399.
  - `[Wi24]` Y. Wigderson, *Infinitely many minimally non-Ramsey size linear graphs*, `arXiv:2409.05931` (2024).
