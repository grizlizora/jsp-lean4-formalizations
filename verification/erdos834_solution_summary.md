# Mathematical Summary — `JSP-000690` (Erdős Problem #834)

## Problem Statement (Erdős–Lovász)

Erdős and Lovász asked whether there exists a $3$-critical $3$-uniform hypergraph $\mathcal{H}$ in which every vertex has degree $\ge 7$. As resolved in R. Li, *"On an Erdős–Lovász problem: $3$-critical $3$-graphs of minimum degree $7$"* (`arXiv:2512.24850`, 2025, `[Li25]`), the answer depends on the notion of $3$-criticality:

- **Part (i) (Transversal $3$-criticality):** $\tau(\mathcal{H}) = 3$ and $\tau(\mathcal{H} \setminus \{e\}) = 2$ for every $e \in \mathcal{H}$. **Answer: No.**
- **Part (ii) (Chromatic $3$-criticality):** $\chi(\mathcal{H}) = 3$, and deleting any edge or any vertex reduces the weak chromatic number to $2$. **Answer: Yes** (realized on $n = 9$ vertices with $\delta(\mathcal{H}) = 7$).

---

## Proof of Part (i) — Transversal Criticality (`Erdos834PartI.lean`)

Suppose for contradiction that $\mathcal{H}$ is a $3$-uniform hypergraph on $n$ vertices with $\tau(\mathcal{H}) > 2$, $\tau(\mathcal{H} \setminus \{e\}) \le 2$ for every $e \in \mathcal{H}$, and $\deg_{\mathcal{H}}(v) \ge 7$ for every $v \in V(\mathcal{H})$.

1. **Upper bound $|\mathcal{H}| \le 10$ via Bollobás's Set-Pairs Inequality (1965):**
   For each edge $e \in \mathcal{H}$, choose a transversal $T_e \subseteq V$ of $\mathcal{H} \setminus \{e\}$ with $|T_e| \le 2$.
   - Since $\tau(\mathcal{H}) > 2$, $T_e$ cannot intersect $e$, so $e \cap T_e = \emptyset$.
   - For any $f \in \mathcal{H}$ with $f \ne e$, $T_e$ is a transversal of $\mathcal{H} \setminus \{e\}$, so $f \cap T_e \ne \emptyset$.

   Applying Bollobás's Set-Pairs Inequality (proved self-containedly in Lean 4 by induction on ground-set cardinality $|U|$ using the Pascal absorption identity $\frac{b}{\binom{a+b-1}{a}} + \frac{u-a-b}{\binom{a+b}{a}} = \frac{u}{\binom{a+b}{a}}$) to the family $\{(e, T_e) : e \in \mathcal{H}\}$ yields:
   $$\sum_{e \in \mathcal{H}} \frac{1}{\binom{|e| + |T_e|}{|e|}} \le 1.$$
   Since $|e| = 3$ and $|T_e| \le 2$, we have $\binom{3 + |T_e|}{3} \le \binom{5}{3} = 10$ for every $e \in \mathcal{H}$, hence
   $$\frac{|\mathcal{H}|}{10} \le 1 \implies |\mathcal{H}| \le 10.$$
   *(Sharp: $K_5^{(3)}$ has $10$ edges and uniform degree $6$.)*

2. **Lower bound $|\mathcal{H}| \ge 14$ via degree and double counting:**
   - Because $\tau(\mathcal{H}) > 2$, $\mathcal{H}$ is nonempty, so $n \ge 3$.
   - Fix any vertex $v_0 \in V$. Each edge $e \in \mathcal{H}$ containing $v_0$ corresponds injectively to the $2$-subset $e \setminus \{v_0\} \subseteq V \setminus \{v_0\}$, giving
     $$7 \le \deg_{\mathcal{H}}(v_0) \le \binom{n - 1}{2}.$$
     Since $\binom{4}{2} = 6 < 7$, we must have $n \ge 6$.
   - Double counting incidences gives
     $$3 |\mathcal{H}| = \sum_{e \in \mathcal{H}} |e| = \sum_{v \in V} \deg_{\mathcal{H}}(v) \ge 7n \ge 42 \implies |\mathcal{H}| \ge 14.$$

3. **Contradiction:** $14 \le |\mathcal{H}| \le 10$ is impossible. $\blacksquare$

---

## Proof of Part (ii) — Chromatic Criticality (`Erdos834PartII.lean`)

Using our 4-core Rust `kissat-hybrid` SAT portfolio (`jsp_core/py_orch/src/jsp_orch/erdos834_witness.py`, `seed=42`, runtime `0.403s`), we synthesized a **$7$-regular, $21$-edge, $3$-uniform hypergraph $\mathcal{H}$ on $V = \mathrm{Fin}\;9$** (matching the extremal parameters of `[Li25]`):

$$\mathcal{H} = \Big\{ \begin{aligned}
&\{0,1,3\},\{0,1,5\},\{0,1,7\},\{0,2,4\},\{0,2,7\},\{0,3,5\},\{0,4,7\},\\
&\{1,2,7\},\{1,3,5\},\{1,3,6\},\{1,3,7\},\{2,4,7\},\{2,4,8\},\{2,6,8\},\\
&\{2,7,8\},\{3,5,6\},\{3,6,8\},\{4,5,6\},\{4,5,8\},\{4,6,8\},\{5,6,8\}
\end{aligned} \Big\}.$$

All five conditions of `erdos_834.parts.ii` are verified purely in the Lean 4 kernel without `native_decide`:
1. **$3$-uniformity:** Every listed triple satisfies $a < b < c$ in $\mathrm{Fin}\;9$, hence $|\{a,b,c\}| = 3$.
2. **Minimum degree $\ge 7$:** Every vertex $v \in \{0,\dots,8\}$ belongs to exactly $7$ distinct edges of $\mathcal{H}$.
3. **$\chi(\mathcal{H}) = 3$:**
   - Proper $3$-coloring: $c_3 = (2, 0, 1, 0, 0, 1, 1, 1, 0)$ leaves no edge monochromatic.
   - Non-$2$-colorability: after fixing $c(0) = 0$ by color-flip symmetry, all $2^8 = 256$ Boolean assignments $(b_1,\dots,b_8)$ are checked via pure kernel `rfl` reflection (`checkNon2Colorable = true`) to contain a monochromatic edge in $\mathcal{H}$; $0$- and $1$-colorings are ruled out directly.
4. **Edge criticality ($\forall e \in \mathcal{H},\; \mathcal{H} \setminus \{e\}$ is $2$-colorable):** Each of the $21$ edges $e \in \mathcal{H}$ is paired with an explicit $9$-bit $2$-coloring mask (`witnessWithMask`) verified by kernel `rfl` to properly $2$-color every $e' \in \mathcal{H} \setminus \{e\}$.
5. **Vertex criticality ($\forall v \in \mathrm{Fin}\;9,\; \mathcal{H} - v$ is $2$-colorable):** Since $\deg_{\mathcal{H}}(v) \ge 7 > 0$, choose any edge $e \in \mathcal{H}$ with $v \in e$; every edge avoiding $v$ lies in $\mathcal{H} \setminus \{e\}$, so the $2$-coloring of $\mathcal{H} \setminus \{e\}$ properly $2$-colors $\mathcal{H} - v$. $\blacksquare$
