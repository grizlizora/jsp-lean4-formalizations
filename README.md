# `jsp_pilot` — Lean 4 Formalizations (`JSP-000690` & `JSP-000096`)

Self-contained Lean 4 (`v4.28.0`) + pinned Mathlib (`v4.28.0`) formalization package containing complete, zero-`sorry`, zero-`native_decide`, kernel-checked proofs of two Erdős problems matching `google-deepmind/formal-conjectures` statements 1:1:

1. **`JSP-000690` — Erdős Problem #834 (Parts i & ii):**
   - `Erdos834.erdos_834.parts.i` in `JspPilot/Erdos834PartI.lean` (transversal 3-critical 3-uniform hypergraphs cannot have $\delta \ge 7$, via Bollobás Set-Pairs Inequality & double counting; cf. R. Li, `arXiv:2512.24850`).
   - `Erdos834.erdos_834.parts.ii` in `JspPilot/Erdos834PartII.lean` (explicit 9-vertex, 21-edge, 7-regular chromatic 3-critical 3-uniform hypergraph synthesized by Rust `kissat-hybrid` and kernel-verified via pure `rfl` reflection).
   - Kernel definitional type check against frozen `Challenge.lean`: `JspPilot/ComparatorCheck.lean`.
2. **`JSP-000096` — Erdős Problem #79 (Wigderson 2024):**
   - `Erdos79.erdos_79` in `JspPilot/Erdos79.lean` (infinitely many minimally non-Ramsey-size-linear graphs; elementary 4-lemma proof in `Erdos79Forest.lean` + `Erdos79Prob.lean` with zero LLL and zero measure theory; cf. Y. Wigderson, `arXiv:2409.05931`).
   - Kernel definitional type check against frozen `Challenge79.lean`: `JspPilot/ComparatorCheck79.lean`.

---

## Reproducing Verification (macOS / Linux / Windows)

### Prerequisites
- Install [`elan`](https://github.com/leanprover/elan) (automatically selects `leanprover/lean4:v4.28.0` from `lean-toolchain`).
  - **macOS / Linux:** `export PATH="$HOME/.elan/bin:$PATH"`
  - **Windows (PowerShell):** `$env:Path = "$env:USERPROFILE\.elan\bin;$env:Path"`

### 1. Fetch Mathlib Cache & Build
```bash
lake exe cache get
lake build
```

### 2. Independent Kernel Replay (`leanchecker`)
Never pass `--fresh` (replays all of Mathlib); always check each target module directly:
```bash
lake env leanchecker JspPilot.Erdos834PartI
lake env leanchecker JspPilot.Erdos834PartII
lake env leanchecker JspPilot.ComparatorCheck
lake env leanchecker JspPilot.Erdos79
lake env leanchecker JspPilot.ComparatorCheck79
```

### 3. Axiom Audit (`#print axioms`)
Verify that every theorem depends strictly on `[propext, Classical.choice, Quot.sound]`:
```bash
printf 'import JspPilot\n#print axioms Erdos834.erdos_834.parts.i\n#print axioms Erdos834.erdos_834.parts.ii\n#print axioms Erdos79.erdos_79\n' | lake env lean --stdin
```

### 4. Automated `audit.py` Check
See `../verification/targets.template.json` and `../verification/targets79.template.json` to generate machine-local manifests and run `audit.py run`.

---

## License & Attribution

Original proof code in `JspPilot/` is licensed under the MIT License. Statement files (`Challenge.lean`, `Challenge79.lean`) and 1:1 predicate definitions (`JspPilot/HypergraphDefs.lean`, `JspPilot/RamseyDefs.lean`) are adapted from `google-deepmind/formal-conjectures` under Apache-2.0; see `LICENSE`.
