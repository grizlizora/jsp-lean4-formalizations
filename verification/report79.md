# Verification Report — `JSP-000096` (Erdős Problem #79)

## Conclusion

> **Overall verdict: Verification passed.**
>
> For `JSP-000096` (Erdős Problem #79 as specified in `FormalConjectures/ErdosProblems/79.lean`), this Lean 4 submission at commit `7eb1c09ba86c57e2910e0d450b26b8f161cc9f57` fully solves the original problem. Decisive reason: `Erdos79.erdos_79` compiles cleanly on pinned `leanprover/lean4:v4.28.0` + `mathlib v4.28.0`, passes `audit.py run` (`exit_code = 0`, `mechanical_status = "standard_axioms_only"`, `inputs_stable = true`) depending solely on `[propext, Classical.choice, Quot.sound]`, passes independent kernel replay via `lake env leanchecker` on both `JspPilot.Erdos79` and `JspPilot.ComparatorCheck79`, and matches the frozen `Challenge79.lean` specification definitionally inside the Lean 4 kernel.

| Required question | Explicit judgment | Decisive evidence |
| --- | --- | --- |
| Does the proof address the specified original problem? | Yes | `JspPilot/RamseyDefs.lean` reproduces `SimpleGraph.graphRamsey` and `SimpleGraph.IsRamseySizeLinear` 1:1 from `FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Ramsey.lean`; `JspPilot/ComparatorCheck79.lean` checks definitional type equality against the frozen `Challenge79.lean` statement verbatim from `79.lean`. |
| Did the specified commit actually pass verification? | Yes | Commit `7eb1c09ba86c57e2910e0d450b26b8f161cc9f57` passed `lake build` (1945 jobs, exit 0), `audit.py run` (exit 0, `audit_out_79/result.json`), and `lake env leanchecker` on `JspPilot.Erdos79` and `JspPilot.ComparatorCheck79` (all exit 0). |
| Does it fully solve the original problem? | Yes | 100% coverage of `Erdos79.erdos_79` (infinitely many minimally non-Ramsey-size-linear graphs) with zero `sorryAx`, zero `native_decide`, zero custom axioms, and only standard axioms `[propext, Classical.choice, Quot.sound]`. |
| Does it meet the Lean completeness requirements for this verification? | Meets | Satisfies all `lean-verify` (`SKILL.md`) and `GS-1..GS-5` completeness criteria with zero extended trust assumptions. |

**Verification levels completed:**
1. Static review + nested comment & forbidden-declaration scan + Rust Hot-DFA (`error_dfa.rs`).
2. Actual Lean 4.28.0 build and explicit target checks (`lake build`, `lake env lean`, `audit.py run`).
3. Independent kernel replay (`lake env leanchecker` on `JspPilot.Erdos79` and `JspPilot.ComparatorCheck79`, plus zero regressions on `JspPilot.Erdos834PartI`, `JspPilot.Erdos834PartII`, `JspPilot.ComparatorCheck`).
4. Independent frozen `Challenge79.lean` (`SHA-256`) + kernel-level definitional type comparator (`JspPilot/ComparatorCheck79.lean`).

**Acceptance standard:** `lean-verify` (`SKILL.md`) completeness criteria and project `GS-1..GS-5`. Awards PR base/head URLs: Not applicable (local submission bundle prepared for PR).

> **Dual-Commit Record (`docs/verification.md`):** This `verification/` evidence bundle is added in Commit B and verifies proof **Commit A** (`7eb1c09ba86c57e2910e0d450b26b8f161cc9f57`) on `https://github.com/grizlizora/jsp-lean4-formalizations`.

---

## Pinned Evidence

- **Check timestamp:** `2026-12-19T10:25:53+02:00`
- **Problem ID:** `JSP-000096` / Erdős Problem #79 (`erdosproblems.com/79`; Y. Wigderson, `[Wi24]`, `arXiv:2409.05931`, 2024)
- **Original formal statement source:** `дослідження_jsp/код_github/formal-conjectures/FormalConjectures/ErdosProblems/79.lean` (`SHA-256: 2a8efc97febf8d04df38f2eecfe3faf04f135bcf8e57242b78b3f41bf86d48e5`)
- **Frozen challenge file:** `jsp_core/lean_pilot/Challenge79.lean` (`SHA-256: 2a8efc97febf8d04df38f2eecfe3faf04f135bcf8e57242b78b3f41bf86d48e5`)
- **Lean project root:** `jsp_core/lean_pilot/`
- **Pinned commit SHA (`HEAD`):** `7eb1c09ba86c57e2910e0d450b26b8f161cc9f57` (clean working tree)
- **Target manifest:** `verification/targets79.template.json` (SHA-256: `46a232418bc53855c748c0cce7039b12381e4256ba363f2d7a20684f893752ef`); normalized `verification/audit_out_79/manifest.json` (SHA-256: `19ee501bc5292e595d8d3225ebc8ffcf4935cfb0ccf474a665c367f489179126`)
- **Audit script:** `дослідження_jsp/код_github/awards/skills/lean-verify/scripts/audit.py` (`SHA-256: 5db45dddcb4d588bc27e7c7161fbca5cedaa3e73e1c40843d21f5a214323cd07`)
- **Target declaration & supporting modules:**
  - `Erdos79.erdos_79` in `JspPilot/Erdos79.lean` (`SHA-256: 54f5896087cd47e06c2d77c18553d495f330c99975782a7432dee85ba26d7995`)
  - `JspPilot/RamseyDefs.lean` (`SHA-256: 546442c71a38eeae9402a7ca5c3c30424bda356ddf5bcdf29d363b06253c23fc`)
  - `JspPilot/Erdos79Forest.lean` (`SHA-256: f6a7118fa2311472d67edf3e7771084cba04eb80cc456855c2e4f1224500cda3`)
  - `JspPilot/Erdos79Prob.lean` (`SHA-256: fc71cc01258b913f6c08c0af058cc46952cdcc822125250a8c6f785f383e4f22`)
  - `JspPilot/ComparatorCheck79.lean` (`SHA-256: 4fe924bf13a3f1c0b02f8285ed64c6f206d7ea3b7982eabc70cb1a6c2f023e23`)

---

## Mathematical Statement and Coverage

| Requirement | Original source (`79.lean`) | Lean target | Correspondence | Evidence | Gap |
| --- | --- | --- | --- | --- | --- |
| Infinitely many minimally non-Ramsey-size-linear graphs | `theorem erdos_79 : ∀ (N : ℕ), ∃ (n : ℕ) (_ : N ≤ n) (G : SimpleGraph (Fin n)), ¬ G.IsRamseySizeLinear ∧ ∀ H : G.Subgraph, H < ⊤ → H.coe.IsRamseySizeLinear` | `Erdos79.erdos_79` (`JspPilot/Erdos79.lean`) | Exact 1:1 match (`ComparatorCheck79.lean` verified) | Proved via Chvátal (1977) forest bound + elementary finite Bernoulli first-moment dense non-RSL bound + Erdős (1959) high-girth dense graph + inclusion-minimal subgraph induction; `audit.py` + `leanchecker` exit 0 | None |

---

## Environment and Execution

| Item | Observed value and evidence |
| --- | --- |
| OS / architecture | macOS `arm64-apple-darwin24.6.0` (Apple Silicon) |
| Toolchain | `leanprover/lean4:v4.28.0` (`Lean 4.28.0`, `Lake 5.0.0-src+7e01a1b`, `elan 4.5.0`, `~/.elan/bin/lake`, `~/.elan/bin/leanchecker`) |
| Dependencies | `mathlib` pinned at `v4.28.0` (`8f9d9cff6bd728b17a24e163c9402775d9e6a365`), `lake-manifest.json` SHA-256 `306d19cd9b40de6a8d7e9447e14811a3d7b6c3603b8c1c7e828411c37b34210c`, precompiled `.olean` cache from `leanprover-community/mathlib4` |
| Unmodified build | `lake build` → exit `0` (1945 jobs) |
| Automated target audit | `audit.py run jsp_core/verification/targets79.json --out jsp_core/verification/audit_out_79 --lake ~/.elan/bin/lake` → exit `0`, `mechanical_status = "standard_axioms_only"`, `inputs_stable = true`, 1/1 target verified |
| Kernel replay (`leanchecker`) | `lake env leanchecker JspPilot.Erdos79` (exit `0`), `lake env leanchecker JspPilot.ComparatorCheck79` (exit `0`) |
| Post-run state | `git status --porcelain --untracked-files=all` empty; `before.file_sha256 == after.file_sha256` in `audit_out_79/result.json` |

---

## Proof Dependencies and Gaps

- **`Erdos79.erdos_79`:** `[propext, Classical.choice, Quot.sound]` (`audit_out_79/0000-2.log`). Zero `sorryAx`, zero `Lean.ofReduceBool`/`native_decide`, zero custom axioms.
- **Unfinished steps / warnings:** None.

---

## Findings, Limitations, and Next Steps

- **Confirmed defects:** None.
- **Scope note:** `JspPilot/RamseyDefs.lean` defines `SimpleGraph.graphRamsey` and `SimpleGraph.IsRamseySizeLinear` verbatim from `FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Ramsey.lean` so `jsp_pilot` compiles on `v4.28.0` without depending on `formal-conjectures`'s `v4.34.1` toolchain. When upstreaming directly into `formal-conjectures`, replace `import JspPilot.RamseyDefs` with `import FormalConjecturesUtil`.

---

## Reproducible Artifacts

- Frozen challenge: `jsp_core/lean_pilot/Challenge79.lean` & `jsp_core/verification/challenge79_freeze.json`
- Formal proofs & comparator: `jsp_core/lean_pilot/JspPilot/RamseyDefs.lean`, `Erdos79Forest.lean`, `Erdos79Prob.lean`, `Erdos79.lean`, `ComparatorCheck79.lean`
- Target manifest & audit output: `jsp_core/verification/targets79.json`, `jsp_core/verification/audit_out_79/result.json`, `0000-2.log`
- Mathematical summary: `jsp_core/verification/erdos79_solution_summary.md`

```bash
export PATH="$HOME/.elan/bin:$PATH"
cd jsp_core/lean_pilot
lake build
lake env leanchecker JspPilot.Erdos79
lake env leanchecker JspPilot.ComparatorCheck79
cd ..
python3 "../дослідження_jsp/код_github/awards/skills/lean-verify/scripts/audit.py" run \
  verification/targets79.json --out /tmp/jsp_audit79_repro --lake "$HOME/.elan/bin/lake" --timeout 180
```
