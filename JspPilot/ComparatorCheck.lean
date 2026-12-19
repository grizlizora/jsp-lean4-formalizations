/-
Kernel-level type comparator verifying exact definitional type equality between
`JspPilot.Erdos834PartI` / `JspPilot.Erdos834PartII` and the frozen statements in
`Challenge.lean` (verbatim from `FormalConjectures/ErdosProblems/834.lean`).
-/
import JspPilot.Erdos834PartI
import JspPilot.Erdos834PartII

namespace ComparatorCheck

example :
    ¬ ∃ (n : ℕ) (H : Finset (Finset (Fin n))),
    H.IsUniform 3 ∧ (H : Set (Finset (Fin n))).HasFiniteTransversal 3 ∧
      ¬ (H : Set (Finset (Fin n))).HasFiniteTransversal 2 ∧
      (∀ e ∈ H, (H.erase e : Set (Finset (Fin n))).HasFiniteTransversal 2) ∧
      ∀ v : Fin n, 7 ≤ H.hypergraphDegree v :=
  Erdos834.erdos_834.parts.i

example :
    ∃ (n : ℕ) (H : Finset (Finset (Fin n))),
    H.IsUniform 3 ∧ H.HasHypergraphChromaticNumber 3 ∧
      (∀ e ∈ H, (H.erase e).HypergraphColorable 2) ∧
      (∀ v : Fin n, (H.filter (fun e ↦ v ∉ e)).HypergraphColorable 2) ∧
      ∀ v : Fin n, 7 ≤ H.hypergraphDegree v :=
  Erdos834.erdos_834.parts.ii

end ComparatorCheck
