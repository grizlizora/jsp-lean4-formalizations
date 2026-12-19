/-
Kernel-level type comparator for JSP-000096 (Erdős #79):
Verifies inside the Lean 4 kernel exact definitional type equality between
`Erdos79.erdos_79` and the frozen statement in `Challenge79.lean`.
-/
import JspPilot.Erdos79

namespace ComparatorCheck79

open scoped Classical in
example :
    ∀ (N : ℕ), ∃ (n : ℕ) (_ : N ≤ n) (G : SimpleGraph (Fin n)),
      ¬ G.IsRamseySizeLinear ∧
      ∀ H : G.Subgraph, H < ⊤ → H.coe.IsRamseySizeLinear :=
  Erdos79.erdos_79

end ComparatorCheck79
