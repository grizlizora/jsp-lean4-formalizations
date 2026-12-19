/-
JSP-000690 (Erdős Problem #834, Part i) — Formal Proof in Lean 4
Proves via Bollobás's Set-Pairs Inequality (1965) that every transversal 3-critical
3-uniform hypergraph has at most 10 edges, contradicting minimum degree >= 7 (which
forces n >= 6 and hence at least 14 edges).
-/
import JspPilot.HypergraphDefs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith

namespace Erdos834

private lemma choose_absorption_nat (a b : ℕ) (hb : 1 ≤ b) :
    b * (a + b).choose a = (a + b) * (a + (b - 1)).choose a := by
  obtain ⟨k, rfl⟩ : ∃ k, b = k + 1 := ⟨b - 1, (Nat.sub_add_cancel hb).symm⟩
  simp only [Nat.add_sub_cancel]
  have h1 : (a + (k + 1)).choose a = (a + (k + 1)).choose (k + 1) := by
    rw [Nat.add_comm a (k + 1), Nat.choose_symm_add]
  have h2 : (a + k).choose a = (a + k).choose k := by
    rw [Nat.add_comm a k, Nat.choose_symm_add]
  rw [h1, h2]
  have h3 : (a + k + 1) * (a + k).choose k = (a + k + 1).choose (k + 1) * (k + 1) :=
    Nat.add_one_mul_choose_eq (a + k) k
  have h4 : a + (k + 1) = a + k + 1 := by omega
  rw [h4, mul_comm (k + 1), ← h3]

private lemma choose_absorption_rat (a b u : ℕ) (hb : 1 ≤ b) (hu : a + b ≤ u) :
    (b : ℚ) / ((a + (b - 1)).choose a : ℚ) +
      ((u - a - b : ℕ) : ℚ) / ((a + b).choose a : ℚ) =
      (u : ℚ) / ((a + b).choose a : ℚ) := by
  have hc1 : (0 : ℚ) < ((a + (b - 1)).choose a : ℚ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_right a (b - 1)))
  have hc2 : (0 : ℚ) < ((a + b).choose a : ℚ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_right a b))
  have hnat : (b : ℚ) * ((a + b).choose a : ℚ) =
      ((a + b : ℕ) : ℚ) * ((a + (b - 1)).choose a : ℚ) := by
    exact_mod_cast choose_absorption_nat a b hb
  have hterm : (b : ℚ) / ((a + (b - 1)).choose a : ℚ) =
      ((a + b : ℕ) : ℚ) / ((a + b).choose a : ℚ) := by
    rw [div_eq_div_iff (ne_of_gt hc1) (ne_of_gt hc2)]
    exact hnat
  rw [hterm, ← add_div]
  congr 1
  have hsum : (a + b) + (u - a - b) = u := by omega
  exact_mod_cast hsum

/-- Bollobás's Set-Pairs Inequality (1965), proved by induction on ground-set cardinality `|U|`. -/
private theorem bollobas_set_pairs {V ι : Type*} [DecidableEq V] [DecidableEq ι]
    (U : Finset V) (I : Finset ι) (A B : ι → Finset V)
    (hAU : ∀ i ∈ I, A i ⊆ U)
    (hBU : ∀ i ∈ I, B i ⊆ U)
    (hdisj : ∀ i ∈ I, Disjoint (A i) (B i))
    (hcross : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ¬ Disjoint (A i) (B j)) :
    ∑ i ∈ I, (1 : ℚ) / (((A i).card + (B i).card).choose (A i).card : ℚ) ≤ 1 := by
  induction hn : U.card generalizing U I B with
  | zero =>
    have hUempty : U = ∅ := Finset.card_eq_zero.mp hn
    by_cases hI : I.card ≤ 1
    · rcases I.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
      · simp
      · have hsing : I = {a} := Finset.eq_singleton_iff_unique_mem.mpr ⟨ha, fun x hx => Finset.card_le_one_iff.mp hI hx ha⟩
        rw [hsing, Finset.sum_singleton]
        have hpos : (1 : ℚ) ≤ (((A a).card + (B a).card).choose (A a).card : ℚ) := by
          exact_mod_cast Nat.choose_pos (Nat.le_add_right (A a).card (B a).card)
        exact div_le_one_of_le₀ hpos (by linarith)
    · push_neg at hI
      rcases Finset.one_lt_card.mp hI with ⟨i, hi, j, hj, hij⟩
      exfalso
      have hBi : B j = ∅ := Finset.subset_empty.mp (hUempty ▸ hBU j hj)
      exact hcross i hi j hj hij (hBi ▸ Finset.disjoint_empty_right (A i))
  | succ m ih =>
    by_cases hI : I.card ≤ 1
    · rcases I.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
      · simp
      · have hsing : I = {a} := Finset.eq_singleton_iff_unique_mem.mpr ⟨ha, fun x hx => Finset.card_le_one_iff.mp hI hx ha⟩
        rw [hsing, Finset.sum_singleton]
        have hpos : (1 : ℚ) ≤ (((A a).card + (B a).card).choose (A a).card : ℚ) := by
          exact_mod_cast Nat.choose_pos (Nat.le_add_right (A a).card (B a).card)
        exact div_le_one_of_le₀ hpos (by linarith)
    · push_neg at hI
      have hBpos : ∀ i ∈ I, 1 ≤ (B i).card := by
        intro i hi
        have ⟨j, hj, hji⟩ : ∃ j ∈ I, j ≠ i := by
          rcases Finset.one_lt_card.mp hI with ⟨a, ha, b, hb, hab⟩
          by_cases hai : a = i
          · exact ⟨b, hb, fun h => hab (hai.trans h.symm)⟩
          · exact ⟨a, ha, hai⟩
        have hnd := hcross j hj i hi hji
        by_contra h0
        have hBe : B i = ∅ := Finset.card_eq_zero.mp (by omega)
        exact hnd (hBe ▸ Finset.disjoint_empty_right (A j))
      have hstep : ∀ x ∈ U,
          ∑ i ∈ I.filter (fun i => x ∉ A i),
            (1 : ℚ) / (((A i).card + ((B i).erase x).card).choose (A i).card : ℚ) ≤ 1 := by
        intro x hx
        refine ih (U.erase x) (I.filter (fun i => x ∉ A i)) (fun i => (B i).erase x) ?_ ?_ ?_ ?_ ?_
        · intro i hi
          rw [Finset.mem_filter] at hi
          exact Finset.subset_erase.mpr ⟨hAU i hi.1, hi.2⟩
        · intro i hi
          rw [Finset.mem_filter] at hi
          exact Finset.erase_subset_erase x (hBU i hi.1)
        · intro i hi
          rw [Finset.mem_filter] at hi
          exact (hdisj i hi.1).mono_right (Finset.erase_subset x (B i))
        · intro i hi j hj hij
          rw [Finset.mem_filter] at hi hj
          rw [Finset.not_disjoint_iff]
          rcases (Finset.not_disjoint_iff.mp (hcross i hi.1 j hj.1 hij)) with ⟨v, hvA, hvB⟩
          exact ⟨v, hvA, Finset.mem_erase.mpr ⟨fun hvx => hi.2 (hvx ▸ hvA), hvB⟩⟩
        · rw [Finset.card_erase_of_mem hx, hn]; simp
      have hsum_le :
          ∑ x ∈ U, ∑ i ∈ I,
            (if x ∉ A i then (1 : ℚ) / (((A i).card + ((B i).erase x).card).choose (A i).card : ℚ) else 0)
            ≤ (U.card : ℚ) := by
        calc
          ∑ x ∈ U, ∑ i ∈ I,
              (if x ∉ A i then (1 : ℚ) / (((A i).card + ((B i).erase x).card).choose (A i).card : ℚ) else 0)
            = ∑ x ∈ U, ∑ i ∈ I.filter (fun i => x ∉ A i),
                (1 : ℚ) / (((A i).card + ((B i).erase x).card).choose (A i).card : ℚ) := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.sum_filter]
          _ ≤ ∑ _x ∈ U, (1 : ℚ) := Finset.sum_le_sum hstep
          _ = (U.card : ℚ) := by simp
      rw [Finset.sum_comm] at hsum_le
      have hinner : ∀ i ∈ I,
          ∑ x ∈ U, (if x ∉ A i then (1 : ℚ) / (((A i).card + ((B i).erase x).card).choose (A i).card : ℚ) else 0)
          = (U.card : ℚ) / (((A i).card + (B i).card).choose (A i).card : ℚ) := by
        intro i hi
        rw [← Finset.sum_filter]
        have hfilt_eq : U.filter (fun x => x ∉ A i) = U \ A i := by
          ext x; simp [Finset.mem_sdiff]
        rw [hfilt_eq]
        have hBsub : B i ⊆ U \ A i := by
          intro x hx
          exact Finset.mem_sdiff.mpr ⟨hBU i hi hx, Finset.disjoint_right.mp (hdisj i hi) hx⟩
        rw [← Finset.sum_sdiff hBsub]
        have hpart1 :
            ∑ x ∈ B i, (1 : ℚ) / (((A i).card + ((B i).erase x).card).choose (A i).card : ℚ)
            = ((B i).card : ℚ) / (((A i).card + ((B i).card - 1)).choose (A i).card : ℚ) := by
          have hcongr :
              ∑ x ∈ B i, (1 : ℚ) / (((A i).card + ((B i).erase x).card).choose (A i).card : ℚ)
              = ∑ _x ∈ B i, (1 : ℚ) / (((A i).card + ((B i).card - 1)).choose (A i).card : ℚ) :=
            Finset.sum_congr rfl fun x hx => by rw [Finset.card_erase_of_mem hx]
          rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one_div]
        have hpart2 :
            ∑ x ∈ (U \ A i) \ B i, (1 : ℚ) / (((A i).card + ((B i).erase x).card).choose (A i).card : ℚ)
            = (((U.card - (A i).card - (B i).card : ℕ) : ℚ)) / (((A i).card + (B i).card).choose (A i).card : ℚ) := by
          have hcongr :
              ∑ x ∈ (U \ A i) \ B i, (1 : ℚ) / (((A i).card + ((B i).erase x).card).choose (A i).card : ℚ)
              = ∑ _x ∈ (U \ A i) \ B i, (1 : ℚ) / (((A i).card + (B i).card).choose (A i).card : ℚ) := by
            refine Finset.sum_congr rfl fun x hx => ?_
            rw [Finset.erase_eq_of_notMem (Finset.mem_sdiff.mp hx).2]
          rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one_div]
          congr 2
          rw [Finset.card_sdiff_of_subset hBsub, Finset.card_sdiff_of_subset (hAU i hi)]
        rw [hpart1, hpart2, add_comm]
        have hab_le : (A i).card + (B i).card ≤ U.card := by
          have hsub : A i ∪ B i ⊆ U := Finset.union_subset (hAU i hi) (hBU i hi)
          calc (A i).card + (B i).card = (A i ∪ B i).card := (Finset.card_union_of_disjoint (hdisj i hi)).symm
            _ ≤ U.card := Finset.card_le_card hsub
        exact choose_absorption_rat (A i).card (B i).card U.card (hBpos i hi) hab_le
      have hscaled :
          (U.card : ℚ) * ∑ i ∈ I, (1 : ℚ) / (((A i).card + (B i).card).choose (A i).card : ℚ) ≤ (U.card : ℚ) := by
        calc
          (U.card : ℚ) * ∑ i ∈ I, (1 : ℚ) / (((A i).card + (B i).card).choose (A i).card : ℚ)
            = ∑ i ∈ I, (U.card : ℚ) / (((A i).card + (B i).card).choose (A i).card : ℚ) := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun i _ => mul_one_div _ _
          _ = ∑ i ∈ I, ∑ x ∈ U,
                (if x ∉ A i then (1 : ℚ) / (((A i).card + ((B i).erase x).card).choose (A i).card : ℚ) else 0) :=
              (Finset.sum_congr rfl hinner).symm
          _ ≤ (U.card : ℚ) := hsum_le
      have hUpos : (0 : ℚ) < (U.card : ℚ) := Nat.cast_pos.mpr (by omega)
      nlinarith

private lemma choose_three_le_ten {b : ℕ} (hb : b ≤ 2) : (3 + b).choose 3 ≤ 10 := by
  match b, hb with
  | 0, _ => decide
  | 1, _ => decide
  | 2, _ => decide

private lemma card_le_ten_of_transversal_crit {n : ℕ} {H : Finset (Finset (Fin n))}
    (hunif : H.IsUniform 3)
    (hnot2 : ¬ (H : Set (Finset (Fin n))).HasFiniteTransversal 2)
    (hcrit : ∀ e ∈ H, (H.erase e : Set (Finset (Fin n))).HasFiniteTransversal 2) :
    H.card ≤ 10 := by
  classical
  let B : Finset (Fin n) → Finset (Fin n) := fun e =>
    if he : e ∈ H then Classical.choose (hcrit e he) else ∅
  have hBcard : ∀ e ∈ H, (B e).card ≤ 2 := fun e he => by
    simp only [B, dif_pos he]; exact (Classical.choose_spec (hcrit e he)).1
  have hBhit : ∀ e ∈ H, ∀ f ∈ H, f ≠ e → ¬ Disjoint f (B e) := by
    intro e he f hf hne
    have hspec := (Classical.choose_spec (hcrit e he)).2 f (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hne, hf⟩))
    rcases hspec with ⟨v, hvB, hvf⟩
    rw [Finset.not_disjoint_iff]
    exact ⟨v, hvf, by simpa [B, dif_pos he] using hvB⟩
  have hdisj : ∀ e ∈ H, Disjoint e (B e) := by
    intro e he
    by_contra hnd
    rcases Finset.not_disjoint_iff.mp hnd with ⟨v, hve, hvB⟩
    apply hnot2
    refine ⟨B e, hBcard e he, ?_⟩
    intro f hf
    have hfH : f ∈ H := Finset.mem_coe.mp hf
    by_cases hfe : f = e
    · exact ⟨v, hvB, hfe ▸ hve⟩
    · rcases Finset.not_disjoint_iff.mp (hBhit e he f hfH hfe) with ⟨w, hwf, hwB⟩
      exact ⟨w, hwB, hwf⟩
  have hbol := bollobas_set_pairs (Finset.univ : Finset (Fin n)) H id B
    (fun _ _ => Finset.subset_univ _)
    (fun _ _ => Finset.subset_univ _)
    hdisj
    (fun e he f hf hef => hBhit f hf e he hef)
  have hlower : (H.card : ℚ) / 10 ≤ ∑ e ∈ H, (1 : ℚ) / (((e.card + (B e).card).choose e.card) : ℚ) := by
    calc
      (H.card : ℚ) / 10 = ∑ _e ∈ H, ((1 : ℚ) / 10) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
      _ ≤ ∑ e ∈ H, (1 : ℚ) / (((e.card + (B e).card).choose e.card) : ℚ) := by
        refine Finset.sum_le_sum fun e he => ?_
        have he3 : e.card = 3 := hunif e he
        have hc : (e.card + (B e).card).choose e.card ≤ 10 := by
          rw [he3]; exact choose_three_le_ten (hBcard e he)
        have hpos : (0 : ℚ) < (((e.card + (B e).card).choose e.card) : ℚ) :=
          Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_right e.card (B e).card))
        have hc_q : (((e.card + (B e).card).choose e.card) : ℚ) ≤ 10 := by exact_mod_cast hc
        rw [div_le_div_iff₀ (by norm_num : (0 : ℚ) < 10) hpos]
        linarith
  dsimp only [id] at hbol
  have hq : (H.card : ℚ) ≤ 10 := by linarith
  exact_mod_cast hq

private lemma fourteen_le_card_of_min_deg_seven {n : ℕ} {H : Finset (Finset (Fin n))}
    (hunif : H.IsUniform 3)
    (hne : H.Nonempty)
    (hdeg : ∀ v : Fin n, 7 ≤ H.hypergraphDegree v) :
    14 ≤ H.card := by
  have hn_pos : 0 < n := by
    rcases hne with ⟨e, he⟩
    have hc : e.card = 3 := hunif e he
    have hle : e.card ≤ n := by simpa using Finset.card_le_univ e
    omega
  let v0 : Fin n := ⟨0, hn_pos⟩
  have hdeg0 : 7 ≤ (H.filter (fun e => v0 ∈ e)).card := hdeg v0
  have hdeg_le : (H.filter (fun e => v0 ∈ e)).card ≤ (n - 1).choose 2 := by
    have hinj : Set.InjOn (fun e : Finset (Fin n) => e.erase v0) (H.filter (fun e => v0 ∈ e)) := by
      intro e1 he1 e2 he2 heq
      rw [Finset.mem_coe, Finset.mem_filter] at he1 he2
      have h1 : insert v0 (e1.erase v0) = e1 := Finset.insert_erase he1.2
      have h2 : insert v0 (e2.erase v0) = e2 := Finset.insert_erase he2.2
      dsimp only at heq
      rw [← h1, ← h2, heq]
    have hmaps : Set.MapsTo (fun e : Finset (Fin n) => e.erase v0)
        (H.filter (fun e => v0 ∈ e)) ((Finset.univ.erase v0).powersetCard 2) := by
      intro e he
      rw [Finset.mem_coe, Finset.mem_filter] at he
      rw [Finset.mem_coe, Finset.mem_powersetCard]
      refine ⟨Finset.erase_subset_erase v0 (Finset.subset_univ e), ?_⟩
      rw [Finset.card_erase_of_mem he.2, hunif e he.1]
    calc
      (H.filter (fun e => v0 ∈ e)).card
        ≤ ((Finset.univ.erase v0).powersetCard 2).card := Finset.card_le_card_of_injOn _ hmaps hinj
      _ = (Finset.univ.erase v0).card.choose 2 := Finset.card_powersetCard 2 _
      _ = (n - 1).choose 2 := by simp [Finset.card_erase_of_mem (Finset.mem_univ v0)]
  have hn6 : 6 ≤ n := by
    by_contra hlt
    push_neg at hlt
    have hch : (n - 1).choose 2 ≤ 6 := by
      match n, hlt with
      | 0, _ => decide
      | 1, _ => decide
      | 2, _ => decide
      | 3, _ => decide
      | 4, _ => decide
      | 5, _ => decide
    omega
  have hdouble : 3 * H.card = ∑ v : Fin n, H.hypergraphDegree v := by
    calc
      3 * H.card = ∑ _e ∈ H, 3 := by simp [mul_comm]
      _ = ∑ e ∈ H, e.card := Finset.sum_congr rfl fun e he => (hunif e he).symm
      _ = ∑ e ∈ H, ∑ v : Fin n, if v ∈ e then 1 else 0 := by
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
            congr 1; ext v; simp
      _ = ∑ v : Fin n, ∑ e ∈ H, if v ∈ e then 1 else 0 := Finset.sum_comm
      _ = ∑ v : Fin n, H.hypergraphDegree v := by
            refine Finset.sum_congr rfl fun v _ => ?_
            simp only [Finset.hypergraphDegree, Finset.card_filter]
  have hsum_ge : 7 * n ≤ ∑ v : Fin n, H.hypergraphDegree v := by
    calc
      7 * n = ∑ _v : Fin n, 7 := by simp [mul_comm]
      _ ≤ ∑ v : Fin n, H.hypergraphDegree v := Finset.sum_le_sum fun v _ => hdeg v
  omega

/--
Does there exist a $3$-critical $3$-uniform hypergraph in which every vertex has degree
$\geq 7$, where criticality means that the transversal number is $3$ and deleting any edge
reduces it to $2$?

Formal proof of Part (i) of `JSP-000690` (Erdős Problem #834): No such hypergraph exists.
-/
theorem erdos_834.parts.i :
    ¬ ∃ (n : ℕ) (H : Finset (Finset (Fin n))),
    H.IsUniform 3 ∧ (H : Set (Finset (Fin n))).HasFiniteTransversal 3 ∧
      ¬ (H : Set (Finset (Fin n))).HasFiniteTransversal 2 ∧
      (∀ e ∈ H, (H.erase e : Set (Finset (Fin n))).HasFiniteTransversal 2) ∧
      ∀ v : Fin n, 7 ≤ H.hypergraphDegree v := by
  rintro ⟨n, H, hunif, _ht3, hnot2, hcrit, hdeg⟩
  have hne : H.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply hnot2
    refine ⟨∅, by simp, ?_⟩
    intro e he
    simp [hempty] at he
  have hle : H.card ≤ 10 := card_le_ten_of_transversal_crit hunif hnot2 hcrit
  have hge : 14 ≤ H.card := fourteen_le_card_of_min_deg_seven hunif hne hdeg
  omega

end Erdos834
