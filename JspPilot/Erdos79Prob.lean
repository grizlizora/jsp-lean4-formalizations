/-
Lemmas 2 and 3 for JSP-000096 (Erdős #79):
- Elementary finite Bernoulli expectation on edge subsets (zero measure theory, zero LLL).
- Lemma 2: If `4 * |V(G)| ≤ |E(G)|` (with `|V(G)| ≥ 1`), then `¬ G.IsRamseySizeLinear`.
- Lemma 3 (Erdős 1959): For any `g ≥ 3`, there exists a finite graph `G₀` on `M ≥ 1` vertices
  with `4 * M ≤ |E(G₀)|` and girth strictly greater than `g`.
-/
import JspPilot.Erdos79Forest
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Basic

open SimpleGraph

namespace Erdos79

section Bernoulli

variable {ι : Type*} [DecidableEq ι]

/-- Finite Bernoulli product weight `p^|S| * (1 - p)^(|E| - |S|)` for `S ⊆ E`. -/
def bernW (E : Finset ι) (p : ℝ) (S : Finset ι) : ℝ :=
  p ^ S.card * (1 - p) ^ (E.card - S.card)

omit [DecidableEq ι] in
lemma bernW_nonneg {E : Finset ι} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (S : Finset ι) :
    0 ≤ bernW E p S := by
  unfold bernW
  have h1 : 0 ≤ 1 - p := by linarith
  positivity

lemma sum_bernW_eq_one (E : Finset ι) (p : ℝ) :
    ∑ S ∈ E.powerset, bernW E p S = 1 := by
  induction E using Finset.induction_on with
  | empty =>
    simp [bernW]
  | @insert a E ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · have h1 : ∑ S ∈ E.powerset, bernW (insert a E) p S =
          (1 - p) * ∑ S ∈ E.powerset, bernW E p S := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S hS => ?_
        have hle : S.card ≤ E.card := Finset.card_le_card (Finset.mem_powerset.mp hS)
        unfold bernW
        rw [Finset.card_insert_of_notMem ha, Nat.succ_sub hle, pow_succ]
        ring
      have h2 : ∑ S ∈ E.powerset.image (insert a), bernW (insert a E) p S =
          p * ∑ S ∈ E.powerset, bernW E p S := by
        rw [Finset.sum_image]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun S hS => ?_
          have hna : a ∉ S := fun h => ha (Finset.mem_powerset.mp hS h)
          unfold bernW
          rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem hna,
            Nat.succ_sub_succ_eq_sub, pow_succ]
          ring
        · intro S1 hS1 S2 hS2 heq
          have ha1 : a ∉ S1 := fun h => ha (Finset.mem_powerset.mp hS1 h)
          have ha2 : a ∉ S2 := fun h => ha (Finset.mem_powerset.mp hS2 h)
          have := congrArg (fun T => T.erase a) heq
          simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this
      rw [h1, h2, ih]
      ring
    · rw [Finset.disjoint_left]
      intro S hS1 hS2
      rcases Finset.mem_image.mp hS2 with ⟨T, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hS1 (Finset.mem_insert_self a T))

lemma sum_bernW_subset {E A : Finset ι} (hAE : A ⊆ E) (p : ℝ) :
    ∑ S ∈ E.powerset.filter (fun S => A ⊆ S), bernW E p S = p ^ A.card := by
  have hbij : ∑ S ∈ E.powerset.filter (fun S => A ⊆ S), bernW E p S =
      ∑ T ∈ (E \ A).powerset, p ^ A.card * bernW (E \ A) p T := by
    refine Finset.sum_bij (fun S _ => S \ A) ?_ ?_ ?_ ?_
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_powerset] at hS ⊢
      exact Finset.sdiff_subset_sdiff hS.1 subset_rfl
    · intro S1 hS1 S2 hS2 heq
      dsimp only at heq
      simp only [Finset.mem_filter] at hS1 hS2
      rw [← Finset.sdiff_union_of_subset hS1.2, ← Finset.sdiff_union_of_subset hS2.2, heq]
    · intro T hT
      rw [Finset.mem_powerset] at hT
      have hdisj : Disjoint T A :=
        Disjoint.mono_left hT Finset.sdiff_disjoint
      refine ⟨T ∪ A, ?_, Finset.union_sdiff_cancel_right hdisj⟩
      simp only [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.union_subset (hT.trans Finset.sdiff_subset) hAE, Finset.subset_union_right⟩
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_powerset] at hS
      have hcard_S : (S \ A).card + A.card = S.card := by
        have := Finset.card_sdiff_add_card_eq_card hS.2
        exact this
      have hcard_E : (E \ A).card + A.card = E.card :=
        Finset.card_sdiff_add_card_eq_card hAE
      have hsub : E.card - S.card = (E \ A).card - (S \ A).card := by omega
      unfold bernW
      rw [hsub, ← hcard_S, pow_add]
      ring
  rw [hbij, ← Finset.mul_sum, sum_bernW_eq_one, mul_one]

lemma sum_bernW_disjoint {E B : Finset ι} (hBE : B ⊆ E) (p : ℝ) :
    ∑ S ∈ E.powerset.filter (fun S => Disjoint B S), bernW E p S = (1 - p) ^ B.card := by
  have hfilt : E.powerset.filter (fun S => Disjoint B S) = (E \ B).powerset := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_sdiff]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2.symm⟩, fun ⟨h1, h2⟩ => ⟨h1, h2.symm⟩⟩
  rw [hfilt]
  have hrew : ∑ S ∈ (E \ B).powerset, bernW E p S =
      ∑ S ∈ (E \ B).powerset, (1 - p) ^ B.card * bernW (E \ B) p S := by
    refine Finset.sum_congr rfl fun S hS => ?_
    have hSEB : S ⊆ E \ B := Finset.mem_powerset.mp hS
    have hcard_S : S.card ≤ (E \ B).card := Finset.card_le_card hSEB
    have hcard_E : (E \ B).card + B.card = E.card := Finset.card_sdiff_add_card_eq_card hBE
    have hsub : E.card - S.card = B.card + ((E \ B).card - S.card) := by omega
    unfold bernW
    rw [hsub, pow_add]
    ring
  rw [hrew, ← Finset.mul_sum, sum_bernW_eq_one, mul_one]

lemma sum_bernW_card (E : Finset ι) (p : ℝ) :
    ∑ S ∈ E.powerset, bernW E p S * (S.card : ℝ) = p * (E.card : ℝ) := by
  have h1 : ∀ S ∈ E.powerset, (S.card : ℝ) = ∑ e ∈ E, if e ∈ S then (1 : ℝ) else 0 := by
    intro S hS
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (Finset.mem_powerset.mp hS)]
  calc ∑ S ∈ E.powerset, bernW E p S * (S.card : ℝ)
      = ∑ S ∈ E.powerset, bernW E p S * ∑ e ∈ E, (if e ∈ S then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl fun S hS => by rw [h1 S hS]
    _ = ∑ S ∈ E.powerset, ∑ e ∈ E, (if e ∈ S then bernW E p S else 0) :=
        Finset.sum_congr rfl fun S _ => by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
    _ = ∑ e ∈ E, ∑ S ∈ E.powerset, (if e ∈ S then bernW E p S else 0) := Finset.sum_comm
    _ = ∑ e ∈ E, p := by
        refine Finset.sum_congr rfl fun e he => ?_
        rw [← Finset.sum_filter]
        have hfilt : E.powerset.filter (fun S => e ∈ S) = E.powerset.filter (fun S => {e} ⊆ S) := by
          ext S; simp
        rw [hfilt, sum_bernW_subset (Finset.singleton_subset_iff.mpr he) p]
        simp
    _ = p * (E.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- Existence principle: if `E[f] < c`, then some `S ∈ E.powerset` satisfies `f S < c`. -/
lemma exists_lt_of_sum_bernW_lt {E : Finset ι} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (f : Finset ι → ℝ) (c : ℝ)
    (hlt : ∑ S ∈ E.powerset, bernW E p S * f S < c) :
    ∃ S ∈ E.powerset, f S < c := by
  by_contra hall
  push_neg at hall
  have hge : c ≤ ∑ S ∈ E.powerset, bernW E p S * f S := by
    calc c = ∑ S ∈ E.powerset, bernW E p S * c := by
            rw [← Finset.sum_mul, sum_bernW_eq_one, one_mul]
      _ ≤ ∑ S ∈ E.powerset, bernW E p S * f S :=
            Finset.sum_le_sum fun S hS =>
              mul_le_mul_of_nonneg_left (hall S hS) (bernW_nonneg hp0 hp1 S)
  linarith

/-- Existence principle: if `c ≤ E[f]`, then some `S ∈ E.powerset` satisfies `c ≤ f S`. -/
lemma exists_ge_of_sum_bernW_ge {E : Finset ι} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (f : Finset ι → ℝ) (c : ℝ)
    (hge : c ≤ ∑ S ∈ E.powerset, bernW E p S * f S) :
    ∃ S ∈ E.powerset, c ≤ f S := by
  by_contra hall
  push_neg at hall
  have hlt : ∑ S ∈ E.powerset, bernW E p S * f S < c := by
    have hne : E.powerset.Nonempty := ⟨∅, Finset.empty_mem_powerset E⟩
    have hpos_sum : ∑ S ∈ E.powerset, bernW E p S * (c - f S) > 0 := by
      have hex : ∃ S ∈ E.powerset, 0 < bernW E p S := by
        by_contra h0
        push_neg at h0
        have hzero : ∑ S ∈ E.powerset, bernW E p S = 0 :=
          Finset.sum_eq_zero fun S hS => le_antisymm (h0 S hS) (bernW_nonneg hp0 hp1 S)
        linarith [sum_bernW_eq_one E p]
      rcases hex with ⟨S0, hS0, hpos0⟩
      exact Finset.sum_pos'
        (fun S hS => mul_nonneg (bernW_nonneg hp0 hp1 S) (by linarith [hall S hS]))
        ⟨S0, hS0, mul_pos hpos0 (by linarith [hall S0 hS0])⟩
    have hdiff : ∑ S ∈ E.powerset, bernW E p S * (c - f S) =
        c - ∑ S ∈ E.powerset, bernW E p S * f S := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_bernW_eq_one, one_mul]
    linarith
  linarith

end Bernoulli

section GraphPairs

/-- All unordered pairs of distinct vertices in `Fin M`. -/
def nonDiagPairs (M : ℕ) : Finset (Sym2 (Fin M)) :=
  (Finset.univ : Finset (Sym2 (Fin M))).filter (fun e => ¬ e.IsDiag)

/-- Simple graph on `Fin M` whose edges are the non-diagonal pairs in `S`. -/
def graphOfEdges {M : ℕ} (S : Finset (Sym2 (Fin M))) : SimpleGraph (Fin M) where
  Adj u v := u ≠ v ∧ s(u, v) ∈ S
  symm := by
    intro u v ⟨hne, h⟩
    exact ⟨hne.symm, by rwa [Sym2.eq_swap]⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

instance {M : ℕ} (S : Finset (Sym2 (Fin M))) : DecidableRel (graphOfEdges S).Adj :=
  fun u v => inferInstanceAs (Decidable (u ≠ v ∧ s(u, v) ∈ S))

lemma edgeFinset_graphOfEdges {M : ℕ} {S : Finset (Sym2 (Fin M))} (hS : S ⊆ nonDiagPairs M) :
    (graphOfEdges S).edgeFinset = S := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, graphOfEdges]
    constructor
    · intro h; exact h.2
    · intro h
      have hnd := (Finset.mem_filter.mp (hS h)).2
      exact ⟨fun heq => hnd (by rw [heq]; exact Sym2.mk_isDiag_iff.mpr rfl), h⟩

lemma nonDiagPairs_eq_top_edgeFinset (M : ℕ) :
    nonDiagPairs M = (⊤ : SimpleGraph (Fin M)).edgeFinset := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    simp [nonDiagPairs]

lemma card_nonDiagPairs (M : ℕ) : (nonDiagPairs M).card = M.choose 2 := by
  rw [nonDiagPairs_eq_top_edgeFinset, SimpleGraph.card_edgeFinset_top_eq_card_choose_two,
    Fintype.card_fin]

lemma two_mul_card_nonDiagPairs (M : ℕ) : 2 * (nonDiagPairs M).card = M * (M - 1) := by
  rw [card_nonDiagPairs, Nat.choose_two_right]
  have heven : 2 ∣ M * (M - 1) := Nat.even_mul_pred_self M |>.two_dvd
  exact Nat.mul_div_cancel' heven

end GraphPairs

section Lemma2

/-- Elementary `log` upper bound: for `x > 0`, `Real.log x ≤ x`. -/
private lemma log_le_self_of_pos {x : ℝ} (hx : 0 < x) : Real.log x ≤ x := by
  have := Real.log_le_sub_one_of_pos hx
  linarith

/-- For an injective map `f : α → Fin M`, the image of `G.edgeFinset` under `Sym2.map f`
has the same cardinality and lies in `nonDiagPairs M`. -/
private lemma map_edgeFinset_props {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] {M : ℕ}
    (f : α → Fin M) (hf : Function.Injective f) :
    G.edgeFinset.image (Sym2.map f) ⊆ nonDiagPairs M ∧
    (G.edgeFinset.image (Sym2.map f)).card = G.edgeFinset.card := by
  constructor
  · intro e he
    rcases Finset.mem_image.mp he with ⟨e0, he0, rfl⟩
    induction e0 using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeFinset] at he0
      simp only [nonDiagPairs, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.map_pair_eq,
        Sym2.mk_isDiag_iff]
      exact fun h => G.ne_of_adj he0 (hf h)
  · exact Finset.card_image_of_injective _ (Sym2.map.injective hf)

/-- Lemma 2: Every finite graph `G` with `|V(G)| ≥ 1` and `|E(G)| ≥ 4 |V(G)|` is NOT
Ramsey size linear. Proof uses elementary finite Bernoulli expectation (no LLL, no measure theory). -/
theorem not_isRamseySizeLinear_of_four_mul_le {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj]
    (hv_pos : 1 ≤ Fintype.card α) (hdense : 4 * Fintype.card α ≤ G.edgeFinset.card) :
    ¬ G.IsRamseySizeLinear := by
  intro hlin
  rcases hlin with ⟨c, hc_pos, hc_bound⟩
  obtain ⟨t, ht256, htc⟩ : ∃ t : ℕ, 256 ≤ t ∧ c + 3 ≤ (t : ℝ) := by
    refine ⟨max 256 (Nat.ceil c + 4), le_max_left _ _, ?_⟩
    have h1 : Nat.ceil c + 4 ≤ max 256 (Nat.ceil c + 4) := le_max_right _ _
    have h2 : c ≤ (Nat.ceil c : ℝ) := Nat.le_ceil c
    have h3 : (Nat.ceil c : ℝ) + 4 ≤ ((max 256 (Nat.ceil c + 4) : ℕ) : ℝ) := by
      exact_mod_cast h1
    linarith
  obtain ⟨m, hm_def⟩ : ∃ m : ℕ, m = t ^ 8 := ⟨t ^ 8, rfl⟩
  have hm_ge8 : 8 ≤ m := by
    have h1 : 8 ≤ t := by omega
    have h2 : t ≤ t ^ 8 := Nat.le_self_pow (by norm_num) t
    omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have ht_pos : (0 : ℝ) < (t : ℝ) := by
    have : 0 < t := by omega
    positivity
  have hlog_m_pos : 0 < Real.log (m : ℝ) := by
    apply Real.log_pos
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 2 ≤ m by omega)
    linarith
  obtain ⟨M, hM_def⟩ : ∃ M : ℕ, M = m ^ 3 := ⟨m ^ 3, rfl⟩
  let p : ℝ := 8 * Real.log (m : ℝ) / (m : ℝ)
  have hlog_le : Real.log (m : ℝ) ≤ 8 * (t : ℝ) := by
    have hm_cast : (m : ℝ) = (t : ℝ) ^ 8 := by simp [hm_def]
    rw [hm_cast, Real.log_pow]
    have hlt : Real.log (t : ℝ) ≤ (t : ℝ) := log_le_self_of_pos ht_pos
    push_cast
    linarith
  have hp0 : 0 ≤ p := by
    unfold p; positivity
  have hp_le_64 : p ≤ 64 * (t : ℝ) / (m : ℝ) := by
    unfold p
    exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hm_pos)
  have hp1 : p ≤ 1 := by
    have h64 : 64 * (t : ℝ) ≤ (m : ℝ) := by
      have hm_cast : (m : ℝ) = (t : ℝ) ^ 8 := by simp [hm_def]
      rw [hm_cast]
      have ht_ge : (256 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht256
      have hpow : (256 : ℝ) ^ 7 ≤ (t : ℝ) ^ 7 := by gcongr
      have : (64 : ℝ) ≤ (t : ℝ) ^ 7 := by linarith [show (64 : ℝ) ≤ (256 : ℝ) ^ 7 by norm_num]
      calc 64 * (t : ℝ) ≤ (t : ℝ) ^ 7 * (t : ℝ) := by nlinarith
        _ = (t : ℝ) ^ 8 := by ring
    exact le_trans hp_le_64 ((div_le_one hm_pos).mpr h64)
  let E := nonDiagPairs M
  let redCopies (S : Finset (Sym2 (Fin M))) : Finset (α → Fin M) :=
    Finset.univ.filter (fun f => Function.Injective f ∧ G.edgeFinset.image (Sym2.map f) ⊆ S)
  let blueCopies (S : Finset (Sym2 (Fin M))) : Finset (Fin m → Fin M) :=
    Finset.univ.filter (fun g => Function.Injective g ∧
      Disjoint ((nonDiagPairs m).image (Sym2.map g)) S)
  -- Bound E[redCopies] < 1/2
  have hred_exp : ∑ S ∈ E.powerset, bernW E p S * ((redCopies S).card : ℝ) < (1 : ℝ) / 2 := by
    have hswap : ∑ S ∈ E.powerset, bernW E p S * ((redCopies S).card : ℝ) =
        ∑ f ∈ (Finset.univ : Finset (α → Fin M)).filter Function.Injective,
          p ^ G.edgeFinset.card := by
      have hcard : ∀ S ∈ E.powerset, ((redCopies S).card : ℝ) =
          ∑ f ∈ (Finset.univ : Finset (α → Fin M)).filter Function.Injective,
            if G.edgeFinset.image (Sym2.map f) ⊆ S then (1 : ℝ) else 0 := by
        intro S _
        rw [Finset.sum_boole]
        congr 2
        ext f
        simp [redCopies]
      calc ∑ S ∈ E.powerset, bernW E p S * ((redCopies S).card : ℝ)
          = ∑ S ∈ E.powerset, ∑ f ∈ (Finset.univ : Finset (α → Fin M)).filter Function.Injective,
              if G.edgeFinset.image (Sym2.map f) ⊆ S then bernW E p S else 0 := by
            refine Finset.sum_congr rfl fun S hS => ?_
            rw [hcard S hS, Finset.mul_sum]
            refine Finset.sum_congr rfl fun f _ => by split_ifs <;> ring
        _ = ∑ f ∈ (Finset.univ : Finset (α → Fin M)).filter Function.Injective,
              ∑ S ∈ E.powerset, if G.edgeFinset.image (Sym2.map f) ⊆ S then bernW E p S else 0 :=
            Finset.sum_comm
        _ = ∑ f ∈ (Finset.univ : Finset (α → Fin M)).filter Function.Injective,
              p ^ G.edgeFinset.card := by
            refine Finset.sum_congr rfl fun f hf => ?_
            have hinj : Function.Injective f := (Finset.mem_filter.mp hf).2
            have hprops := map_edgeFinset_props G f hinj
            rw [← Finset.sum_filter, sum_bernW_subset hprops.1 p, hprops.2]
    rw [hswap, Finset.sum_const, nsmul_eq_mul]
    have hcnt : (((Finset.univ : Finset (α → Fin M)).filter Function.Injective).card : ℝ) ≤
        (M : ℝ) ^ Fintype.card α := by
      have hle := Finset.card_filter_le (Finset.univ : Finset (α → Fin M)) Function.Injective
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at hle
      exact_mod_cast hle
    have hp_pow : p ^ G.edgeFinset.card ≤ p ^ (4 * Fintype.card α) :=
      pow_le_pow_of_le_one hp0 hp1 hdense
    have hbase : (M : ℝ) * p ^ 4 ≤ (1 : ℝ) / 256 := by
      have hm_cast : (m : ℝ) = (t : ℝ) ^ 8 := by simp [hm_def]
      have hM_cast : (M : ℝ) = (m : ℝ) ^ 3 := by simp [hM_def]
      have hp4 : p ^ 4 ≤ (64 * (t : ℝ) / (m : ℝ)) ^ 4 := by gcongr
      calc (M : ℝ) * p ^ 4
          ≤ (m : ℝ) ^ 3 * (64 * (t : ℝ) / (m : ℝ)) ^ 4 := by
            rw [hM_cast]; exact mul_le_mul_of_nonneg_left hp4 (by positivity)
        _ = (64 : ℝ) ^ 4 * (t : ℝ) ^ 4 / (m : ℝ) := by
            field_simp [ne_of_gt hm_pos]
        _ = (64 / (t : ℝ)) ^ 4 := by
            rw [hm_cast]
            field_simp [ne_of_gt ht_pos]
        _ ≤ ((1 : ℝ) / 4) ^ 4 := by
            have ht_ge : (256 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht256
            have hdiv : 64 / (t : ℝ) ≤ 1 / 4 := by
              rw [div_le_div_iff₀ ht_pos (by norm_num : (0 : ℝ) < 4)]
              linarith
            gcongr
        _ = (1 : ℝ) / 256 := by norm_num
    have hpow_le : ((M : ℝ) * p ^ 4) ^ Fintype.card α ≤ ((1 : ℝ) / 256) ^ Fintype.card α := by
      gcongr
    have hle_256 : ((1 : ℝ) / 256) ^ Fintype.card α ≤ (1 : ℝ) / 256 := by
      calc ((1 : ℝ) / 256) ^ Fintype.card α ≤ ((1 : ℝ) / 256) ^ 1 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hv_pos
        _ = (1 : ℝ) / 256 := pow_one _
    calc (((Finset.univ : Finset (α → Fin M)).filter Function.Injective).card : ℝ) *
            p ^ G.edgeFinset.card
        ≤ (M : ℝ) ^ Fintype.card α * p ^ (4 * Fintype.card α) :=
          mul_le_mul hcnt hp_pow (by positivity) (by positivity)
      _ = ((M : ℝ) * p ^ 4) ^ Fintype.card α := by
          rw [mul_pow, ← pow_mul]
      _ ≤ (1 : ℝ) / 256 := le_trans hpow_le hle_256
      _ < (1 : ℝ) / 2 := by norm_num
  -- Bound E[blueCopies] < 1/2
  have hblue_exp : ∑ S ∈ E.powerset, bernW E p S * ((blueCopies S).card : ℝ) < (1 : ℝ) / 2 := by
    have hswap : ∑ S ∈ E.powerset, bernW E p S * ((blueCopies S).card : ℝ) =
        ∑ g ∈ (Finset.univ : Finset (Fin m → Fin M)).filter Function.Injective,
          (1 - p) ^ (m.choose 2) := by
      have hcard : ∀ S ∈ E.powerset, ((blueCopies S).card : ℝ) =
          ∑ g ∈ (Finset.univ : Finset (Fin m → Fin M)).filter Function.Injective,
            if Disjoint ((nonDiagPairs m).image (Sym2.map g)) S then (1 : ℝ) else 0 := by
        intro S _
        rw [Finset.sum_boole]
        congr 2
        ext g
        simp [blueCopies]
      calc ∑ S ∈ E.powerset, bernW E p S * ((blueCopies S).card : ℝ)
          = ∑ S ∈ E.powerset, ∑ g ∈ (Finset.univ : Finset (Fin m → Fin M)).filter Function.Injective,
              if Disjoint ((nonDiagPairs m).image (Sym2.map g)) S then bernW E p S else 0 := by
            refine Finset.sum_congr rfl fun S hS => ?_
            rw [hcard S hS, Finset.mul_sum]
            refine Finset.sum_congr rfl fun g _ => by split_ifs <;> ring
        _ = ∑ g ∈ (Finset.univ : Finset (Fin m → Fin M)).filter Function.Injective,
              ∑ S ∈ E.powerset,
                if Disjoint ((nonDiagPairs m).image (Sym2.map g)) S then bernW E p S else 0 :=
            Finset.sum_comm
        _ = ∑ g ∈ (Finset.univ : Finset (Fin m → Fin M)).filter Function.Injective,
              (1 - p) ^ (m.choose 2) := by
            refine Finset.sum_congr rfl fun g hg => ?_
            have hinj : Function.Injective g := (Finset.mem_filter.mp hg).2
            have hsub : (nonDiagPairs m).image (Sym2.map g) ⊆ E := by
              intro e he
              rcases Finset.mem_image.mp he with ⟨e0, he0, rfl⟩
              induction e0 using Sym2.ind with
              | _ u v =>
                have hne : u ≠ v := by
                  intro h; exact (Finset.mem_filter.mp he0).2 (by rw [h]; exact Sym2.mk_isDiag_iff.mpr rfl)
                simp only [E, nonDiagPairs, Finset.mem_filter, Finset.mem_univ, true_and,
                  Sym2.map_pair_eq, Sym2.mk_isDiag_iff]
                exact fun h => hne (hinj h)
            have hcard_img : ((nonDiagPairs m).image (Sym2.map g)).card = m.choose 2 := by
              rw [Finset.card_image_of_injective _ (Sym2.map.injective hinj), card_nonDiagPairs]
            rw [← Finset.sum_filter, sum_bernW_disjoint hsub p, hcard_img]
    rw [hswap, Finset.sum_const, nsmul_eq_mul]
    have hcnt : (((Finset.univ : Finset (Fin m → Fin M)).filter Function.Injective).card : ℝ) ≤
        (M : ℝ) ^ m := by
      have hle := Finset.card_filter_le (Finset.univ : Finset (Fin m → Fin M)) Function.Injective
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hle
      exact_mod_cast hle
    have h1mp_le : 1 - p ≤ Real.exp (-p) := by
      have := Real.add_one_le_exp (-p)
      linarith
    have h1mp_pow : (1 - p) ^ (m.choose 2) ≤ Real.exp (-((m.choose 2 : ℝ) * p)) := by
      calc (1 - p) ^ (m.choose 2) ≤ (Real.exp (-p)) ^ (m.choose 2) :=
            pow_le_pow_left₀ (by linarith) h1mp_le _
        _ = Real.exp ((m.choose 2 : ℕ) * (-p)) := (Real.exp_nat_mul (-p) (m.choose 2)).symm
        _ = Real.exp (-((m.choose 2 : ℝ) * p)) := by ring_nf
    have hMm_eq : (M : ℝ) ^ m = Real.exp ((3 * m : ℝ) * Real.log (m : ℝ)) := by
      have hM_cast : (M : ℝ) = (m : ℝ) ^ 3 := by simp [hM_def]
      rw [hM_cast, ← pow_mul]
      have := (Real.exp_nat_mul (Real.log (m : ℝ)) (3 * m)).symm
      rw [Real.exp_log hm_pos] at this
      rw [this]
      push_cast; ring_nf
    have hchoose_p : (m.choose 2 : ℝ) * p = 4 * ((m : ℝ) - 1) * Real.log (m : ℝ) := by
      have h2c : (2 : ℝ) * (m.choose 2 : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
        have hnat : 2 * m.choose 2 = m * (m - 1) := by
          simpa [card_nonDiagPairs] using two_mul_card_nonDiagPairs m
        have h1 : (1 : ℕ) ≤ m := by omega
        have : ((2 * m.choose 2 : ℕ) : ℝ) = ((m * (m - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h1] at this
        simpa using this
      unfold p
      have hne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
      field_simp [hne]
      linarith
    have hexp_le : (M : ℝ) ^ m * Real.exp (-((m.choose 2 : ℝ) * p)) ≤ (m : ℝ)⁻¹ := by
      rw [hMm_eq, ← Real.exp_add, hchoose_p]
      have harg : (3 * (m : ℝ)) * Real.log (m : ℝ) + -(4 * ((m : ℝ) - 1) * Real.log (m : ℝ)) ≤
          -Real.log (m : ℝ) := by
        have hm8r : (8 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge8
        nlinarith
      calc Real.exp ((3 * (m : ℝ)) * Real.log (m : ℝ) + -(4 * ((m : ℝ) - 1) * Real.log (m : ℝ)))
          ≤ Real.exp (-Real.log (m : ℝ)) := Real.exp_le_exp.mpr harg
        _ = (Real.exp (Real.log (m : ℝ)))⁻¹ := Real.exp_neg _
        _ = (m : ℝ)⁻¹ := by rw [Real.exp_log hm_pos]
    have hinv_lt : (m : ℝ)⁻¹ < (1 : ℝ) / 2 := by
      rw [inv_eq_one_div, div_lt_div_iff₀ hm_pos (by norm_num : (0 : ℝ) < 2)]
      have : (8 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge8
      linarith
    calc (((Finset.univ : Finset (Fin m → Fin M)).filter Function.Injective).card : ℝ) *
            (1 - p) ^ (m.choose 2)
        ≤ (M : ℝ) ^ m * Real.exp (-((m.choose 2 : ℝ) * p)) :=
          mul_le_mul hcnt h1mp_pow (pow_nonneg (by linarith) _) (by positivity)
      _ ≤ (m : ℝ)⁻¹ := hexp_le
      _ < (1 : ℝ) / 2 := hinv_lt
  -- Combine expectations and extract a witness graph C = graphOfEdges S
  have hsum_lt : ∑ S ∈ E.powerset, bernW E p S *
      (((redCopies S).card : ℝ) + ((blueCopies S).card : ℝ)) < 1 := by
    have hsplit : ∑ S ∈ E.powerset, bernW E p S *
        (((redCopies S).card : ℝ) + ((blueCopies S).card : ℝ)) =
        (∑ S ∈ E.powerset, bernW E p S * ((redCopies S).card : ℝ)) +
        (∑ S ∈ E.powerset, bernW E p S * ((blueCopies S).card : ℝ)) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
    linarith
  obtain ⟨S, hS_mem, hS_lt⟩ := exists_lt_of_sum_bernW_lt hp0 hp1
    (fun S => ((redCopies S).card : ℝ) + ((blueCopies S).card : ℝ)) 1 hsum_lt
  have hS_sub : S ⊆ E := Finset.mem_powerset.mp hS_mem
  have hred0 : (redCopies S).card = 0 := by
    by_contra hne
    have h1 : (1 : ℝ) ≤ ((redCopies S).card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hne
    have h2 : (0 : ℝ) ≤ ((blueCopies S).card : ℝ) := Nat.cast_nonneg _
    linarith
  have hblue0 : (blueCopies S).card = 0 := by
    by_contra hne
    have h1 : (1 : ℝ) ≤ ((blueCopies S).card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hne
    have h2 : (0 : ℝ) ≤ ((redCopies S).card : ℝ) := Nat.cast_nonneg _
    linarith
  let C : SimpleGraph (Fin M) := graphOfEdges S
  have hno_G : ¬ G.IsContained C := by
    rintro ⟨φ⟩
    have hmem : (fun x => φ x) ∈ redCopies S := by
      simp only [redCopies, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨φ.injective, ?_⟩
      intro e he
      rcases Finset.mem_image.mp he with ⟨e0, he0, rfl⟩
      induction e0 using Sym2.ind with
      | _ u v =>
        rw [SimpleGraph.mem_edgeFinset] at he0
        exact (φ.toHom.map_rel he0).2
    have hpos : 0 < (redCopies S).card := Finset.card_pos.mpr ⟨_, hmem⟩
    omega
  have hno_Km : ¬ (⊤ : SimpleGraph (Fin m)).IsContained Cᶜ := by
    rintro ⟨ψ⟩
    have hmem : (fun x => ψ x) ∈ blueCopies S := by
      simp only [blueCopies, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨ψ.injective, ?_⟩
      rw [Finset.disjoint_left]
      intro e he heS
      rcases Finset.mem_image.mp he with ⟨e0, he0, rfl⟩
      induction e0 using Sym2.ind with
      | _ u v =>
        have hne : u ≠ v := by
          intro h; exact (Finset.mem_filter.mp he0).2 (by rw [h]; exact Sym2.mk_isDiag_iff.mpr rfl)
        have hadj := ψ.toHom.map_rel hne
        rw [compl_adj] at hadj
        exact hadj.2 ⟨ψ.injective.ne hne, heS⟩
    have hpos : 0 < (blueCopies S).card := Finset.card_pos.mpr ⟨_, hmem⟩
    omega
  have hram_gt : M < graphRamsey G (⊤ : SimpleGraph (Fin m)) :=
    lt_graphRamsey_of_exists G (⊤ : SimpleGraph (Fin m)) M ⟨C, hno_G, hno_Km⟩
  have hdeg_top : ∀ v : Fin m, 0 < (⊤ : SimpleGraph (Fin m)).degree v := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_pos]
    let w : Fin m := ⟨(v.val + 1) % m, Nat.mod_lt _ (by omega)⟩
    refine ⟨w, (SimpleGraph.mem_neighborFinset _ _ _).mpr ?_⟩
    intro heq
    have hval : v.val = (v.val + 1) % m := congrArg Fin.val heq
    have hv := v.isLt
    by_cases hlt : v.val + 1 < m
    · rw [Nat.mod_eq_of_lt hlt] at hval; omega
    · have : v.val + 1 = m := by omega
      rw [this, Nat.mod_self] at hval; omega
  have hbound := hc_bound m (⊤ : SimpleGraph (Fin m)) hdeg_top
  have hedge_le : ((⊤ : SimpleGraph (Fin m)).edgeSet.ncard : ℝ) ≤ (m : ℝ) ^ 2 := by
    have hnc : (⊤ : SimpleGraph (Fin m)).edgeSet.ncard = m.choose 2 := by
      rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset,
        SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
      simp
    have hle : m.choose 2 ≤ m ^ 2 := by
      have h2 := two_mul_card_nonDiagPairs m
      rw [card_nonDiagPairs] at h2
      nlinarith [Nat.sub_le m 1]
    rw [hnc]
    exact_mod_cast hle
  have hM_lt : (m : ℝ) ^ 3 < c * (m : ℝ) ^ 2 := by
    have h1 : ((m ^ 3 : ℕ) : ℝ) < (graphRamsey G (⊤ : SimpleGraph (Fin m)) : ℝ) := by
      rw [← hM_def]; exact_mod_cast hram_gt
    have h2 : c * ((⊤ : SimpleGraph (Fin m)).edgeSet.ncard : ℝ) ≤ c * (m : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left hedge_le (le_of_lt hc_pos)
    push_cast at h1
    linarith
  have hm_lt_c : (m : ℝ) < c := by
    nlinarith [sq_pos_of_pos hm_pos]
  have ht_le_m : (t : ℝ) ≤ (m : ℝ) := by
    have : t ≤ m := by rw [hm_def]; exact Nat.le_self_pow (by norm_num) t
    exact_mod_cast this
  linarith

end Lemma2

section Lemma3

/-- The set of `ℓ` cycle edges generated by a tuple `f : Fin ℓ → Fin M`. -/
def cycleEdges {M ℓ : ℕ} (hℓ : 0 < ℓ) (f : Fin ℓ → Fin M) : Finset (Sym2 (Fin M)) :=
  Finset.univ.image (fun i : Fin ℓ => s(f i, f ⟨(i.val + 1) % ℓ, Nat.mod_lt _ hℓ⟩))

private lemma cycleEdges_props {M ℓ : ℕ} (hℓ : 3 ≤ ℓ) (f : Fin ℓ → Fin M)
    (hf : Function.Injective f) :
    cycleEdges (by omega) f ⊆ nonDiagPairs M ∧ (cycleEdges (by omega) f).card = ℓ := by
  have hℓ0 : 0 < ℓ := by omega
  constructor
  · intro e he
    rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
    simp only [nonDiagPairs, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mk_isDiag_iff]
    intro heq
    have hi := hf heq
    have hval : i.val = (i.val + 1) % ℓ := congrArg Fin.val hi
    have hlt := i.isLt
    by_cases hlast : i.val + 1 < ℓ
    · rw [Nat.mod_eq_of_lt hlast] at hval; omega
    · have : i.val + 1 = ℓ := by omega
      rw [this, Nat.mod_self] at hval; omega
  · unfold cycleEdges
    rw [Finset.card_image_of_injective]
    · simp
    · intro i j hij
      rcases Sym2.eq_iff.mp hij with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact hf h1
      · exfalso
        have hi : i.val = (j.val + 1) % ℓ := congrArg Fin.val (hf h1)
        have hj : (i.val + 1) % ℓ = j.val := congrArg Fin.val (hf h2)
        have hi_lt := i.isLt
        have hj_lt := j.isLt
        by_cases h1lt : i.val + 1 < ℓ <;> by_cases h2lt : j.val + 1 < ℓ
        · rw [Nat.mod_eq_of_lt h2lt] at hi
          rw [Nat.mod_eq_of_lt h1lt] at hj
          omega
        · have hj_eq : j.val + 1 = ℓ := by omega
          rw [hj_eq, Nat.mod_self] at hi
          rw [Nat.mod_eq_of_lt h1lt] at hj
          omega
        · have hi_eq : i.val + 1 = ℓ := by omega
          rw [hi_eq, Nat.mod_self] at hj
          rw [Nat.mod_eq_of_lt h2lt] at hi
          omega
        · have hi_eq : i.val + 1 = ℓ := by omega
          have hj_eq : j.val + 1 = ℓ := by omega
          rw [hj_eq, Nat.mod_self] at hi
          rw [hi_eq, Nat.mod_self] at hj
          omega

/-- Every cycle of length `ℓ` in `graphOfEdges S` yields an injective `ℓ`-tuple whose
`cycleEdges` lie in `S`. -/
private lemma cycle_gives_tuple {M : ℕ} {S : Finset (Sym2 (Fin M))}
    {u : Fin M} {c : (graphOfEdges S).Walk u u} (hc : c.IsCycle) :
    ∃ f : Fin c.length → Fin M,
      Function.Injective f ∧ cycleEdges (by have := hc.three_le_length; omega) f ⊆ S := by
  have hℓ3 : 3 ≤ c.length := hc.three_le_length
  have hℓ0 : 0 < c.length := by omega
  let f : Fin c.length → Fin M := fun i => c.getVert i.val
  refine ⟨f, ?_, ?_⟩
  · -- Injectivity from `c.support.tail.Nodup`
    have hnodup : c.support.tail.Nodup := hc.support_nodup
    have hlen : c.support.length = c.length + 1 := SimpleGraph.Walk.length_support c
    have htail_len : c.support.tail.length = c.length := by
      rw [List.length_tail, hlen]; omega
    intro i j hij
    -- Map `i : Fin c.length` to index `(if i = 0 then c.length - 1 else i - 1)` in `c.support.tail`
    have hget : ∀ k : Fin c.length,
        c.support.tail[if k.val = 0 then c.length - 1 else k.val - 1]'(by
          rw [htail_len]; split_ifs <;> omega) = f k := by
      intro k
      rw [List.getElem_tail]
      by_cases hk0 : k.val = 0
      · simp only [hk0, ↓reduceIte]
        have hidx : c.length - 1 + 1 = c.length := by omega
        simp only [hidx]
        rw [← SimpleGraph.Walk.getVert_eq_support_getElem c (le_refl _)]
        simp only [f, hk0, SimpleGraph.Walk.getVert_zero, SimpleGraph.Walk.getVert_length]
      · simp only [hk0, ↓reduceIte]
        have hidx : k.val - 1 + 1 = k.val := by omega
        simp only [hidx]
        exact (SimpleGraph.Walk.getVert_eq_support_getElem c (le_of_lt k.isLt)).symm
    have h1 := hget i
    have h2 := hget j
    have heq_elem : c.support.tail[if i.val = 0 then c.length - 1 else i.val - 1]'(by
          rw [htail_len]; split_ifs <;> omega) =
        c.support.tail[if j.val = 0 then c.length - 1 else j.val - 1]'(by
          rw [htail_len]; split_ifs <;> omega) := by
      rw [h1, h2, hij]
    have hidx_eq := (List.Nodup.getElem_inj_iff hnodup).mp heq_elem
    apply Fin.ext
    have hi := i.isLt
    have hj := j.isLt
    split_ifs at hidx_eq with hi0 hj0 hj0 <;> omega
  · intro e he
    rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
    have hadj : (graphOfEdges S).Adj (c.getVert i.val) (c.getVert (i.val + 1)) :=
      c.adj_getVert_succ i.isLt
    have hnext : f ⟨(i.val + 1) % c.length, Nat.mod_lt _ hℓ0⟩ = c.getVert (i.val + 1) := by
      dsimp only [f]
      by_cases hlt : i.val + 1 < c.length
      · rw [Nat.mod_eq_of_lt hlt]
      · have heq : i.val + 1 = c.length := by omega
        rw [heq, Nat.mod_self, SimpleGraph.Walk.getVert_zero, SimpleGraph.Walk.getVert_length]
    rw [hnext]
    exact hadj.2

/-- Lemma 3 (Erdős 1959): For every `g ≥ 3`, there exists a finite graph `G₀` on `M ≥ 1` vertices
with `|E(G₀)| ≥ 4 M` and girth strictly greater than `g`. -/
theorem exists_high_girth_dense_graph (g : ℕ) (hg : 3 ≤ g) :
    ∃ (M : ℕ) (G₀ : SimpleGraph (Fin M)),
      1 ≤ M ∧ 4 * M ≤ G₀.edgeSet.ncard ∧
      ∀ (u : Fin M) (c : G₀.Walk u u), c.IsCycle → g < c.length := by
  classical
  let k : ℕ := 4 * g + 20
  have hk_ge : 32 ≤ k := by omega
  let M : ℕ := k ^ (2 * g)
  have hM_ge1 : 1 ≤ M := Nat.one_le_pow _ _ (by omega)
  have hk_lt_M : k < M := by
    calc k = k ^ 1 := (pow_one k).symm
      _ < k ^ (2 * g) := Nat.pow_lt_pow_right (by omega) (by omega)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  let p : ℝ := (k : ℝ) / (M : ℝ)
  have hp0 : 0 ≤ p := by unfold p; positivity
  have hp1 : p ≤ 1 := by
    unfold p
    rw [div_le_one hM_pos]
    exact_mod_cast le_of_lt hk_lt_M
  let E := nonDiagPairs M
  let shortTuples (ℓ : ℕ) (S : Finset (Sym2 (Fin M))) : Finset (Fin ℓ → Fin M) :=
    if hℓ : 0 < ℓ then
      Finset.univ.filter (fun f => Function.Injective f ∧ cycleEdges hℓ f ⊆ S)
    else ∅
  let Y (S : Finset (Sym2 (Fin M))) : ℕ :=
    ∑ ℓ ∈ Finset.Icc 3 g, (shortTuples ℓ S).card
  -- Compute E[|S|]
  have hE_edges : ∑ S ∈ E.powerset, bernW E p S * (S.card : ℝ) =
      (k : ℝ) * ((M : ℝ) - 1) / 2 := by
    rw [sum_bernW_card]
    have h2E : (2 : ℝ) * (E.card : ℝ) = (M : ℝ) * ((M : ℝ) - 1) := by
      have hnat := two_mul_card_nonDiagPairs M
      have : ((2 * E.card : ℕ) : ℝ) = ((M * (M - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hM_ge1] at this
      simpa using this
    unfold p
    have hne : (M : ℝ) ≠ 0 := ne_of_gt hM_pos
    field_simp [hne]
    linarith
  -- Bound E[Y] ≤ g * k^g
  have hE_cycles : ∑ S ∈ E.powerset, bernW E p S * (Y S : ℝ) ≤ (g : ℝ) * (k : ℝ) ^ g := by
    have hswap : ∑ S ∈ E.powerset, bernW E p S * (Y S : ℝ) =
        ∑ ℓ ∈ Finset.Icc 3 g, ∑ S ∈ E.powerset, bernW E p S * ((shortTuples ℓ S).card : ℝ) := by
      calc ∑ S ∈ E.powerset, bernW E p S * (Y S : ℝ)
          = ∑ S ∈ E.powerset, ∑ ℓ ∈ Finset.Icc 3 g, bernW E p S * ((shortTuples ℓ S).card : ℝ) := by
            refine Finset.sum_congr rfl fun S _ => ?_
            simp only [Y, Nat.cast_sum, Finset.mul_sum]
        _ = ∑ ℓ ∈ Finset.Icc 3 g, ∑ S ∈ E.powerset, bernW E p S * ((shortTuples ℓ S).card : ℝ) :=
            Finset.sum_comm
    rw [hswap]
    have hterm : ∀ ℓ ∈ Finset.Icc 3 g,
        ∑ S ∈ E.powerset, bernW E p S * ((shortTuples ℓ S).card : ℝ) ≤ (k : ℝ) ^ g := by
      intro ℓ hℓ_mem
      have hℓ3 : 3 ≤ ℓ := (Finset.mem_Icc.mp hℓ_mem).1
      have hℓg : ℓ ≤ g := (Finset.mem_Icc.mp hℓ_mem).2
      have hℓ0 : 0 < ℓ := by omega
      have hinner : ∑ S ∈ E.powerset, bernW E p S * ((shortTuples ℓ S).card : ℝ) =
          ∑ f ∈ (Finset.univ : Finset (Fin ℓ → Fin M)).filter Function.Injective, p ^ ℓ := by
        have hcard : ∀ S ∈ E.powerset, ((shortTuples ℓ S).card : ℝ) =
            ∑ f ∈ (Finset.univ : Finset (Fin ℓ → Fin M)).filter Function.Injective,
              if cycleEdges hℓ0 f ⊆ S then (1 : ℝ) else 0 := by
          intro S _
          rw [Finset.sum_boole]
          congr 2
          ext f
          simp [shortTuples, hℓ0]
        calc ∑ S ∈ E.powerset, bernW E p S * ((shortTuples ℓ S).card : ℝ)
            = ∑ S ∈ E.powerset,
                ∑ f ∈ (Finset.univ : Finset (Fin ℓ → Fin M)).filter Function.Injective,
                  if cycleEdges hℓ0 f ⊆ S then bernW E p S else 0 := by
              refine Finset.sum_congr rfl fun S hS => ?_
              rw [hcard S hS, Finset.mul_sum]
              refine Finset.sum_congr rfl fun f _ => by split_ifs <;> ring
          _ = ∑ f ∈ (Finset.univ : Finset (Fin ℓ → Fin M)).filter Function.Injective,
                ∑ S ∈ E.powerset, if cycleEdges hℓ0 f ⊆ S then bernW E p S else 0 :=
              Finset.sum_comm
          _ = ∑ f ∈ (Finset.univ : Finset (Fin ℓ → Fin M)).filter Function.Injective, p ^ ℓ := by
              refine Finset.sum_congr rfl fun f hf => ?_
              have hinj := (Finset.mem_filter.mp hf).2
              have hprops := cycleEdges_props hℓ3 f hinj
              rw [← Finset.sum_filter, sum_bernW_subset hprops.1 p, hprops.2]
      rw [hinner, Finset.sum_const, nsmul_eq_mul]
      have hcnt : (((Finset.univ : Finset (Fin ℓ → Fin M)).filter Function.Injective).card : ℝ) ≤
          (M : ℝ) ^ ℓ := by
        have hle := Finset.card_filter_le (Finset.univ : Finset (Fin ℓ → Fin M)) Function.Injective
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hle
        exact_mod_cast hle
      calc (((Finset.univ : Finset (Fin ℓ → Fin M)).filter Function.Injective).card : ℝ) * p ^ ℓ
          ≤ (M : ℝ) ^ ℓ * p ^ ℓ := mul_le_mul_of_nonneg_right hcnt (by positivity)
        _ = (k : ℝ) ^ ℓ := by
            unfold p
            rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero _ (ne_of_gt hM_pos))]
        _ ≤ (k : ℝ) ^ g := by
            have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
            exact pow_le_pow_right₀ hk1 hℓg
    calc ∑ ℓ ∈ Finset.Icc 3 g, ∑ S ∈ E.powerset, bernW E p S * ((shortTuples ℓ S).card : ℝ)
        ≤ ∑ _ℓ ∈ Finset.Icc 3 g, (k : ℝ) ^ g := Finset.sum_le_sum hterm
      _ = ((Finset.Icc 3 g).card : ℝ) * (k : ℝ) ^ g := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (g : ℝ) * (k : ℝ) ^ g := by
          have hcard_le : (Finset.Icc 3 g).card ≤ g := by
            rw [Nat.card_Icc]; omega
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (by positivity)
  -- Show E[|S| - Y(S)] ≥ 4 M
  have hge_exp : (4 * M : ℝ) ≤ ∑ S ∈ E.powerset, bernW E p S * ((S.card : ℝ) - (Y S : ℝ)) := by
    have hsplit : ∑ S ∈ E.powerset, bernW E p S * ((S.card : ℝ) - (Y S : ℝ)) =
        (∑ S ∈ E.powerset, bernW E p S * (S.card : ℝ)) -
        (∑ S ∈ E.powerset, bernW E p S * (Y S : ℝ)) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [hsplit, hE_edges]
    have hkg_le : (g : ℝ) * (k : ℝ) ^ g ≤ (M : ℝ) := by
      have hnat : g * k ^ g ≤ M := by
        have h1 : g ≤ k ^ g := by
          calc g ≤ k := by omega
            _ = k ^ 1 := (pow_one k).symm
            _ ≤ k ^ g := Nat.pow_le_pow_right (by omega) (by omega)
        calc g * k ^ g ≤ k ^ g * k ^ g := Nat.mul_le_mul_right _ h1
          _ = k ^ (g + g) := (pow_add k g g).symm
          _ = M := by simp [M, two_mul]
      exact_mod_cast hnat
    have hk_le_M : (k : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_of_lt hk_lt_M
    have hk32 : (32 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge
    nlinarith
  obtain ⟨S, hS_mem, hS_ge⟩ := exists_ge_of_sum_bernW_ge hp0 hp1
    (fun S => (S.card : ℝ) - (Y S : ℝ)) (4 * M : ℝ) hge_exp
  have hS_sub : S ⊆ E := Finset.mem_powerset.mp hS_mem
  have hS_nat : 4 * M + Y S ≤ S.card := by
    have : ((4 * M + Y S : ℕ) : ℝ) ≤ (S.card : ℝ) := by
      push_cast; linarith
    exact_mod_cast this
  -- Delete one edge `s(f 0, f 1)` per short-cycle tuple in S
  let T : Finset (Sym2 (Fin M)) :=
    (Finset.Icc 3 g).biUnion (fun ℓ =>
      if hℓ : 3 ≤ ℓ then
        (shortTuples ℓ S).image (fun f => s(f ⟨0, by omega⟩, f ⟨1, by omega⟩))
      else ∅)
  have hT_sub : T ⊆ S := by
    intro e he
    rcases Finset.mem_biUnion.mp he with ⟨ℓ, hℓ_mem, he_img⟩
    have hℓ3 : 3 ≤ ℓ := (Finset.mem_Icc.mp hℓ_mem).1
    have hℓ0 : 0 < ℓ := by omega
    simp only [hℓ3, ↓reduceDIte] at he_img
    rcases Finset.mem_image.mp he_img with ⟨f, hf, rfl⟩
    simp only [shortTuples, hℓ0, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and] at hf
    have hmem_ce : s(f ⟨0, by omega⟩, f ⟨1, by omega⟩) ∈ cycleEdges hℓ0 f := by
      unfold cycleEdges
      rw [Finset.mem_image]
      refine ⟨⟨0, hℓ0⟩, Finset.mem_univ _, ?_⟩
      have hmod : (0 + 1) % ℓ = 1 := Nat.mod_eq_of_lt (by omega)
      simp [hmod]
    exact hf.2 hmem_ce
  have hT_card : T.card ≤ Y S := by
    calc T.card ≤ ∑ ℓ ∈ Finset.Icc 3 g,
          (if hℓ : 3 ≤ ℓ then
            ((shortTuples ℓ S).image (fun f => s(f ⟨0, by omega⟩, f ⟨1, by omega⟩))).card
           else 0) := by
          refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun ℓ _ => ?_)
          split_ifs <;> simp
      _ ≤ ∑ ℓ ∈ Finset.Icc 3 g, (shortTuples ℓ S).card := by
          refine Finset.sum_le_sum fun ℓ _ => ?_
          split_ifs
          · exact Finset.card_image_le
          · exact Nat.zero_le _
  let S' : Finset (Sym2 (Fin M)) := S \ T
  have hS'_sub : S' ⊆ E := Finset.sdiff_subset.trans hS_sub
  let G₀ : SimpleGraph (Fin M) := graphOfEdges S'
  refine ⟨M, G₀, hM_ge1, ?_, ?_⟩
  · rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset, edgeFinset_graphOfEdges hS'_sub]
    have hcard_sdiff : S'.card + T.card = S.card := Finset.card_sdiff_add_card_eq_card hT_sub
    omega
  · intro u c hc
    by_contra hle
    push_neg at hle
    have hℓ3 : 3 ≤ c.length := hc.three_le_length
    have hℓ0 : 0 < c.length := by omega
    obtain ⟨f, hf_inj, hf_sub⟩ := cycle_gives_tuple hc
    have hf_sub_S : cycleEdges hℓ0 f ⊆ S := hf_sub.trans Finset.sdiff_subset
    have hf_mem : f ∈ shortTuples c.length S := by
      simp only [shortTuples, hℓ0, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hf_inj, hf_sub_S⟩
    have he_in_T : s(f ⟨0, by omega⟩, f ⟨1, by omega⟩) ∈ T := by
      rw [Finset.mem_biUnion]
      refine ⟨c.length, Finset.mem_Icc.mpr ⟨hℓ3, hle⟩, ?_⟩
      simp only [hℓ3, ↓reduceDIte, Finset.mem_image]
      exact ⟨f, hf_mem, rfl⟩
    have he_in_S' : s(f ⟨0, by omega⟩, f ⟨1, by omega⟩) ∈ S' := by
      apply hf_sub
      unfold cycleEdges
      rw [Finset.mem_image]
      refine ⟨⟨0, hℓ0⟩, Finset.mem_univ _, ?_⟩
      have hmod : (0 + 1) % c.length = 1 := Nat.mod_eq_of_lt (by omega)
      simp [hmod]
    exact (Finset.mem_sdiff.mp he_in_S').2 he_in_T

end Lemma3

end Erdos79
