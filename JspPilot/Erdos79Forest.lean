/-
Lemma 1 for JSP-000096 (Erdős #79):
- Basic Ramsey monotonicity, isomorphism invariance, and finite Ramsey existence.
- Chvátal (1977): every finite acyclic graph (forest) is Ramsey size linear.
-/
import JspPilot.RamseyDefs
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith

open SimpleGraph

namespace Erdos79

/-- Finite Ramsey existence for complete graphs: `R(a, b) ≤ 2^(a + b)` (classic induction). -/
lemma ramsey_complete_exists :
    ∀ k : ℕ, ∀ a b : ℕ, a + b = k →
      ∃ R : ℕ, ∀ C : SimpleGraph (Fin R),
        (⊤ : SimpleGraph (Fin a)).IsContained C ∨ (⊤ : SimpleGraph (Fin b)).IsContained Cᶜ := by
  intro k
  induction k with
  | zero =>
    intro a b hab
    have ha : a = 0 := by omega
    subst ha
    refine ⟨0, fun C => Or.inl ?_⟩
    exact IsContained.of_isEmpty
  | succ k ih =>
    intro a b hab
    by_cases ha0 : a = 0
    · subst ha0; exact ⟨0, fun _ => Or.inl IsContained.of_isEmpty⟩
    by_cases hb0 : b = 0
    · subst hb0; exact ⟨0, fun _ => Or.inr IsContained.of_isEmpty⟩
    obtain ⟨R₁, hR₁⟩ := ih (a - 1) b (by omega)
    obtain ⟨R₂, hR₂⟩ := ih a (b - 1) (by omega)
    refine ⟨R₁ + R₂ + 1, fun C => ?_⟩
    classical
    let x : Fin (R₁ + R₂ + 1) := ⟨0, by omega⟩
    let red : Finset (Fin (R₁ + R₂ + 1)) := Finset.univ.filter (fun y => C.Adj x y)
    let blue : Finset (Fin (R₁ + R₂ + 1)) := Finset.univ.filter (fun y => y ≠ x ∧ ¬ C.Adj x y)
    have hcard : red.card + blue.card = R₁ + R₂ := by
      have hdisj : Disjoint red blue := by
        rw [Finset.disjoint_left]
        intro y hy1 hy2
        simp only [red, blue, Finset.mem_filter, Finset.mem_univ, true_and] at hy1 hy2
        exact hy2.2 hy1
      have hunion : red ∪ blue = Finset.univ.erase x := by
        ext y
        simp only [red, blue, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_erase]
        constructor
        · rintro (h | ⟨hne, _⟩)
          · exact ⟨C.ne_of_adj h |>.symm, trivial⟩
          · exact ⟨hne, trivial⟩
        · rintro ⟨hne, _⟩
          by_cases h : C.Adj x y
          · exact Or.inl h
          · exact Or.inr ⟨hne, h⟩
      have hsum := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_fin] at hsum
      omega
    by_cases hred : R₁ ≤ red.card
    · have e : Fin R₁ ↪ red :=
        (Fin.castLEEmb hred).trans (Fintype.equivFinOfCardEq (Fintype.card_coe red)).symm.toEmbedding
      let f : Fin R₁ ↪ Fin (R₁ + R₂ + 1) := e.trans (Function.Embedding.subtype _)
      rcases hR₁ (C.comap f) with h1 | h2
      · obtain ⟨g⟩ := h1
        left
        have ha1 : a - 1 + 1 = a := by omega
        let emb : Fin a ↪ Fin (R₁ + R₂ + 1) :=
          { toFun := fun i => if h : i.val < a - 1 then f (g ⟨i.val, h⟩) else x
            inj' := by
              intro i j hij
              dsimp only at hij
              split_ifs at hij with hi hj hj
              · have := g.injective (f.injective hij)
                exact Fin.ext (by simpa [Fin.ext_iff] using this)
              · exfalso
                have hmem : f (g ⟨i.val, hi⟩) ∈ red := (e (g ⟨i.val, hi⟩)).2
                simp only [red, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
                exact C.ne_of_adj hmem hij.symm
              · exfalso
                have hmem : f (g ⟨j.val, hj⟩) ∈ red := (e (g ⟨j.val, hj⟩)).2
                simp only [red, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
                exact C.ne_of_adj hmem hij
              · exact Fin.ext (by omega) }
        refine ⟨⟨⟨emb, ?_⟩, emb.injective⟩⟩
        intro u v huv
        dsimp only [emb, Function.Embedding.coeFn_mk]
        split_ifs with hu hv hv
        · have hne : (⟨u.val, hu⟩ : Fin (a - 1)) ≠ ⟨v.val, hv⟩ := fun h =>
            huv (Fin.ext (by simpa [Fin.ext_iff] using h))
          exact g.toHom.map_rel hne
        · have hmem : f (g ⟨u.val, hu⟩) ∈ red := (e (g ⟨u.val, hu⟩)).2
          simp only [red, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
          exact C.symm hmem
        · have hmem : f (g ⟨v.val, hv⟩) ∈ red := (e (g ⟨v.val, hv⟩)).2
          simp only [red, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
          exact hmem
        · exfalso; exact huv (Fin.ext (by omega))
      · obtain ⟨g⟩ := h2
        right
        refine ⟨⟨⟨f.toFun ∘ g, ?_⟩, f.injective.comp g.injective⟩⟩
        intro u v huv
        have h := g.toHom.map_rel huv
        simp only [compl_adj, comap_adj] at h ⊢
        exact ⟨fun heq => h.1 (f.injective heq), h.2⟩
    · have hblue : R₂ ≤ blue.card := by omega
      have e : Fin R₂ ↪ blue :=
        (Fin.castLEEmb hblue).trans (Fintype.equivFinOfCardEq (Fintype.card_coe blue)).symm.toEmbedding
      let f : Fin R₂ ↪ Fin (R₁ + R₂ + 1) := e.trans (Function.Embedding.subtype _)
      rcases hR₂ (C.comap f) with h1 | h2
      · obtain ⟨g⟩ := h1
        left
        refine ⟨⟨⟨f.toFun ∘ g, ?_⟩, f.injective.comp g.injective⟩⟩
        intro u v huv
        exact g.toHom.map_rel huv
      · obtain ⟨g⟩ := h2
        right
        let emb : Fin b ↪ Fin (R₁ + R₂ + 1) :=
          { toFun := fun i => if h : i.val < b - 1 then f (g ⟨i.val, h⟩) else x
            inj' := by
              intro i j hij
              dsimp only at hij
              split_ifs at hij with hi hj hj
              · have := g.injective (f.injective hij)
                exact Fin.ext (by simpa [Fin.ext_iff] using this)
              · exfalso
                have hmem : f (g ⟨i.val, hi⟩) ∈ blue := (e (g ⟨i.val, hi⟩)).2
                simp only [blue, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
                exact hmem.1 hij
              · exfalso
                have hmem : f (g ⟨j.val, hj⟩) ∈ blue := (e (g ⟨j.val, hj⟩)).2
                simp only [blue, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
                exact hmem.1 hij.symm
              · exact Fin.ext (by omega) }
        refine ⟨⟨⟨emb, ?_⟩, emb.injective⟩⟩
        intro u v huv
        dsimp only [emb, Function.Embedding.coeFn_mk]
        split_ifs with hu hv hv
        · have hne : (⟨u.val, hu⟩ : Fin (b - 1)) ≠ ⟨v.val, hv⟩ := fun h =>
            huv (Fin.ext (by simpa [Fin.ext_iff] using h))
          have h := g.toHom.map_rel hne
          simp only [compl_adj, comap_adj] at h ⊢
          exact ⟨fun heq => h.1 (f.injective heq), h.2⟩
        · have hmem : f (g ⟨u.val, hu⟩) ∈ blue := (e (g ⟨u.val, hu⟩)).2
          simp only [blue, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
          rw [compl_adj]
          exact ⟨hmem.1, fun h => hmem.2 (C.symm h)⟩
        · have hmem : f (g ⟨v.val, hv⟩) ∈ blue := (e (g ⟨v.val, hv⟩)).2
          simp only [blue, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
          rw [compl_adj]
          exact ⟨hmem.1.symm, hmem.2⟩
        · exfalso; exact huv (Fin.ext (by omega))

lemma ramsey_set_nonempty {α β : Type*} [Fintype α] [Fintype β]
    (G : SimpleGraph α) (H : SimpleGraph β) :
    { n : ℕ | ∀ (C : SimpleGraph (Fin n)), G.IsContained C ∨ H.IsContained Cᶜ }.Nonempty := by
  obtain ⟨R, hR⟩ := ramsey_complete_exists (Fintype.card α + Fintype.card β)
    (Fintype.card α) (Fintype.card β) rfl
  refine ⟨R, fun C => ?_⟩
  have hG : G.IsContained (⊤ : SimpleGraph (Fin (Fintype.card α))) := by
    let e := Fintype.equivFin α
    exact ⟨⟨⟨e, fun {u v} huv => e.injective.ne (G.ne_of_adj huv)⟩, e.injective⟩⟩
  have hH : H.IsContained (⊤ : SimpleGraph (Fin (Fintype.card β))) := by
    let e := Fintype.equivFin β
    exact ⟨⟨⟨e, fun {u v} huv => e.injective.ne (H.ne_of_adj huv)⟩, e.injective⟩⟩
  rcases hR C with h1 | h2
  · exact Or.inl (hG.trans h1)
  · exact Or.inr (hH.trans h2)

lemma graphRamsey_le_of_forall {α β : Type*} [Fintype α] [Fintype β]
    (G : SimpleGraph α) (H : SimpleGraph β) (M : ℕ)
    (hM : ∀ C : SimpleGraph (Fin M), G.IsContained C ∨ H.IsContained Cᶜ) :
    graphRamsey G H ≤ M :=
  Nat.sInf_le hM

lemma lt_graphRamsey_of_exists {α β : Type*} [Fintype α] [Fintype β]
    (G : SimpleGraph α) (H : SimpleGraph β) (M : ℕ)
    (hM : ∃ C : SimpleGraph (Fin M), ¬ G.IsContained C ∧ ¬ H.IsContained Cᶜ) :
    M < graphRamsey G H := by
  by_contra hle
  push_neg at hle
  have hmem := Nat.sInf_mem (ramsey_set_nonempty G H)
  rcases hM with ⟨C, hG, hH⟩
  let f : Fin (graphRamsey G H) ↪ Fin M := Fin.castLEEmb hle
  rcases hmem (C.comap f) with h1 | h2
  · obtain ⟨g⟩ := h1
    exact hG ⟨⟨⟨f.toFun ∘ g, fun huv => g.toHom.map_rel huv⟩, f.injective.comp g.injective⟩⟩
  · obtain ⟨g⟩ := h2
    refine hH ⟨⟨⟨f.toFun ∘ g, ?_⟩, f.injective.comp g.injective⟩⟩
    intro u v huv
    have h := g.toHom.map_rel huv
    simp only [compl_adj, comap_adj] at h ⊢
    exact ⟨fun heq => h.1 (f.injective heq), h.2⟩

lemma isRamseySizeLinear_of_iso {α β : Type*} [Fintype α] [Fintype β]
    {G : SimpleGraph α} {G' : SimpleGraph β} (e : G ≃g G')
    (h : G.IsRamseySizeLinear) : G'.IsRamseySizeLinear := by
  rcases h with ⟨c, hc, hbound⟩
  refine ⟨c, hc, fun n H _ hdeg => ?_⟩
  have heq : graphRamsey G' H = graphRamsey G H := by
    unfold graphRamsey
    congr 1; ext m
    simp only [Set.mem_setOf_eq]
    constructor <;> intro hm C
    · exact (hm C).imp ((isContained_congr_left e).mpr) id
    · exact (hm C).imp ((isContained_congr_left e).mp) id
  rw [heq]
  exact hbound n H hdeg

/-- Every nonempty finite acyclic graph has a vertex of degree at most 1. -/
private lemma exists_degree_le_one_of_isAcyclic {α : Type*} [Fintype α] [Nonempty α]
    (F : SimpleGraph α) [DecidableRel F.Adj] (hF : F.IsAcyclic) :
    ∃ u : α, F.degree u ≤ 1 := by
  classical
  obtain ⟨v0⟩ := ‹Nonempty α›
  let c := F.connectedComponentMk v0
  have hTree : (F.induce c.supp).IsTree := hF.isTree_connectedComponent c
  by_cases hnt : Nontrivial c.supp
  · obtain ⟨⟨u, hu⟩, hdeg1⟩ := hTree.exists_vert_degree_one_of_nontrivial
    refine ⟨u, ?_⟩
    have hbij : F.degree u = (F.induce c.supp).degree ⟨u, hu⟩ := by
      rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun w hw => ⟨w, ?_⟩) ?_ ?_ ?_
      · rw [mem_neighborFinset] at hw
        exact (ConnectedComponent.eq.mpr hw.reachable.symm).trans hu
      · intro w hw
        rw [mem_neighborFinset] at hw ⊢
        exact hw
      · intro w1 _ w2 _ h; exact congrArg Subtype.val h
      · rintro ⟨w, hw⟩ hmem
        rw [mem_neighborFinset] at hmem
        exact ⟨w, (mem_neighborFinset F u w).mpr hmem, rfl⟩
    omega
  · rw [not_nontrivial_iff_subsingleton] at hnt
    refine ⟨v0, ?_⟩
    have hdeg0 : F.degree v0 = 0 := by
      rw [← card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro w hw
      rw [mem_neighborFinset] at hw
      have h1 : v0 ∈ c.supp := rfl
      have h2 : w ∈ c.supp := ConnectedComponent.eq.mpr hw.reachable.symm
      have heq : (⟨v0, h1⟩ : c.supp) = ⟨w, h2⟩ := Subsingleton.elim _ _
      exact F.ne_of_adj hw (congrArg Subtype.val heq)
    omega

/-- Chvátal (1977) generalized directly to forests: `r(F, K_m) ≤ (t - 1)(m - 1) + 1` for `t, m ≥ 1`. -/
private lemma chvatal_forest :
    ∀ s : ℕ, ∀ {α : Type*} [Fintype α] (F : SimpleGraph α),
      F.IsAcyclic → ∀ m : ℕ, Fintype.card α + m = s → 1 ≤ m →
      ∀ M : ℕ, (Fintype.card α - 1) * (m - 1) + 1 ≤ M →
      ∀ C : SimpleGraph (Fin M),
        F.IsContained C ∨ (⊤ : SimpleGraph (Fin m)).IsContained Cᶜ := by
  intro s
  induction s with
  | zero =>
    intro α _ F _ m hs hm
    omega
  | succ s ih =>
    intro α _ F hF m hs hm M hM C
    classical
    by_cases ht0 : Fintype.card α = 0
    · haveI : IsEmpty α := Fintype.card_eq_zero_iff.mp ht0
      exact Or.inl IsContained.of_isEmpty
    by_cases hm1 : m = 1
    · subst hm1
      right
      have hMpos : 0 < M := by omega
      let emb : Fin 1 ↪ Fin M := ⟨fun _ => ⟨0, hMpos⟩, fun a b _ => Subsingleton.elim a b⟩
      exact ⟨⟨⟨emb, fun {u v} huv => absurd (Subsingleton.elim u v) huv⟩, emb.injective⟩⟩
    have ht_pos : 1 ≤ Fintype.card α := by omega
    have hm2 : 2 ≤ m := by omega
    haveI : Nonempty α := Fintype.card_pos_iff.mp ht_pos
    -- Split on whether every vertex of C has red degree ≥ t - 1
    by_cases hmin : ∀ x : Fin M, Fintype.card α - 1 ≤ C.degree x
    · -- Remove a leaf/isolated vertex u of F and apply IH to (F - u, m)
      obtain ⟨u, hu_deg⟩ := exists_degree_le_one_of_isAcyclic F hF
      let α' := {v : α // v ≠ u}
      let F' : SimpleGraph α' := F.induce {u}ᶜ
      have hcard' : Fintype.card α' = Fintype.card α - 1 := by
        simp [α', Fintype.card_subtype_compl]
      have hF' : F'.IsAcyclic := hF.induce {u}ᶜ
      have hM' : (Fintype.card α' - 1) * (m - 1) + 1 ≤ M := by
        rw [hcard']
        exact le_trans (by gcongr; omega) hM
      rcases ih F' hF' m (by omega) hm M hM' C with hred | hblue
      · obtain ⟨φ⟩ := hred
        left
        -- Find a free vertex y ∈ Fin M outside image(φ) adjacent to φ(w) if u has a neighbor w
        let img : Finset (Fin M) := Finset.univ.image (fun v : α' => φ v)
        have himg_card : img.card = Fintype.card α - 1 := by
          have hinj : Function.Injective (fun v : α' => φ v) := φ.injective
          rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, hcard']
        have hex_y : ∃ y : Fin M, y ∉ img ∧ ∀ w : α', F.Adj u w.1 → C.Adj y (φ w) := by
          by_cases hnbr : ∃ w : α', F.Adj u w.1
          · rcases hnbr with ⟨w0, hw0⟩
            have huniq : ∀ w : α', F.Adj u w.1 → w = w0 := by
              intro w hw
              have hmem1 : w.1 ∈ F.neighborFinset u := (mem_neighborFinset F u w.1).mpr hw
              have hmem0 : w0.1 ∈ F.neighborFinset u := (mem_neighborFinset F u w0.1).mpr hw0
              have hle1 : (F.neighborFinset u).card ≤ 1 := by simpa [card_neighborFinset_eq_degree] using hu_deg
              exact Subtype.ext (Finset.card_le_one_iff.mp hle1 hmem1 hmem0)
            have hdeg_phi : Fintype.card α - 1 ≤ (C.neighborFinset (φ w0)).card := by
              simpa [card_neighborFinset_eq_degree] using hmin (φ w0)
            have hnot_sub : ¬ C.neighborFinset (φ w0) ⊆ img := by
              intro hsub
              have hmem_self : φ w0 ∈ img := Finset.mem_image_of_mem _ (Finset.mem_univ w0)
              have hnot_self : φ w0 ∉ C.neighborFinset (φ w0) := by
                simp [mem_neighborFinset]
              have hsub2 : C.neighborFinset (φ w0) ⊆ img.erase (φ w0) :=
                Finset.subset_erase.mpr ⟨hsub, hnot_self⟩
              have hle := Finset.card_le_card hsub2
              rw [Finset.card_erase_of_mem hmem_self, himg_card] at hle
              have hw_card : 1 ≤ Fintype.card α - 1 := by
                have : 1 ≤ Fintype.card α' := Fintype.card_pos_iff.mpr ⟨w0⟩
                omega
              omega
            rcases Finset.not_subset.mp hnot_sub with ⟨y, hy_nbr, hy_nimg⟩
            refine ⟨y, hy_nimg, fun w hw => ?_⟩
            rw [huniq w hw]
            exact C.symm ((mem_neighborFinset C (φ w0) y).mp hy_nbr)
          · push_neg at hnbr
            have hlt : img.card < (Finset.univ : Finset (Fin M)).card := by
              rw [himg_card, Finset.card_fin]
              have : Fintype.card α - 1 ≤ (Fintype.card α - 1) * (m - 1) :=
                Nat.le_mul_of_pos_right _ (by omega)
              omega
            rcases Finset.exists_mem_notMem_of_card_lt_card hlt with ⟨y, _, hy_nimg⟩
            exact ⟨y, hy_nimg, fun w hw => absurd hw (hnbr w)⟩
        rcases hex_y with ⟨y, hy_nimg, hy_adj⟩
        let f : α → Fin M := fun v => if hv : v = u then y else φ ⟨v, hv⟩
        have hf_inj : Function.Injective f := by
          intro v1 v2 h12
          dsimp only [f] at h12
          split_ifs at h12 with h1 h2 h2
          · exact h1.trans h2.symm
          · exfalso; exact hy_nimg (h12 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))
          · exfalso; exact hy_nimg (h12.symm ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))
          · exact congrArg Subtype.val (φ.injective h12)
        refine ⟨⟨⟨f, ?_⟩, hf_inj⟩⟩
        intro v1 v2 h12
        dsimp only [f]
        split_ifs with h1 h2 h2
        · exfalso; exact F.ne_of_adj h12 (h1.trans h2.symm)
        · exact hy_adj ⟨v2, h2⟩ (by simpa [h1] using h12)
        · exact C.symm (hy_adj ⟨v1, h1⟩ (by simpa [h2] using F.symm h12))
        · exact φ.toHom.map_rel h12
      · exact Or.inr hblue
    · -- Some vertex x has red degree ≤ t - 2, so its blue neighborhood B has size ≥ (t - 1)(m - 2) + 1
      push_neg at hmin
      rcases hmin with ⟨x, hx_deg⟩
      let B : Finset (Fin M) := Finset.univ.filter (fun y => y ≠ x ∧ ¬ C.Adj x y)
      have hB_card : (Fintype.card α - 1) * (m - 2) + 1 ≤ B.card := by
        have hdisj : Disjoint (C.neighborFinset x) B := by
          rw [Finset.disjoint_left]
          intro y hy1 hy2
          rw [mem_neighborFinset] at hy1
          simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hy2
          exact hy2.2 hy1
        have hunion : C.neighborFinset x ∪ B = Finset.univ.erase x := by
          ext y
          simp only [B, Finset.mem_union, mem_neighborFinset, Finset.mem_filter, Finset.mem_univ,
            true_and, Finset.mem_erase]
          constructor
          · rintro (h | ⟨hne, _⟩)
            · exact ⟨(C.ne_of_adj h).symm, trivial⟩
            · exact ⟨hne, trivial⟩
          · rintro ⟨hne, _⟩
            by_cases h : C.Adj x y
            · exact Or.inl h
            · exact Or.inr ⟨hne, h⟩
        have hsum := Finset.card_union_of_disjoint hdisj
        rw [hunion, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_fin,
          card_neighborFinset_eq_degree] at hsum
        have hmul : (Fintype.card α - 1) * (m - 1) = (Fintype.card α - 1) * (m - 2) + (Fintype.card α - 1) := by
          have : m - 1 = (m - 2) + 1 := by omega
          rw [this, mul_add, mul_one]
        omega
      let M' := B.card
      let eB : Fin M' ≃ B := (Fintype.equivFinOfCardEq (Fintype.card_coe B)).symm
      let embB : Fin M' ↪ Fin M := eB.toEmbedding.trans (Function.Embedding.subtype _)
      rcases ih F hF (m - 1) (by omega) (by omega) M' hB_card (C.comap embB) with hred | hblue
      · obtain ⟨φ⟩ := hred
        left
        exact ⟨⟨⟨embB.toFun ∘ φ, fun h => φ.toHom.map_rel h⟩, embB.injective.comp φ.injective⟩⟩
      · obtain ⟨ψ⟩ := hblue
        right
        let embK : Fin m ↪ Fin M :=
          { toFun := fun i => if h : i.val < m - 1 then embB (ψ ⟨i.val, h⟩) else x
            inj' := by
              intro i j hij
              dsimp only at hij
              split_ifs at hij with hi hj hj
              · exact Fin.ext (by simpa [Fin.ext_iff] using ψ.injective (embB.injective hij))
              · exfalso
                have hmB : embB (ψ ⟨i.val, hi⟩) ∈ B := (eB (ψ ⟨i.val, hi⟩)).2
                simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hmB
                exact hmB.1 hij
              · exfalso
                have hmB : embB (ψ ⟨j.val, hj⟩) ∈ B := (eB (ψ ⟨j.val, hj⟩)).2
                simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hmB
                exact hmB.1 hij.symm
              · exact Fin.ext (by omega) }
        refine ⟨⟨⟨embK, ?_⟩, embK.injective⟩⟩
        intro u v huv
        dsimp only [embK, Function.Embedding.coeFn_mk]
        split_ifs with hu hv hv
        · have hne : (⟨u.val, hu⟩ : Fin (m - 1)) ≠ ⟨v.val, hv⟩ := fun h =>
            huv (Fin.ext (by simpa [Fin.ext_iff] using h))
          have h := ψ.toHom.map_rel hne
          simp only [compl_adj, comap_adj] at h ⊢
          exact ⟨fun heq => h.1 (embB.injective heq), h.2⟩
        · have hmB : embB (ψ ⟨u.val, hu⟩) ∈ B := (eB (ψ ⟨u.val, hu⟩)).2
          simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hmB
          rw [compl_adj]
          exact ⟨hmB.1, fun h => hmB.2 (C.symm h)⟩
        · have hmB : embB (ψ ⟨v.val, hv⟩) ∈ B := (eB (ψ ⟨v.val, hv⟩)).2
          simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hmB
          rw [compl_adj]
          exact ⟨hmB.1.symm, hmB.2⟩
        · exfalso; exact huv (Fin.ext (by omega))

/-- Lemma 1: Every finite acyclic graph (forest) is Ramsey size linear. -/
theorem isRamseySizeLinear_of_isAcyclic {α : Type*} [Fintype α]
    (F : SimpleGraph α) (hF : F.IsAcyclic) : F.IsRamseySizeLinear := by
  refine ⟨max 1 (2 * (Fintype.card α : ℝ)), by positivity, fun n H _ hdeg => ?_⟩
  by_cases hn0 : n = 0
  · subst hn0
    have h0 : graphRamsey F H ≤ 0 := graphRamsey_le_of_forall F H 0 fun _ => Or.inr IsContained.of_isEmpty
    have hr0 : graphRamsey F H = 0 := Nat.le_zero.mp h0
    rw [hr0]; simp
  have hn1 : 1 ≤ n := by omega
  have hH_le_K : H.IsContained (⊤ : SimpleGraph (Fin n)) :=
    ⟨⟨⟨id, fun {u v} huv => H.ne_of_adj huv⟩, Function.injective_id⟩⟩
  have hram : graphRamsey F H ≤ (Fintype.card α - 1) * (n - 1) + 1 := by
    refine graphRamsey_le_of_forall F H ((Fintype.card α - 1) * (n - 1) + 1) fun C => ?_
    rcases chvatal_forest (Fintype.card α + n) F hF n rfl hn1 _ le_rfl C with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (hH_le_K.trans h2)
  have hcard_le : n ≤ 2 * H.edgeFinset.card := by
    have hsum : n ≤ ∑ v : Fin n, H.degree v := by
      calc n = ∑ _v : Fin n, 1 := by simp
        _ ≤ ∑ v : Fin n, H.degree v := Finset.sum_le_sum fun v _ => hdeg v
    have htwice := H.sum_degrees_eq_twice_card_edges
    omega
  have he_eq : H.edgeSet.ncard = H.edgeFinset.card := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  have hlin_nat : graphRamsey F H ≤ max 1 (Fintype.card α) * n := by
    calc graphRamsey F H ≤ (Fintype.card α - 1) * (n - 1) + 1 := hram
      _ ≤ max 1 (Fintype.card α) * n := by
        by_cases ht : Fintype.card α = 0
        · simp [ht]; omega
        · have ht1 : 1 ≤ Fintype.card α := by omega
          have hmax : max 1 (Fintype.card α) = Fintype.card α := max_eq_right ht1
          rw [hmax]
          zify [ht1, hn1]
          nlinarith
  have hlin_e : (graphRamsey F H : ℝ) ≤ (max 1 (2 * (Fintype.card α : ℝ))) * (H.edgeSet.ncard : ℝ) := by
    rw [he_eq]
    have h1 : (graphRamsey F H : ℝ) ≤ (max 1 (Fintype.card α) : ℕ) * (n : ℝ) := by exact_mod_cast hlin_nat
    have h2 : (n : ℝ) ≤ 2 * (H.edgeFinset.card : ℝ) := by exact_mod_cast hcard_le
    have h3 : (2 : ℝ) * (max 1 (Fintype.card α) : ℕ) ≤ 2 * max 1 (Fintype.card α : ℝ) := by
      push_cast; linarith
    by_cases ht0 : Fintype.card α = 0
    · have h0 : graphRamsey F H = 0 := by
        haveI : IsEmpty α := Fintype.card_eq_zero_iff.mp ht0
        exact Nat.le_zero.mp (graphRamsey_le_of_forall F H 0 fun _ => Or.inl IsContained.of_isEmpty)
      rw [h0]
      simp only [Nat.cast_zero]
      positivity
    · have ht1 : (1 : ℝ) ≤ (Fintype.card α : ℝ) := by exact_mod_cast (show 1 ≤ Fintype.card α by omega)
      have hm1 : (max 1 (Fintype.card α) : ℕ) = Fintype.card α := max_eq_right (by omega)
      have hm2 : max 1 (2 * (Fintype.card α : ℝ)) = 2 * (Fintype.card α : ℝ) := max_eq_right (by linarith)
      rw [hm1] at h1
      rw [hm2]
      nlinarith
  exact hlin_e

end Erdos79
