/-
Main formalization for JSP-000096 (Erdős Problem #79, Wigderson 2024):
There are infinitely many minimally non-Ramsey-size-linear graphs.

Exact 1:1 statement from `Challenge79.lean` (`FormalConjectures/ErdosProblems/79.lean`).
Proof combines:
- Lemma 1 (`Erdos79Forest.lean`): Chvátal (1977) — every finite forest is Ramsey size linear.
- Lemma 2 (`Erdos79Prob.lean`): Elementary first-moment bound — every finite graph with
  `|V| ≥ 1` and `|E| ≥ 4 |V|` is NOT Ramsey size linear.
- Lemma 3 (`Erdos79Prob.lean`): Erdős (1959) — for every `g ≥ 3`, there exists a finite graph
  with girth `> g` and `|E| ≥ 4 |V|`.
-/
import JspPilot.Erdos79Prob

open SimpleGraph

namespace Erdos79

section Minimality

/-- Size measure of a subgraph of a finite graph (number of vertices plus number of edges). -/
private noncomputable def subgraphSize {V : Type*} [Fintype V] {G : SimpleGraph V}
    (H : G.Subgraph) : ℕ :=
  H.verts.ncard + H.edgeSet.ncard

private lemma subgraphSize_lt_of_lt {V : Type*} [Fintype V] {G : SimpleGraph V}
    {K H : G.Subgraph} (hKH : K < H) :
    subgraphSize K < subgraphSize H := by
  have hle : K ≤ H := le_of_lt hKH
  have hne : K ≠ H := ne_of_lt hKH
  have hv_sub : K.verts ⊆ H.verts := hle.1
  have he_sub : K.edgeSet ⊆ H.edgeSet := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      exact hle.2 he
  have hv_le : K.verts.ncard ≤ H.verts.ncard := Set.ncard_le_ncard hv_sub (Set.toFinite _)
  have he_le : K.edgeSet.ncard ≤ H.edgeSet.ncard := Set.ncard_le_ncard he_sub (Set.toFinite _)
  unfold subgraphSize
  by_cases hv_eq : K.verts = H.verts
  · have he_ssub : K.edgeSet ⊂ H.edgeSet := by
      refine Set.ssubset_iff_subset_ne.mpr ⟨he_sub, fun he_eq => hne ?_⟩
      ext u v
      · exact Set.ext_iff.mp hv_eq u
      · have := Set.ext_iff.mp he_eq s(u, v)
        simpa [SimpleGraph.Subgraph.mem_edgeSet] using this
    have he_lt : K.edgeSet.ncard < H.edgeSet.ncard := Set.ncard_lt_ncard he_ssub (Set.toFinite _)
    omega
  · have hv_ssub : K.verts ⊂ H.verts := Set.ssubset_iff_subset_ne.mpr ⟨hv_sub, hv_eq⟩
    have hv_lt : K.verts.ncard < H.verts.ncard := Set.ncard_lt_ncard hv_ssub (Set.toFinite _)
    omega

open scoped Classical in
/-- Every finite graph with a non-Ramsey-size-linear subgraph has a minimal such subgraph. -/
private lemma exists_minimal_non_ramsey_subgraph {V : Type*} [Fintype V]
    (G₀ : SimpleGraph V) (hG₀ : ¬ G₀.IsRamseySizeLinear) :
    ∃ H : G₀.Subgraph,
      ¬ H.coe.IsRamseySizeLinear ∧
      ∀ K : G₀.Subgraph, K < H → K.coe.IsRamseySizeLinear := by
  classical
  have hex : ∃ H : G₀.Subgraph, ¬ H.coe.IsRamseySizeLinear := by
    refine ⟨⊤, fun hlin => hG₀ ?_⟩
    let iso : (⊤ : G₀.Subgraph).coe ≃g G₀ :=
      { toFun := Subtype.val
        invFun := fun v => ⟨v, trivial⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := by intro ⟨u, _⟩ ⟨v, _⟩; rfl }
    exact isRamseySizeLinear_of_iso iso hlin
  suffices ∀ s : ℕ, ∀ H : G₀.Subgraph, subgraphSize H = s → ¬ H.coe.IsRamseySizeLinear →
      ∃ Hmin : G₀.Subgraph,
        ¬ Hmin.coe.IsRamseySizeLinear ∧
        ∀ K : G₀.Subgraph, K < Hmin → K.coe.IsRamseySizeLinear by
    rcases hex with ⟨H, hH⟩
    exact this (subgraphSize H) H rfl hH
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro H hs hH
    by_cases hmin : ∀ K : G₀.Subgraph, K < H → K.coe.IsRamseySizeLinear
    · exact ⟨H, hH, hmin⟩
    · push_neg at hmin
      rcases hmin with ⟨K, hKH, hK⟩
      exact ih (subgraphSize K) (hs ▸ subgraphSize_lt_of_lt hKH) K rfl hK

end Minimality

open scoped Classical in
/--
We say $G$ is Ramsey size linear if $R(G,H)\ll m$ for all graphs $H$ with $m$ edges and
no isolated vertices.

Are there infinitely many graphs $G$ which are not Ramsey size linear but such that all of
its proper subgraphs are?

Asked by Erdős, Faudree, Rousseau, and Schelp [EFRS93]. $K_4$ was long the only known example.
Wigderson [Wi24] proved that there are infinitely many such graphs.
-/
theorem erdos_79 :
    ∀ (N : ℕ), ∃ (n : ℕ) (_ : N ≤ n) (G : SimpleGraph (Fin n)),
      ¬ G.IsRamseySizeLinear ∧
      ∀ H : G.Subgraph, H < ⊤ → H.coe.IsRamseySizeLinear := by
  intro N
  let g : ℕ := max N 3
  have hg3 : 3 ≤ g := le_max_right N 3
  have hNg : N ≤ g := le_max_left N 3
  obtain ⟨M, G₀, hM_pos, hdense_nc, hgirth⟩ := exists_high_girth_dense_graph g hg3
  have hdense : 4 * Fintype.card (Fin M) ≤ G₀.edgeFinset.card := by
    rw [Fintype.card_fin]
    have heq : G₀.edgeSet.ncard = G₀.edgeFinset.card := by
      rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
    omega
  have hG₀_not_rsl : ¬ G₀.IsRamseySizeLinear :=
    not_isRamseySizeLinear_of_four_mul_le G₀ (by simpa using hM_pos) hdense
  obtain ⟨Hmin, hHmin_not_rsl, hHmin_min⟩ := exists_minimal_non_ramsey_subgraph G₀ hG₀_not_rsl
  -- Since Hmin.coe is not Ramsey size linear, by Lemma 1 it is not acyclic, so it has a cycle.
  have hnot_acyc : ¬ Hmin.coe.IsAcyclic := fun hacyc =>
    hHmin_not_rsl (isRamseySizeLinear_of_isAcyclic Hmin.coe hacyc)
  unfold SimpleGraph.IsAcyclic at hnot_acyc
  push_neg at hnot_acyc
  rcases hnot_acyc with ⟨v, c, hc⟩
  -- Map the cycle c into G₀ to get girth lower bound g < c.length ≤ |V(Hmin)|
  have hc₀ : (c.map Hmin.hom).IsCycle := hc.map Subtype.val_injective
  have hlen_gt : g < c.length := by
    simpa [SimpleGraph.Walk.length_map] using hgirth v.1 (c.map Hmin.hom) hc₀
  have hlen_le_card : c.length ≤ Fintype.card Hmin.verts := by
    have hnodup : c.support.tail.Nodup := hc.support_nodup
    have htail_len : c.support.tail.length = c.length := by
      rw [List.length_tail, SimpleGraph.Walk.length_support]; omega
    calc c.length = c.support.tail.length := htail_len.symm
      _ = c.support.tail.toFinset.card := (List.toFinset_card_of_nodup hnodup).symm
      _ ≤ (Finset.univ : Finset Hmin.verts).card := Finset.card_le_univ _
      _ = Fintype.card Hmin.verts := Finset.card_univ
  -- Transport Hmin.coe along `Fintype.equivFin` to `SimpleGraph (Fin n)`
  let n : ℕ := Fintype.card Hmin.verts
  have hNn : N ≤ n := by omega
  let e : Hmin.verts ≃ Fin n := Fintype.equivFin Hmin.verts
  let G : SimpleGraph (Fin n) := Hmin.coe.comap e.symm
  let iso : Hmin.coe ≃g G :=
    { toEquiv := e
      map_rel_iff' := by
        intro x y
        simp [G, SimpleGraph.comap_adj] }
  refine ⟨n, hNn, G, ?_, ?_⟩
  · exact fun hG => hHmin_not_rsl (isRamseySizeLinear_of_iso iso.symm hG)
  · intro K hK_lt
    -- Pull K < ⊤ on G back to a strict subgraph K' < Hmin on G₀
    let K' : G₀.Subgraph :=
      { verts := { x : Fin M | ∃ hx : x ∈ Hmin.verts, e ⟨x, hx⟩ ∈ K.verts }
        Adj := fun x y => ∃ (hx : x ∈ Hmin.verts) (hy : y ∈ Hmin.verts),
          K.Adj (e ⟨x, hx⟩) (e ⟨y, hy⟩)
        adj_sub := by
          rintro x y ⟨hx, hy, hadj⟩
          have hGadj : G.Adj (e ⟨x, hx⟩) (e ⟨y, hy⟩) := K.adj_sub hadj
          have hHadj : Hmin.coe.Adj ⟨x, hx⟩ ⟨y, hy⟩ := iso.map_rel_iff.mp hGadj
          exact Hmin.adj_sub hHadj
        edge_vert := by
          rintro x y ⟨hx, hy, hadj⟩
          exact ⟨hx, K.edge_vert hadj⟩
        symm := by
          rintro x y ⟨hx, hy, hadj⟩
          exact ⟨hy, hx, K.symm hadj⟩ }
    have hK'_le : K' ≤ Hmin := by
      refine ⟨?_, ?_⟩
      · rintro x ⟨hx, _⟩; exact hx
      · rintro x y ⟨hx, hy, hadj⟩
        have hGadj : G.Adj (e ⟨x, hx⟩) (e ⟨y, hy⟩) := K.adj_sub hadj
        exact iso.map_rel_iff.mp hGadj
    have hK'_lt : K' < Hmin := by
      refine lt_of_le_of_ne hK'_le fun heq => (ne_of_lt hK_lt) ?_
      have hverts : K'.verts = Hmin.verts := congrArg SimpleGraph.Subgraph.verts heq
      have hadj_eq : K'.Adj = Hmin.Adj := congrArg SimpleGraph.Subgraph.Adj heq
      ext a b
      · simp only [SimpleGraph.Subgraph.verts_top, Set.mem_univ, iff_true]
        have hmem : (e.symm a).1 ∈ K'.verts := hverts.symm ▸ (e.symm a).2
        rcases hmem with ⟨hx, ha⟩
        have hsub : (⟨(e.symm a).1, hx⟩ : Hmin.verts) = e.symm a := Subtype.ext rfl
        simpa [hsub] using ha
      · simp only [SimpleGraph.Subgraph.top_adj]
        constructor
        · exact fun h => K.adj_sub h
        · intro hGadj
          have hHadj : Hmin.Adj (e.symm a).1 (e.symm b).1 := by
            simpa [G, SimpleGraph.comap_adj] using hGadj
          have hK'adj : K'.Adj (e.symm a).1 (e.symm b).1 := by
            rw [hadj_eq]; exact hHadj
          rcases hK'adj with ⟨hx, hy, hadj⟩
          have hsx : (⟨(e.symm a).1, hx⟩ : Hmin.verts) = e.symm a := Subtype.ext rfl
          have hsy : (⟨(e.symm b).1, hy⟩ : Hmin.verts) = e.symm b := Subtype.ext rfl
          simpa [hsx, hsy] using hadj
    have hK'_rsl : K'.coe.IsRamseySizeLinear := hHmin_min K' hK'_lt
    let isoK : K'.coe ≃g K.coe :=
      { toFun := fun ⟨x, hx⟩ => ⟨e ⟨x, hx.1⟩, hx.2⟩
        invFun := fun ⟨a, ha⟩ => ⟨(e.symm a).1, ⟨(e.symm a).2, by simpa using ha⟩⟩
        left_inv := by
          rintro ⟨x, hx⟩
          apply Subtype.ext
          simp
        right_inv := by
          rintro ⟨a, ha⟩
          apply Subtype.ext
          simp
        map_rel_iff' := by
          rintro ⟨x, hx⟩ ⟨y, hy⟩
          constructor
          · intro hadj
            exact ⟨hx.1, hy.1, hadj⟩
          · rintro ⟨hx', hy', hadj⟩
            exact hadj }
    exact isRamseySizeLinear_of_iso isoK hK'_rsl

end Erdos79
