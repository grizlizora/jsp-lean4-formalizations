/-
JSP-000690 (Erdős Problem #834, Part ii) — Formal Proof in Lean 4
Witness synthesized by Rust kissat-hybrid SAT portfolio (`jsp-rust-cli`, seed=42)
and verified purely in the Lean 4 kernel (standard axioms only).
-/
import JspPilot.HypergraphDefs

namespace Erdos834

abbrev Triple9 := Fin 9 × Fin 9 × Fin 9

/-- 21 strictly sorted 3-edges on `Fin 9` paired with 9-bit criticality 2-coloring masks
    synthesized by our Rust `kissat-hybrid` SAT core (`seed=42`). -/
def witnessWithMask : List (Triple9 × Nat) :=
  [ ((0, 1, 3), 228), ((0, 1, 5), 216), ((0, 1, 7), 60),
    ((0, 2, 4), 418), ((0, 2, 7), 282), ((0, 3, 5), 86),
    ((0, 4, 7), 102), ((1, 2, 7), 230), ((1, 3, 5), 62),
    ((1, 3, 6), 94),  ((1, 3, 7), 410), ((2, 4, 7), 188),
    ((2, 4, 8), 286), ((2, 6, 8), 184), ((2, 7, 8), 428),
    ((3, 5, 6), 236), ((3, 6, 8), 54),  ((4, 5, 6), 118),
    ((4, 5, 8), 434), ((4, 6, 8), 172), ((5, 6, 8), 30) ]

def witnessTriples : List Triple9 := witnessWithMask.map Prod.fst

def edgeSet (t : Triple9) : Finset (Fin 9) := {t.1, t.2.1, t.2.2}

def witnessH : Finset (Finset (Fin 9)) := (witnessTriples.map edgeSet).toFinset

def threeCol : Fin 9 → Fin 3
  | 0 => 2 | 1 => 0 | 2 => 1 | 3 => 0 | 4 => 0 | 5 => 1 | 6 => 1 | 7 => 1 | 8 => 0

def maskCol (m : Nat) (v : Fin 9) : Fin 2 :=
  if Nat.testBit m v.val then 1 else 0

def isSortedTriple (t : Triple9) : Bool :=
  decide (t.1 < t.2.1 ∧ t.2.1 < t.2.2)

def hasMonoTriple (b : Fin 9 → Bool) : Bool :=
  witnessTriples.any fun t => b t.1 == b t.2.1 && b t.1 == b t.2.2

def checkNon2Colorable : Bool :=
  [false, true].all fun b1 => [false, true].all fun b2 =>
  [false, true].all fun b3 => [false, true].all fun b4 =>
  [false, true].all fun b5 => [false, true].all fun b6 =>
  [false, true].all fun b7 => [false, true].all fun b8 =>
    hasMonoTriple fun v => match v.val with
      | 0 => false | 1 => b1 | 2 => b2 | 3 => b3
      | 4 => b4 | 5 => b5 | 6 => b6 | 7 => b7 | _ => b8

def listNoDupBool : List Triple9 → Bool
  | [] => true
  | t :: ts => ts.all (fun t' => t != t') && listNoDupBool ts

private lemma witnessTriples_sorted : witnessTriples.all isSortedTriple = true := by rfl
private lemma witnessTriples_nodup_bool : listNoDupBool witnessTriples = true := by rfl
private lemma witnessTriples_3col_ok :
    witnessTriples.all (fun t => decide (threeCol t.1 ≠ threeCol t.2.1 ∨ threeCol t.1 ≠ threeCol t.2.2)) = true := by
  rfl
private lemma witness_non2col_ok : checkNon2Colorable = true := by rfl
private lemma witness_crit_ok :
    witnessWithMask.all (fun p =>
      witnessTriples.all (fun t' =>
        decide (t' = p.1) ||
        decide (maskCol p.2 t'.1 ≠ maskCol p.2 t'.2.1 ∨ maskCol p.2 t'.1 ≠ maskCol p.2 t'.2.2))) = true := by
  rfl
private lemma witness_deg_ok :
    (List.finRange 9).all (fun v =>
      decide (7 ≤ (witnessTriples.filter (fun t => decide (v = t.1 ∨ v = t.2.1 ∨ v = t.2.2))).length)) = true := by
  rfl

private lemma card_edgeSet_of_sorted {t : Triple9} (h : isSortedTriple t = true) :
    (edgeSet t).card = 3 := by
  rcases t with ⟨a, b, c⟩
  simp only [isSortedTriple, decide_eq_true_eq] at h
  have h1 : a.val < b.val := h.1
  have h2 : b.val < c.val := h.2
  have hab : a ≠ b := fun heq => by simp [Fin.ext_iff] at heq; omega
  have hac : a ≠ c := fun heq => by simp [Fin.ext_iff] at heq; omega
  have hbc : b ≠ c := fun heq => by simp [Fin.ext_iff] at heq; omega
  simp [edgeSet, Finset.card_insert_of_notMem, hab, hac, hbc]

private lemma edgeSet_inj_of_sorted {t₁ t₂ : Triple9}
    (h₁ : isSortedTriple t₁ = true) (h₂ : isSortedTriple t₂ = true)
    (heq : edgeSet t₁ = edgeSet t₂) : t₁ = t₂ := by
  rcases t₁ with ⟨a₁, b₁, c₁⟩
  rcases t₂ with ⟨a₂, b₂, c₂⟩
  simp only [isSortedTriple, decide_eq_true_eq] at h₁ h₂
  have mem12 : ∀ x, x ∈ edgeSet (a₁, b₁, c₁) ↔ x ∈ edgeSet (a₂, b₂, c₂) := fun x => by rw [heq]
  have ha1 : a₁.val = a₂.val ∨ a₁.val = b₂.val ∨ a₁.val = c₂.val := by
    simpa [edgeSet, Fin.ext_iff] using (mem12 a₁).mp (by simp [edgeSet])
  have hb1 : b₁.val = a₂.val ∨ b₁.val = b₂.val ∨ b₁.val = c₂.val := by
    simpa [edgeSet, Fin.ext_iff] using (mem12 b₁).mp (by simp [edgeSet])
  have hc1 : c₁.val = a₂.val ∨ c₁.val = b₂.val ∨ c₁.val = c₂.val := by
    simpa [edgeSet, Fin.ext_iff] using (mem12 c₁).mp (by simp [edgeSet])
  have ha2 : a₂.val = a₁.val ∨ a₂.val = b₁.val ∨ a₂.val = c₁.val := by
    simpa [edgeSet, Fin.ext_iff] using (mem12 a₂).mpr (by simp [edgeSet])
  have hc2 : c₂.val = a₁.val ∨ c₂.val = b₁.val ∨ c₂.val = c₁.val := by
    simpa [edgeSet, Fin.ext_iff] using (mem12 c₂).mpr (by simp [edgeSet])
  have h1a : a₁.val < b₁.val := h₁.1
  have h1b : b₁.val < c₁.val := h₁.2
  have h2a : a₂.val < b₂.val := h₂.1
  have h2b : b₂.val < c₂.val := h₂.2
  have ha : a₁ = a₂ := Fin.ext (by omega)
  have hc : c₁ = c₂ := Fin.ext (by omega)
  have hb : b₁ = b₂ := Fin.ext (by omega)
  subst ha; subst hb; subst hc; rfl

private lemma nodup_of_listNoDupBool : ∀ l : List Triple9, listNoDupBool l = true → l.Nodup
  | [], _ => List.nodup_nil
  | t :: ts, h => by
    simp only [listNoDupBool, Bool.and_eq_true, List.all_eq_true, bne_iff_ne] at h
    exact List.nodup_cons.mpr ⟨fun hm => h.1 t hm rfl, nodup_of_listNoDupBool ts h.2⟩

private lemma witnessTriples_nodup : witnessTriples.Nodup :=
  nodup_of_listNoDupBool witnessTriples witnessTriples_nodup_bool

private lemma map_edgeSet_nodup : (witnessTriples.map edgeSet).Nodup := by
  have hsort : ∀ t ∈ witnessTriples, isSortedTriple t = true := by
    simpa [List.all_eq_true] using witnessTriples_sorted
  refine List.Nodup.map_on ?_ witnessTriples_nodup
  intro t₁ ht₁ t₂ ht₂ heq
  exact edgeSet_inj_of_sorted (hsort t₁ ht₁) (hsort t₂ ht₂) heq

private lemma witnessH_isUniform : witnessH.IsUniform 3 := by
  intro e he
  simp only [witnessH, List.mem_toFinset, List.mem_map] at he
  rcases he with ⟨t, ht, rfl⟩
  have hsort : isSortedTriple t = true := (List.all_eq_true.mp witnessTriples_sorted) t ht
  exact card_edgeSet_of_sorted hsort

private lemma proper_of_triples {C : Type*} (c : Fin 9 → C)
    (h : ∀ t ∈ witnessTriples, c t.1 ≠ c t.2.1 ∨ c t.1 ≠ c t.2.2) :
    witnessH.IsProperHypergraphColoring c := by
  intro e he
  simp only [witnessH, List.mem_toFinset, List.mem_map] at he
  rcases he with ⟨t, ht, rfl⟩
  rcases h t ht with h1 | h2
  · exact ⟨t.1, by simp [edgeSet], t.2.1, by simp [edgeSet], h1⟩
  · exact ⟨t.1, by simp [edgeSet], t.2.2, by simp [edgeSet], h2⟩

private lemma witnessH_colorable3 : witnessH.HypergraphColorable 3 := by
  refine ⟨threeCol, proper_of_triples threeCol ?_⟩
  intro t ht
  have := List.all_eq_true.mp witnessTriples_3col_ok t ht
  simpa using this

private lemma hasMonoTriple_of_zero_false (b : Fin 9 → Bool) (hb0 : b 0 = false) :
    hasMonoTriple b = true := by
  have h := witness_non2col_ok
  have memB : ∀ x : Bool, x ∈ [false, true] := fun x => by cases x <;> simp
  simp only [checkNon2Colorable, List.all_eq_true] at h
  have hspec := h (b 1) (memB _) (b 2) (memB _) (b 3) (memB _) (b 4) (memB _)
                  (b 5) (memB _) (b 6) (memB _) (b 7) (memB _) (b 8) (memB _)
  have hfun : (fun v : Fin 9 => match v.val with
      | 0 => false | 1 => b 1 | 2 => b 2 | 3 => b 3
      | 4 => b 4 | 5 => b 5 | 6 => b 6 | 7 => b 7 | _ => b 8) = b := by
    funext ⟨k, hk⟩
    match k, hk with
    | 0, _ => exact hb0.symm
    | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl
    | 5, _ => rfl | 6, _ => rfl | 7, _ => rfl | 8, _ => rfl
  rwa [hfun] at hspec

private lemma witnessH_not_colorable2 : ¬ witnessH.HypergraphColorable 2 := by
  rintro ⟨c, hc⟩
  let b : Fin 9 → Bool := fun v => decide (c v ≠ c 0)
  have hb0 : b 0 = false := by simp [b]
  have hmono := hasMonoTriple_of_zero_false b hb0
  simp only [hasMonoTriple, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hmono
  rcases hmono with ⟨t, ht, h12, h13⟩
  have he : edgeSet t ∈ witnessH := by
    simp only [witnessH, List.mem_toFinset, List.mem_map]
    exact ⟨t, ht, rfl⟩
  rcases hc (edgeSet t) he with ⟨x, hx, y, hy, hxy⟩
  have b_eq_iff : ∀ u v : Fin 9, b u = b v → c u = c v := by
    intro u v huv
    have hu : (c u).val < 2 := (c u).isLt
    have hv : (c v).val < 2 := (c v).isLt
    have h0 : (c 0).val < 2 := (c 0).isLt
    simp only [b, decide_eq_decide] at huv
    exact Fin.ext (by omega)
  have hc12 : c t.1 = c t.2.1 := b_eq_iff t.1 t.2.1 h12
  have hc13 : c t.1 = c t.2.2 := b_eq_iff t.1 t.2.2 h13
  simp only [edgeSet, Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    exact hxy (by first | rfl | exact hc12 | exact hc12.symm | exact hc13 | exact hc13.symm | exact hc12.symm.trans hc13 | exact hc13.symm.trans hc12)

private lemma witnessH_chromatic3 : witnessH.HasHypergraphChromaticNumber 3 := by
  refine ⟨witnessH_colorable3, ?_⟩
  intro j hj
  match j, hj with
  | 0, _ =>
    rintro ⟨c, _⟩; exact Fin.elim0 (c 0)
  | 1, _ =>
    rintro ⟨c, hc⟩
    have he : edgeSet (0, 1, 3) ∈ witnessH := by
      simp only [witnessH, List.mem_toFinset, List.mem_map]
      exact ⟨(0, 1, 3), by simp [witnessTriples, witnessWithMask], rfl⟩
    rcases hc _ he with ⟨x, _, y, _, hxy⟩
    exact hxy (Subsingleton.elim (c x) (c y))
  | 2, _ => exact witnessH_not_colorable2

private lemma witnessH_erase_colorable2 : ∀ e ∈ witnessH, (witnessH.erase e).HypergraphColorable 2 := by
  intro e he
  simp only [witnessH, List.mem_toFinset, List.mem_map, witnessTriples] at he
  rcases he with ⟨t, ht, rfl⟩
  rcases ht with ⟨⟨t0, m⟩, hpm, rfl⟩
  refine ⟨maskCol m, ?_⟩
  intro e' he'
  rw [Finset.mem_erase] at he'
  rcases he' with ⟨hne, he'H⟩
  simp only [witnessH, List.mem_toFinset, List.mem_map] at he'H
  rcases he'H with ⟨t', ht', rfl⟩
  have htne : t' ≠ t0 := fun h => hne (by rw [h])
  have hall := List.all_eq_true.mp witness_crit_ok (t0, m) hpm
  have hcur := List.all_eq_true.mp hall t' ht'
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hcur
  rcases hcur with heqt | hcol
  · exact absurd heqt htne
  · rcases hcol with h1 | h2
    · exact ⟨t'.1, by simp [edgeSet], t'.2.1, by simp [edgeSet], h1⟩
    · exact ⟨t'.1, by simp [edgeSet], t'.2.2, by simp [edgeSet], h2⟩

private lemma witnessH_min_degree : ∀ v : Fin 9, 7 ≤ witnessH.hypergraphDegree v := by
  intro v
  have hfilt : witnessH.filter (fun e => v ∈ e) =
      ((witnessTriples.map edgeSet).filter (fun e => decide (v ∈ e))).toFinset := by
    ext e
    simp [witnessH]
  have hcard : witnessH.hypergraphDegree v =
      (witnessTriples.filter (fun t => decide (v = t.1 ∨ v = t.2.1 ∨ v = t.2.2))).length := by
    simp only [Finset.hypergraphDegree, hfilt]
    have hnodup_f : ((witnessTriples.map edgeSet).filter (fun e => decide (v ∈ e))).Nodup :=
      map_edgeSet_nodup.filter _
    rw [List.toFinset_card_of_nodup hnodup_f, List.filter_map]
    simp only [List.length_map]
    congr 1
    apply List.filter_congr
    intro t _
    simp [edgeSet, Finset.mem_insert, Finset.mem_singleton]
  rw [hcard]
  have hok := List.all_eq_true.mp witness_deg_ok v (List.mem_finRange v)
  simpa using hok

private lemma witnessH_vertex_del_colorable2 :
    ∀ v : Fin 9, (witnessH.filter (fun e => v ∉ e)).HypergraphColorable 2 := by
  intro v
  have hdeg : 0 < (witnessH.filter (fun e => v ∈ e)).card := by
    have := witnessH_min_degree v
    unfold Finset.hypergraphDegree at this
    omega
  rcases Finset.card_pos.mp hdeg with ⟨e, he⟩
  rw [Finset.mem_filter] at he
  rcases witnessH_erase_colorable2 e he.1 with ⟨c, hc⟩
  refine ⟨c, ?_⟩
  intro e' he'
  rw [Finset.mem_filter] at he'
  have hne : e' ≠ e := fun h => he'.2 (h ▸ he.2)
  exact hc e' (Finset.mem_erase.mpr ⟨hne, he'.1⟩)

/--
Does there exist a $3$-critical $3$-uniform hypergraph with minimum degree at least $7$,
where criticality means that deleting any edge or vertex reduces chromatic number $3$ to $2$?

Formal proof of Part (ii) of `JSP-000690` (Erdős Problem #834).
-/
theorem erdos_834.parts.ii :
    ∃ (n : ℕ) (H : Finset (Finset (Fin n))),
    H.IsUniform 3 ∧ H.HasHypergraphChromaticNumber 3 ∧
      (∀ e ∈ H, (H.erase e).HypergraphColorable 2) ∧
      (∀ v : Fin n, (H.filter (fun e ↦ v ∉ e)).HypergraphColorable 2) ∧
      ∀ v : Fin n, 7 ≤ H.hypergraphDegree v := by
  exact ⟨9, witnessH, witnessH_isUniform, witnessH_chromatic3,
    witnessH_erase_colorable2, witnessH_vertex_del_colorable2, witnessH_min_degree⟩

end Erdos834
