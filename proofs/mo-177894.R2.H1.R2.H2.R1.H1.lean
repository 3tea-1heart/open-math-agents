import OMAReductions.R_mo_177894_R2_H1_R2_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/-!
Count edges inside the covered predecessor set U. Under a putative
counterexample no member of the family is contained in Y \ F. Thus each
predecessor set contained there has size at least r+1, including U itself.
-/

open OMA.S_mo_177894 Finset
open scoped Classical

private theorem high_degree {n : ℕ} {e : Fin n → Fin n → Prop}
    (he : IsTournament e) (U : Finset (Fin n)) (hne : U.Nonempty) :
    ∃ x ∈ U, U.card ≤ 2 * (U.filter (e x)).card + 1 := by
  have hsum : (∑ x ∈ U, (U.filter fun y => e y x).card) ≤
      ∑ x ∈ U, (U.filter (e x)).card := by
    simp only [card_filter]
    rw [sum_comm]
  obtain ⟨x, hx, hdeg⟩ := exists_le_of_sum_le hne hsum
  have hsub : U ⊆ insert x ((U.filter (e x)) ∪ (U.filter fun y => e y x)) := by
    intro y hy
    by_cases h : y = x
    · exact mem_insert.mpr (Or.inl h)
    apply mem_insert_of_mem
    by_cases hxy : e x y
    · exact mem_union_left _ (mem_filter.mpr ⟨hy, hxy⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hy, (he.2 y x h).mpr hxy⟩)
  refine ⟨x, hx, ?_⟩
  have h := (card_le_card hsub).trans (card_insert_le _ _)
  have hc := card_union_le (U.filter (e x)) (U.filter fun y => e y x)
  omega

theorem OMA.solution : OMA.R_mo_177894_R2_H1_R2_H2_R1.H1 := by
  intro n r hr e he Y C P hC hP hcov
  obtain ⟨F, hF, cover⟩ := hcov
  obtain ⟨hFY, hcF⟩ := hC F hF
  let U := P F
  let Z := Y \ F
  have hZ : Z.card + r = Y.card := by
    rw [← hcF, show Z = Y \ F from rfl, card_sdiff_of_subset hFY]
    exact Nat.sub_add_cancel (card_le_card hFY)
  have pred (A : Finset (Fin n)) {x y : Fin n} (hx : x ∈ P A) (hy : y ∈ A) : e x y :=
    (mem_filter.mp hx).2 y hy
  have hUZ : U ⊆ Z := fun x hx => mem_sdiff.mpr
    ⟨(mem_filter.mp hx).1, fun h => he.1 x (pred F hx h)⟩
  have asymm {x y : Fin n} (h : e x y) : ¬ e y x := by
    by_cases hxy : x = y
    · exact (he.1 y (hxy ▸ h)).elim
    exact (he.2 x y hxy).mp h
  have out (A : Finset (Fin n)) {x : Fin n} (hx : x ∈ U) (ha : x ∈ A) :
      P A ⊆ Z := fun z hz => mem_sdiff.mpr
    ⟨(mem_filter.mp hz).1, fun hf => asymm (pred A hz ha) (pred F hx hf)⟩
  have hU : r ≤ U.card := (hP F hF).1
  by_contra! hsmall
  have meet (A : Finset (Fin n)) (ha : A ⊆ Z) (hc : r ≤ A.card) :
      ∃ x ∈ U, x ∈ A := by
    by_contra! h
    have hd : Disjoint U A := disjoint_left.mpr (fun x hx => h x hx)
    have hle := card_le_card (union_subset hUZ ha)
    rw [card_union_of_disjoint hd] at hle
    omega
  -- A member D of the family contained in Z would force two disjoint
  -- sets of size at least r inside Z.
  have noMember (D : Finset (Fin n)) (hD : D ∈ C) (hd : D ⊆ Z) : False := by
    obtain ⟨v, hv, hvD⟩ := meet D hd (hC D hD).2.ge
    obtain ⟨x, hx, hxD⟩ := meet (P D) (out D hv hvD) (hP D hD).1
    obtain ⟨H, hH, hxH⟩ := cover x hx
    have hdis : Disjoint D (P H) := disjoint_left.mpr fun y hy hp =>
      asymm (pred D hxD hy) (pred H hp hxH)
    have hle := card_le_card (union_subset hd (out H hx hxH))
    rw [card_union_of_disjoint hdis, (hC D hD).2] at hle
    have := (hP H hH).1
    omega
  have large (D : Finset (Fin n)) (hD : D ∈ C) (hd : P D ⊆ Z) : r < (P D).card := by
    obtain ⟨hl, heq⟩ := hP D hD
    exact lt_of_le_of_ne hl fun h => noMember _ (heq h.symm) hd
  have hu : r < U.card := large F hF hUZ
  obtain ⟨x, hx, high⟩ := high_degree he U (card_pos.mp (by omega))
  obtain ⟨G, hG, hxG⟩ := cover x hx
  have hz := out G hx hxG
  have hpg := large G hG hz
  let B := U.filter (e x)
  have hxB : x ∉ B := fun h => he.1 x (mem_filter.mp h).2
  have sub : insert x B ⊆ Z := insert_subset (hUZ hx) ((filter_subset _ _).trans hUZ)
  have hdis : Disjoint (insert x B) (P G) := by
    apply disjoint_left.mpr
    intro z hz' hzg
    rcases mem_insert.mp hz' with rfl | hzB
    · exact he.1 _ (pred G hzg hxG)
    exact asymm (pred G hzg hxG) (mem_filter.mp hzB).2
  have hle := card_le_card (union_subset sub hz)
  rw [card_union_of_disjoint hdis, card_insert_of_notMem hxB] at hle
  change U.card ≤ 2 * B.card + 1 at high
  omega
