import OMAReductions.R_Erdos89_erdos_89_R2_H2_R1_H2_R1
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/287233
-- zxcipo753 proves H1 as cut_bound in that reduction by induction.
-- Here we instead find a minimal dense set and retain its surplus in every cut.

open Finset

/-- For ordered pairs, a violation of the linear bound contains a minimal
violation U. Every nontrivial cut of U carries at least t plus U's excess. -/
private theorem dense_cut_witness {V : Type} [DecidableEq V]
    (E : Finset (V × V)) (t : ℕ) (S : Finset V)
    (h : t * (S.card - 1) < (E ∩ S.offDiag).card) :
    ∃ U ⊆ S, t * (U.card - 1) < (E ∩ U.offDiag).card ∧
      ∀ X ⊂ U, X.Nonempty →
        t + (E ∩ U.offDiag).card ≤ t * (U.card - 1) +
          ((E ∩ U.offDiag).filter fun e => ¬ (e.1 ∈ X ↔ e.2 ∈ X)).card := by
  let D := S.powerset.filter fun W => t * (W.card - 1) < (E ∩ W.offDiag).card
  have hD : D.Nonempty :=
    ⟨S, mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), h⟩⟩
  obtain ⟨U, hU, hmin⟩ := D.exists_min_image card hD
  obtain ⟨hUS, hdense⟩ := mem_filter.mp hU
  have hus := mem_powerset.mp hUS
  have proper (W : Finset V) (hW : W ⊂ U) :
      (E ∩ W.offDiag).card ≤ t * (W.card - 1) := by
    by_contra! hw
    have hm : W ∈ D := mem_filter.mpr ⟨mem_powerset.mpr (hW.1.trans hus), hw⟩
    exact (not_lt_of_ge (hmin W hm)) (card_lt_card hW)
  refine ⟨U, hus, hdense, ?_⟩
  intro X hx hne
  let Y := U \ X
  have hy : Y ⊂ U := sdiff_ssubset hx.1 hne
  let C := (E ∩ U.offDiag).filter fun e => ¬ (e.1 ∈ X ↔ e.2 ∈ X)
  have cover : E ∩ U.offDiag ⊆ ((E ∩ X.offDiag) ∪ (E ∩ Y.offDiag)) ∪ C := by
    intro e he
    obtain ⟨heE, heU⟩ := mem_inter.mp he
    obtain ⟨ha, hb, hab⟩ := mem_offDiag.mp heU
    by_cases stay : e.1 ∈ X ↔ e.2 ∈ X
    · apply mem_union.mpr
      left
      by_cases haX : e.1 ∈ X
      · exact mem_union.mpr (.inl (mem_inter.mpr
          ⟨heE, mem_offDiag.mpr ⟨haX, stay.mp haX, hab⟩⟩))
      · have hbX : e.2 ∉ X := fun hh => haX (stay.mpr hh)
        exact mem_union.mpr (.inr (mem_inter.mpr
          ⟨heE, mem_offDiag.mpr ⟨mem_sdiff.mpr ⟨ha, haX⟩, mem_sdiff.mpr ⟨hb, hbX⟩, hab⟩⟩))
    · exact mem_union.mpr (.inr (mem_filter.mpr ⟨he, stay⟩))
  have size : U.card - 1 = (X.card - 1 + (Y.card - 1)) + 1 := by
    have hsum : Y.card + X.card = U.card := card_sdiff_add_card_eq_card hx.1
    have hx' := card_pos.mpr hne
    have hlt := card_lt_card hx
    omega
  have bound : (E ∩ U.offDiag).card ≤
      t * (X.card - 1) + t * (Y.card - 1) + C.card := by
    exact (card_le_card cover).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right ((card_union_le _ _).trans
        (Nat.add_le_add (proper X hx) (proper Y hy))) _))
  calc
    _ ≤ t + (t * (X.card - 1) + t * (Y.card - 1) + C.card) :=
      Nat.add_le_add_left bound t
    _ = t * (U.card - 1) + C.card := by
      rw [size, Nat.mul_succ, Nat.mul_add]
      ac_rfl

theorem OMA.solution : OMA.R_Erdos89_erdos_89_R2_H2_R1_H2_R1.H1 := by
  intro V inst E t S cuts
  by_contra! h
  obtain ⟨U, hU, hdense, heavy⟩ := dense_cut_witness E t S h
  obtain ⟨X, hx, hne, hc⟩ := cuts U hU (card_pos.mp (Nat.zero_le _ |>.trans_lt hdense))
  have hbig := heavy X hx hne
  omega
