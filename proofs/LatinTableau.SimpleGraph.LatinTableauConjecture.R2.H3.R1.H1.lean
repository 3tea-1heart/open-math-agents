import OMAReductions.R_LatinTableau_SimpleGraph_LatinTableauConjecture_R2_H3_R1

-- Credit: @derek1403
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/386003

open Finset

theorem OMA.solution : OMA.R_LatinTableau_SimpleGraph_LatinTableauConjecture_R2_H3_R1.H1 := by
  intro μ hcard h6
  let I := range (μ.colLen 0)
  let R := (I.image μ.rowLen).filter (0 < ·)
  change 6 ≤ R.card at h6
  have area : (∑ i ∈ I, μ.rowLen i) ≤ μ.card := by
    simp_rw [μ.rowLen_eq_card, YoungDiagram.row]
    rw [sum_card_fiberwise_eq_card_filter μ.cells I Prod.fst]
    exact card_filter_le _ _
  have upper : (∑ r ∈ R, r) ≤ 20 := by
    calc
      _ ≤ ∑ r ∈ I.image μ.rowLen, r := sum_le_sum_of_subset (filter_subset _ _)
      _ ≤ ∑ i ∈ I, μ.rowLen i := sum_image_le_of_nonneg (f := fun r => r) (fun _ _ => Nat.zero_le _)
      _ ≤ 20 := area.trans hcard
  -- Distinct positive lengths below six can fall short by at most 15 in total.
  have deficit : (∑ r ∈ R, (6 - r)) ≤ 15 := by
    rw [← sum_filter_of_ne (s := R) (f := fun r : ℕ => 6 - r) (p := fun r => r < 6) (by intros; omega)]
    refine le_trans (sum_le_sum_of_subset (f := fun r : ℕ => 6 - r) (t := Icc 1 5) ?_) (by decide)
    intro r hr
    obtain ⟨hr, lt⟩ := mem_filter.mp hr
    exact mem_Icc.mpr ⟨(mem_filter.mp hr).2, Nat.le_of_lt_succ lt⟩
  have total : R.card * 6 ≤ (∑ r ∈ R, r) + ∑ r ∈ R, (6 - r) := by
    have six : R.card * 6 = ∑ _ ∈ R, (6 : ℕ) := by rw [sum_const, smul_eq_mul]
    rw [six, ← sum_add_distrib]
    exact sum_le_sum fun r _ => by omega
  omega
