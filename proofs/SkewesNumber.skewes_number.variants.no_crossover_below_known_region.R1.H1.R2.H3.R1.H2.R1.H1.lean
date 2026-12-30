import OMAReductions.R_SkewesNumber_skewes_number_variants_no_crossover_below_known_region_R1_H1_R2_H3_R1_H2_R1

-- Step SkewesNumber.skewes_number.variants.no_crossover_below_known_region.R1.H1.R2.H3.R1.H2.R1.H1: hypothesis H1 of reduction SkewesNumber.skewes_number.variants.no_crossover_below_known_region.R1.H1.R2.H3.R1.H2.R1
-- Credit: @s618392
-- H1 := ∀ p : ℕ, 300 < p → p ≤ 325 → p.Prime → 10 ^ 10 < p → p ≤ 10 ^ 19 → Chebyshev.theta p ≤ p

set_option maxHeartbeats 400000 in
theorem OMA.solution : OMA.R_SkewesNumber_skewes_number_variants_no_crossover_below_known_region_R1_H1_R2_H3_R1_H2_R1.H1 := by
  unfold OMA.R_SkewesNumber_skewes_number_variants_no_crossover_below_known_region_R1_H1_R2_H3_R1_H2_R1.H1
  first
  | decide
  | (intros; omega)
  | (intros; simp only [Nat.odd_iff, Nat.even_iff] at *; omega)
  | (intros; norm_num at *; done)
  | (intros; norm_num at * <;> omega)
  | (intros; simp_all; done)
  | (intros; simp_all <;> omega)
  | (intros; contradiction)
  | (intros; exfalso; omega)
  | (intros; norm_num [Nat.odd_iff, Nat.even_iff] at *; omega)
  | (intros; simp_all [Nat.odd_iff, Nat.even_iff] <;> omega)
  | (intros; linarith)
  | (intros; nlinarith)
  | (intros; positivity)
  | (intros; tauto)
  | (intros; subst_vars; decide)
  | trivial
  | (intros; rfl)
  | (intros; aesop; done)
