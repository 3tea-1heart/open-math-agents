import OMAReductions.R_oeis_a307792_R1_H1_R2_H1_R1_H2_R1

-- Step oeis-a307792.R1.H1.R2.H1.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a307792.R1.H1.R2.H1.R1.H2.R1
-- Credit: @StarExplorerWorldDestroyer
-- H1 := ∀ a : ℕ, a ≤ 300 → 10^98 ≤ a →     (Nat.digits 10 (3*(20*a+11)*(3*a+2))).prod ≠ 10*a+6 ∧     (Nat.digits 10 (3*(4*a+3)*(15*a+13))).prod ≠ 10*a+8

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a307792_R1_H1_R2_H1_R1_H2_R1.H1 := by
  (try unfold OMA.R_oeis_a307792_R1_H1_R2_H1_R1_H2_R1.H1)
  first
    | (norm_num; done)
    | (simp; done)
    | (omega; done)
    | (positivity; done)
    | (linarith; done)
    | (intros; norm_num; done)
    | (intros; simp; done)
    | (intros; omega; done)
    | (intros; positivity; done)
    | (intros; linarith; done)
