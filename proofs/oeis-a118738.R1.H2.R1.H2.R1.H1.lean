import OMAReductions.R_oeis_a118738_R1_H2_R1_H2_R1

-- Step oeis-a118738.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a118738.R1.H2.R1.H2.R1
-- Credit: @amp2600
-- H1 := ∀ (B : List (List ℕ)) (t : ℝ),     2*t*((B.flatten.length : ℝ) - 2*B.flatten.sum) ≤       (B.length : ℝ)*t^2 + (B.map fun b => ((b.length : ℝ) - 2*b.sum)^2).sum

-- The slack is the sum of the squares of the differences between t
-- and each individual block imbalance.
theorem OMA.solution : OMA.R_oeis_a118738_R1_H2_R1_H2_R1.H1 := by
  intro B t
  induction B with
  | nil => simp
  | cons b B ih =>
    simp only [List.flatten_cons, List.length_append, List.sum_append,
      List.length_cons, List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_one]
    linarith only [ih, sq_nonneg (t - ((b.length : ℝ) - 2*b.sum))]
