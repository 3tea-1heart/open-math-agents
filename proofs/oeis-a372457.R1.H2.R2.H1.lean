import OMAReductions.R_oeis_a372457_R1_H2_R2

-- Step oeis-a372457.R1.H2.R2.H1: hypothesis H1 of reduction oeis-a372457.R1.H2.R2
-- Credit: @dchaplinsky
-- H1 := ∀ n k p : ℕ, 11 ≤ n → n ≤ 10000000 → p ∈ [13,19,31,37,43] →     p^n ∣ k^2+k+1 → 19065629298411921598*10^n ≤ 10000000000000000000*k

theorem OMA.solution : OMA.R_oeis_a372457_R1_H2_R2.H1 := by
  exact OMA.R_oeis_a372457_R1_H2_R2.done137

