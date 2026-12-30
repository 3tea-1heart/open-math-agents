import OMAReductions.R_oeis_a007366_R1_H2_R1_H1_R1_H2_R1

-- Problem: oeis-a007366.R1.H2.R1.H1.R1.H2.R1.H1
-- Credit: @parton69
-- Uses: @Dugongue's statement, @loopstudioapp's first reduction,
-- @strickvl's necessary divisibility conditions (following @minimumnz),
-- and @walterreade's interval split.
-- Source: https://oeis.org/A007366

/- Every allowed x is a positive multiple of 47 squared.
   The totient of that divisor alone exceeds the entire interval. -/
set_option maxHeartbeats 600000 in
theorem OMA.solution : OMA.R_oeis_a007366_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro k x _ hk hx _ _ _ _ _ _ h47 heq
  have hm : x ∈ {m : ℕ | m.totient = k} := by
    rw [heq]
    simp
  change x.totient = k at hm
  have hdiv := Nat.totient_dvd_of_dvd h47
  have bound := Nat.le_of_dvd (Nat.totient_pos.mpr hx) hdiv
  have value : Nat.totient 2209 = 2162 := by
    rw [show (2209 : ℕ) = 47 ^ (1 + 1 : ℕ) by decide,
      Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 47)]
    decide
  rw [value, hm] at bound
  exact (by decide : ¬ (2162 : ℕ) ≤ 600) (bound.trans hk)
