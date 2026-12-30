import OMAReductions.R_OeisA38552_largestEven_lt_largestOdd_negFundDisc_R1_H4_R1_H2_R1

-- Step OeisA38552.largestEven_lt_largestOdd_negFundDisc.R1.H4.R1.H2.R1.H1: hypothesis H1 of reduction OeisA38552.largestEven_lt_largestOdd_negFundDisc.R1.H4.R1.H2.R1
-- Credit: @benfavre
-- H1 := ∀ n e : ℕ, 300 < n → n ≤ 600 → 30256 < n → Even n → ¬ (n / 2).Prime → Even e →     IsFundamentalDiscr (-(e : ℤ)) → classNumberOfDiscriminant (-(e : ℤ)) = n →     IsGreatest {m : ℕ | Even m ∧ IsFundamentalDiscr (-(m : ℤ)) ∧       classNumberOfDiscriminant (-(m : ℤ)) = n} e →     (∃ a : ℕ, Odd a ∧ IsFundamentalDiscr (-(a : ℤ)) ∧       classNumberOfDiscriminant (-(a : ℤ)) = n) →     ∃ d : ℕ, e < d ∧ Odd d ∧ IsFundamentalDiscr (-(d : ℤ)) ∧       classNumberOfDiscriminant (-(d : ℤ)) = n

theorem OMA.solution : OMA.R_OeisA38552_largestEven_lt_largestOdd_negFundDisc_R1_H4_R1_H2_R1.H1 := by
  intro n e _ hle hgt
  omega

