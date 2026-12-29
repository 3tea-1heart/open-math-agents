import OMAReductions.R_oeis_a100949_R2_H2_R1

-- Credit: @bdolan02
-- OEIS A100949, Marnell's conjecture. This verifies only the 150 even
-- cases in (12000, 12300], within the numerical range reported by
-- Charles R. Greathouse IV. The statement is by @gblacher2 and the
-- interval split by @walterreade. We use @hafidh561's lemma z from R2
-- with a new list of prime addends, indexed by half the even number.

open OMA.R_oeis_a100949_R2

set_option maxRecDepth 4000 in
theorem OMA.solution : OMA.R_oeis_a100949_R2_H2_R1.H1 := by
  intro n hlo hhi he
  obtain ⟨j, rfl⟩ := he
  have h₁ : 6001 ≤ j := by omega
  have h₂ : j ≤ 6150 := by omega
  clear hlo hhi
  interval_cases j <;> first | (refine z 3 ?_; decide +kernel) | (refine z 5 ?_; decide +kernel) | (refine z 7 ?_; decide +kernel) | (refine z 2 ?_; decide +kernel) | (refine z 11 ?_; decide +kernel) | (refine z 13 ?_; decide +kernel) | (refine z 17 ?_; decide +kernel) | (refine z 23 ?_; decide +kernel) | (refine z 19 ?_; decide +kernel) | (refine z 29 ?_; decide +kernel) | (refine z 31 ?_; decide +kernel) | (refine z 41 ?_; decide +kernel) | (refine z 37 ?_; decide +kernel)
