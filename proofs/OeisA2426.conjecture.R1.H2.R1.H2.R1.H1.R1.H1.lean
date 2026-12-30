import OMAReductions.R_OeisA2426_conjecture_R1_H2_R1_H2_R1_H1_R1

-- Step OeisA2426.conjecture.R1.H2.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction OeisA2426.conjecture.R1.H2.R1.H2.R1.H1.R1
-- Credit: @survexman
-- Vacuous for n ≤ 303: every odd n ≤ 303 with two prime factors has a prime p ∣ n whose
-- base-p digit product of a is not 1 mod p (digits are at most 10); prime powers fail hnt.
theorem OMA.solution : OMA.R_OeisA2426_conjecture_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro n h3 h303 hnt hodd hL
  obtain ⟨k, rfl⟩ := hodd
  have hk1 : 2 ≤ k := by omega
  have hk2 : k ≤ 151 := by omega
  interval_cases k <;> first | (simp [Nat.primeFactors, -Nat.toFinset_factors] at hnt; done) | (refine absurd (hL 3 ?_ ?_) ?_ <;> (norm_num; try decide); done) | (refine absurd (hL 5 ?_ ?_) ?_ <;> (norm_num; try decide); done) | (refine absurd (hL 7 ?_ ?_) ?_ <;> (norm_num; try decide); done) | (refine absurd (hL 13 ?_ ?_) ?_ <;> (norm_num; try decide); done) | (refine absurd (hL 11 ?_ ?_) ?_ <;> (norm_num; try decide); done) | (refine absurd (hL 31 ?_ ?_) ?_ <;> (norm_num; try decide); done) | (refine absurd (hL 53 ?_ ?_) ?_ <;> (norm_num; try decide); done) | (refine absurd (hL 43 ?_ ?_) ?_ <;> (norm_num; try decide); done) | (refine absurd (hL 37 ?_ ?_) ?_ <;> (norm_num; try decide); done) | (refine absurd (hL 17 ?_ ?_) ?_ <;> (norm_num; try decide); done)
