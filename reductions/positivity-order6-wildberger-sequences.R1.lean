import OMAStatements.S_positivity_order6_wildberger_sequences

-- Reduction positivity-order6-wildberger-sequences.R1 of Wildberger-type order-6 sequences:
-- a negative term for C = 10^20? infinitely many for C = 25?
-- Credit: @Williamwzy18
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- The source asks two independent questions (a) and (b) and says each part counts alone; the
-- statement conjoins the affirmative forms. This reduction separates them into two steps:
-- H1 is question (a) (C = 10^20 has a negative term), H2 is question (b) (C = 25 has
-- arbitrarily late negative terms). Neither step implies the other; main is their conjunction.

namespace OMA.R_positivity_order6_wildberger_sequences_R1

/-- Part (a): for C = 10^20 some term u_n^(C) with n >= 1 is negative. -/
def H1 : Prop := ∃ n : ℕ, 1 ≤ n ∧
  OMA.S_positivity_order6_wildberger_sequences.u (10 ^ 20) n < 0

/-- Part (b): for C = 25 negative terms occur at arbitrarily large indices. -/
def H2 : Prop := ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
  OMA.S_positivity_order6_wildberger_sequences.u 25 n < 0

theorem main : H1 → H2 → type_of% @OMA.S_positivity_order6_wildberger_sequences.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_positivity_order6_wildberger_sequences_R1
