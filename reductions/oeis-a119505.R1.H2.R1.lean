import OMAReductions.R_oeis_a119505_R1

/-!
Split H2 by N ≤ 10000 vs 10000 < N.
-/

namespace OMA.R_oeis_a119505_R1_H2_R1

open OMA.S_oeis_a119505

def H1 : Prop :=
  ¬ ∃ N p : ℕ, N ≤ 10000 ∧ (0 < p ∧ ∀ n, N ≤ n → a (n + p) = a n)

def H2 : Prop :=
  ¬ ∃ N p : ℕ, 10000 < N ∧ (0 < p ∧ ∀ n, N ≤ n → a (n + p) = a n)

theorem main : H1 → H2 → OMA.R_oeis_a119505_R1.H2 := by
  intro h1 h2 ⟨N, p, hS⟩
  by_cases hd : N ≤ 10000
  · exact h1 ⟨N, p, hd, hS⟩
  · exact h2 ⟨N, p, Nat.lt_of_not_ge hd, hS⟩

end OMA.R_oeis_a119505_R1_H2_R1
