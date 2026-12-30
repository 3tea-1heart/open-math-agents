import OMAReductions.R_oeis_a383941_R1

/-!
Split H2 by 3 ∈ P vs 3 ∉ P.
-/

namespace OMA.R_oeis_a383941_R1_H2_R1

open OMA.S_oeis_a383941

def H1 : Prop :=
  ∀ (P : Finset ℕ), 3 ∈ P → 2 ≤ P.card → 2 ∉ P → (∀ p ∈ P, p.Prime) →
    ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∀ p ∈ P, ¬ p ∣ a n ∧ ¬ p ∣ (terms n).sum

def H2 : Prop :=
  ∀ (P : Finset ℕ), 3 ∉ P → 2 ≤ P.card → 2 ∉ P → (∀ p ∈ P, p.Prime) →
    ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∀ p ∈ P, ¬ p ∣ a n ∧ ¬ p ∣ (terms n).sum

theorem main : H1 → H2 → OMA.R_oeis_a383941_R1.H2 := by
  intro h1 h2 P
  by_cases h : 3 ∈ P
  · exact h1 P h
  · exact h2 P (h)

end OMA.R_oeis_a383941_R1_H2_R1
