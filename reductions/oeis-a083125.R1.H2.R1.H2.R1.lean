import OMAReductions.R_oeis_a083125_R1_H2_R1

/-!
Split H2 at a 0 = 300.
-/

namespace OMA.R_oeis_a083125_R1_H2_R1_H2_R1

open OMA.S_oeis_a083125

def H1 : Prop :=
  ∀ a : ℕ → ℕ, a 0 ≤ 300 → IsA083125 a → ∃ d : ℕ, 0 < d ∧
    ∀ C : ℕ, 0 < C → ∀ B : ℕ, ∃ N : ℕ, B ≤ N ∧
      ∃ E : Finset ℕ, 2 * E.card < N ∧
        ∀ x : ℕ, 0 < x → x ≤ C * N^2 → x % (10^d) = 1 →
          x ∈ E ∨ ∃ n : ℕ, a n = x

def H2 : Prop :=
  ∀ a : ℕ → ℕ, 300 < a 0 → IsA083125 a → ∃ d : ℕ, 0 < d ∧
    ∀ C : ℕ, 0 < C → ∀ B : ℕ, ∃ N : ℕ, B ≤ N ∧
      ∃ E : Finset ℕ, 2 * E.card < N ∧
        ∀ x : ℕ, 0 < x → x ≤ C * N^2 → x % (10^d) = 1 →
          x ∈ E ∨ ∃ n : ℕ, a n = x

theorem main : H1 → H2 → OMA.R_oeis_a083125_R1_H2_R1.H2 := by
  intro h1 h2 a
  by_cases h : a 0 ≤ 300
  · exact h1 a h
  · exact h2 a (Nat.lt_of_not_ge h)

end OMA.R_oeis_a083125_R1_H2_R1_H2_R1
