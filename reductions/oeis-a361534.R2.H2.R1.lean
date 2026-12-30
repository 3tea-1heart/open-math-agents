import OMAReductions.R_oeis_a361534_R2

/-!
Split H2 at a 0 = 300.
-/

namespace OMA.R_oeis_a361534_R2_H2_R1

open OMA.S_oeis_a361534

def H1 : Prop :=
  ∀ a : ℕ → ℕ, a 0 ≤ 300 → a 0 = 1 → a 1 = 2 → a 2 = 3 →
    (∀ n : ℕ, ∃ p : ℕ, IsChosenPrime (a n) (a (n + 1)) (a (n + 2)) p ∧
      IsLeast {v : ℕ | 0 < v ∧ p ∣ v ∧ ∀ j < n + 3, a j ≠ v} (a (n + 3))) →
    Set.BijOn a Set.univ (Set.Ioi 0)

def H2 : Prop :=
  ∀ a : ℕ → ℕ, 300 < a 0 → a 0 = 1 → a 1 = 2 → a 2 = 3 →
    (∀ n : ℕ, ∃ p : ℕ, IsChosenPrime (a n) (a (n + 1)) (a (n + 2)) p ∧
      IsLeast {v : ℕ | 0 < v ∧ p ∣ v ∧ ∀ j < n + 3, a j ≠ v} (a (n + 3))) →
    Set.BijOn a Set.univ (Set.Ioi 0)

theorem main : H1 → H2 → OMA.R_oeis_a361534_R2.H2 := by
  intro h1 h2 a
  by_cases h : a 0 ≤ 300
  · exact h1 a h
  · exact h2 a (Nat.lt_of_not_ge h)

end OMA.R_oeis_a361534_R2_H2_R1
