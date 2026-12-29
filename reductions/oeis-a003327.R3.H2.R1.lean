import OMAReductions.R_oeis_a003327_R3

/-!
Split H2 at n = 7373170280150.
-/

namespace OMA.R_oeis_a003327_R3_H2_R1

open OMA.S_oeis_a003327 (IsSumOfFourPositiveCubes)

def H1 : Prop :=
  ∀ n : ℕ, 7373170279850 < n → n ≤ 7373170280150 → (∃ a b c : ℕ, n = a^3 + b^3 + c^3) →
    (∀ q d : ℕ, 1 < d → n = q * d^3 → q ≤ 7373170279850) →
    IsSumOfFourPositiveCubes n

def H2 : Prop :=
  ∀ n : ℕ, 7373170280150 < n → (∃ a b c : ℕ, n = a^3 + b^3 + c^3) →
    (∀ q d : ℕ, 1 < d → n = q * d^3 → q ≤ 7373170279850) →
    IsSumOfFourPositiveCubes n

theorem main : H1 → H2 → OMA.R_oeis_a003327_R3.H2 := by
  intro h1 h2 n hn
  by_cases h : n ≤ 7373170280150
  · exact h1 n hn h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a003327_R3_H2_R1
