import OMAReductions.R_oeis_a396456_R1_H3_R1

/-!
Refine H2 at x = 600.
-/

namespace OMA.R_oeis_a396456_R1_H3_R1_H2_R1

open OMA.S_oeis_a396456

def H1 : Prop :=
  ∀ x y : ℕ, 300 < x → x ≤ 600 → PrimeComplete x → PrimeComplete y → x < y →
    (∀ a : ℕ, y ≠ x + 2^a) → nextPrime x = nextPrime y →
    (x,y) ∈ ([(90,96),(480,486),(4608,4620)] : List (ℕ × ℕ))

def H2 : Prop :=
  ∀ x y : ℕ, 600 < x → PrimeComplete x → PrimeComplete y → x < y →
    (∀ a : ℕ, y ≠ x + 2^a) → nextPrime x = nextPrime y →
    (x,y) ∈ ([(90,96),(480,486),(4608,4620)] : List (ℕ × ℕ))

theorem main : H1 → H2 → OMA.R_oeis_a396456_R1_H3_R1.H2 := by
  intro h1 h2 x y hlo
  by_cases h : x ≤ 600
  · exact h1 x y hlo h
  · exact h2 x y (Nat.lt_of_not_ge h)

end OMA.R_oeis_a396456_R1_H3_R1_H2_R1
