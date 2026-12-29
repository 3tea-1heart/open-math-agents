import OMAReductions.R_EulerBrick_cuboidThree_R1

/-!
Split H2 at a = 0.
-/

namespace OMA.R_EulerBrick_cuboidThree_R1_H2_R1

open Polynomial IntermediateField Finset

def H1 : Prop :=
  ∀ (a b c : ℤ), a ≤ 0 → gcd a (gcd b c) = 1 → 0 < a → 0 < b → 0 < c →
    a ≠ b → b ≠ c → c ≠ a → b * c ≠ a ^ 2 → a * c ≠ b ^ 2 →
    ∀ p : ℤ[X], p.Monic → p.natDegree = 2 → ¬ p ∣ (
      ((X - C (a ^ 2)) * (X + C (b ^ 2)) * (X + C (c ^ 2))) ^ 2
      + ((X - C (b ^ 2)) * (X + C (a ^ 2)) * (X + C (c ^ 2))) ^ 2
      - ((X - C (c ^ 2)) * (X + C (a ^ 2)) * (X + C (b ^ 2))) ^ 2)

def H2 : Prop :=
  ∀ (a b c : ℤ), 0 < a → gcd a (gcd b c) = 1 → 0 < a → 0 < b → 0 < c →
    a ≠ b → b ≠ c → c ≠ a → b * c ≠ a ^ 2 → a * c ≠ b ^ 2 →
    ∀ p : ℤ[X], p.Monic → p.natDegree = 2 → ¬ p ∣ (
      ((X - C (a ^ 2)) * (X + C (b ^ 2)) * (X + C (c ^ 2))) ^ 2
      + ((X - C (b ^ 2)) * (X + C (a ^ 2)) * (X + C (c ^ 2))) ^ 2
      - ((X - C (c ^ 2)) * (X + C (a ^ 2)) * (X + C (b ^ 2))) ^ 2)

theorem main : H1 → H2 → OMA.R_EulerBrick_cuboidThree_R1.H2 := by
  intro h1 h2 a b c
  rcases le_or_gt a 0 with hle | hgt
  · exact h1 a b c hle
  · exact h2 a b c hgt

end OMA.R_EulerBrick_cuboidThree_R1_H2_R1
