import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H2_R2_H1_R1_H2_R1

/-!
Split H2 at x = 0.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (x y : ℤ), x ≤ 0 → ∀ (b : ℕ), 0 < x → y < x → -x < y → y ≠ 0 →
    ¬ (3 : ℤ) ∣ x + y → (5 : ℤ) ∣ x + y → ¬ (5 : ℤ) ∣ x → ¬ (5 : ℤ) ∣ y →
    11 ≤ b → ¬ 5 ∣ b → b % 30 = 11 → ((b : ℤ) ^ 3 - x ^ 4) % 5 = 0 →
    x.natAbs.Coprime y.natAbs → x.natAbs.Coprime b → y.natAbs.Coprime b →
    (x + y).natAbs.Coprime b →
    (∀ p : ℕ, p.Prime → p ∣ b → p % 5 = 1) →
    x ^ 4 - x ^ 3 * y + x ^ 2 * y ^ 2 - x * y ^ 3 + y ^ 4 ≠ 5 * (b : ℤ) ^ 3

def H2 : Prop :=
  ∀ (x y : ℤ), 0 < x → ∀ (b : ℕ), 0 < x → y < x → -x < y → y ≠ 0 →
    ¬ (3 : ℤ) ∣ x + y → (5 : ℤ) ∣ x + y → ¬ (5 : ℤ) ∣ x → ¬ (5 : ℤ) ∣ y →
    11 ≤ b → ¬ 5 ∣ b → b % 30 = 11 → ((b : ℤ) ^ 3 - x ^ 4) % 5 = 0 →
    x.natAbs.Coprime y.natAbs → x.natAbs.Coprime b → y.natAbs.Coprime b →
    (x + y).natAbs.Coprime b →
    (∀ p : ℕ, p.Prime → p ∣ b → p % 5 = 1) →
    x ^ 4 - x ^ 3 * y + x ^ 2 * y ^ 2 - x * y ^ 3 + y ^ 4 ≠ 5 * (b : ℤ) ^ 3

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H2_R2_H1_R1_H2_R1.H2 := by
  intro h1 h2 x y
  rcases le_or_gt x 0 with hle | hgt
  · exact h1 x y hle
  · exact h2 x y hgt

end OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1
