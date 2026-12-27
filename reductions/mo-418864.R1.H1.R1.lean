import OMAReductions.R_mo_418864_R1

/-!
Split H1 at a = 0.
-/

namespace OMA.R_mo_418864_R1_H1_R1

open Filter
open OMA.S_mo_418864

def H1 : Prop :=
  ∀ a b : ℤ, a ≤ 0 → a ≠ -1 → ¬ IsSquare a → b ≠ 0 →
    {p : ℕ | p.Prime ∧ 2 < p ∧ ¬ (p : ℤ) ∣ a ∧ ¬ (p : ℤ) ∣ b ∧
      ∃ s : ℕ, 0 < s ∧
        a ^ (p - 1) ≡ 1 [ZMOD (p : ℤ) ^ s] ∧
        ¬ a ^ (p - 1) ≡ 1 [ZMOD (p : ℤ) ^ (s + 1)] ∧
        ∃ k : ℕ, a ^ k ≡ b [ZMOD (p : ℤ) ^ s]}.Infinite

def H2 : Prop :=
  ∀ a b : ℤ, 0 < a → a ≠ -1 → ¬ IsSquare a → b ≠ 0 →
    {p : ℕ | p.Prime ∧ 2 < p ∧ ¬ (p : ℤ) ∣ a ∧ ¬ (p : ℤ) ∣ b ∧
      ∃ s : ℕ, 0 < s ∧
        a ^ (p - 1) ≡ 1 [ZMOD (p : ℤ) ^ s] ∧
        ¬ a ^ (p - 1) ≡ 1 [ZMOD (p : ℤ) ^ (s + 1)] ∧
        ∃ k : ℕ, a ^ k ≡ b [ZMOD (p : ℤ) ^ s]}.Infinite

theorem main : H1 → H2 → OMA.R_mo_418864_R1.H1 := by
  intro h1 h2 a b
  rcases le_or_gt a 0 with hle | hgt
  · exact h1 a b hle
  · exact h2 a b hgt

end OMA.R_mo_418864_R1_H1_R1
