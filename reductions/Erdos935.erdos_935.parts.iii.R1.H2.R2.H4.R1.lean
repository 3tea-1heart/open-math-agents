import OMAReductions.R_Erdos935_erdos_935_parts_iii_R1_H2_R2

/-!
Split H4 at L = 300.
-/

namespace OMA.R_Erdos935_erdos_935_parts_iii_R1_H2_R2_H4_R1

open Filter
open scoped Classical

def H1 : Prop :=
  ∀ L : ℕ, L ≤ 300 → ∃ C : ℕ, ∀ b d t z y : ℕ, 1 < b → Squarefree b → 1 < d → Squarefree d →
    0 < z → 0 < y → t = b*z^2 → t^2 = 1 + d*y^2 →
    (∀ a w : ℕ, 0 < w → a^2 = 1 + d*w^2 → b ∣ a → t ≤ a) →
    (∀ p : ℕ, p.Prime → p ∣ b → L < p → p ∣ z) →
    (∀ p : ℕ, p.Prime → p ∣ d → L < p → p ∣ y) → b ≤ C ∧ d ≤ C

def H2 : Prop :=
  ∀ L : ℕ, 300 < L → ∃ C : ℕ, ∀ b d t z y : ℕ, 1 < b → Squarefree b → 1 < d → Squarefree d →
    0 < z → 0 < y → t = b*z^2 → t^2 = 1 + d*y^2 →
    (∀ a w : ℕ, 0 < w → a^2 = 1 + d*w^2 → b ∣ a → t ≤ a) →
    (∀ p : ℕ, p.Prime → p ∣ b → L < p → p ∣ z) →
    (∀ p : ℕ, p.Prime → p ∣ d → L < p → p ∣ y) → b ≤ C ∧ d ≤ C

theorem main : H1 → H2 → OMA.R_Erdos935_erdos_935_parts_iii_R1_H2_R2.H4 := by
  intro h1 h2 L
  by_cases h : L ≤ 300
  · exact h1 L h
  · exact h2 L (Nat.lt_of_not_ge h)

end OMA.R_Erdos935_erdos_935_parts_iii_R1_H2_R2_H4_R1
