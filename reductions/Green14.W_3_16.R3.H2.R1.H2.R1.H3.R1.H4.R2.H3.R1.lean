import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2

/-!
Split H3 on (c 0).val = 0.
-/

namespace OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H3_R1

def H1 : Prop :=
  ∀ c : ℕ → Fin 2, (c 0).val = 0 → ∀ p : ℕ, 100 ≤ p → p ≤ 102 →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

def H2 : Prop :=
  ∀ c : ℕ → Fin 2, (c 0).val ≠ 0 → ∀ p : ℕ, 100 ≤ p → p ≤ 102 →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

theorem main : H1 → H2 → OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2.H3 := by
  intro h1 h2 c
  by_cases h : (c 0).val = 0
  · exact h1 c h
  · exact h2 c h

end OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H3_R1
