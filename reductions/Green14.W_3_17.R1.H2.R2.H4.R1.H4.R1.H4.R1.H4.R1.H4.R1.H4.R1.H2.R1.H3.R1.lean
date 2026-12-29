import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1

/-!
Split H3 on c 1000.
-/

namespace OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1

def H1 : Prop :=
  ∀ c : ℕ → Bool, c 1000 = true → c 137 = false → c 178 = false → c 100 = false →
    (c (128 + 0) = true ∧ c (150 - 0) = true ∧
        ∀ j : ℕ, j < 0 → c (128 + j) ≠ c (150 - j)) →
    (c (138 - 2) = c (139 + 2) ∧
      (∀ j : ℕ, j < 2 → c (138 - j) ≠ c (139 + j)) ∧
      (c (138 - 2) = true → 2 < 2) ∧
      (c (138 - 2) = false → 2 = 3 → c 138 ≠ c 136) ∧
      (c (138 - 2) = false → 2 = 4 → c 138 = c 137 ∧ c 136 = c 135 ∧ c 138 ≠ c 136)) →
    c 278 = false →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
        ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

def H2 : Prop :=
  ∀ c : ℕ → Bool, c 1000 = false → c 137 = false → c 178 = false → c 100 = false →
    (c (128 + 0) = true ∧ c (150 - 0) = true ∧
        ∀ j : ℕ, j < 0 → c (128 + j) ≠ c (150 - j)) →
    (c (138 - 2) = c (139 + 2) ∧
      (∀ j : ℕ, j < 2 → c (138 - j) ≠ c (139 + j)) ∧
      (c (138 - 2) = true → 2 < 2) ∧
      (c (138 - 2) = false → 2 = 3 → c 138 ≠ c 136) ∧
      (c (138 - 2) = false → 2 = 4 → c 138 = c 137 ∧ c 136 = c 135 ∧ c 138 ≠ c 136)) →
    c 278 = false →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
        ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

theorem main : H1 → H2 → OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1.H3 := by
  intro h1 h2 c
  cases h : c 1000
  · exact h2 c h
  · exact h1 c h

end OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1
