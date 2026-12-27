import OMAReductions.R_Green14_W_3_16_R2_H3_R1

/-!
Split H1 on c 1000.
-/

namespace OMA.R_Green14_W_3_16_R2_H3_R1_H1_R1

def H1 : Prop :=
  ∀ c : ℕ → Bool, c 1000 = true → c 111 = true →
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t ≤ 2, c (a + t * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t ≤ 15, c (a + t * d) = false) →
    (∀ n o : ℕ, n = 233 ∨ n = 238 → o + n ≤ 238 →
      (∃ a d : ℕ, 0 < d ∧ a + 2 * d < n ∧ ∀ t ≤ 2,
        c (o + (a + t * d)) = true ∨ c (o + (n - 1 - (a + t * d))) = true) ∧
      (∃ a d : ℕ, 0 < d ∧ a + 15 * d < n ∧ ∀ t ≤ 15,
        c (o + (a + t * d)) = false ∨ c (o + (n - 1 - (a + t * d))) = false)) →
    False

def H2 : Prop :=
  ∀ c : ℕ → Bool, c 1000 = false → c 111 = true →
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t ≤ 2, c (a + t * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t ≤ 15, c (a + t * d) = false) →
    (∀ n o : ℕ, n = 233 ∨ n = 238 → o + n ≤ 238 →
      (∃ a d : ℕ, 0 < d ∧ a + 2 * d < n ∧ ∀ t ≤ 2,
        c (o + (a + t * d)) = true ∨ c (o + (n - 1 - (a + t * d))) = true) ∧
      (∃ a d : ℕ, 0 < d ∧ a + 15 * d < n ∧ ∀ t ≤ 15,
        c (o + (a + t * d)) = false ∨ c (o + (n - 1 - (a + t * d))) = false)) →
    False

theorem main : H1 → H2 → OMA.R_Green14_W_3_16_R2_H3_R1.H1 := by
  intro h1 h2 c
  cases h : c 1000
  · exact h2 c h
  · exact h1 c h

end OMA.R_Green14_W_3_16_R2_H3_R1_H1_R1
