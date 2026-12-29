import OMAReductions.R_Green14_W_3_16_R2_H3_R1

/-!
Split H2 by c 50 = true vs c 50 = false.
-/

namespace OMA.R_Green14_W_3_16_R2_H3_R1_H2_R1

def H1 : Prop :=
  ∀ (c : ℕ → Bool) (i : ℕ), c 50 = true → 112 ≤ i → i ≤ 113 → c i = true →
    (∀ j, 111 ≤ j → j < i → c j = false) →
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t ≤ 2, c (a + t * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t ≤ 15, c (a + t * d) = false) →
    (∀ n o : ℕ, n = 233 ∨ n = 238 → o + n ≤ 238 →
      (∃ a d : ℕ, 0 < d ∧ a + 2 * d < n ∧ ∀ t ≤ 2,
        c (o + (a + t * d)) = true ∨ c (o + (n - 1 - (a + t * d))) = true) ∧
      (∃ a d : ℕ, 0 < d ∧ a + 15 * d < n ∧ ∀ t ≤ 15,
        c (o + (a + t * d)) = false ∨ c (o + (n - 1 - (a + t * d))) = false)) →
    False

def H2 : Prop :=
  ∀ (c : ℕ → Bool) (i : ℕ), c 50 = false → 112 ≤ i → i ≤ 113 → c i = true →
    (∀ j, 111 ≤ j → j < i → c j = false) →
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t ≤ 2, c (a + t * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t ≤ 15, c (a + t * d) = false) →
    (∀ n o : ℕ, n = 233 ∨ n = 238 → o + n ≤ 238 →
      (∃ a d : ℕ, 0 < d ∧ a + 2 * d < n ∧ ∀ t ≤ 2,
        c (o + (a + t * d)) = true ∨ c (o + (n - 1 - (a + t * d))) = true) ∧
      (∃ a d : ℕ, 0 < d ∧ a + 15 * d < n ∧ ∀ t ≤ 15,
        c (o + (a + t * d)) = false ∨ c (o + (n - 1 - (a + t * d))) = false)) →
    False

theorem main : H1 → H2 → OMA.R_Green14_W_3_16_R2_H3_R1.H2 := by
  intro h1 h2 c i
  by_cases h : c 50 = true
  · exact h1 c i h
  · exact h2 c i (Bool.eq_false_iff.mpr h)

end OMA.R_Green14_W_3_16_R2_H3_R1_H2_R1
