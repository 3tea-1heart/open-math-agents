import OMAReductions.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1

/-!
Split H4 by c 50 = true vs c 50 = false.
-/

namespace OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1

def H1 : Prop :=
  ∀ (c : ℕ → Bool) (k : ℕ), c 50 = true → c 0 = true →
    ((c (128 + k) = true ∧ k < 1) ∨ (c (128 + k) = false ∧ k < 3)) →
    c (128 + k) = c (150 - k) →
    (∀ j : ℕ, j < k → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    (∀ n h o : ℕ, ((n = 257 ∧ h = 129) ∨ (n = 280 ∧ h = 140)) → o + h ≤ 279 →
      ∃ (b : Bool) (a d : ℕ), 0 < d ∧ a < h ∧ h ≤ a + (if b then 2 else 16) * d ∧
        a + (if b then 2 else 16) * d < n ∧
        ∀ t : ℕ, t ≤ (if b then 2 else 16) →
          c (o + min (a + t * d) (n - 1 - (a + t * d))) = b) →
    False

def H2 : Prop :=
  ∀ (c : ℕ → Bool) (k : ℕ), c 50 = false → c 0 = true →
    ((c (128 + k) = true ∧ k < 1) ∨ (c (128 + k) = false ∧ k < 3)) →
    c (128 + k) = c (150 - k) →
    (∀ j : ℕ, j < k → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    (∀ n h o : ℕ, ((n = 257 ∧ h = 129) ∨ (n = 280 ∧ h = 140)) → o + h ≤ 279 →
      ∃ (b : Bool) (a d : ℕ), 0 < d ∧ a < h ∧ h ≤ a + (if b then 2 else 16) * d ∧
        a + (if b then 2 else 16) * d < n ∧
        ∀ t : ℕ, t ≤ (if b then 2 else 16) →
          c (o + min (a + t * d) (n - 1 - (a + t * d))) = b) →
    False

theorem main : H1 → H2 → OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1.H4 := by
  intro h1 h2 c k
  by_cases h : c 50 = true
  · exact h1 c k h
  · exact h2 c k (Bool.eq_false_iff.mpr h)

end OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1
