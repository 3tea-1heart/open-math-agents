import OMAReductions.R_Green14_W_3_17_R3_H2_R1_H1_R1_H2_R2

/-!
Split H4 on c 1000.
-/

namespace OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H2_R2_H4_R1

def H1 : Prop :=
  ∀ c : ℕ → Bool, c 1000 = true → c (128 + 5) = false →
    c (150 - 5) = false →
    c 128 = true →
    (∀ j : ℕ, j < 5 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

def H2 : Prop :=
  ∀ c : ℕ → Bool, c 1000 = false → c (128 + 5) = false →
    c (150 - 5) = false →
    c 128 = true →
    (∀ j : ℕ, j < 5 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

theorem main : H1 → H2 → OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H2_R2.H4 := by
  intro h1 h2 c
  cases h : c 1000
  · exact h2 c h
  · exact h1 c h

end OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H2_R2_H4_R1
