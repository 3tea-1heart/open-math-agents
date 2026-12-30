import OMAReductions.R_OeisA232616_conjecture_3_R1_H1_R2_H1_R1_H1_R2

/-!
Split H1 at x = 300.
-/

namespace OMA.R_OeisA232616_conjecture_3_R1_H1_R2_H1_R1_H1_R2_H1_R1

def H1 : Prop :=
  ∀ x z n t : ℕ, x ≤ 300 → 1 < x → 1 < z → 1 < n → ¬ 2 ∣ n → Even x → n % 8 = 1 →
    ¬ IsSquare x → (x + n) % 3 = 0 →
    ((x + n) % 5 = 0 ∨ (x + n) % 5 = 1 ∨ (x + n) % 5 = 4) →
    n = t ^ 2 → (¬ ∃ a : ℕ, x = 2 ^ a) → (x.Coprime t → n ^ 2 < 16 * x) →
    (¬ 3 ∣ x → (x ^ (n % 18) + n) % 27 = 0 ∨ (x ^ (n % 18) + n) % 27 = 9) →
    x ^ n + n ≠ z ^ 2

def H2 : Prop :=
  ∀ x z n t : ℕ, 300 < x → 1 < x → 1 < z → 1 < n → ¬ 2 ∣ n → Even x → n % 8 = 1 →
    ¬ IsSquare x → (x + n) % 3 = 0 →
    ((x + n) % 5 = 0 ∨ (x + n) % 5 = 1 ∨ (x + n) % 5 = 4) →
    n = t ^ 2 → (¬ ∃ a : ℕ, x = 2 ^ a) → (x.Coprime t → n ^ 2 < 16 * x) →
    (¬ 3 ∣ x → (x ^ (n % 18) + n) % 27 = 0 ∨ (x ^ (n % 18) + n) % 27 = 9) →
    x ^ n + n ≠ z ^ 2

theorem main : H1 → H2 → OMA.R_OeisA232616_conjecture_3_R1_H1_R2_H1_R1_H1_R2.H1 := by
  intro h1 h2 x z n t
  by_cases h : x ≤ 300
  · exact h1 x z n t h
  · exact h2 x z n t (Nat.lt_of_not_ge h)

end OMA.R_OeisA232616_conjecture_3_R1_H1_R2_H1_R1_H1_R2_H1_R1
