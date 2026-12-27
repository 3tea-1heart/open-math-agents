import OMAReductions.R_OeisA219055_conjecture_2_R1

/-!
Split H1 at d₁ = 0.
-/

namespace OMA.R_OeisA219055_conjecture_2_R1_H1_R1

def H1 : Prop :=
  ∀ d₁ d₂ : ℤ, d₁ ≤ 0 → 6 ∣ d₁ → 6 ∣ d₂ →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      ∃ p q p' q' : ℕ, q < p ∧ p.Prime ∧ q.Prime ∧ p'.Prime ∧ q'.Prime ∧
        (p : ℤ) - d₁ = p' ∧ (q : ℤ) + d₂ = q' ∧ n = p + (1 + n % 2) * q

def H2 : Prop :=
  ∀ d₁ d₂ : ℤ, 0 < d₁ → 6 ∣ d₁ → 6 ∣ d₂ →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      ∃ p q p' q' : ℕ, q < p ∧ p.Prime ∧ q.Prime ∧ p'.Prime ∧ q'.Prime ∧
        (p : ℤ) - d₁ = p' ∧ (q : ℤ) + d₂ = q' ∧ n = p + (1 + n % 2) * q

theorem main : H1 → H2 → OMA.R_OeisA219055_conjecture_2_R1.H1 := by
  intro h1 h2 d₁ d₂
  rcases le_or_gt d₁ 0 with hle | hgt
  · exact h1 d₁ d₂ hle
  · exact h2 d₁ d₂ hgt

end OMA.R_OeisA219055_conjecture_2_R1_H1_R1
