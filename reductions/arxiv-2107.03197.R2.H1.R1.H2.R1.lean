import OMAReductions.R_arxiv_2107_03197_R2_H1_R1

/-!
Split H2 by h ≤ 10000 vs 10000 < h.
-/

namespace OMA.R_arxiv_2107_03197_R2_H1_R1_H2_R1

def H1 : Prop :=
  ¬ ∃ h s d j k : ℕ, h ≤ 10000 ∧ (0 < h ∧ 0 < d ∧ d < h ∧ 2*h+d ≤ s ∧ Odd (s+d) ∧
    Nat.gcd (2*h) (Nat.gcd (s-d) (s+d)) = 1 ∧
    0 < j ∧ 3*j < h ∧ j < k ∧ j+k = 2*s ∧ j*k = h^2-d^2 ∧
    (∀ p : ℕ, p.Prime → p ≠ 2 →
      ((p ∣ 2*h ∧ p ∣ s-d) ∨ (p ∣ 2*h ∧ p ∣ s+d) ∨ (p ∣ s-d ∧ p ∣ s+d)) →
      p % 8 = 1) ∧
    IsSquare ((((h:ℤ)^2-(d:ℤ)^2)*((s:ℤ)^2-(h:ℤ)^2) : ℤ) : ℚ) ∧
    IsSquare ((8*(h:ℤ)^2+(s:ℤ)^2+(d:ℤ)^2+6*(s:ℤ)*(d:ℤ) : ℤ) : ℚ) ∧
    IsSquare ((8*(h:ℤ)^2+(s:ℤ)^2+(d:ℤ)^2-6*(s:ℤ)*(d:ℤ) : ℤ) : ℚ))

def H2 : Prop :=
  ¬ ∃ h s d j k : ℕ, 10000 < h ∧ (0 < h ∧ 0 < d ∧ d < h ∧ 2*h+d ≤ s ∧ Odd (s+d) ∧
    Nat.gcd (2*h) (Nat.gcd (s-d) (s+d)) = 1 ∧
    0 < j ∧ 3*j < h ∧ j < k ∧ j+k = 2*s ∧ j*k = h^2-d^2 ∧
    (∀ p : ℕ, p.Prime → p ≠ 2 →
      ((p ∣ 2*h ∧ p ∣ s-d) ∨ (p ∣ 2*h ∧ p ∣ s+d) ∨ (p ∣ s-d ∧ p ∣ s+d)) →
      p % 8 = 1) ∧
    IsSquare ((((h:ℤ)^2-(d:ℤ)^2)*((s:ℤ)^2-(h:ℤ)^2) : ℤ) : ℚ) ∧
    IsSquare ((8*(h:ℤ)^2+(s:ℤ)^2+(d:ℤ)^2+6*(s:ℤ)*(d:ℤ) : ℤ) : ℚ) ∧
    IsSquare ((8*(h:ℤ)^2+(s:ℤ)^2+(d:ℤ)^2-6*(s:ℤ)*(d:ℤ) : ℤ) : ℚ))

theorem main : H1 → H2 → OMA.R_arxiv_2107_03197_R2_H1_R1.H2 := by
  intro h1 h2 ⟨h, s, d, j, k, hS⟩
  by_cases hd : h ≤ 10000
  · exact h1 ⟨h, s, d, j, k, hd, hS⟩
  · exact h2 ⟨h, s, d, j, k, Nat.lt_of_not_ge hd, hS⟩

end OMA.R_arxiv_2107_03197_R2_H1_R1_H2_R1
