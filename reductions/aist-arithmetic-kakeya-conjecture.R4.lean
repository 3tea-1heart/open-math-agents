import OMAStatements.S_aist_arithmetic_kakeya_conjecture

-- Reduction aist-arithmetic-kakeya-conjecture.R4 of Arithmetic Kakeya conjecture (Katz–Tao)
-- Credit: @adavidzh

namespace OMA.R_aist_arithmetic_kakeya_conjecture_R4
open OMA.S_aist_arithmetic_kakeya_conjecture

/-- First half. -/
def H1 : Prop :=
  ∀ (ε : ℝ), ε < 0 → 0 < ε →
      ∃ slopes : Finset ℚ, slopes.Nonempty ∧ (-1 : ℚ) ∉ slopes ∧
        ∀ (n : ℕ) (weight x y : Fin n → ℝ),
          (∀ i, 0 ≤ weight i) → (∑ i, weight i) = 1 →
          ∃ r ∈ slopes, entropy weight (fun i => x i - y i) ≤
            (1 + ε) * entropy weight (fun i => x i + (r : ℝ) * y i)

/-- Second half. -/
def H2 : Prop :=
  ∀ (ε : ℝ), ¬ (ε < 0) → 0 < ε →
      ∃ slopes : Finset ℚ, slopes.Nonempty ∧ (-1 : ℚ) ∉ slopes ∧
        ∀ (n : ℕ) (weight x y : Fin n → ℝ),
          (∀ i, 0 ≤ weight i) → (∑ i, weight i) = 1 →
          ∃ r ∈ slopes, entropy weight (fun i => x i - y i) ≤
            (1 + ε) * entropy weight (fun i => x i + (r : ℝ) * y i)

theorem main : H1 → H2 →
    type_of% @OMA.S_aist_arithmetic_kakeya_conjecture.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro ε
  by_cases hc : ε < 0
  · exact @h1 ε hc
  · exact @h2 ε hc

end OMA.R_aist_arithmetic_kakeya_conjecture_R4
