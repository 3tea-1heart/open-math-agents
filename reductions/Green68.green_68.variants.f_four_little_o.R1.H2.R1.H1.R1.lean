import OMAReductions.R_Green68_green_68_variants_f_four_little_o_R1_H2_R1

/-!
Bisect H1 band (0, 300] at k = 150.
-/

namespace OMA.R_Green68_green_68_variants_f_four_little_o_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ k : ℕ, 0 < k → k ≤ 150 → ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p →
    k * Green68.maxNoThreeCollinear 4 p ≤ p ^ 3

def H2 : Prop :=
  ∀ k : ℕ, 150 < k → k ≤ 300 → ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p →
    k * Green68.maxNoThreeCollinear 4 p ≤ p ^ 3

theorem main : H1 → H2 → OMA.R_Green68_green_68_variants_f_four_little_o_R1_H2_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 150
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_Green68_green_68_variants_f_four_little_o_R1_H2_R1_H1_R1
