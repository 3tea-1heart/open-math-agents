import OMAReductions.R_SymbolLengthMilnorKTheory_symbol_length_problem_variants_uniform_R2_H2_R1

/-!
Refine H2 at m = 600.
-/

namespace OMA.R_SymbolLengthMilnorKTheory_symbol_length_problem_variants_uniform_R2_H2_R1_H2_R1

open MilnorK

def H1 : Prop :=
  ∀ m n : ℕ, 300 < m → m ≤ 600 → 2 ≤ m → 2 ≤ n → ∃ k : ℕ, ∀ p : ℕ, p.Prime →
    k ∈ symbolLengthBounds (MvRatFunc (Fin m) ℂ) p n

def H2 : Prop :=
  ∀ m n : ℕ, 600 < m → 2 ≤ m → 2 ≤ n → ∃ k : ℕ, ∀ p : ℕ, p.Prime →
    k ∈ symbolLengthBounds (MvRatFunc (Fin m) ℂ) p n

theorem main : H1 → H2 → OMA.R_SymbolLengthMilnorKTheory_symbol_length_problem_variants_uniform_R2_H2_R1.H2 := by
  intro h1 h2 m n hlo
  by_cases h : m ≤ 600
  · exact h1 m n hlo h
  · exact h2 m n (Nat.lt_of_not_ge h)

end OMA.R_SymbolLengthMilnorKTheory_symbol_length_problem_variants_uniform_R2_H2_R1_H2_R1
