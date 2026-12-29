import OMAReductions.R_arxiv_2110_09029_R1_H2_R1

/-!
Split H2 at f.natDegree = 10.
-/

namespace OMA.R_arxiv_2110_09029_R1_H2_R1_H2_R1

open OMA.S_arxiv_2110_09029
open OMA.R_arxiv_2110_09029_R1

def H1 : Prop :=
  ∀ f : Polynomial ℤ, f.natDegree ≤ 10 → 3 ≤ f.natDegree → f.coeff 0 ≠ 0 →
    ∃ k : ℕ, 0 < k ∧
      ∀ (G : Type) [Group G] [Finite G] (α : MulAut G),
        (∀ g : G, α g = g → g = 1) → Nat.Coprime (Nat.card G) k →
        IsOrderedIdentity α f → FittingHeightLE G (irr f)

def H2 : Prop :=
  ∀ f : Polynomial ℤ, 10 < f.natDegree → 3 ≤ f.natDegree → f.coeff 0 ≠ 0 →
    ∃ k : ℕ, 0 < k ∧
      ∀ (G : Type) [Group G] [Finite G] (α : MulAut G),
        (∀ g : G, α g = g → g = 1) → Nat.Coprime (Nat.card G) k →
        IsOrderedIdentity α f → FittingHeightLE G (irr f)

theorem main : H1 → H2 → OMA.R_arxiv_2110_09029_R1_H2_R1.H2 := by
  intro h1 h2 f
  by_cases h : f.natDegree ≤ 10
  · exact h1 f h
  · exact h2 f (Nat.lt_of_not_ge h)

end OMA.R_arxiv_2110_09029_R1_H2_R1_H2_R1
