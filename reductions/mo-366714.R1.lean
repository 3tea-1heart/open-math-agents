import OMAStatements.S_mo_366714

-- Reduction mo-366714.R1 of Quadratic non-residues in elliptic divisibility sequences
-- Credit: @adavidzh

namespace OMA.R_mo_366714_R1
open OMA.S_mo_366714

/-- First half. -/
def H1 : Prop :=
  ∀ (a b : ℤ), a < 0 → 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
      ∀ P : (E a b).toAffine.Point, ¬ IsOfFinAddOrder P →
        ∃ S : Finset ℕ, ∀ p : ℕ, (hp : p.Prime) → p ∉ S →
          ∃ n : ℕ, 0 < n ∧
            haveI := Fact.mk hp
            legendreSym p (d (n • P) : ℤ) = -1

/-- Second half. -/
def H2 : Prop :=
  ∀ (a b : ℤ), ¬ (a < 0) → 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
      ∀ P : (E a b).toAffine.Point, ¬ IsOfFinAddOrder P →
        ∃ S : Finset ℕ, ∀ p : ℕ, (hp : p.Prime) → p ∉ S →
          ∃ n : ℕ, 0 < n ∧
            haveI := Fact.mk hp
            legendreSym p (d (n • P) : ℤ) = -1

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_366714.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro a b
  by_cases hc : a < 0
  · exact @h1 a b hc
  · exact @h2 a b hc

end OMA.R_mo_366714_R1
