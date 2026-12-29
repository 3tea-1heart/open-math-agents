import OMAStatements.S_mo_91692

-- Reduction mo-91692.R2 of Need there be infinitely many Gaussian primes along lines that contain at least one?
-- Credit: @adavidzh

namespace OMA.R_mo_91692_R2
open OMA.S_mo_91692

/-- First half. -/
def H1 : Prop :=
  ∀ (a b : ℤ), a < 0 → Prime (⟨a, b⟩ : GaussianInt) →
    {k : ℤ | Prime (⟨a, k⟩ : GaussianInt)}.Infinite ∧ {k : ℤ | Prime (⟨k, b⟩ : GaussianInt)}.Infinite

/-- Second half. -/
def H2 : Prop :=
  ∀ (a b : ℤ), ¬ (a < 0) → Prime (⟨a, b⟩ : GaussianInt) →
    {k : ℤ | Prime (⟨a, k⟩ : GaussianInt)}.Infinite ∧ {k : ℤ | Prime (⟨k, b⟩ : GaussianInt)}.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_91692.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro a b
  by_cases hc : a < 0
  · exact @h1 a b hc
  · exact @h2 a b hc

end OMA.R_mo_91692_R2
