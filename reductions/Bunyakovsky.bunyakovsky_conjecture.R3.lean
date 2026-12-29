import FormalConjectures.Wikipedia.Bunyakovsky

-- Reduction Bunyakovsky.bunyakovsky_conjecture.R3 of Bunyakovsky conjecture
-- Credit: @adavidzh

namespace OMA.R_Bunyakovsky_bunyakovsky_conjecture_R3
open Bunyakovsky
open Polynomial

/-- First half. -/
def H1 : Prop :=
  ∀ (f : ℤ[X]), Nonempty (ℤ[X]) → BunyakovskyCondition f ∧ SchinzelCondition {f} →
    Infinite {n : ℕ | (f.eval (n : ℤ)).natAbs.Prime}

/-- Second half. -/
def H2 : Prop :=
  ∀ (f : ℤ[X]), ¬ Nonempty (ℤ[X]) → BunyakovskyCondition f ∧ SchinzelCondition {f} →
    Infinite {n : ℕ | (f.eval (n : ℤ)).natAbs.Prime}

theorem main : H1 → H2 →
    type_of% @Bunyakovsky.bunyakovsky_conjecture := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro f
  by_cases hc : Nonempty (ℤ[X])
  · exact @h1 f hc
  · exact @h2 f hc

end OMA.R_Bunyakovsky_bunyakovsky_conjecture_R3
