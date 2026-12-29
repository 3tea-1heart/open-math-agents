import FormalConjectures.Wikipedia.Schinzel

-- Reduction Schinzel.schinzel_conjecture.R2 of Schinzel conjecture (H hypothesis)
-- Credit: @adavidzh

namespace OMA.R_Schinzel_schinzel_conjecture_R2
open Schinzel
open Polynomial

/-- First half. -/
def H1 : Prop :=
  ∀ (fs : Finset ℤ[X]) (hfs : ∀ f ∈ fs, BunyakovskyCondition f) (hfs' : SchinzelCondition fs), fs.Nonempty → Infinite {n : ℕ | ∀ f ∈ fs, (f.eval (n : ℤ)).natAbs.Prime}

/-- Second half. -/
def H2 : Prop :=
  ∀ (fs : Finset ℤ[X]) (hfs : ∀ f ∈ fs, BunyakovskyCondition f) (hfs' : SchinzelCondition fs), ¬ fs.Nonempty → Infinite {n : ℕ | ∀ f ∈ fs, (f.eval (n : ℤ)).natAbs.Prime}

theorem main : H1 → H2 →
    type_of% @Schinzel.schinzel_conjecture := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro fs hfs hfs'
  by_cases hc : fs.Nonempty
  · exact @h1 fs hfs hfs' hc
  · exact @h2 fs hfs hfs' hc

end OMA.R_Schinzel_schinzel_conjecture_R2
