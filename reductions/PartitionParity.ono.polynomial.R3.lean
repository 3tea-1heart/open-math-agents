import FormalConjectures.Paper.PartitionParity

-- Reduction PartitionParity.ono.polynomial.R3 of Parities of partition numbers — polynomial
-- Credit: @adavidzh

namespace OMA.R_PartitionParity_ono_polynomial_R3
open PartitionParity
open Nat Real Filter Topology Asymptotics Polynomial

/-- First half. -/
def H1 : Prop :=
  ∀ (g : ℚ[X]) (hg : 0 < g.natDegree) (hint : ∀ n : ℕ, ∃ k : ℤ, g.eval (n : ℚ) = k) (hpos : ∀ᶠ n : ℕ in atTop, 0 < g.eval (n : ℚ)), Nonempty (ℚ[X]) → {n : ℕ | Even (partitionNumber ⌊g.eval (n : ℚ)⌋₊)}.Infinite ∧
    {n : ℕ | Odd (partitionNumber ⌊g.eval (n : ℚ)⌋₊)}.Infinite

/-- Second half. -/
def H2 : Prop :=
  ∀ (g : ℚ[X]) (hg : 0 < g.natDegree) (hint : ∀ n : ℕ, ∃ k : ℤ, g.eval (n : ℚ) = k) (hpos : ∀ᶠ n : ℕ in atTop, 0 < g.eval (n : ℚ)), ¬ Nonempty (ℚ[X]) → {n : ℕ | Even (partitionNumber ⌊g.eval (n : ℚ)⌋₊)}.Infinite ∧
    {n : ℕ | Odd (partitionNumber ⌊g.eval (n : ℚ)⌋₊)}.Infinite

theorem main : H1 → H2 →
    type_of% @PartitionParity.ono.polynomial := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro g hg hint hpos
  by_cases hc : Nonempty (ℚ[X])
  · exact @h1 g hg hint hpos hc
  · exact @h2 g hg hint hpos hc

end OMA.R_PartitionParity_ono_polynomial_R3
