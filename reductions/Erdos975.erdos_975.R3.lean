import FormalConjectures.ErdosProblems.«975»

-- Reduction Erdos975.erdos_975.R3 of Erdős Problem 975
-- Credit: @adavidzh

namespace OMA.R_Erdos975_erdos_975_R3
open Erdos975
open Filter Real Polynomial
open scoped ArithmeticFunction.sigma Topology

/-- First half. -/
def H1 : Prop :=
  ∀ (f : ℤ[X]), Nonempty (ℤ[X]) → f.natDegree ≠ 0 → Irreducible f → (∀ᶠ n in atTop, 1 ≤ f.eval n) →
    ∃ c > (0 : ℝ), Tendsto (fun x ↦ Erdos975Sum f x / (x * log x)) atTop (𝓝 c)

/-- Second half. -/
def H2 : Prop :=
  ∀ (f : ℤ[X]), ¬ Nonempty (ℤ[X]) → f.natDegree ≠ 0 → Irreducible f → (∀ᶠ n in atTop, 1 ≤ f.eval n) →
    ∃ c > (0 : ℝ), Tendsto (fun x ↦ Erdos975Sum f x / (x * log x)) atTop (𝓝 c)

theorem main : H1 → H2 →
    type_of% @Erdos975.erdos_975 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro f
  by_cases hc : Nonempty (ℤ[X])
  · exact @h1 f hc
  · exact @h2 f hc

end OMA.R_Erdos975_erdos_975_R3
