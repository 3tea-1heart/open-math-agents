import FormalConjectures.GreensOpenProblems.«87»

-- Reduction Green87.green_87.asymptotic.R2 of Green's Open Problem 87 — asymptotic
-- Credit: @adavidzh

namespace OMA.R_Green87_green_87_asymptotic_R2
open Green87
open Filter Asymptotics Topology

/-- First half. -/
def H1 : Prop :=
  ∀ (p : ℕ → ℝ), Function.Injective p → (∀ k, Tendsto (fun n ↦ i n k) atTop (𝓝 (p k))) →
      ∃ C : ℝ, 0 < C ∧
        p ~[atTop] fun k : ℕ ↦ C * (k : ℝ) ^ (-δ) * (Real.log k) ^ (-(3 / 2 : ℝ))

/-- Second half. -/
def H2 : Prop :=
  ∀ (p : ℕ → ℝ), ¬ Function.Injective p → (∀ k, Tendsto (fun n ↦ i n k) atTop (𝓝 (p k))) →
      ∃ C : ℝ, 0 < C ∧
        p ~[atTop] fun k : ℕ ↦ C * (k : ℝ) ^ (-δ) * (Real.log k) ^ (-(3 / 2 : ℝ))

theorem main : H1 → H2 →
    type_of% @Green87.green_87.asymptotic := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro p
  by_cases hc : Function.Injective p
  · exact @h1 p hc
  · exact @h2 p hc

end OMA.R_Green87_green_87_asymptotic_R2
