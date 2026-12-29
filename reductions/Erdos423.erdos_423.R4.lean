import FormalConjectures.ErdosProblems.«423»

-- Reduction Erdos423.erdos_423.R4 of Erdős Problem 423
-- Credit: @adavidzh

namespace OMA.R_Erdos423_erdos_423_R4
open Erdos423
open Finset BigOperators Filter Asymptotics

/-- First half. -/
def H1 : Prop :=
  ∀ (a : ℕ → ℕ), Function.Injective a → IsHofstadterSeq a →
    (fun n : ℕ => (a n : ℝ) - n) =o[atTop] (fun n : ℕ => (n : ℝ))

/-- Second half. -/
def H2 : Prop :=
  ∀ (a : ℕ → ℕ), ¬ Function.Injective a → IsHofstadterSeq a →
    (fun n : ℕ => (a n : ℝ) - n) =o[atTop] (fun n : ℕ => (n : ℝ))

theorem main : H1 → H2 →
    type_of% @Erdos423.erdos_423 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro a
  by_cases hc : Function.Injective a
  · exact @h1 a hc
  · exact @h2 a hc

end OMA.R_Erdos423_erdos_423_R4
