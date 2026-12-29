import FormalConjectures.ErdosProblems.«951»

-- Reduction Erdos951.erdos_951.R5 of Erdős Problem 951
-- Credit: @adavidzh

namespace OMA.R_Erdos951_erdos_951_R5
open Erdos951
open scoped Finsupp Nat.Prime Topology
open Filter

/-- First half. -/
def H1 : Prop :=
  ∀ (a : ℕ → ℝ), Function.Injective a → 1 < a 0 → StrictMono a → Erdos951Prop a →
      ∀ᶠ (x : ℝ) in Filter.atTop, {i : ℕ | a i ≤ x}.ncard ≤ π ⌊x⌋₊

/-- Second half. -/
def H2 : Prop :=
  ∀ (a : ℕ → ℝ), ¬ Function.Injective a → 1 < a 0 → StrictMono a → Erdos951Prop a →
      ∀ᶠ (x : ℝ) in Filter.atTop, {i : ℕ | a i ≤ x}.ncard ≤ π ⌊x⌋₊

theorem main : H1 → H2 →
    type_of% @Erdos951.erdos_951 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro a
  by_cases hc : Function.Injective a
  · exact @h1 a hc
  · exact @h2 a hc

end OMA.R_Erdos951_erdos_951_R5
