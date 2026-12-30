import FormalConjectures.ErdosProblems.«28»

-- Reduction Erdos28.erdos_28.R4 of Erdős Problem 28
-- Credit: @adavidzh

namespace OMA.R_Erdos28_erdos_28_R4
open Erdos28
open Filter Set AdditiveCombinatorics
open scoped Pointwise

/-- First half. -/
def H1 : Prop :=
  ∀ (A : Set ℕ) (h : (A + A)ᶜ.Finite), A.Nonempty → limsup (fun (n : ℕ) => (sumRep A n : ℕ∞)) atTop = (⊤ : ℕ∞)

/-- Second half. -/
def H2 : Prop :=
  ∀ (A : Set ℕ) (h : (A + A)ᶜ.Finite), ¬ A.Nonempty → limsup (fun (n : ℕ) => (sumRep A n : ℕ∞)) atTop = (⊤ : ℕ∞)

theorem main : H1 → H2 →
    type_of% @Erdos28.erdos_28 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro A h
  by_cases hc : A.Nonempty
  · exact @h1 A h hc
  · exact @h2 A h hc

end OMA.R_Erdos28_erdos_28_R4
