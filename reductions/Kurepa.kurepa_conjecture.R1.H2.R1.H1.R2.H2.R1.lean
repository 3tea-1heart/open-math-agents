import OMAReductions.R_Kurepa_kurepa_conjecture_R1_H2_R1_H1_R2

/-!
Split H2 at p = 300.
-/

namespace OMA.R_Kurepa_kurepa_conjecture_R1_H2_R1_H1_R2_H2_R1

open Finset Polynomial
open scoped BigOperators

def H1 : Prop :=
  ∀ (p : ℕ), p ≤ 300 → ∀ [Fact p.Prime], 50000 < p → p % 4 = 1 →
    ∀ f : ZMod p → ZMod p, (∀ x, f (x+1) = 1-(x+1)*f x) →
      ∃ h : ℕ, p + h.choose 3 <
        h * (-(∑ j ∈ range ((p-1)/2), ∑ x : ZMod p, (2*f x-1)^(2*(j+1)))).val

def H2 : Prop :=
  ∀ (p : ℕ), 300 < p → ∀ [Fact p.Prime], 50000 < p → p % 4 = 1 →
    ∀ f : ZMod p → ZMod p, (∀ x, f (x+1) = 1-(x+1)*f x) →
      ∃ h : ℕ, p + h.choose 3 <
        h * (-(∑ j ∈ range ((p-1)/2), ∑ x : ZMod p, (2*f x-1)^(2*(j+1)))).val

theorem main : H1 → H2 → OMA.R_Kurepa_kurepa_conjecture_R1_H2_R1_H1_R2.H2 := by
  intro h1 h2 p
  by_cases h : p ≤ 300
  · exact h1 p h
  · exact h2 p (Nat.lt_of_not_ge h)

end OMA.R_Kurepa_kurepa_conjecture_R1_H2_R1_H1_R2_H2_R1
