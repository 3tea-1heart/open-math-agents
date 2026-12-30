import OMAReductions.R_mo_462681_R2

/-!
Split H2 at Module.finrank ℚ K = 2.
-/

namespace OMA.R_mo_462681_R2_H2_R1

open Finset Filter Polynomial
open NumberField
open Classical

def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (a : 𝓞 K), Module.finrank ℚ K ≤ 2 → (∀ m : ℤ, a ≠ m) →
    ∀ δ : ℝ, 0 < δ → ∀ᶠ B : ℕ in atTop, ∀ᶠ X : ℕ in atTop,
    ∀ S : Finset (Σ p : ℕ, 𝓞 K →+* ZMod p),
      (∀ u, u ∈ S ↔ u.1.Prime ∧ B < u.1 ∧ u.1 ≤ X) →
      0 ≤ ∑ u ∈ S, (Real.cos (2 * Real.pi * ((u.2 a).val : ℝ) / u.1) + δ)

variable {K : Type} [Field K] [NumberField K]

def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (a : 𝓞 K), 2 < Module.finrank ℚ K → (∀ m : ℤ, a ≠ m) →
    ∀ δ : ℝ, 0 < δ → ∀ᶠ B : ℕ in atTop, ∀ᶠ X : ℕ in atTop,
    ∀ S : Finset (Σ p : ℕ, 𝓞 K →+* ZMod p),
      (∀ u, u ∈ S ↔ u.1.Prime ∧ B < u.1 ∧ u.1 ≤ X) →
      0 ≤ ∑ u ∈ S, (Real.cos (2 * Real.pi * ((u.2 a).val : ℝ) / u.1) + δ)

variable {K : Type} [Field K] [NumberField K]

theorem main : H1 → H2 → OMA.R_mo_462681_R2.H2 := by
  intro h1 h2 K _ _ a
  by_cases h : Module.finrank ℚ K ≤ 2
  · exact h1 K a h
  · exact h2 K a (Nat.lt_of_not_ge h)

end OMA.R_mo_462681_R2_H2_R1
