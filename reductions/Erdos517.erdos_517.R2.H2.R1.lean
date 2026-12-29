import OMAReductions.R_Erdos517_erdos_517_R2

/-!
Split H2 by ‖f 0‖ ≤ 1 vs 1 < ‖f 0‖.
-/

namespace OMA.R_Erdos517_erdos_517_R2_H2_R1

open Finset
open Erdos517NL4 in
open Complex Metric
open scoped Real
open Complex Polynomial Filter Topology Metric
open Finset Real
open Polynomial Metric Filter Topology Real

def H1 : Prop :=
  ∀ (f : ℂ → ℂ) (n : ℕ → ℕ) (a : ℕ → ℂ), ‖f 0‖ ≤ 1 → HasFabryGaps n → (∀ k, a k ≠ 0) →
    (∀ z, HasSum (fun k => a k * z ^ n k) (f z)) →
    ¬ Summable (fun k => (n k : ℝ)⁻¹) →
    (∀ A : ℝ, ∀ᶠ r in Filter.atTop, ∃ z : ℂ, ‖z‖ = r ∧ Real.exp (r ^ A) < ‖f z‖) →
    ∀ c x₀ : ℂ, f x₀ = c → {x | f x = c}.Infinite

def H2 : Prop :=
  ∀ (f : ℂ → ℂ) (n : ℕ → ℕ) (a : ℕ → ℂ), 1 < ‖f 0‖ → HasFabryGaps n → (∀ k, a k ≠ 0) →
    (∀ z, HasSum (fun k => a k * z ^ n k) (f z)) →
    ¬ Summable (fun k => (n k : ℝ)⁻¹) →
    (∀ A : ℝ, ∀ᶠ r in Filter.atTop, ∃ z : ℂ, ‖z‖ = r ∧ Real.exp (r ^ A) < ‖f z‖) →
    ∀ c x₀ : ℂ, f x₀ = c → {x | f x = c}.Infinite

theorem main : H1 → H2 → OMA.R_Erdos517_erdos_517_R2.H2 := by
  intro h1 h2 f n a
  by_cases h : ‖f 0‖ ≤ 1
  · exact h1 f n a h
  · exact h2 f n a (lt_of_not_ge h)

end OMA.R_Erdos517_erdos_517_R2_H2_R1
