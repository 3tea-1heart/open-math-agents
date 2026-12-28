import OMAReductions.R_Erdos517_erdos_517_R4

/-!
Split H2 at c.re = 0.
-/

namespace OMA.R_Erdos517_erdos_517_R4_H2_R1

open Polynomial Filter Topology

def H1 : Prop :=
  ∀ (c : ℂ), c.re ≤ 0 → ∀ (P : ℂ[X]) (h : ℂ → ℂ) (n : ℕ → ℕ) (a : ℕ → ℂ), P ≠ 0 → Differentiable ℂ h →
    (∀ Q : ℂ[X], ∃ z, h z ≠ Q.eval z) → (∃ d C : ℝ, ∀ z, ‖h z‖ ≤ C * Real.exp (‖z‖ ^ d)) →
    HasFabryGaps n → (∀ k, a k ≠ 0) →
    (∀ z, HasSum (fun k => a k * z ^ n k) (c + P.eval z * Complex.exp (h z))) → False

def H2 : Prop :=
  ∀ (c : ℂ), 0 < c.re → ∀ (P : ℂ[X]) (h : ℂ → ℂ) (n : ℕ → ℕ) (a : ℕ → ℂ), P ≠ 0 → Differentiable ℂ h →
    (∀ Q : ℂ[X], ∃ z, h z ≠ Q.eval z) → (∃ d C : ℝ, ∀ z, ‖h z‖ ≤ C * Real.exp (‖z‖ ^ d)) →
    HasFabryGaps n → (∀ k, a k ≠ 0) →
    (∀ z, HasSum (fun k => a k * z ^ n k) (c + P.eval z * Complex.exp (h z))) → False

theorem main : H1 → H2 → OMA.R_Erdos517_erdos_517_R4.H2 := by
  intro h1 h2 c
  rcases le_or_gt c.re 0 with hle | hgt
  · exact h1 c hle
  · exact h2 c hgt

end OMA.R_Erdos517_erdos_517_R4_H2_R1
