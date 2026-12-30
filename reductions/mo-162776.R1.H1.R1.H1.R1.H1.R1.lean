import OMAReductions.R_mo_162776_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_162776_R1_H1_R1_H1_R1_H1_R1

open OMA.S_mo_162776 Set Function

-- The open step tests only one finite return on a compact initial set.
-- Intermediate trajectories may leave U. Neither forward invariance nor
-- solutions for unbounded time are required. In particular U may be a box.
def H1 : Prop :=
  ∀ (d r : ℕ), 0 < d → 0 < r → ∀ v : Space d → Space d, ContDiff ℝ r v →
    HasLocallyBoundedTrajectories v →
    ∀ ε : Space d → ℝ, Continuous ε → (∀ x, 0 < ε x) →
      ∀ a : ℝ, 0 ≤ a →
        ∃ (R : ℝ) (q : Space d → Space d) (U : Set (Space d)) (T : ℝ)
          (ψ : Space d → ℝ → Space d),
          ContDiff ℝ r q ∧
          (∀ x, ‖x‖ ≤ a + 1 / 4 ∨ R ≤ ‖x‖ → q x = 0) ∧
          (∀ k ≤ r, ∀ x, ‖iteratedFDeriv ℝ k q x‖ < ε x) ∧
          Metric.closedBall (0 : Space d) a ⊆ U ∧ IsCompact (closure U) ∧ 0 < T ∧
          (∀ x ∈ closure U, ψ x 0 = x) ∧
          MapsTo (fun x => ψ x T) (closure U) U ∧
          ContinuousOn (uncurry ψ) (closure U ×ˢ Icc 0 T) ∧
          (∀ t ∈ Icc 0 T, IsOpen ((fun x => ψ x t) '' U)) ∧
          (∀ x ∈ closure U, ∀ t ∈ Icc 0 T,
            HasDerivWithinAt (ψ x) (v (ψ x t) + q (ψ x t)) (Icc 0 T) t)

def H2 : Prop :=
  ∀ (d : ℕ) (w : Space d → Space d) (U : Set (Space d)) (T : ℝ)
    (ψ : Space d → ℝ → Space d),
    0 < T → IsCompact (closure U) →
    (∀ x ∈ closure U, ψ x 0 = x) →
    MapsTo (fun x => ψ x T) (closure U) U →
    ContinuousOn (uncurry ψ) (closure U ×ˢ Icc 0 T) →
    (∀ t ∈ Icc 0 T, IsOpen ((fun x => ψ x t) '' U)) →
    (∀ x ∈ closure U, ∀ t ∈ Icc 0 T, HasDerivWithinAt (ψ x) (w (ψ x t)) (Icc 0 T) t) →
    ∃ W : Set (Space d), ∃ Φ : Space d → ℝ → Space d,
      IsOpen W ∧ U ⊆ W ∧ IsCompact (closure W) ∧
      (∀ x ∈ closure W, Φ x 0 = x ∧
        ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (Φ x) (w (Φ x t)) (Ici 0) t ∧
          Φ x t ∈ closure W) ∧
      (∀ x ∈ W, ∀ t ∈ Ici (0 : ℝ), Φ x t ∈ W) ∧
      closure ((fun x => Φ x T) '' closure W) ⊆ W

theorem main : H1 → H2 → OMA.R_mo_162776_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 d r hd hr v hv hbounded ε hε hpos a ha
  obtain ⟨R, q, U, T, ψ, hq, hqs, hqε, haU, hU, hT, hzero, hret, hc, ho, hD⟩ :=
    h1 d r hd hr v hv hbounded ε hε hpos a ha
  obtain ⟨W, Φ, hWo, hUW, hWc, hΦ, hΦW, hretW⟩ :=
    h2 d (fun x => v x + q x) U T ψ hT hU hzero hret hc ho hD
  obtain ⟨B, hB⟩ := (Metric.isBounded_iff_subset_ball (0 : Space d)).1 hWc.isBounded
  let b := max B (max (a + 1) (R + 1 / 4))
  have hB' : B ≤ b := le_max_left _ _
  have hab : a + 1 ≤ b := (le_max_left _ _).trans (le_max_right _ _)
  have hRb : R + 1 / 4 ≤ b := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨b, q, W, T, Φ, hab, hq, ?_, hqε, hWo, haU.trans hUW, ?_, hT, hΦ, hΦW, hretW⟩
  · intro x hx
    exact hqs x (hx.imp_right fun hx' => by linarith)
  · exact subset_closure.trans (hB.trans (Metric.ball_subset_ball hB'))

end OMA.R_mo_162776_R1_H1_R1_H1_R1_H1_R1
