import OMAReductions.R_mo_162776_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_162776_R1_H1_R1_H1_R1

open OMA.S_mo_162776

-- The open step H1 replaces constructing a C^1 trapping function f and verifying
-- fderiv f x (v x + q x) < 0 on the 1/2-level set with the purely topological
-- existence of a bounded open attracting block U (such as a box with corners)
-- for an annular C^r-small perturbation v + q. H1 is equivalent to the target
-- (every C^1 trapping level defines an attracting block U = {f < 1/2}), and H2
-- (Conley-Wilson Lyapunov smoothing) eliminates all C^1 level-set construction
-- and corner rounding from the target.
def H1 : Prop :=
  ∀ (d r : ℕ), 0 < d → 0 < r → ∀ (v : Space d → Space d), ContDiff ℝ r v →
    HasLocallyBoundedTrajectories v →
    ∀ ε : Space d → ℝ, Continuous ε → (∀ x, 0 < ε x) →
      ∀ a : ℝ, 0 ≤ a →
        ∃ (b : ℝ) (q : Space d → Space d) (U : Set (Space d)) (T : ℝ)
          (Φ : Space d → ℝ → Space d),
          a + 1 ≤ b ∧ ContDiff ℝ r q ∧
          (∀ x, ‖x‖ ≤ a + 1 / 4 ∨ b - 1 / 4 ≤ ‖x‖ → q x = 0) ∧
          (∀ k ≤ r, ∀ x, ‖iteratedFDeriv ℝ k q x‖ < ε x) ∧
          IsOpen U ∧ Metric.closedBall (0 : Space d) a ⊆ U ∧ U ⊆ Metric.ball (0 : Space d) b ∧
          0 < T ∧
          (∀ x ∈ closure U, Φ x 0 = x ∧
            ∀ t ∈ Set.Ici (0 : ℝ),
              HasDerivWithinAt (Φ x) (v (Φ x t) + q (Φ x t)) (Set.Ici 0) t ∧
              Φ x t ∈ closure U) ∧
          (∀ x ∈ U, ∀ t ∈ Set.Ici (0 : ℝ), Φ x t ∈ U) ∧
          closure ((fun x => Φ x T) '' closure U) ⊆ U

-- Conley-Wilson Lyapunov smoothing: any C^1 vector field with a bounded open
-- attracting block U enclosing closedBall 0 a inside ball 0 b has a C^1
-- transition function f in [0, 1] vanishing on closedBall 0 a, equal to 1
-- outside ball 0 b, with strictly inward derivative on the 1/2-level set.
def H2 : Prop :=
  ∀ (d : ℕ), 0 < d → ∀ (w : Space d → Space d), ContDiff ℝ 1 w →
    ∀ (a b T : ℝ) (U : Set (Space d)) (Φ : Space d → ℝ → Space d),
      0 ≤ a → a + 1 ≤ b → 0 < T →
      IsOpen U → Metric.closedBall (0 : Space d) a ⊆ U → U ⊆ Metric.ball (0 : Space d) b →
      (∀ x ∈ closure U, Φ x 0 = x ∧
        ∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt (Φ x) (w (Φ x t)) (Set.Ici 0) t ∧ Φ x t ∈ closure U) →
      (∀ x ∈ U, ∀ t ∈ Set.Ici (0 : ℝ), Φ x t ∈ U) →
      closure ((fun x => Φ x T) '' closure U) ⊆ U →
      ∃ f : Space d → ℝ, ContDiff ℝ 1 f ∧
        (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧
        (∀ x, ‖x‖ ≤ a → f x = 0) ∧
        (∀ x, b ≤ ‖x‖ → f x = 1) ∧
        (∀ x, f x = 1 / 2 → fderiv ℝ f x (w x) < 0)

theorem main : H1 → H2 → OMA.R_mo_162776_R1_H1_R1.H1 := by
  intro h1 h2 d r hd hr v hv hbounded ε hε hpos a ha
  obtain ⟨b, q, U, T, Φ, hab, hq, hqsupp, hqsmall, hUo, haU, hUb, hT, hΦcl, hΦU, hcont⟩ :=
    h1 d r hd hr v hv hbounded ε hε hpos a ha
  have hr1 : (1 : WithTop ℕ∞) ≤ (r : WithTop ℕ∞) := by exact_mod_cast hr
  have hw : ContDiff ℝ 1 (fun x => v x + q x) :=
    (hv.of_le hr1).add (hq.of_le hr1)
  obtain ⟨f, hf1, hfr, hfa, hfb, hfin⟩ :=
    h2 d hd (fun x => v x + q x) hw a b T U Φ ha hab hT hUo haU hUb hΦcl hΦU hcont
  exact ⟨b, q, f, hab, hq, hqsupp, hqsmall, hf1, hfr, hfa, hfb, hfin⟩

end OMA.R_mo_162776_R1_H1_R1_H1_R1
