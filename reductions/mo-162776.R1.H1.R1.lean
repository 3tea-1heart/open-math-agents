import OMAReductions.R_mo_162776_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_162776_R1_H1_R1

open OMA.S_mo_162776 Filter

-- The open step asks for one trapping level outside a prescribed ball.
-- The perturbation may be confined to a bounded annulus. No proper
-- function, common perturbation, or sequence of compatible levels is needed.
def H1 : Prop :=
  ∀ (d r : ℕ), 0 < d → 0 < r → ∀ (v : Space d → Space d), ContDiff ℝ r v →
    HasLocallyBoundedTrajectories v →
    ∀ ε : Space d → ℝ, Continuous ε → (∀ x, 0 < ε x) →
      ∀ a : ℝ, 0 ≤ a →
        ∃ (b : ℝ) (q : Space d → Space d) (f : Space d → ℝ),
          a + 1 ≤ b ∧ ContDiff ℝ r q ∧
          (∀ x, ‖x‖ ≤ a + 1 / 4 ∨ b - 1 / 4 ≤ ‖x‖ → q x = 0) ∧
          (∀ k ≤ r, ∀ x, ‖iteratedFDeriv ℝ k q x‖ < ε x) ∧ ContDiff ℝ 1 f ∧
          (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧ (∀ x, ‖x‖ ≤ a → f x = 0) ∧
          (∀ x, b ≤ ‖x‖ → f x = 1) ∧
          (∀ x, f x = 1 / 2 → fderiv ℝ f x (v x + q x) < 0)

def H2 : Prop :=
  ∀ {d r : ℕ} {v : Space d → Space d} {ε : Space d → ℝ},
    ContDiff ℝ r v → (∀ x, 0 < ε x) →
    ∀ (a b : ℕ → ℝ) (q : ℕ → Space d → Space d) (f : ℕ → Space d → ℝ),
      0 ≤ a 0 → (∀ n, a n + 1 ≤ b n) → (∀ n, b n + 1 ≤ a (n + 1)) →
      (∀ n, ContDiff ℝ r (q n)) →
      (∀ n x, ‖x‖ ≤ a n + 1 / 4 ∨ b n - 1 / 4 ≤ ‖x‖ → q n x = 0) →
      (∀ n k, k ≤ r → ∀ x, ‖iteratedFDeriv ℝ k (q n) x‖ < ε x) →
      (∀ n, ContDiff ℝ 1 (f n)) →
      (∀ n x, 0 ≤ f n x ∧ f n x ≤ 1) →
      (∀ n x, ‖x‖ ≤ a n → f n x = 0) →
      (∀ n x, b n ≤ ‖x‖ → f n x = 1) →
      (∀ n x, f n x = 1 / 2 → fderiv ℝ (f n) x (v x + q n x) < 0) →
      ∃ w : Space d → Space d, ContDiff ℝ r w ∧
        (∀ k ≤ r, ∀ x, ‖iteratedFDeriv ℝ k w x - iteratedFDeriv ℝ k v x‖ < ε x) ∧
        ∃ V : Space d → ℝ, ContDiff ℝ 1 V ∧
          Tendsto V (cocompact (Space d)) atTop ∧
          ∀ n : ℕ, ∀ x, V x = (n : ℝ) + 1 / 2 → fderiv ℝ V x (w x) < 0

theorem main : H1 → H2 → OMA.R_mo_162776_R1.H1 := by
  intro h1 h2 d r hd hr v hv hbounded ε hε hpos
  let A := {a : ℝ // 0 ≤ a}
  have hlocal (a : A) := h1 d r hd hr v hv hbounded ε hε hpos a.1 a.2
  choose b q f hb hqc hz hs hfc hfr hfi hfo hin using hlocal
  let next : A → A := fun a => ⟨b a + 1, by linarith [a.2, hb a]⟩
  let radii : ℕ → A := Nat.rec ⟨0, le_rfl⟩ (fun _ a => next a)
  obtain ⟨w, hw, hdiff, V, hV, hproper, hinward⟩ :=
    h2 hv hpos (fun n => (radii n).1) (b ∘ radii) (q ∘ radii) (f ∘ radii)
      le_rfl (fun n => hb (radii n)) (fun _ => le_rfl)
      (fun n => hqc (radii n)) (fun n => hz (radii n)) (fun n => hs (radii n))
      (fun n => hfc (radii n)) (fun n => hfr (radii n)) (fun n => hfi (radii n))
      (fun n => hfo (radii n)) (fun n => hin (radii n))
  refine ⟨w, hw, hdiff, V, hV, hproper, fun n => (n : ℝ) + 1 / 2, ?_, hinward⟩
  exact (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)

end OMA.R_mo_162776_R1_H1_R1
