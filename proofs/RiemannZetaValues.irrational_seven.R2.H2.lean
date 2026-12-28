import OMAReductions.R_RiemannZetaValues_irrational_seven_R2
import Mathlib

/-!
# Direct Bridge Proof `RiemannZetaValues.irrational_seven.R2.H2`

-/

private lemma _riemannZeta_nat_im_zero (k : ℕ) (hk : 2 ≤ k) :
    (riemannZeta (k : ℂ)).im = 0 := by
  have hre : 1 < ((k : ℂ)).re := by
    rw [Complex.natCast_re]
    exact_mod_cast (show 1 < k by omega)
  have hsum := zeta_eq_tsum_one_div_nat_add_one_cpow hre
  rw [hsum]
  have hconj : starRingEnd ℂ (∑' n : ℕ, 1 / ((n : ℂ) + 1) ^ (k : ℂ)) =
      ∑' n : ℕ, 1 / ((n : ℂ) + 1) ^ (k : ℂ) := by
    rw [Complex.conj_tsum]
    congr 1; ext n
    rw [map_div₀, map_one, Complex.cpow_natCast, map_pow, map_add, map_one, Complex.conj_natCast]
  exact Complex.conj_eq_iff_im.mp hconj

theorem OMA.solution : OMA.R_RiemannZetaValues_irrational_seven_R2.H2 := by
  intro hAI
  have htr : Transcendental ℚ (riemannZeta 7) := by
    have h := (hAI.transcendental (some 2)).restrictScalars (algebraMap ℚ (algebraicClosure ℚ ℂ)).injective
    dsimp only at h
    rwa [show (2 * (2 : ℕ) + 3 : ℂ) = 7 by norm_num] at h
  have him : (riemannZeta (7 : ℂ)).im = 0 := by
    simpa using _riemannZeta_nat_im_zero 7 (by omega)
  have hcast : ((riemannZeta (7 : ℂ)).re : ℂ) = riemannZeta (7 : ℂ) :=
    Complex.ext rfl (by rw [Complex.ofReal_im, him])
  refine ⟨(riemannZeta (7 : ℂ)).re, ?_, hcast.symm⟩
  apply Transcendental.irrational
  apply (transcendental_algebraMap_iff (algebraMap ℝ ℂ).injective).mp
  change Transcendental ℚ ((riemannZeta (7 : ℂ)).re : ℂ)
  rwa [hcast]

