import OMAReductions.R_RiemannZetaValues_irrational_odd_R3
import Mathlib

/-!
# Direct Bridge Proof `RiemannZetaValues.irrational_odd.R3.H2`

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

theorem OMA.solution : OMA.R_RiemannZetaValues_irrational_odd_R3.H2 := by
  intro hAI n hn
  obtain _ | m := n
  · omega
  have htr : Transcendental ℚ (riemannZeta (2 * (m : ℕ) + 3)) :=
    (hAI.transcendental (some m)).restrictScalars (algebraMap ℚ (algebraicClosure ℚ ℂ)).injective
  have heq : (2 * ((m + 1 : ℕ) : ℂ) + 1 : ℂ) = ((2 * m + 3 : ℕ) : ℂ) := by push_cast; ring
  have him : (riemannZeta ((2 * m + 3 : ℕ) : ℂ)).im = 0 := _riemannZeta_nat_im_zero (2 * m + 3) (by omega)
  have hcast : ((riemannZeta ((2 * m + 3 : ℕ) : ℂ)).re : ℂ) = riemannZeta ((2 * m + 3 : ℕ) : ℂ) :=
    Complex.ext rfl (by rw [Complex.ofReal_im, him])
  refine ⟨(riemannZeta ((2 * m + 3 : ℕ) : ℂ)).re, ?_, ?_⟩
  · apply Transcendental.irrational
    apply (transcendental_algebraMap_iff (algebraMap ℝ ℂ).injective).mp
    change Transcendental ℚ ((riemannZeta ((2 * m + 3 : ℕ) : ℂ)).re : ℂ)
    rw [hcast]
    convert htr using 2
    push_cast; ring
  · rw [heq, hcast]

