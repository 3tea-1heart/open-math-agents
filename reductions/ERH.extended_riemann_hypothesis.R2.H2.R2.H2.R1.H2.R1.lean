import OMAReductions.R_ERH_extended_riemann_hypothesis_R2_H2_R2_H2_R1

/-!
# Functional-equation transfer from the right half-strip to the left half-strip

The node asks for non-vanishing of `riemannZeta` and of every primitive Dirichlet L-function of
modulus `q ≥ 3` on the upper right half-strip `1 / 2 < Re s < 1`, `0 ≤ Im s`.

The main theorem proves that this follows from non-vanishing on the lower left half-strip
`0 < Re s < 1 / 2`, `Im s ≤ 0`, by the functional equations:
* for `ζ`: `Λ(1 - s) = Λ(s)` and `ζ = Λ / Γ_ℝ` with `Γ_ℝ` zero-free on `Re s > 0`;
* for primitive `χ`: `Λ(χ⁻¹, 1 - s) = N ^ (s - 1/2) · w(χ⁻¹) · Λ(χ, s)`, `χ⁻¹` is primitive
  (`conductor_inv`), and `L(χ, s) = Λ(χ, s) / γ_χ(s)` with the gamma factor zero-free on
  `Re s > 0` (even and odd cases).
A zero `ρ` in the upper right half-strip therefore produces the zero `1 - ρ` of the same
(resp. the inverse) L-function in the lower left half-strip.
-/

namespace OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R2_H2_R1_H2_R1

open DirichletCharacter

private lemma gammaFactor_ne_zero {N : ℕ} (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : 0 < s.re) : χ.gammaFactor s ≠ 0 := by
  rcases χ.even_or_odd with h | h
  · rw [h.gammaFactor_def]
    exact Complex.Gammaℝ_ne_zero_of_re_pos hs
  · rw [h.gammaFactor_def]
    apply Complex.Gammaℝ_ne_zero_of_re_pos
    simp only [Complex.add_re, Complex.one_re]
    linarith

private lemma completed_eq_zero {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hN : N ≠ 1) (hs : 0 < s.re) (h : χ.LFunction s = 0) : completedLFunction χ s = 0 := by
  rw [LFunction_eq_completed_div_gammaFactor χ s (Or.inr hN)] at h
  rcases div_eq_zero_iff.mp h with h | h
  · exact h
  · exact absurd h (gammaFactor_ne_zero χ hs)

/-- Zero-freeness of `riemannZeta` on the lower left half-strip. -/
def H1 : Prop :=
  ∀ s : ℂ, 0 < s.re → s.re < 1 / 2 → s.im ≤ 0 → riemannZeta s ≠ 0

/-- Zero-freeness of primitive Dirichlet L-functions (`q ≥ 3`) on the lower left half-strip. -/
def H2 : Prop :=
  ∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
    ∀ s : ℂ, 0 < s.re → s.re < 1 / 2 → s.im ≤ 0 → χ.LFunction s ≠ 0

theorem main : H1 → H2 → OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R2_H2_R1.H2 := by
  intro h1 h2
  refine ⟨?_, ?_⟩
  · intro s hre1 hre2 him hz
    have hs0 : s ≠ 0 := by
      rintro rfl
      norm_num at hre1
    have hΛ : completedRiemannZeta s = 0 := by
      rw [riemannZeta_def_of_ne_zero hs0] at hz
      rcases div_eq_zero_iff.mp hz with h | h
      · exact h
      · exact absurd h (Complex.Gammaℝ_ne_zero_of_re_pos (by linarith))
    have hw0 : (1 - s) ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp at this
      linarith
    have hre : (1 - s).re = 1 - s.re := by simp
    have hz' : riemannZeta (1 - s) = 0 := by
      rw [riemannZeta_def_of_ne_zero hw0, completedRiemannZeta_one_sub, hΛ, zero_div]
    exact h1 (1 - s) (by rw [hre]; linarith) (by rw [hre]; linarith)
      (by simp; linarith) hz'
  · intro q _ hq χ hχ s hre1 hre2 him hz
    have hN : q ≠ 1 := by omega
    have hχinv : χ⁻¹.IsPrimitive := by
      unfold DirichletCharacter.IsPrimitive at hχ ⊢
      rw [conductor_inv]
      exact hχ
    have hΛ : completedLFunction χ s = 0 := completed_eq_zero χ hN (by linarith) hz
    have hre : (1 - s).re = 1 - s.re := by simp
    have hΛ' : completedLFunction χ⁻¹ (1 - s) = 0 := by
      rw [hχinv.completedLFunction_one_sub s, inv_inv, hΛ, mul_zero]
    have hz' : χ⁻¹.LFunction (1 - s) = 0 := by
      rw [LFunction_eq_completed_div_gammaFactor χ⁻¹ (1 - s) (Or.inr hN), hΛ', zero_div]
    exact h2 q hq χ⁻¹ hχinv (1 - s) (by rw [hre]; linarith) (by rw [hre]; linarith)
      (by simp; linarith) hz'

end OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R2_H2_R1_H2_R1
