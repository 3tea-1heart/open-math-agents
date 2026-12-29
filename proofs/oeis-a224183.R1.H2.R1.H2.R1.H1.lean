import OMAReductions.R_oeis_a224183_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/-!
On a parity class, twice the first iterate is affine with nonnegative
coefficients. Taking one step loses at most one factor of two from a
difference, so the affine representation composes by induction.
-/

open OMA.S_oeis_a224183

theorem OMA.solution : OMA.R_oeis_a224183_R1_H2_R1_H2_R1.H1 := by
  intro k
  induction k with
  | zero =>
    intro r
    exact ⟨1, 0, by decide, by decide, fun x _ => by simp⟩
  | succ k ih =>
    intro r
    have step : ∃ a b : ℤ, 0 ≤ a ∧ 0 ≤ b ∧
        ∀ y : ℤ, 2 ∣ y-r → 2 * collatz y = a*y+b := by
      by_cases hr : Even r
      · refine ⟨1, 0, by decide, by decide, ?_⟩
        intro y hy
        rw [Int.even_iff] at hr
        have he : Even y := Int.even_iff.mpr (by omega)
        rw [collatz, if_pos he]
        omega
      · refine ⟨6, 2, by decide, by decide, ?_⟩
        intro y hy
        rw [Int.even_iff] at hr
        have ho : ¬Even y := by rw [Int.even_iff]; omega
        rw [collatz, if_neg ho]
        ring
    obtain ⟨a,b,ha,hb,h⟩ := step
    obtain ⟨d,c,hd,hc,hf⟩ := ih (collatz r)
    refine ⟨d*a, d*b+2*c, by positivity, by positivity, ?_⟩
    intro x hx
    rw [pow_succ] at hx ⊢
    obtain ⟨z,hz⟩ := hx
    have e := h x ⟨2^k*z, by rw [hz]; ring⟩
    have e' := h r (by simp)
    have div : (2:ℤ)^k ∣ collatz x - collatz r := by
      refine ⟨a*z, ?_⟩
      apply mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0)
      linear_combination e - e' + a * hz
    rw [Function.iterate_succ_apply]
    linear_combination 2 * hf _ div + d * e
