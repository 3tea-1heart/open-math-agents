import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/-!
Apply character orthogonality at each point. The trivial character
contributes the entire mass. The other modes have a common bound
after summing their individual bounds, uniform in the index n.
-/

open Finset

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H3 := by
  classical
  intro G I _ _ s w a large bound g C
  let _ := Fintype.ofFinite G
  let mode (χ : AddChar G ℂ) (n : ℕ) := ∑ i ∈ s n, χ (a i) * (w i : ℂ)
  let term (χ : AddChar G ℂ) (n : ℕ) := χ (-g) * mode χ n
  let rest := (univ : Finset (AddChar G ℂ)).erase 0
  have bounds (χ : AddChar G ℂ) : ∃ B : ℝ, ∀ n, χ ≠ 0 → ‖term χ n‖ ≤ B := by
    by_cases h : χ = 0
    · exact ⟨0,fun _ ne => (ne h).elim⟩
    obtain ⟨D,hD⟩ := bound χ h
    refine ⟨‖χ (-g)‖ * D,fun n _ => ?_⟩
    rw [show term χ n = χ (-g) * mode χ n from rfl, norm_mul]
    exact mul_le_mul_of_nonneg_left (hD n) (norm_nonneg _)
  choose B hB using bounds
  obtain ⟨n,hn⟩ := large ((Fintype.card G : ℝ) * C + ∑ χ ∈ rest, B χ)
  let W := ∑ i ∈ s n with a i = g, w i
  have inversion : (∑ χ, term χ n) = (Fintype.card G : ℂ) * (W : ℂ) := by
    simp only [term, mode, W, mul_sum, Complex.ofReal_sum]
    rw [sum_comm, sum_filter]
    refine sum_congr rfl fun i _ => ?_
    simp_rw [← mul_assoc, ← AddChar.map_add_eq_mul]
    rw [← sum_mul,AddChar.sum_apply_eq_ite]
    by_cases h : a i = g
    · simp [h]
    · simp [neg_add_eq_zero, Ne.symm h,h]
  have small : ‖∑ χ ∈ rest, term χ n‖ ≤ ∑ χ ∈ rest, B χ :=
    (norm_sum_le _ _).trans (sum_le_sum fun χ h => hB χ n (mem_erase.mp h).1)
  have tr : term 0 n = ((∑ i ∈ s n, w i) : ℝ) := by simp [term,mode]
  rw [← add_sum_erase _ _ (mem_univ (0 : AddChar G ℂ)), tr] at inversion
  have re := congrArg Complex.re inversion
  simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.natCast_re,
    Complex.natCast_im,zero_mul,sub_zero] at re
  have err := (Complex.abs_re_le_norm _).trans small
  have pos : (0 : ℝ) < Fintype.card G := by positivity
  refine ⟨n,?_⟩
  apply lt_of_mul_lt_mul_left _ pos.le
  change (Fintype.card G : ℝ) * C < (Fintype.card G : ℝ) * W
  dsimp only [rest] at hn err
  linarith [(abs_le.mp err).1]
