import OMAReductions.R_mo_454107_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @remuonageru
open Finset

theorem OMA.solution : OMA.R_mo_454107_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
  unfold OMA.R_mo_454107_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2
  intro L B _ h m n x α y β a b M hx hα hy hβ cols
  have hm : 0 ≤ M := by simpa using (abs_nonneg _).trans (cols 0)
  by_contra! bad
  let δ := (a+b-B*M) / (|a|+1)
  have hp : 0 < δ := div_pos (by linarith) (by positivity)
  obtain ⟨N,c,cost,approx,norm,neg,pos⟩ := h δ hp
  let s := range (N+1)
  let X {m : ℕ} (v w : Fin m → ℝ) (k : ℕ) :=
    ∑ i, w i * (L k (v i) * Real.exp (-(v i / 2)))
  have pair {m : ℕ} (v w : Fin m → ℝ) (f : ℕ → ℝ) :
      ∑ k ∈ s, f k * X v w k =
      ∑ i, w i * Real.exp (-(v i / 2)) * ∑ k ∈ s, f k * L k (v i) := by
    simp only [X, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring
  have low : (∑ k ∈ s, c k * X x α k) ≤ 0 := by
    rw [pair]
    exact sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (hα i) (Real.exp_pos _).le) (neg _ (hx i))
  have high : 0 ≤ ∑ k ∈ s, (-1:ℝ)^k * c k * X y β k := by
    rw [pair y β (fun k => (-1:ℝ)^k * c k)]
    exact sum_nonneg fun i _ => mul_nonneg
      (mul_nonneg (hβ i) (Real.exp_pos _).le) (pos _ (hy i))
  have upper : a * (∑ k ∈ s, c k) + b * (∑ k ∈ s, (-1:ℝ)^k * c k) -
      (∑ k ∈ s, c k * X x α k) + (∑ k ∈ s, (-1:ℝ)^k * c k * X y β k) ≤ B*M := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right cost hm)
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib, ← sum_add_distrib, sum_mul]
    refine sum_le_sum fun k _ => ?_
    have z := mul_le_mul_of_nonneg_left (cols k) (abs_nonneg (c k))
    rw [← abs_mul] at z
    unfold X
    linarith only [(le_abs_self _).trans z]
  have err : a * (1 - ∑ k ∈ s, c k) ≤ |a| * δ := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_sub_comm]
    exact mul_le_mul_of_nonneg_left approx (abs_nonneg _)
  have gap : δ * (|a|+1) = a+b-B*M := div_mul_cancel₀ _ (by positivity)
  change (∑ k ∈ s, (-1:ℝ)^k * c k) = 1 at norm
  rw [norm] at upper
  linarith only [low, high, upper, err, gap, hp]
