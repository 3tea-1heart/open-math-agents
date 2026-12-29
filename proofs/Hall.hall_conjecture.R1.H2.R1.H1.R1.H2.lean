import OMAReductions.R_Hall_hall_conjecture_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

open OMA.R_Hall_hall_conjecture_R1_H2_R1_H1_R1

theorem OMA.solution : OMA.R_Hall_hall_conjecture_R1_H2_R1_H1_R1.H2 := by
  intro n d y k hk hn hy hd hdn h
  have hn' : 1024 ≤ n := by omega
  have hs : 1024*n ≤ n^2 := by nlinarith
  have hy' : n^3 ≤ y := by
    by_contra! hylt
    have hh := pow_lt_pow_left₀ hylt hy (by decide : (2 : ℕ) ≠ 0)
    have hx := pow_le_pow_left₀ (sq_nonneg n) (show n^2 ≤ n^2+d by omega) 3
    linarith only [hh, hx, h, hk]
  let P := 8*n^4 + 12*n^2*d + 3*d^2
  let V := P + 8*n*y
  let t := P - 8*n*y
  have hv : 16*n^4 ≤ V := by
    unfold V P
    linarith only [mul_le_mul_of_nonneg_left hy' (show 0 ≤ n by omega),
      mul_nonneg (sq_nonneg n) hd, sq_nonneg d]
  have hV : 0 < V := lt_of_lt_of_le (by positivity) hv
  have he : t*V = d^3*(8*n^2+9*d) - 64*n^2*k := by
    unfold t V P
    linear_combination -64*n^2*h
  have ht : 0 ≤ t := by
    by_contra! hneg
    have h1 := mul_le_mul_of_nonneg_right (show t ≤ -1 by omega) hV.le
    have h2 := mul_lt_mul_of_pos_left (show 64*k < 16*n^2 by linarith)
      (show 0 < n^2 by positivity)
    linarith only [he, hv, h1, h2, show 0 ≤ d^3*(8*n^2+9*d) by positivity]
  have hu : t ≤ 5*n := by
    apply le_of_mul_le_mul_right _ hV
    have h1 := pow_le_pow_left₀ hd hdn 3
    have h2 : 8*n^2+9*d ≤ 9*n^2 := by linarith
    have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
    linarith only [he, h3, mul_le_mul_of_nonneg_left hv (show 0 ≤ n by omega),
      show 0 < n^2*k by positivity, show 0 ≤ n^5 by positivity]
  have hm : P % (8*n) = t := by
    calc
      _ = (P-8*n*y) % (8*n) := by rw [Int.sub_mul_emod_self_left]
      _ = t := Int.emod_eq_of_lt ht (show t < 8*n by omega)
  change 32*n^2*k ≤ d^3*(8*n^2+9*d)-2*P*(P % (8*n)) ∧
    d^3*(8*n^2+9*d)-2*P*(P % (8*n)) ≤ 64*n^2*k
  rw [hm]
  have hh : d^3*(8*n^2+9*d)-2*P*t = 64*n^2*k - t^2 := by
    unfold V t at he
    unfold t
    linear_combination -he
  rw [hh]
  constructor
  · linarith only [pow_le_pow_left₀ ht hu 2,
      mul_le_mul_of_nonneg_left (show 1 ≤ k by omega) (sq_nonneg n), sq_nonneg n]
  · linarith only [sq_nonneg t]
