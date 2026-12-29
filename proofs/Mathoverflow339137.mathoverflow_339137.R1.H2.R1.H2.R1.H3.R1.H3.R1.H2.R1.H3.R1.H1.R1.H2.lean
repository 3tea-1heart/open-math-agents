import OMAReductions.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
/-!
The constant terms and the coefficient in degree ten force all the
other contributions to degree ten to vanish. In particular the positive
coefficients of Q at 1, 2 and 3 rule out terms of P at 9, 8 and 7.

Write x for the linear coefficient of P and t, u, v for its coefficients
at 4, 5, 6. The remaining supports inside degrees 2 through 9 are
{5}, {4,6}, {4,5,6} and {4}. In each case the convolution identities
determine the next coefficients of Q. They violate either nonnegativity
or the vanishing of its ninth coefficient. The displays proving the signs
are polynomial identities in nonnegative factors on subintervals of (0,1).
-/

open Polynomial

namespace TenBound

set_option maxHeartbeats 4000000 in
private lemma five (x t u v q1 q2 q3 q4 q5 q6 q7 q8 q9 : ℝ)
    (hx : 0 < x) (hy : x < 1)
    (c1 : q1 + x = 1)
    (c2 : q1 * x + q2 = 1)
    (c3 : q2 * x + q3 = 1)
    (c4 : q3 * x + q4 + t = 1)
    (c5 : q1 * t + q4 * x + q5 + u = 1)
    (c6 : q1 * u + q2 * t + q5 * x + q6 + v = 1)
    (c7 : q1 * v + q2 * u + q3 * t + q6 * x + q7 = 1)
    (c8 : q2 * v + q3 * u + q4 * t + q7 * x + q8 = 1)
    (c9 : q3 * v + q4 * u + q5 * t + q8 * x + q9 = 1)
    (end9 : q9 = 0) (nn : 0 ≤ q7)
    (z0 : t = 0) (z1 : v = 0) (z2 : q5 = 0) : False := by
  subst t
  subst v
  subst q5
  have e1 : q1 = 1 - x := by linarith only [c1]
  have e2 : q2 = -q1 * x + 1 := by linarith only [c2]
  have e3 : q3 = -q2 * x + 1 := by linarith only [c3]
  have e4 : q4 = -q3 * x + 1 := by linarith only [c4]
  have e5 : u = -q4 * x + 1 := by linarith only [c5]
  have e6 : q6 = -q1 * u + 1 := by linarith only [c6]
  have e7 : q7 = -q2 * u - q6 * x + 1 := by linarith only [c7]
  have e8 : q8 = -q3 * u - q7 * x + 1 := by linarith only [c8]
  have e9 : q9 = -q4 * u - q8 * x + 1 := by linarith only [c9]
  have key9 : q9 = 4 * x ^ 9 - 8 * x ^ 8 + 11 * x ^ 7 - 13 * x ^ 6 + 14 * x ^ 5 - 14 * x ^ 4 + 9 * x ^ 3 - 5 * x ^ 2 + 2 * x := by
    simp only [e1, e2, e3, e4, e5, e6, e7, e8, e9]
    ring
  have key7 : q7 = 2 * x ^ 7 - 4 * x ^ 6 + 5 * x ^ 5 - 5 * x ^ 4 + 5 * x ^ 3 - 5 * x ^ 2 + 2 * x := by
    simp only [e1, e2, e3, e4, e5, e6, e7]
    ring
  rw [key7] at nn
  rw [end9] at key9
  rcases le_or_gt (4 * x) 3 with h | h
  · have hh : 0 ≤ 3 - 4 * x := by linarith
    have sign : 0 < 4 * x ^ 9 - 8 * x ^ 8 + 11 * x ^ 7 - 13 * x ^ 6 + 14 * x ^ 5 - 14 * x ^ 4 + 9 * x ^ 3 - 5 * x ^ 2 + 2 * x := by
      have id : (6561 : ℝ) * (4 * x ^ 9 - 8 * x ^ 8 + 11 * x ^ 7 - 13 * x ^ 6 + 14 * x ^ 5 - 14 * x ^ 4 + 9 * x ^ 3 - 5 * x ^ 2 + 2 * x) =
          2708 * x ^ 9 +
          31216 * (3 - 4 * x) * x ^ 8 +
          54911 * (3 - 4 * x) ^ 2 * x ^ 7 +
          38473 * (3 - 4 * x) ^ 3 * x ^ 6 +
          15254 * (3 - 4 * x) ^ 4 * x ^ 5 +
          3694 * (3 - 4 * x) ^ 5 * x ^ 4 +
          557 * (3 - 4 * x) ^ 6 * x ^ 3 +
          49 * (3 - 4 * x) ^ 7 * x ^ 2 +
          2 * (3 - 4 * x) ^ 8 * x := by ring
      have hp : 0 < (6561 : ℝ) * (4 * x ^ 9 - 8 * x ^ 8 + 11 * x ^ 7 - 13 * x ^ 6 + 14 * x ^ 5 - 14 * x ^ 4 + 9 * x ^ 3 - 5 * x ^ 2 + 2 * x) := by
        rw [id]
        positivity
      linarith only [hp]
    linarith only [sign, key9]
  · have hh : 0 < 4 * x - 3 := by linarith
    have ho : 0 < 1 - x := by linarith
    have sign : 0 < -2 * x ^ 7 + 4 * x ^ 6 - 5 * x ^ 5 + 5 * x ^ 4 - 5 * x ^ 3 + 5 * x ^ 2 - 2 * x := by
      have id : (1 : ℝ) * (-2 * x ^ 7 + 4 * x ^ 6 - 5 * x ^ 5 + 5 * x ^ 4 - 5 * x ^ 3 + 5 * x ^ 2 - 2 * x) =
          714 * (1 - x) ^ 7 +
          2062 * (1 - x) ^ 6 * (4 * x - 3) +
          2063 * (1 - x) ^ 5 * (4 * x - 3) ^ 2 +
          1010 * (1 - x) ^ 4 * (4 * x - 3) ^ 3 +
          265 * (1 - x) ^ 3 * (4 * x - 3) ^ 4 +
          36 * (1 - x) ^ 2 * (4 * x - 3) ^ 5 +
          2 * (1 - x) * (4 * x - 3) ^ 6 := by ring
      have hp : 0 < (1 : ℝ) * (-2 * x ^ 7 + 4 * x ^ 6 - 5 * x ^ 5 + 5 * x ^ 4 - 5 * x ^ 3 + 5 * x ^ 2 - 2 * x) := by
        rw [id]
        positivity
      linarith only [hp]
    linarith only [sign, nn]

set_option maxHeartbeats 4000000 in
private lemma fourSix (x t u v q1 q2 q3 q4 q5 q6 q7 q8 q9 : ℝ)
    (hx : 0 < x) (hy : x < 1)
    (c1 : q1 + x = 1)
    (c2 : q1 * x + q2 = 1)
    (c3 : q2 * x + q3 = 1)
    (c4 : q3 * x + q4 + t = 1)
    (c5 : q1 * t + q4 * x + q5 + u = 1)
    (c6 : q1 * u + q2 * t + q5 * x + q6 + v = 1)
    (c7 : q1 * v + q2 * u + q3 * t + q6 * x + q7 = 1)
    (c8 : q2 * v + q3 * u + q4 * t + q7 * x + q8 = 1)
    (c9 : q3 * v + q4 * u + q5 * t + q8 * x + q9 = 1)
    (end9 : q9 = 0) (nn : 0 ≤ v)
    (z0 : u = 0) (z1 : q4 = 0) (z2 : q6 = 0) : False := by
  subst u
  subst q4
  subst q6
  have e1 : q1 = 1 - x := by linarith only [c1]
  have e2 : q2 = -q1 * x + 1 := by linarith only [c2]
  have e3 : q3 = -q2 * x + 1 := by linarith only [c3]
  have e4 : t = -q3 * x + 1 := by linarith only [c4]
  have e5 : q5 = -q1 * t + 1 := by linarith only [c5]
  have e6 : v = -q2 * t - q5 * x + 1 := by linarith only [c6]
  have e7 : q7 = -q1 * v - q3 * t + 1 := by linarith only [c7]
  have e8 : q8 = -q2 * v - q7 * x + 1 := by linarith only [c8]
  have e9 : q9 = -q3 * v - q5 * t - q8 * x + 1 := by linarith only [c9]
  have key9 : q9 = -6 * x ^ 9 + 19 * x ^ 8 - 33 * x ^ 7 + 43 * x ^ 6 - 49 * x ^ 5 + 41 * x ^ 4 - 25 * x ^ 3 + 13 * x ^ 2 - 5 * x + 1 := by
    simp only [e1, e2, e3, e4, e5, e6, e7, e8, e9]
    ring
  have key6 : v = -2 * x ^ 6 + 4 * x ^ 5 - 5 * x ^ 4 + 5 * x ^ 3 - 5 * x ^ 2 + 2 * x := by
    simp only [e1, e2, e3, e4, e5, e6]
    ring
  rw [key6] at nn
  rw [end9] at key9
  rcases le_or_gt (3 * x) 2 with h | h
  · have hh : 0 ≤ 2 - 3 * x := by linarith
    have sign : 0 < -6 * x ^ 9 + 19 * x ^ 8 - 33 * x ^ 7 + 43 * x ^ 6 - 49 * x ^ 5 + 41 * x ^ 4 - 25 * x ^ 3 + 13 * x ^ 2 - 5 * x + 1 := by
      have id : (512 : ℝ) * (-6 * x ^ 9 + 19 * x ^ 8 - 33 * x ^ 7 + 43 * x ^ 6 - 49 * x ^ 5 + 41 * x ^ 4 - 25 * x ^ 3 + 13 * x ^ 2 - 5 * x + 1) =
          2205 * x ^ 9 +
          8005 * (2 - 3 * x) * x ^ 8 +
          9960 * (2 - 3 * x) ^ 2 * x ^ 7 +
          7552 * (2 - 3 * x) ^ 3 * x ^ 6 +
          4330 * (2 - 3 * x) ^ 4 * x ^ 5 +
          1970 * (2 - 3 * x) ^ 5 * x ^ 4 +
          640 * (2 - 3 * x) ^ 6 * x ^ 3 +
          136 * (2 - 3 * x) ^ 7 * x ^ 2 +
          17 * (2 - 3 * x) ^ 8 * x +
          1 * (2 - 3 * x) ^ 9 := by ring
      have hp : 0 < (512 : ℝ) * (-6 * x ^ 9 + 19 * x ^ 8 - 33 * x ^ 7 + 43 * x ^ 6 - 49 * x ^ 5 + 41 * x ^ 4 - 25 * x ^ 3 + 13 * x ^ 2 - 5 * x + 1) := by
        rw [id]
        positivity
      linarith only [hp]
    linarith only [sign, key9]
  · have hh : 0 < 3 * x - 2 := by linarith
    have ho : 0 < 1 - x := by linarith
    have sign : 0 < 2 * x ^ 6 - 4 * x ^ 5 + 5 * x ^ 4 - 5 * x ^ 3 + 5 * x ^ 2 - 2 * x := by
      have id : (1 : ℝ) * (2 * x ^ 6 - 4 * x ^ 5 + 5 * x ^ 4 - 5 * x ^ 3 + 5 * x ^ 2 - 2 * x) =
          32 * (1 - x) ^ 6 +
          190 * (1 - x) ^ 5 * (3 * x - 2) +
          285 * (1 - x) ^ 4 * (3 * x - 2) ^ 2 +
          195 * (1 - x) ^ 3 * (3 * x - 2) ^ 3 +
          70 * (1 - x) ^ 2 * (3 * x - 2) ^ 4 +
          13 * (1 - x) * (3 * x - 2) ^ 5 +
          1 * (3 * x - 2) ^ 6 := by ring
      have hp : 0 < (1 : ℝ) * (2 * x ^ 6 - 4 * x ^ 5 + 5 * x ^ 4 - 5 * x ^ 3 + 5 * x ^ 2 - 2 * x) := by
        rw [id]
        positivity
      linarith only [hp]
    linarith only [sign, nn]

set_option maxHeartbeats 4000000 in
private lemma fourFiveSix (x t u v q1 q2 q3 q4 q5 q6 q7 q8 q9 : ℝ)
    (hx : 0 < x) (hy : x < 1)
    (c1 : q1 + x = 1)
    (c2 : q1 * x + q2 = 1)
    (c3 : q2 * x + q3 = 1)
    (c4 : q3 * x + q4 + t = 1)
    (c5 : q1 * t + q4 * x + q5 + u = 1)
    (c6 : q1 * u + q2 * t + q5 * x + q6 + v = 1)
    (c7 : q1 * v + q2 * u + q3 * t + q6 * x + q7 = 1)
    (c8 : q2 * v + q3 * u + q4 * t + q7 * x + q8 = 1)
    (c9 : q3 * v + q4 * u + q5 * t + q8 * x + q9 = 1)
    (end9 : q9 = 0)
    (z0 : q4 = 0) (z1 : q5 = 0) (z2 : q6 = 0) : False := by
  subst q4
  subst q5
  subst q6
  have e1 : q1 = 1 - x := by linarith only [c1]
  have e2 : q2 = -q1 * x + 1 := by linarith only [c2]
  have e3 : q3 = -q2 * x + 1 := by linarith only [c3]
  have e4 : t = -q3 * x + 1 := by linarith only [c4]
  have e5 : u = -q1 * t + 1 := by linarith only [c5]
  have e6 : v = -q1 * u - q2 * t + 1 := by linarith only [c6]
  have e7 : q7 = -q1 * v - q2 * u - q3 * t + 1 := by linarith only [c7]
  have e8 : q8 = -q2 * v - q3 * u - q7 * x + 1 := by linarith only [c8]
  have e9 : q9 = -q3 * v - q8 * x + 1 := by linarith only [c9]
  have key9 : q9 = -x ^ 9 + x ^ 8 - x ^ 7 + x ^ 6 - x ^ 5 + x ^ 4 - x ^ 3 + x ^ 2 - x + 1 := by
    simp only [e1, e2, e3, e4, e5, e6, e7, e8, e9]
    ring
  rw [end9] at key9
  have sign : 0 < (1-x)*(x^4-x^3+x^2-x+1)*(x^4+x^3+x^2+x+1) := by
    have a : 0 < 1-x := by linarith
    have b : 0 < x^4-x^3+x^2-x+1 := by nlinarith [mul_pos (mul_pos (sq_pos_of_pos hx) a) a, mul_pos (pow_pos hx 3) a]
    positivity
  linarith only [sign, key9]

set_option maxHeartbeats 4000000 in
private lemma four (x t u v q1 q2 q3 q4 q5 q6 q7 q8 q9 : ℝ)
    (hx : 0 < x) (hy : x < 1)
    (c1 : q1 + x = 1)
    (c2 : q1 * x + q2 = 1)
    (c3 : q2 * x + q3 = 1)
    (c4 : q3 * x + q4 + t = 1)
    (c5 : q1 * t + q4 * x + q5 + u = 1)
    (c6 : q1 * u + q2 * t + q5 * x + q6 + v = 1)
    (c7 : q1 * v + q2 * u + q3 * t + q6 * x + q7 = 1)
    (c8 : q2 * v + q3 * u + q4 * t + q7 * x + q8 = 1)
    (c9 : q3 * v + q4 * u + q5 * t + q8 * x + q9 = 1)
    (end9 : q9 = 0) (nn : 0 ≤ q4)
    (z0 : u = 0) (z1 : v = 0) (z2 : q6 = 0) : False := by
  subst u
  subst v
  subst q6
  have e1 : q1 = 1 - x := by linarith only [c1]
  have e2 : q2 = -q1 * x + 1 := by linarith only [c2]
  have e3 : q3 = -q2 * x + 1 := by linarith only [c3]
  have e4 : q4 = -q3 * x - t + 1 := by linarith only [c4]
  have e5 : q5 = -q1 * t - q4 * x + 1 := by linarith only [c5]
  have e7 : q7 = -q3 * t + 1 := by linarith only [c7]
  have e8 : q8 = -q4 * t - q7 * x + 1 := by linarith only [c8]
  have e9 : q9 = -q5 * t - q8 * x + 1 := by linarith only [c9]
  have rel : -3 * t * x ^ 2 + 2 * t * x - t + x ^ 6 - x ^ 5 + x ^ 4 - x ^ 3 + x ^ 2 - x + 1 = 0 := by
    simp only [e1, e2, e3, e4, e5] at c6
    linarith only [c6]
  have key9 : (9 * x ^ 4 - 12 * x ^ 3 + 10 * x ^ 2 - 4 * x + 1) * q9 = 6 * x ^ 13 - 17 * x ^ 12 + 31 * x ^ 11 - 45 * x ^ 10 + 56 * x ^ 9 - 62 * x ^ 8 + 62 * x ^ 7 - 47 * x ^ 6 + 24 * x ^ 5 - 9 * x ^ 3 + 9 * x ^ 2 - 5 * x + 1 := by
    simp only [e1, e2, e3, e4, e5, e7, e8, e9]
    linear_combination (9 * t * x ^ 3 - 9 * t * x ^ 2 + 5 * t * x - t - 6 * x ^ 7 + 11 * x ^ 6 - 14 * x ^ 5 + 14 * x ^ 4 - 11 * x ^ 3 + 6 * x ^ 2) * rel
  have key4 : (3 * x ^ 2 - 2 * x + 1) * q4 = 2 * x ^ 6 - 4 * x ^ 5 + 5 * x ^ 4 - 5 * x ^ 3 + 5 * x ^ 2 - 2 * x := by
    simp only [e1, e2, e3, e4]
    linear_combination (1) * rel
  have nn4 : 0 ≤ (3 * x ^ 2 - 2 * x + 1) * q4 := mul_nonneg (by nlinarith [sq_nonneg (x-1)]) nn
  rw [key4] at nn4
  rw [end9, mul_zero] at key9
  rcases le_or_gt (5 * x) 3 with h | h
  · have hh : 0 ≤ 3 - 5 * x := by linarith
    have sign : 0 < -2 * x ^ 6 + 4 * x ^ 5 - 5 * x ^ 4 + 5 * x ^ 3 - 5 * x ^ 2 + 2 * x := by
      have id : (243 : ℝ) * (-2 * x ^ 6 + 4 * x ^ 5 - 5 * x ^ 4 + 5 * x ^ 3 - 5 * x ^ 2 + 2 * x) =
          259 * x ^ 6 +
          1099 * (3 - 5 * x) * x ^ 5 +
          790 * (3 - 5 * x) ^ 2 * x ^ 4 +
          245 * (3 - 5 * x) ^ 3 * x ^ 3 +
          35 * (3 - 5 * x) ^ 4 * x ^ 2 +
          2 * (3 - 5 * x) ^ 5 * x := by ring
      have hp : 0 < (243 : ℝ) * (-2 * x ^ 6 + 4 * x ^ 5 - 5 * x ^ 4 + 5 * x ^ 3 - 5 * x ^ 2 + 2 * x) := by
        rw [id]
        positivity
      linarith only [hp]
    linarith only [sign, nn4]
  · have hh : 0 < 5 * x - 3 := by linarith
    have ho : 0 < 1 - x := by linarith
    have sign : 0 < 6 * x ^ 13 - 17 * x ^ 12 + 31 * x ^ 11 - 45 * x ^ 10 + 56 * x ^ 9 - 62 * x ^ 8 + 62 * x ^ 7 - 47 * x ^ 6 + 24 * x ^ 5 - 9 * x ^ 3 + 9 * x ^ 2 - 5 * x + 1 := by
      have id : (4096 : ℝ) * (6 * x ^ 13 - 17 * x ^ 12 + 31 * x ^ 11 - 45 * x ^ 10 + 56 * x ^ 9 - 62 * x ^ 8 + 62 * x ^ 7 - 47 * x ^ 6 + 24 * x ^ 5 - 9 * x ^ 3 + 9 * x ^ 2 - 5 * x + 1) =
          23926189 * (1 - x) ^ 13 +
          134934628 * (1 - x) ^ 12 * (5 * x - 3) +
          280598220 * (1 - x) ^ 11 * (5 * x - 3) ^ 2 +
          319741610 * (1 - x) ^ 10 * (5 * x - 3) ^ 3 +
          232793009 * (1 - x) ^ 9 * (5 * x - 3) ^ 4 +
          116922162 * (1 - x) ^ 8 * (5 * x - 3) ^ 5 +
          42227584 * (1 - x) ^ 7 * (5 * x - 3) ^ 6 +
          11200260 * (1 - x) ^ 6 * (5 * x - 3) ^ 7 +
          2195647 * (1 - x) ^ 5 * (5 * x - 3) ^ 8 +
          315848 * (1 - x) ^ 4 * (5 * x - 3) ^ 9 +
          32564 * (1 - x) ^ 3 * (5 * x - 3) ^ 10 +
          2290 * (1 - x) ^ 2 * (5 * x - 3) ^ 11 +
          99 * (1 - x) * (5 * x - 3) ^ 12 +
          2 * (5 * x - 3) ^ 13 := by ring
      have hp : 0 < (4096 : ℝ) * (6 * x ^ 13 - 17 * x ^ 12 + 31 * x ^ 11 - 45 * x ^ 10 + 56 * x ^ 9 - 62 * x ^ 8 + 62 * x ^ 7 - 47 * x ^ 6 + 24 * x ^ 5 - 9 * x ^ 3 + 9 * x ^ 2 - 5 * x + 1) := by
        rw [id]
        positivity
      linarith only [hp]
    linarith only [sign, key9]



set_option maxHeartbeats 3000000 in
private lemma impossible (x t u v b c d q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 : ℝ)
    (hx : 0 < x) (hy : x < 1)
    (nt : 0 ≤ t)
    (nu : 0 ≤ u)
    (nv : 0 ≤ v)
    (nb : 0 ≤ b)
    (nc : 0 ≤ c)
    (nd : 0 ≤ d)
    (nq1 : 0 ≤ q1)
    (nq2 : 0 ≤ q2)
    (nq3 : 0 ≤ q3)
    (nq4 : 0 ≤ q4)
    (nq5 : 0 ≤ q5)
    (nq6 : 0 ≤ q6)
    (nq7 : 0 ≤ q7)
    (nq8 : 0 ≤ q8)
    (nq9 : 0 ≤ q9)
    (nq10 : 0 ≤ q10)
    (mid : 0 < t ∨ 0 < u ∨ 0 < v ∨ 0 < b ∨ 0 < c ∨ 0 < d)
    (h1 : q1 + x = 0 ∨
        q1 + x = 1)
    (h2 : q1 * x + q2 = 0 ∨
        q1 * x + q2 = 1)
    (h3 : q2 * x + q3 = 0 ∨
        q2 * x + q3 = 1)
    (h4 : q3 * x + q4 + t = 0 ∨
        q3 * x + q4 + t = 1)
    (h5 : q1 * t + q4 * x + q5 + u = 0 ∨
        q1 * t + q4 * x + q5 + u = 1)
    (h6 : q1 * u + q2 * t + q5 * x + q6 + v = 0 ∨
        q1 * u + q2 * t + q5 * x + q6 + v = 1)
    (h7 : q1 * v + q2 * u + q3 * t + q6 * x + q7 + b = 0 ∨
        q1 * v + q2 * u + q3 * t + q6 * x + q7 + b = 1)
    (h8 : q1 * b + q2 * v + q3 * u + q4 * t + q7 * x + q8 + c = 0 ∨
        q1 * b + q2 * v + q3 * u + q4 * t + q7 * x + q8 + c = 1)
    (h9 : q1 * c + q2 * b + q3 * v + q4 * u + q5 * t + q8 * x + q9 + d = 0 ∨
        q1 * c + q2 * b + q3 * v + q4 * u + q5 * t + q8 * x + q9 + d = 1)
    (h10 : q10 + x * q9 + t * q6 + u * q5 + v * q4 + b * q3 + c * q2 + d * q1 + 1 = 0 ∨
        q10 + x * q9 + t * q6 + u * q5 + v * q4 + b * q3 + c * q2 + d * q1 + 1 = 1) : False := by
  have nxq9 : 0 ≤ x * q9 := by positivity
  have ntq6 : 0 ≤ t * q6 := by positivity
  have nuq5 : 0 ≤ u * q5 := by positivity
  have nvq4 : 0 ≤ v * q4 := by positivity
  have nbq3 : 0 ≤ b * q3 := by positivity
  have ncq2 : 0 ≤ c * q2 := by positivity
  have ndq1 : 0 ≤ d * q1 := by positivity
  have top : x * q9 + t * q6 + u * q5 + v * q4 + b * q3 + c * q2 + d * q1 = 0 := by
    rcases h10 with h | h <;> linarith only [h, nq10, nxq9, ntq6, nuq5, nvq4, nbq3, ncq2, ndq1]
  have zx : x * q9 = 0 := by
    linarith only [top, nxq9, ntq6, nuq5, nvq4, nbq3, ncq2, ndq1]
  have zt : t * q6 = 0 := by
    linarith only [top, nxq9, ntq6, nuq5, nvq4, nbq3, ncq2, ndq1]
  have zu : u * q5 = 0 := by
    linarith only [top, nxq9, ntq6, nuq5, nvq4, nbq3, ncq2, ndq1]
  have zv : v * q4 = 0 := by
    linarith only [top, nxq9, ntq6, nuq5, nvq4, nbq3, ncq2, ndq1]
  have zb : b * q3 = 0 := by
    linarith only [top, nxq9, ntq6, nuq5, nvq4, nbq3, ncq2, ndq1]
  have zc : c * q2 = 0 := by
    linarith only [top, nxq9, ntq6, nuq5, nvq4, nbq3, ncq2, ndq1]
  have zd : d * q1 = 0 := by
    linarith only [top, nxq9, ntq6, nuq5, nvq4, nbq3, ncq2, ndq1]
  have end9 := (mul_eq_zero.mp zx).resolve_left hx.ne'
  have c1 := h1.resolve_left (by positivity)
  have a1 : 0 < q1 := by linarith
  have b1 : q1 < 1 := by linarith
  have c2 := h2.resolve_left (by positivity)
  have a2 : 0 < q2 := by nlinarith only [c2, b1, hy, hx]
  have b2 : q2 < 1 := by nlinarith only [c2, a1, hx]
  have c3 := h3.resolve_left (by positivity)
  have a3 : 0 < q3 := by nlinarith only [c3, b2, hy, hx]
  have b3 : q3 < 1 := by nlinarith only [c3, a2, hx]
  have hb := (mul_eq_zero.mp zb).resolve_right a3.ne'
  have hc := (mul_eq_zero.mp zc).resolve_right a2.ne'
  have hd := (mul_eq_zero.mp zd).resolve_right a1.ne'
  subst b c d
  simp only [mul_zero, add_zero, zero_add] at h7 h8 h9
  have c4 := h4.resolve_left (by positivity)
  have t1 : t < 1 := by nlinarith only [c4, a3, hx, nq4]
  have mix4 : 0 < t ∨ 0 < q4 := by
    by_contra! m
    nlinarith only [c4, b3, hy, hx, m.1, m.2]
  have c5 := h5.resolve_left (by rcases mix4 with h | h <;> positivity)
  have mix5 : 0 < t ∨ 0 < u ∨ 0 < q5 := by
    by_contra! l
    have qq : q4 < 1 := by nlinarith only [c4, a3, hx, nt]
    nlinarith only [l.1, l.2.1, l.2.2, c5, qq, hx, hy, a1]
  have c6 := h6.resolve_left (by rcases mix5 with h | h | h <;> positivity)
  have pos : 0 < t ∨ 0 < u ∨ 0 < v := by grind
  have c7 := h7.resolve_left (by rcases pos with h | h | h <;> positivity)
  have c8 := h8.resolve_left (by
    by_cases hu : 0 < u
    · positivity
    by_cases hv : 0 < v
    · positivity
    have ht : 0 < t := by grind
    have z6 := (mul_eq_zero.mp zt).resolve_left ht.ne'
    have a7 : 0 < q7 := by
      rw [le_antisymm (le_of_not_gt hu) nu, le_antisymm (le_of_not_gt hv) nv, z6] at c7
      nlinarith only [c7, t1, ht, b3]
    positivity)
  have nz (h5z : q5 = 0) (ht : 0 < t) : 0 < v := by
    have z6 := (mul_eq_zero.mp zt).resolve_left ht.ne'
    rw [h5z, z6] at c6
    have e : q2 - q1 * q1 = x := by linear_combination -q1 * c1 + c2 - c1
    have hi : u + t * q1 ≤ 1 := by nlinarith only [c5, nq4, hx, nq5]
    nlinarith only [c6, c1, mul_le_mul_of_nonneg_right hi nq1,
      congrArg (fun a : ℝ => t * a) e, mul_lt_mul_of_pos_right t1 hx]
  have c9 := h9.resolve_left (by
    by_cases hv : 0 < v
    · positivity
    by_cases ht : 0 < t
    · have a5 : 0 < q5 := lt_of_le_of_ne nq5 (fun z => hv (nz z.symm ht))
      positivity
    have hu : 0 < u := by grind
    have a4 : 0 < q4 := by grind
    positivity)
  rcases eq_or_lt_of_le nt with ht | ht
  · have a4 := mix4.resolve_left (by linarith)
    have v0 := (mul_eq_zero.mp zv).resolve_right a4.ne'
    have hu : 0 < u := by grind
    have z5 := (mul_eq_zero.mp zu).resolve_left hu.ne'
    exact five x t u v q1 q2 q3 q4 q5 q6 q7 q8 q9 hx hy
        c1 c2 c3 c4 c5 c6 c7 c8 c9 end9 nq7 ht.symm v0 z5
  have z6 := (mul_eq_zero.mp zt).resolve_left ht.ne'
  rcases eq_or_lt_of_le nu with hu | hu
  · rcases eq_or_lt_of_le nv with hv | hv
    · exact four x t u v q1 q2 q3 q4 q5 q6 q7 q8 q9 hx hy
        c1 c2 c3 c4 c5 c6 c7 c8 c9 end9 nq4 hu.symm hv.symm z6
    · exact fourSix x t u v q1 q2 q3 q4 q5 q6 q7 q8 q9 hx hy
        c1 c2 c3 c4 c5 c6 c7 c8 c9 end9 nv hu.symm ((mul_eq_zero.mp zv).resolve_left hv.ne') z6
  have z5 := (mul_eq_zero.mp zu).resolve_left hu.ne'
  exact fourFiveSix x t u v q1 q2 q3 q4 q5 q6 q7 q8 q9 hx hy
        c1 c2 c3 c4 c5 c6 c7 c8 c9 end9 ((mul_eq_zero.mp zv).resolve_left (nz z5 ht).ne') z5 z6


end TenBound

set_option maxHeartbeats 2200000 in
theorem OMA.solution : OMA.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro P Q _ pm _ pn qn p0 q0 deg h hx hy p2 p3 mid
  have p10 : P.coeff 10 = 1 := deg ▸ pm.coeff_natDegree
  refine TenBound.impossible (P.coeff 1) (P.coeff 4) (P.coeff 5) (P.coeff 6)
    (P.coeff 7) (P.coeff 8) (P.coeff 9)
    (Q.coeff 1) (Q.coeff 2) (Q.coeff 3) (Q.coeff 4) (Q.coeff 5)
    (Q.coeff 6) (Q.coeff 7) (Q.coeff 8) (Q.coeff 9) (Q.coeff 10)
    hx hy (pn 4) (pn 5) (pn 6) (pn 7) (pn 8) (pn 9)
    (qn 1) (qn 2) (qn 3) (qn 4) (qn 5) (qn 6) (qn 7) (qn 8) (qn 9) (qn 10)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · obtain ⟨i, hi, hi', nz⟩ := mid
    have pos := lt_of_le_of_ne (pn i) (Ne.symm nz)
    interval_cases i <;> grind
  · simpa [coeff_mul, Finset.Nat.antidiagonal_succ, p0, q0, p2, p3, p10,
      add_assoc, add_left_comm, add_comm, mul_comm] using h 1
  · simpa [coeff_mul, Finset.Nat.antidiagonal_succ, p0, q0, p2, p3, p10,
      add_assoc, add_left_comm, add_comm, mul_comm] using h 2
  · simpa [coeff_mul, Finset.Nat.antidiagonal_succ, p0, q0, p2, p3, p10,
      add_assoc, add_left_comm, add_comm, mul_comm] using h 3
  · simpa [coeff_mul, Finset.Nat.antidiagonal_succ, p0, q0, p2, p3, p10,
      add_assoc, add_left_comm, add_comm, mul_comm] using h 4
  · simpa [coeff_mul, Finset.Nat.antidiagonal_succ, p0, q0, p2, p3, p10,
      add_assoc, add_left_comm, add_comm, mul_comm] using h 5
  · simpa [coeff_mul, Finset.Nat.antidiagonal_succ, p0, q0, p2, p3, p10,
      add_assoc, add_left_comm, add_comm, mul_comm] using h 6
  · simpa [coeff_mul, Finset.Nat.antidiagonal_succ, p0, q0, p2, p3, p10,
      add_assoc, add_left_comm, add_comm, mul_comm] using h 7
  · simpa [coeff_mul, Finset.Nat.antidiagonal_succ, p0, q0, p2, p3, p10,
      add_assoc, add_left_comm, add_comm, mul_comm] using h 8
  · simpa [coeff_mul, Finset.Nat.antidiagonal_succ, p0, q0, p2, p3, p10,
      add_assoc, add_left_comm, add_comm, mul_comm] using h 9
  · simpa [coeff_mul, Finset.Nat.antidiagonal_succ, p0, q0, p2, p3, p10,
      add_assoc, add_left_comm, add_comm, mul_comm] using h 10
