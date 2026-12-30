import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1

/-!
The energy bound is a rational linear combination of products of nonnegative
mass constraints, squares, and multiples of the mass identity.
-/

open Finset
open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro x
  dsimp only
  intro hp hm ho hpair hmax hhalf hcap hband
  change 1/2 ≤ x 0 + x 2 + x 4 at hhalf
  change x 0 + x 2 + x 4 ≤ 13/20 at hcap
  change x 0 + x 2 + x 4 ≤ 23/40 at hband
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at hm ⊢
  change x 0 + (x 1 + (x 2 + (x 3 + (x 4 + (x 5 + (x 6 + 0)))))) = 1 at hm
  change 7/80 ≤ x 0 * x 1 + (x 1 * x 2 + (x 2 * x 3 + (x 3 * x 4 + (x 4 * x 5 + (x 5 * x 6 + (x 6 * x 0 + 0))))))
  have c1 : 0 ≤ x 1 := hp 1
  have c2 : 0 ≤ x 2 := hp 2
  have c3 : 0 ≤ x 3 := hp 3
  have c4 : 0 ≤ x 4 := hp 4
  have c5 : 0 ≤ x 5 := hp 5
  have c6 : 0 ≤ x 6 := hp 6
  have c7 : 0 ≤ x 0 - x 4 := by linarith only [ho]
  have c8 : 0 ≤ (1 : ℚ) - 2 * x 0 - 2 * x 2 := by
    have hi : x 0 + x 2 ≤ 1/2 := hpair 0
    linarith only [hi]
  have c9 : 0 ≤ (1 : ℚ) - 2 * x 1 - 2 * x 3 := by
    have hi : x 1 + x 3 ≤ 1/2 := hpair 1
    linarith only [hi]
  have c10 : 0 ≤ (1 : ℚ) - 2 * x 2 - 2 * x 4 := by
    have hi : x 2 + x 4 ≤ 1/2 := hpair 2
    linarith only [hi]
  have c11 : 0 ≤ (1 : ℚ) - 2 * x 3 - 2 * x 5 := by
    have hi : x 3 + x 5 ≤ 1/2 := hpair 3
    linarith only [hi]
  have c12 : 0 ≤ (1 : ℚ) - 2 * x 4 - 2 * x 6 := by
    have hi : x 4 + x 6 ≤ 1/2 := hpair 4
    linarith only [hi]
  have c13 : 0 ≤ (1 : ℚ) - 2 * x 0 - 2 * x 5 := by
    have hi : x 5 + x 0 ≤ 1/2 := hpair 5
    linarith only [hi]
  have c14 : 0 ≤ (1 : ℚ) - 2 * x 1 - 2 * x 6 := by
    have hi : x 6 + x 1 ≤ 1/2 := hpair 6
    linarith only [hi]
  have c15 : 0 ≤ x 0 - x 1 + x 2 - x 3 + x 4 - x 5 := by
    have hi : x 1 + x 3 + x 5 ≤ x 0 + x 2 + x 4 := hmax 1
    linarith only [hi]
  have c16 : 0 ≤ x 0 - x 6 := by
    have hi : x 2 + x 4 + x 6 ≤ x 0 + x 2 + x 4 := hmax 2
    linarith only [hi]
  have c17 : 0 ≤ x 2 - x 3 + x 4 - x 5 := by
    have hi : x 3 + x 5 + x 0 ≤ x 0 + x 2 + x 4 := hmax 3
    linarith only [hi]
  have c18 : 0 ≤ x 0 - x 1 + x 2 - x 6 := by
    have hi : x 4 + x 6 + x 1 ≤ x 0 + x 2 + x 4 := hmax 4
    linarith only [hi]
  have c19 : 0 ≤ x 4 - x 5 := by
    have hi : x 5 + x 0 + x 2 ≤ x 0 + x 2 + x 4 := hmax 5
    linarith only [hi]
  have c20 : 0 ≤ x 0 - x 1 + x 2 - x 3 + x 4 - x 6 := by
    have hi : x 6 + x 1 + x 3 ≤ x 0 + x 2 + x 4 := hmax 6
    linarith only [hi]
  have c24 : 0 ≤ (23 : ℚ) - 40 * x 0 - 40 * x 2 - 40 * x 4 := by linarith only [hband]
  have hm0 : -((1 : ℚ)) + x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6 = 0 := by linarith only [hm]
  have hm3 : x 2 * (-((1 : ℚ)) + x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6) = 0 := by rw [hm0, mul_zero]
  have hm4 : x 3 * (-((1 : ℚ)) + x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6) = 0 := by rw [hm0, mul_zero]
  have hm6 : x 5 * (-((1 : ℚ)) + x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6) = 0 := by rw [hm0, mul_zero]
  have hm7 : x 6 * (-((1 : ℚ)) + x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6) = 0 := by rw [hm0, mul_zero]
  linear_combination
    (24510584973/144486820195 : ℚ) * mul_nonneg c1 c2 +
    (49621241863/288973640390 : ℚ) * mul_nonneg c1 c6 +
    (43151536832/144486820195 : ℚ) * mul_nonneg c1 c7 +
    (2061299486/144486820195 : ℚ) * mul_nonneg c1 c15 +
    (31315578041/288973640390 : ℚ) * mul_nonneg c1 c18 +
    (6881578351/577947280780 : ℚ) * mul_nonneg c2 c8 +
    (10274528923/231178912312 : ℚ) * mul_nonneg c2 c10 +
    (89591811483/288973640390 : ℚ) * mul_nonneg c2 c19 +
    (53008136599/577947280780 : ℚ) * mul_nonneg c3 c5 +
    (123533850503/577947280780 : ℚ) * mul_nonneg c3 c17 +
    (25262287397/115589456156 : ℚ) * mul_nonneg c4 c5 +
    (58538838451/144486820195 : ℚ) * mul_nonneg c5 c6 +
    (21577815289/115589456156 : ℚ) * mul_nonneg c5 c19 +
    (6619753985/57794728078 : ℚ) * mul_nonneg c6 c7 +
    (18335143151/144486820195 : ℚ) * mul_nonneg c6 c16 +
    (10447876451/144486820195 : ℚ) * mul_nonneg c7 c7 +
    (7758535231/1155894561560 : ℚ) * mul_nonneg c7 c11 +
    (33589490871/288973640390 : ℚ) * mul_nonneg c7 c17 +
    (43290116469/2311789123120 : ℚ) * mul_nonneg c8 c14 +
    (7903112291/1155894561560 : ℚ) * mul_nonneg c8 c20 +
    (305638087/115589456156 : ℚ) * mul_nonneg c9 c24 +
    (3739882181/1155894561560 : ℚ) * mul_nonneg c11 c24 +
    (26932721237/2311789123120 : ℚ) * mul_nonneg c12 c13 +
    (16981669607/231178912312 : ℚ) * mul_nonneg c13 c16 +
    (3869990619/577947280780 : ℚ) * mul_nonneg c13 c20 +
    (5959681467/2311789123120 : ℚ) * mul_nonneg c14 c24 +
    (44802092371/288973640390 : ℚ) * mul_nonneg c16 c17 +
    (110989583/144486820195 : ℚ) * mul_nonneg c20 c24 +
    (1370922657/288973640390 : ℚ) * sq_nonneg (4 * x 0 - 4 * x 2 - 4 * x 3 + 4 * x 6) +
    (2753432301/577947280780 : ℚ) * sq_nonneg (-(5 * x 1) - 3 * x 2 + 3 * x 4 + 3 * x 5 + 2 * x 6) +
    (2040546501/577947280780 : ℚ) * sq_nonneg ((1 : ℚ) - 4 * x 0 - x 1 + x 2 + 5 * x 3 + 3 * x 4 - 2 * x 5 - 2 * x 6) +
    (-73036734607/231178912312 : ℚ) * hm0 +
    (-10053142327/288973640390 : ℚ) * hm3 +
    (-14325331477/288973640390 : ℚ) * hm4 +
    (-18736499933/144486820195 : ℚ) * hm6 +
    (-2573783093/144486820195 : ℚ) * hm7
