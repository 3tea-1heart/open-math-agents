import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1

/-!
The energy bound is a rational linear combination of products of nonnegative
mass constraints, squares, and multiples of the mass identity.
-/

open Finset
open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro x
  dsimp only
  intro hp hm ho hpair hmax hhalf hcap hband
  change 1/2 ≤ x 0 + x 2 + x 4 at hhalf
  change x 0 + x 2 + x 4 ≤ 13/20 at hcap
  change 23/40 ≤ x 0 + x 2 + x 4 at hband
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at hm ⊢
  change x 0 + (x 1 + (x 2 + (x 3 + (x 4 + (x 5 + (x 6 + 0)))))) = 1 at hm
  change 7/80 ≤ x 0 * x 1 + (x 1 * x 2 + (x 2 * x 3 + (x 3 * x 4 + (x 4 * x 5 + (x 5 * x 6 + (x 6 * x 0 + 0))))))
  have c1 : 0 ≤ x 1 := hp 1
  have c2 : 0 ≤ x 2 := hp 2
  have c3 : 0 ≤ x 3 := hp 3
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
  have c13 : 0 ≤ (1 : ℚ) - 2 * x 0 - 2 * x 5 := by
    have hi : x 5 + x 0 ≤ 1/2 := hpair 5
    linarith only [hi]
  have c14 : 0 ≤ (1 : ℚ) - 2 * x 1 - 2 * x 6 := by
    have hi : x 6 + x 1 ≤ 1/2 := hpair 6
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
  have c21 : 0 ≤ (13 : ℚ) - 20 * x 0 - 20 * x 2 - 20 * x 4 := by linarith only [hcap]
  have c24 : 0 ≤ -((23 : ℚ)) + 40 * x 0 + 40 * x 2 + 40 * x 4 := by linarith only [hband]
  have hm0 : -((1 : ℚ)) + x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6 = 0 := by linarith only [hm]
  have hm1 : x 0 * (-((1 : ℚ)) + x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6) = 0 := by rw [hm0, mul_zero]
  have hm2 : x 1 * (-((1 : ℚ)) + x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6) = 0 := by rw [hm0, mul_zero]
  have hm3 : x 2 * (-((1 : ℚ)) + x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6) = 0 := by rw [hm0, mul_zero]
  have hm4 : x 3 * (-((1 : ℚ)) + x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6) = 0 := by rw [hm0, mul_zero]
  have hm5 : x 4 * (-((1 : ℚ)) + x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6) = 0 := by rw [hm0, mul_zero]
  have hm6 : x 5 * (-((1 : ℚ)) + x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6) = 0 := by rw [hm0, mul_zero]
  have hm7 : x 6 * (-((1 : ℚ)) + x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6) = 0 := by rw [hm0, mul_zero]
  linear_combination
    (8461114841/11442777123453 : ℚ) * mul_nonneg c1 c2 +
    (3637580337227/22885554246906 : ℚ) * mul_nonneg c1 c3 +
    (513097638457/3814259041151 : ℚ) * mul_nonneg c1 c6 +
    (1369849642929/7628518082302 : ℚ) * mul_nonneg c1 c7 +
    (704554563017/22885554246906 : ℚ) * mul_nonneg c1 c18 +
    (21172026665/85713686318 : ℚ) * mul_nonneg c2 c8 +
    (99008431939/7628518082302 : ℚ) * mul_nonneg c2 c19 +
    (2039296679300/11442777123453 : ℚ) * mul_nonneg c3 c17 +
    (2079829920957/3814259041151 : ℚ) * mul_nonneg c5 c19 +
    (22042733053/2640640874643 : ℚ) * mul_nonneg c5 c21 +
    (1155695876792/3814259041151 : ℚ) * mul_nonneg c6 c16 +
    (156043199617/137313325481436 : ℚ) * mul_nonneg c6 c21 +
    (1484673725169/7628518082302 : ℚ) * mul_nonneg c7 c17 +
    (11194022990/3814259041151 : ℚ) * mul_nonneg c7 c21 +
    (344717531413/34328331370359 : ℚ) * mul_nonneg c9 c21 +
    (444202484123/91542216987624 : ℚ) * mul_nonneg c10 c21 +
    (2234752089613/45771108493812 : ℚ) * mul_nonneg c13 c16 +
    (147097610831/45771108493812 : ℚ) * mul_nonneg c14 c21 +
    (1402783094279/11442777123453 : ℚ) * mul_nonneg c16 c17 +
    (1871603503/586809083254 : ℚ) * mul_nonneg c18 c19 +
    (794515993157/2746266509628720 : ℚ) * mul_nonneg c21 c24 +
    (3041947685/7628518082302 : ℚ) * sq_nonneg (-(3 * x 0) + x 1 + 2 * x 2 + 5 * x 3 + 2 * x 4 - 3 * x 5 - 3 * x 6) +
    (5416596936/3814259041151 : ℚ) * sq_nonneg (2 * x 0 - 3 * x 1 - 5 * x 2 - 2 * x 3 + 3 * x 5 + 4 * x 6) +
    (5365666823/7628518082302 : ℚ) * sq_nonneg (-((1 : ℚ)) + 2 * x 0 - 8 * x 1 - 7 * x 2 - 6 * x 3 + 5 * x 4 + 9 * x 5 + 4 * x 6) +
    (10680255480/3814259041151 : ℚ) * sq_nonneg (4 * x 0 + 2 * x 1 - 3 * x 3 - 5 * x 4 - x 5 + 3 * x 6) +
    (21295350963/7628518082302 : ℚ) * sq_nonneg (x 0 + x 1 + 5 * x 2 - 5 * x 5 - 4 * x 6) +
    (58398091033/11442777123453 : ℚ) * sq_nonneg (4 * x 0 + 2 * x 1 - x 2 - 5 * x 3 - 4 * x 4 + x 5 + 2 * x 6) +
    (29218144087/7628518082302 : ℚ) * sq_nonneg (-(x 0) - 3 * x 1 - 5 * x 2 + 2 * x 4 + 4 * x 5 + 4 * x 6) +
    (-16278775390513/68656662740718 : ℚ) * hm0 +
    (-8329057944008/34328331370359 : ℚ) * hm1 +
    (-19852669317529/68656662740718 : ℚ) * hm3 +
    (-7619993712367/22885554246906 : ℚ) * hm6 +
    (-2605931073313/22885554246906 : ℚ) * hm7 +
    (367260391270/3814259041151 : ℚ) * hm2 +
    (27360108361/1760427249762 : ℚ) * hm4 +
    (442254727282/34328331370359 : ℚ) * hm5
