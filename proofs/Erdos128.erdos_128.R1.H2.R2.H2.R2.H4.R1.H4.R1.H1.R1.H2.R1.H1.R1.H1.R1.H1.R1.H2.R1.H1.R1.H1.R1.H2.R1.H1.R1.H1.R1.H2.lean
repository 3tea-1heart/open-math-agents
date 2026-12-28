import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1

/-!
If the maximum independent triple has mass at most 2/3, the energy upper
bound gives a contradiction. Above 2/3, a short list of feasible cuts
certifies the requested cost. Both arguments use nonnegative products
of linear mass constraints.
All coefficients in the resulting contradictions are rational.
-/

open Finset
open scoped BigOperators

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro x
  dsimp only
  intro hp hMass ho _ hLo hHi hpair hmax hk
  by_cases small : x 0 + x 2 + x 4 ≤ 2/3
  · exfalso
    have hk := small
    simp only [Fin.sum_univ_seven] at hMass
    change x 0 + x 2 + x 4 ≤ 2/3 at hk

    have step0 : (0 : Fin 7) + 1 = 1 := by decide
    have step1 : (1 : Fin 7) + 1 = 2 := by decide
    have step2 : (2 : Fin 7) + 1 = 3 := by decide
    have step3 : (3 : Fin 7) + 1 = 4 := by decide
    have step4 : (4 : Fin 7) + 1 = 5 := by decide
    have step5 : (5 : Fin 7) + 1 = 6 := by decide
    have step6 : (6 : Fin 7) + 1 = 0 := by decide

    have elo := sub_nonneg.mpr hLo
    have ehi := sub_nonneg.mpr hHi
    simp only [Fin.sum_univ_seven,step0,step1,step2,step3,step4,step5,step6] at elo ehi
    have h0 : 0 ≤ x 0 := by exact (hp 0).le
    have h1 : 0 ≤ x 1 := by exact (hp 1).le
    have h2 : 0 ≤ x 2 := by exact (hp 2).le
    have h3 : 0 ≤ x 3 := by exact (hp 3).le
    have h4 : 0 ≤ x 4 := by exact (hp 4).le
    have h5 : 0 ≤ x 5 := by exact (hp 5).le
    have h6 : 0 ≤ x 6 := by exact (hp 6).le
    have h7 : 0 ≤ x 0 - x 4 := by linarith only [ho]
    have h8 : 0 ≤ (1 : ℚ) - 2 * x 0 - 2 * x 2 := by have h := hpair 0; change x 0 + x 2 ≤ 1/2 at h; linarith only [h]
    have h9 : 0 ≤ (1 : ℚ) - 2 * x 1 - 2 * x 3 := by have h := hpair 1; change x 1 + x 3 ≤ 1/2 at h; linarith only [h]
    have h10 : 0 ≤ (1 : ℚ) - 2 * x 2 - 2 * x 4 := by have h := hpair 2; change x 2 + x 4 ≤ 1/2 at h; linarith only [h]
    have h11 : 0 ≤ (1 : ℚ) - 2 * x 3 - 2 * x 5 := by have h := hpair 3; change x 3 + x 5 ≤ 1/2 at h; linarith only [h]
    have h12 : 0 ≤ (1 : ℚ) - 2 * x 4 - 2 * x 6 := by have h := hpair 4; change x 4 + x 6 ≤ 1/2 at h; linarith only [h]
    have h13 : 0 ≤ (1 : ℚ) - 2 * x 0 - 2 * x 5 := by have h := hpair 5; change x 5 + x 0 ≤ 1/2 at h; linarith only [h]
    have h14 : 0 ≤ (1 : ℚ) - 2 * x 1 - 2 * x 6 := by have h := hpair 6; change x 6 + x 1 ≤ 1/2 at h; linarith only [h]
    have h15 : 0 ≤ x 0 - x 1 + x 2 - x 3 + x 4 - x 5 := by have h := hmax 1; change x 1 + x 3 + x 5 ≤ x 0 + x 2 + x 4 at h; linarith only [h]
    have h16 : 0 ≤ x 0 - x 6 := by have h := hmax 2; change x 2 + x 4 + x 6 ≤ x 0 + x 2 + x 4 at h; linarith only [h]
    have h17 : 0 ≤ x 2 - x 3 + x 4 - x 5 := by have h := hmax 3; change x 3 + x 5 + x 0 ≤ x 0 + x 2 + x 4 at h; linarith only [h]
    have h18 : 0 ≤ x 0 - x 1 + x 2 - x 6 := by have h := hmax 4; change x 4 + x 6 + x 1 ≤ x 0 + x 2 + x 4 at h; linarith only [h]
    have h19 : 0 ≤ x 4 - x 5 := by have h := hmax 5; change x 5 + x 0 + x 2 ≤ x 0 + x 2 + x 4 at h; linarith only [h]
    have h20 : 0 ≤ x 0 - x 1 + x 2 - x 3 + x 4 - x 6 := by have h := hmax 6; change x 6 + x 1 + x 3 ≤ x 0 + x 2 + x 4 at h; linarith only [h]
    have h21 : 0 ≤ (21 : ℚ) - 25 * x 0 - 25 * x 2 - 25 * x 4 := by linarith only [hk]
    have h22 : 0 ≤ (2 : ℚ) - 3 * x 0 - 3 * x 2 - 3 * x 4 := by linarith only [hk]
    have h23 : 0 ≤ (1 : ℚ) := by norm_num
    have hm0 : -((1 : ℚ)) + x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6 = 0 := by linarith only [hMass]
    have hm1 : x 0 * (-((1 : ℚ)) + x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6) = 0 := by rw [hm0, mul_zero]
    have ub0 : x 0 ≤ 1 := by linarith only [hm0,h1,h2,h3,h4,h5,h6]
    have half0 : x 0 ≤ 1/2 := by linarith only [h8,h2]
    have hm2 : x 1 * (-((1 : ℚ)) + x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6) = 0 := by rw [hm0, mul_zero]
    have ub1 : x 1 ≤ 1 := by linarith only [hm0,h0,h2,h3,h4,h5,h6]
    have half1 : x 1 ≤ 1/2 := by linarith only [h9,h3]
    have hm3 : x 2 * (-((1 : ℚ)) + x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6) = 0 := by rw [hm0, mul_zero]
    have ub2 : x 2 ≤ 1 := by linarith only [hm0,h0,h1,h3,h4,h5,h6]
    have half2 : x 2 ≤ 1/2 := by linarith only [h10,h4]
    have hm4 : x 3 * (-((1 : ℚ)) + x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6) = 0 := by rw [hm0, mul_zero]
    have ub3 : x 3 ≤ 1 := by linarith only [hm0,h0,h1,h2,h4,h5,h6]
    have half3 : x 3 ≤ 1/2 := by linarith only [h11,h5]
    have hm5 : x 4 * (-((1 : ℚ)) + x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6) = 0 := by rw [hm0, mul_zero]
    have ub4 : x 4 ≤ 1 := by linarith only [hm0,h0,h1,h2,h3,h5,h6]
    have half4 : x 4 ≤ 1/2 := by linarith only [h12,h6]
    have hm6 : x 5 * (-((1 : ℚ)) + x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6) = 0 := by rw [hm0, mul_zero]
    have ub5 : x 5 ≤ 1 := by linarith only [hm0,h0,h1,h2,h3,h4,h6]
    have half5 : x 5 ≤ 1/2 := by linarith only [h13,h0]
    have hm7 : x 6 * (-((1 : ℚ)) + x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6) = 0 := by rw [hm0, mul_zero]
    have ub6 : x 6 ≤ 1 := by linarith only [hm0,h0,h1,h2,h3,h4,h5]
    have half6 : x 6 ≤ 1/2 := by linarith only [h14,h1]
    by_cases hs24 : x 0 ≤ (256/1024 : ℚ)
    · have h24 : 0 ≤ (256 : ℚ) - 1024 * x 0 := by linarith only [hs24]
      by_cases hs25 : x 1 ≤ (256/1024 : ℚ)
      · have h25 : 0 ≤ (256 : ℚ) - 1024 * x 1 := by linarith only [hs25]
        by_cases hs26 : x 2 ≤ (256/1024 : ℚ)
        · have h26 : 0 ≤ (256 : ℚ) - 1024 * x 2 := by linarith only [hs26]
          have impossible : (0 : ℚ) ≤ -(3124999999993728657/3125000000000000000 : ℚ) := by
            linear_combination (30353117956423/2000000000000 : ℚ)*(mul_nonneg h1 h2) + (93350864012021/2500000000000 : ℚ)*(mul_nonneg h1 h7) + (6339218632607/1562500000000 : ℚ)*(mul_nonneg h3 h17)
              + (6339218632607/1562500000000 : ℚ)*(mul_nonneg h3 h18) + (183320811419981/10000000000000 : ℚ)*(mul_nonneg h5 h6) + (176558978211869/10000000000000 : ℚ)*(mul_nonneg h7 h7)
              + (15026296018031/10000000000000 : ℚ)*(mul_nonneg h7 h11) + (165289256198371/200000000000000 : ℚ)*(mul_nonneg h7 h17) + (157776108189329/100000000000000 : ℚ)*(mul_nonneg h9 h22)
              + (223516153268223/100000000000000 : ℚ)*(mul_nonneg h12 h13) + (55174680691209/6250000000000 : ℚ)*(mul_nonneg h12 h19) + (78888054094649/50000000000000 : ℚ)*(mul_nonneg h13 h16)
              + (102178812922619/10000000000000 : ℚ)*(mul_nonneg h16 h19) + (150262960180307/50000000000000 : ℚ)*(mul_nonneg h17 h22) + (75131480090159/25000000000000 : ℚ)*(mul_nonneg h20 h22)
              + (557616453794227/100000000000000000 : ℚ)*(mul_nonneg h1 h24) + (78066303531179/2000000000000000 : ℚ)*(mul_nonneg h3 h24) + (93547497182563/12500000000000000 : ℚ)*(mul_nonneg h12 h24)
              + (26706893313299/2000000000000000 : ℚ)*(mul_nonneg h16 h24) + (52826821938391/2000000000000000 : ℚ)*(mul_nonneg h5 h26) + (264134109691963/10000000000000000 : ℚ)*(mul_nonneg h6 h26)
              + (293482344102161/1000000000000000000 : ℚ)*(mul_nonneg h9 h26) + (573207703324553/100000000000000000000 : ℚ)*(mul_nonneg h25 h26) + (291510142749809/5000000000000 : ℚ)*ehi
              + (-62734785875281/5000000000000 : ℚ)*hm0 + (-409466566491367/50000000000000 : ℚ)*hm1 + (-180315552216377/10000000000000 : ℚ)*hm3
              + (-405709992486849/100000000000000 : ℚ)*hm4 + (-37716003005259/2000000000000 : ℚ)*hm5 + (513/12500000000000000 : ℚ)*ub0
              + (23139/195312500000000000 : ℚ)*ub1 + (154813/1562500000000000000 : ℚ)*h2 + (9723/62500000000000000 : ℚ)*ub3
              + (881/12500000000000000 : ℚ)*h4 + (17/250000000000000 : ℚ)*ub5 + (751/3125000000000000 : ℚ)*ub6
              + (7/62500000000000 : ℚ)*(mul_le_one₀ ub0 h0 ub0) + (389/3125000000000000 : ℚ)*(mul_nonneg h0 h1) + (63/200000000000000 : ℚ)*(mul_le_one₀ ub0 h2 ub2)
              + (153/1000000000000000 : ℚ)*(mul_nonneg h0 h3) + (6423/25000000000000000 : ℚ)*(mul_le_one₀ ub0 h4 ub4) + (31/200000000000000 : ℚ)*(mul_nonneg h0 h5)
              + (1813/6250000000000000 : ℚ)*(mul_nonneg h0 h6) + (69849/781250000000000000 : ℚ)*(mul_nonneg h1 h2) + (1/100000000000000 : ℚ)*(mul_le_one₀ ub1 h3 ub3)
              + (1/12500000000000 : ℚ)*(mul_nonneg h1 h4) + (1/5000000000000 : ℚ)*(mul_le_one₀ ub2 h2 ub2) + (11517/62500000000000000 : ℚ)*(mul_nonneg h2 h3)
              + (69/200000000000000 : ℚ)*(mul_le_one₀ ub2 h4 ub4) + (9/125000000000000 : ℚ)*(mul_nonneg h2 h5) + (289/1250000000000000 : ℚ)*(mul_nonneg h2 h6)
              + (1/100000000000000 : ℚ)*(mul_le_one₀ ub3 h3 ub3) + (7/200000000000000 : ℚ)*(mul_nonneg h3 h4) + (1/100000000000000 : ℚ)*(mul_le_one₀ ub3 h5 ub5)
              + (1/100000000000000 : ℚ)*(mul_le_one₀ ub3 h6 ub6) + (33/200000000000000 : ℚ)*(mul_le_one₀ ub4 h4 ub4) + (1/40000000000000 : ℚ)*(mul_nonneg h4 h5)
              + (1/5000000000000 : ℚ)*(mul_nonneg h4 h6) + (1/25000000000000 : ℚ)*(mul_nonneg h5 h6)
          norm_num at impossible
        · have h26 : 0 ≤ -((256 : ℚ)) + 1024 * x 2 := by push Not at hs26; linarith only [hs26]
          have impossible : (0 : ℚ) ≤ -(1 : ℚ) := by
            linear_combination (300/41 : ℚ)*(mul_nonneg h1 h2) + (1300/41 : ℚ)*(mul_nonneg h1 h7) + (75/41 : ℚ)*(mul_nonneg h1 h13)
              + (100/41 : ℚ)*(mul_nonneg h1 h22) + (150/41 : ℚ)*(mul_nonneg h3 h19) + (350/41 : ℚ)*(mul_nonneg h4 h22)
              + (225/41 : ℚ)*(mul_nonneg h5 h10) + (150/41 : ℚ)*(mul_nonneg h5 h19) + (300/41 : ℚ)*(mul_nonneg h6 h10)
              + (550/41 : ℚ)*(mul_nonneg h7 h7) + (150/41 : ℚ)*(mul_nonneg h8 h9) + (125/82 : ℚ)*(mul_nonneg h9 h10)
              + (50/41 : ℚ)*(mul_nonneg h11 h22) + (275/41 : ℚ)*(mul_nonneg h12 h19) + (425/41 : ℚ)*(mul_nonneg h13 h16)
              + (800/41 : ℚ)*(mul_nonneg h16 h19) + (200/41 : ℚ)*(mul_nonneg h16 h22) + (100/41 : ℚ)*(mul_nonneg h17 h22)
              + (525/10496 : ℚ)*(mul_nonneg h3 h24) + (375/10496 : ℚ)*(mul_nonneg h1 h26) + (225/10496 : ℚ)*(mul_nonneg h3 h26)
              + (75/10496 : ℚ)*(mul_nonneg h19 h26) + (75/10747904 : ℚ)*(mul_nonneg h26 h26) + (2350/41 : ℚ)*ehi
              + (-525/41 : ℚ)*hm0 + (-900/41 : ℚ)*hm1 + (-1350/41 : ℚ)*hm5
              + (-150/41 : ℚ)*hm6
          norm_num at impossible
      · have h25 : 0 ≤ -((256 : ℚ)) + 1024 * x 1 := by push Not at hs25; linarith only [hs25]
        have impossible : (0 : ℚ) ≤ -(49999999999993183/50000000000000000 : ℚ) := by
          linear_combination (104166666666667/10000000000000 : ℚ)*(mul_nonneg h2 h3) + (208333333333333/100000000000000 : ℚ)*(mul_nonneg h3 h17) + (208333333333333/100000000000000 : ℚ)*(mul_nonneg h3 h18)
            + (166666666666667/10000000000000 : ℚ)*(mul_nonneg h5 h6) + (25/4 : ℚ)*(mul_nonneg h6 h7) + (208333333333333/100000000000000 : ℚ)*(mul_nonneg h7 h7)
            + (104166666666667/100000000000000 : ℚ)*(mul_nonneg h7 h13) + (25/4 : ℚ)*(mul_nonneg h7 h15) + (208333333333333/100000000000000 : ℚ)*(mul_nonneg h7 h19)
            + (813802083333333/100000000000000000 : ℚ)*(mul_nonneg h18 h24) + (813802083333333/100000000000000000 : ℚ)*(mul_nonneg h19 h24) + (162760416666667/10000000000000000 : ℚ)*(mul_nonneg h2 h25)
            + (25/2048 : ℚ)*(mul_nonneg h7 h25) + (833333333333333/50000000000000 : ℚ)*ehi + (-208333333333333/100000000000000 : ℚ)*hm0
            + (-208333333333333/100000000000000 : ℚ)*hm1 + (-208333333333333/100000000000000 : ℚ)*hm4 + (-25/4 : ℚ)*hm5
            + (31/12500000000000000 : ℚ)*ub0 + (31/12500000000000000 : ℚ)*h1 + (159/12500000000000000 : ℚ)*h2
            + (47/6250000000000000 : ℚ)*h4 + (31/12500000000000000 : ℚ)*h5 + (31/12500000000000000 : ℚ)*h6
            + (31/3125000000000000 : ℚ)*(mul_nonneg h0 h0) + (1/12500000000000000 : ℚ)*(mul_nonneg h0 h1) + (1/12500000000000000 : ℚ)*(mul_le_one₀ ub0 h2 ub2)
            + (1/100000000000000 : ℚ)*(mul_nonneg h0 h3) + (63/6250000000000000 : ℚ)*(mul_le_one₀ ub0 h4 ub4) + (63/6250000000000000 : ℚ)*(mul_nonneg h0 h5)
            + (1/12500000000000000 : ℚ)*(mul_nonneg h0 h6) + (51/1250000000000000 : ℚ)*(mul_le_one₀ ub1 h2 ub2) + (3/100000000000000 : ℚ)*(mul_le_one₀ ub2 h3 ub3)
            + (1/100000000000000 : ℚ)*(mul_le_one₀ ub4 h5 ub5) + (1/25000000000000 : ℚ)*(mul_le_one₀ ub5 h6 ub6)
        norm_num at impossible
    · have h24 : 0 ≤ -((256 : ℚ)) + 1024 * x 0 := by push Not at hs24; linarith only [hs24]
      by_cases hs25 : x 1 ≤ (256/1024 : ℚ)
      · have h25 : 0 ≤ (256 : ℚ) - 1024 * x 1 := by linarith only [hs25]
        by_cases hs26 : x 2 ≤ (256/1024 : ℚ)
        · have h26 : 0 ≤ (256 : ℚ) - 1024 * x 2 := by linarith only [hs26]
          by_cases hs27 : x 3 ≤ (256/1024 : ℚ)
          · have h27 : 0 ≤ (256 : ℚ) - 1024 * x 3 := by linarith only [hs27]
            have impossible : (0 : ℚ) ≤ -(312499999999809987/312500000000000000 : ℚ) := by
              linear_combination (341101694915253/5000000000000 : ℚ)*(mul_nonneg h1 h2) + (670903954802259/10000000000000 : ℚ)*(mul_nonneg h1 h7) + (117231638418079/5000000000000 : ℚ)*(mul_nonneg h1 h17)
                + (439265536723167/10000000000000 : ℚ)*(mul_nonneg h2 h3) + (10593220338983/1562500000000 : ℚ)*(mul_nonneg h2 h19) + (117231638418079/10000000000000 : ℚ)*(mul_nonneg h3 h13)
                + (117231638418079/5000000000000 : ℚ)*(mul_nonneg h3 h17) + (827683615819209/10000000000000 : ℚ)*(mul_nonneg h5 h6) + (162429378531073/2000000000000 : ℚ)*(mul_nonneg h5 h8)
                + (83862994350281/12500000000000 : ℚ)*(mul_nonneg h5 h13) + (100282485875709/10000000000000 : ℚ)*(mul_nonneg h5 h19) + (1454802259887/100000000000 : ℚ)*(mul_nonneg h6 h22)
                + (169491525423727/50000000000000 : ℚ)*(mul_nonneg h7 h7) + (10593220338983/12500000000000 : ℚ)*(mul_nonneg h8 h8) + (137711864406779/10000000000000 : ℚ)*(mul_nonneg h8 h13)
                + (2079802259887/100000000000 : ℚ)*(mul_nonneg h12 h13) + (896892655367233/100000000000000 : ℚ)*(mul_nonneg h13 h16) + (156779661016949/10000000000000 : ℚ)*(mul_nonneg h17 h22)
                + (797250176553673/10000000000000000 : ℚ)*(mul_nonneg h6 h24) + (142070533192091/10000000000000000 : ℚ)*(mul_nonneg h7 h24) + (51552292990819/1250000000000000 : ℚ)*(mul_nonneg h22 h24)
                + (351728019067797/10000000000000000 : ℚ)*(mul_nonneg h8 h25) + (228968043785311/10000000000000000 : ℚ)*(mul_nonneg h6 h27) + (428970250706217/10000000000000000 : ℚ)*(mul_nonneg h7 h27)
                + (84138859463277/10000000000000000 : ℚ)*(mul_nonneg h22 h27) + (231683590991347/2500000000000000000 : ℚ)*(mul_nonneg h24 h27) + (103672316384181/500000000000 : ℚ)*ehi
                + (-22510593220339/625000000000 : ℚ)*hm0 + (-136440677966101/2000000000000 : ℚ)*hm1 + (-4364406779661/100000000000 : ℚ)*hm3
                + (-117231638418079/5000000000000 : ℚ)*hm4 + (-4364406779661/100000000000 : ℚ)*hm5 + (-117231638418079/5000000000000 : ℚ)*hm6
                + (39371/312500000000000000 : ℚ)*ub0 + (1/78125000000000 : ℚ)*h1 + (3/19531250000000 : ℚ)*ub2
                + (25377/156250000000000000 : ℚ)*h3 + (59/625000000000000 : ℚ)*ub4 + (1/50000000000000 : ℚ)*h5
                + (7/2500000000000000 : ℚ)*ub6 + (29/250000000000000 : ℚ)*(mul_nonneg h0 h0) + (121/156250000000000 : ℚ)*(mul_nonneg h0 h1)
                + (159/625000000000000 : ℚ)*(mul_nonneg h0 h2) + (4001/19531250000000000 : ℚ)*(mul_le_one₀ ub0 h3 ub3) + (27/156250000000000 : ℚ)*(mul_nonneg h0 h4)
                + (1/50000000000000 : ℚ)*(mul_nonneg h0 h5) + (453/625000000000000 : ℚ)*(mul_nonneg h0 h6) + (121/156250000000000 : ℚ)*(mul_nonneg h1 h2)
                + (1/10000000000000 : ℚ)*(mul_nonneg h1 h4) + (7/50000000000000 : ℚ)*(mul_nonneg h2 h2) + (191/625000000000000 : ℚ)*(mul_nonneg h2 h3)
                + (7/25000000000000 : ℚ)*(mul_nonneg h2 h4) + (1/50000000000000 : ℚ)*(mul_nonneg h2 h5) + (481/1250000000000000 : ℚ)*(mul_nonneg h3 h4)
                + (29/625000000000000 : ℚ)*(mul_nonneg h3 h6) + (1/6250000000000 : ℚ)*(mul_nonneg h4 h4) + (3/5000000000000 : ℚ)*(mul_nonneg h4 h5)
                + (3/50000000000000 : ℚ)*(mul_nonneg h5 h5) + (1/1562500000000 : ℚ)*(mul_nonneg h5 h6)
            norm_num at impossible
          · have h27 : 0 ≤ -((256 : ℚ)) + 1024 * x 3 := by push Not at hs27; linarith only [hs27]
            have impossible : (0 : ℚ) ≤ -(1 : ℚ) := by
              linear_combination (1530/49 : ℚ)*(mul_nonneg h1 h2) + (1180/49 : ℚ)*(mul_nonneg h1 h7) + (60/49 : ℚ)*(mul_nonneg h1 h17)
                + (900/49 : ℚ)*(mul_nonneg h3 h17) + (120/7 : ℚ)*(mul_nonneg h4 h5) + (1180/49 : ℚ)*(mul_nonneg h5 h6)
                + (375/49 : ℚ)*(mul_nonneg h5 h8) + (95/49 : ℚ)*(mul_nonneg h5 h13) + (80/7 : ℚ)*(mul_nonneg h6 h7)
                + (20/7 : ℚ)*(mul_nonneg h8 h13) + (125/49 : ℚ)*(mul_nonneg h9 h22) + (40/7 : ℚ)*(mul_nonneg h12 h17)
                + (110/49 : ℚ)*(mul_nonneg h14 h17) + (5/49 : ℚ)*(mul_nonneg h14 h22) + (250/49 : ℚ)*(mul_nonneg h16 h22)
                + (25/49 : ℚ)*(mul_nonneg h22 h23) + (155/12544 : ℚ)*(mul_nonneg h6 h24) + (25/3584 : ℚ)*(mul_nonneg h5 h25)
                + (45/1568 : ℚ)*(mul_nonneg h2 h27) + (355/25088 : ℚ)*(mul_nonneg h5 h27) + (235/25088 : ℚ)*(mul_nonneg h8 h27)
                + (155/25088 : ℚ)*(mul_nonneg h12 h27) + (5/3136 : ℚ)*(mul_nonneg h14 h27) + (225/12845056 : ℚ)*(mul_nonneg h27 h27)
                + (2150/49 : ℚ)*ehi + (-480/49 : ℚ)*hm0 + (-190/49 : ℚ)*hm1
                + (-80/7 : ℚ)*hm5 + (-190/49 : ℚ)*hm6
            norm_num at impossible
        · have h26 : 0 ≤ -((256 : ℚ)) + 1024 * x 2 := by push Not at hs26; linarith only [hs26]
          have impossible : (0 : ℚ) ≤ -(1 : ℚ) := by
            linear_combination (400/617 : ℚ)*(mul_nonneg h1 h2) + (12300/617 : ℚ)*(mul_nonneg h1 h7) + (1800/617 : ℚ)*(mul_nonneg h1 h13)
              + (300/617 : ℚ)*(mul_nonneg h1 h23) + (800/617 : ℚ)*(mul_nonneg h3 h8) + (3600/617 : ℚ)*(mul_nonneg h3 h19)
              + (1200/617 : ℚ)*(mul_nonneg h5 h6) + (3600/617 : ℚ)*(mul_nonneg h5 h19) + (2100/617 : ℚ)*(mul_nonneg h8 h14)
              + (750/617 : ℚ)*(mul_nonneg h8 h19) + (475/1234 : ℚ)*(mul_nonneg h8 h23) + (1650/617 : ℚ)*(mul_nonneg h11 h22)
              + (1200/617 : ℚ)*(mul_nonneg h13 h16) + (850/617 : ℚ)*(mul_nonneg h14 h22) + (13500/617 : ℚ)*(mul_nonneg h16 h19)
              + (400/617 : ℚ)*(mul_nonneg h16 h22) + (1200/617 : ℚ)*(mul_nonneg h20 h22) + (225/157952 : ℚ)*(mul_nonneg h5 h24)
              + (225/19744 : ℚ)*(mul_nonneg h7 h24) + (2975/315904 : ℚ)*(mul_nonneg h9 h24) + (425/78976 : ℚ)*(mul_nonneg h8 h25)
              + (275/19744 : ℚ)*(mul_nonneg h3 h26) + (2475/315904 : ℚ)*(mul_nonneg h13 h26) + (3675/157952 : ℚ)*(mul_nonneg h16 h26)
              + (225/39488 : ℚ)*(mul_nonneg h18 h26) + (1275/157952 : ℚ)*(mul_nonneg h19 h26) + (20700/617 : ℚ)*ehi
              + (-7425/617 : ℚ)*hm0 + (-3600/617 : ℚ)*hm5 + (-3600/617 : ℚ)*hm6
          norm_num at impossible
      · have h25 : 0 ≤ -((256 : ℚ)) + 1024 * x 1 := by push Not at hs25; linarith only [hs25]
        have impossible : (0 : ℚ) ≤ -(1 : ℚ) := by
          linear_combination (1400/83 : ℚ)*(mul_nonneg h2 h3) + (100/83 : ℚ)*(mul_nonneg h2 h13) + (200/83 : ℚ)*(mul_nonneg h2 h16)
            + (200/83 : ℚ)*(mul_nonneg h2 h18) + (200/83 : ℚ)*(mul_nonneg h2 h19) + (1800/83 : ℚ)*(mul_nonneg h5 h6)
            + (4100/249 : ℚ)*(mul_nonneg h6 h7) + (100/249 : ℚ)*(mul_nonneg h7 h11) + (1100/249 : ℚ)*(mul_nonneg h7 h17)
            + (100/249 : ℚ)*(mul_nonneg h9 h22) + (200/249 : ℚ)*(mul_nonneg h16 h22) + (400/249 : ℚ)*(mul_nonneg h19 h22)
            + (200/249 : ℚ)*(mul_nonneg h20 h22) + (275/63744 : ℚ)*(mul_nonneg h7 h24) + (25/1328 : ℚ)*(mul_nonneg h2 h25)
            + (1025/63744 : ℚ)*(mul_nonneg h7 h25) + (1800/83 : ℚ)*ehi + (-800/249 : ℚ)*hm0
            + (-100/249 : ℚ)*hm1 + (-2900/249 : ℚ)*hm5
        norm_num at impossible
  · have hLarge := lt_of_not_ge small
    by_contra bad
    have cut (p : Fin 7) (a : Fin 7 → Bool) (ha : a p = false)
        (hl : (∑ i, if a i then x i else 0) ≤ 1/2)
        (hu : 1/2 ≤ (∑ i, if a i then x i else 0) + x p) :
        let v (i : Fin 7) := if i = p then 1/2 - (∑ j, if a j then x j else 0)
          else if a i then x i else 0
        0 ≤ (∑ i, (v i * v (i+1) + (x i-v i)*(x (i+1)-v (i+1)))) -
          11/40 * (∑ i, x i*x (i+1)) := by
      dsimp only
      apply sub_nonneg.mpr
      by_contra! cheap
      exact bad ⟨p,a,ha,hl,hu,cheap.le⟩
    simp only [Fin.sum_univ_seven] at hMass
    change x 0 + x 2 + x 4 ≤ 21/25 at hk
    change 2/3 < x 0 + x 2 + x 4 at hLarge
    have step0 : (0 : Fin 7) + 1 = 1 := by decide
    have step1 : (1 : Fin 7) + 1 = 2 := by decide
    have step2 : (2 : Fin 7) + 1 = 3 := by decide
    have step3 : (3 : Fin 7) + 1 = 4 := by decide
    have step4 : (4 : Fin 7) + 1 = 5 := by decide
    have step5 : (5 : Fin 7) + 1 = 6 := by decide
    have step6 : (6 : Fin 7) + 1 = 0 := by decide

    have elo := sub_nonneg.mpr hLo
    have ehi := sub_nonneg.mpr hHi
    simp only [Fin.sum_univ_seven,step0,step1,step2,step3,step4,step5,step6] at elo ehi
    have h0 : 0 ≤ x 0 := by exact (hp 0).le
    have h1 : 0 ≤ x 1 := by exact (hp 1).le
    have h2 : 0 ≤ x 2 := by exact (hp 2).le
    have h3 : 0 ≤ x 3 := by exact (hp 3).le
    have h4 : 0 ≤ x 4 := by exact (hp 4).le
    have h5 : 0 ≤ x 5 := by exact (hp 5).le
    have h6 : 0 ≤ x 6 := by exact (hp 6).le
    have h7 : 0 ≤ x 0 - x 4 := by linarith only [ho]
    have h8 : 0 ≤ (1 : ℚ) - 2 * x 0 - 2 * x 2 := by have h := hpair 0; change x 0 + x 2 ≤ 1/2 at h; linarith only [h]
    have h9 : 0 ≤ (1 : ℚ) - 2 * x 1 - 2 * x 3 := by have h := hpair 1; change x 1 + x 3 ≤ 1/2 at h; linarith only [h]
    have h10 : 0 ≤ (1 : ℚ) - 2 * x 2 - 2 * x 4 := by have h := hpair 2; change x 2 + x 4 ≤ 1/2 at h; linarith only [h]
    have h11 : 0 ≤ (1 : ℚ) - 2 * x 3 - 2 * x 5 := by have h := hpair 3; change x 3 + x 5 ≤ 1/2 at h; linarith only [h]
    have h12 : 0 ≤ (1 : ℚ) - 2 * x 4 - 2 * x 6 := by have h := hpair 4; change x 4 + x 6 ≤ 1/2 at h; linarith only [h]
    have h13 : 0 ≤ (1 : ℚ) - 2 * x 0 - 2 * x 5 := by have h := hpair 5; change x 5 + x 0 ≤ 1/2 at h; linarith only [h]
    have h14 : 0 ≤ (1 : ℚ) - 2 * x 1 - 2 * x 6 := by have h := hpair 6; change x 6 + x 1 ≤ 1/2 at h; linarith only [h]
    have h15 : 0 ≤ x 0 - x 1 + x 2 - x 3 + x 4 - x 5 := by have h := hmax 1; change x 1 + x 3 + x 5 ≤ x 0 + x 2 + x 4 at h; linarith only [h]
    have h16 : 0 ≤ x 0 - x 6 := by have h := hmax 2; change x 2 + x 4 + x 6 ≤ x 0 + x 2 + x 4 at h; linarith only [h]
    have h17 : 0 ≤ x 2 - x 3 + x 4 - x 5 := by have h := hmax 3; change x 3 + x 5 + x 0 ≤ x 0 + x 2 + x 4 at h; linarith only [h]
    have h18 : 0 ≤ x 0 - x 1 + x 2 - x 6 := by have h := hmax 4; change x 4 + x 6 + x 1 ≤ x 0 + x 2 + x 4 at h; linarith only [h]
    have h19 : 0 ≤ x 4 - x 5 := by have h := hmax 5; change x 5 + x 0 + x 2 ≤ x 0 + x 2 + x 4 at h; linarith only [h]
    have h20 : 0 ≤ x 0 - x 1 + x 2 - x 3 + x 4 - x 6 := by have h := hmax 6; change x 6 + x 1 + x 3 ≤ x 0 + x 2 + x 4 at h; linarith only [h]
    have h21 : 0 ≤ (21 : ℚ) - 25 * x 0 - 25 * x 2 - 25 * x 4 := by linarith only [hk]
    have h22 : 0 ≤ -((2 : ℚ)) + 3 * x 0 + 3 * x 2 + 3 * x 4 := by linarith only [hLarge]
    have h23 : 0 ≤ (1 : ℚ) := by norm_num
    have hm0 : -((1 : ℚ)) + x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6 = 0 := by linarith only [hMass]
    have hm1 : x 0 * (-((1 : ℚ)) + x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6) = 0 := by rw [hm0, mul_zero]
    have ub0 : x 0 ≤ 1 := by linarith only [hm0,h1,h2,h3,h4,h5,h6]
    have half0 : x 0 ≤ 1/2 := by linarith only [h8,h2]
    have hm2 : x 1 * (-((1 : ℚ)) + x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6) = 0 := by rw [hm0, mul_zero]
    have ub1 : x 1 ≤ 1 := by linarith only [hm0,h0,h2,h3,h4,h5,h6]
    have half1 : x 1 ≤ 1/2 := by linarith only [h9,h3]
    have hm3 : x 2 * (-((1 : ℚ)) + x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6) = 0 := by rw [hm0, mul_zero]
    have ub2 : x 2 ≤ 1 := by linarith only [hm0,h0,h1,h3,h4,h5,h6]
    have half2 : x 2 ≤ 1/2 := by linarith only [h10,h4]
    have hm4 : x 3 * (-((1 : ℚ)) + x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6) = 0 := by rw [hm0, mul_zero]
    have ub3 : x 3 ≤ 1 := by linarith only [hm0,h0,h1,h2,h4,h5,h6]
    have half3 : x 3 ≤ 1/2 := by linarith only [h11,h5]
    have hm5 : x 4 * (-((1 : ℚ)) + x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6) = 0 := by rw [hm0, mul_zero]
    have ub4 : x 4 ≤ 1 := by linarith only [hm0,h0,h1,h2,h3,h5,h6]
    have half4 : x 4 ≤ 1/2 := by linarith only [h12,h6]
    have hm6 : x 5 * (-((1 : ℚ)) + x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6) = 0 := by rw [hm0, mul_zero]
    have ub5 : x 5 ≤ 1 := by linarith only [hm0,h0,h1,h2,h3,h4,h6]
    have half5 : x 5 ≤ 1/2 := by linarith only [h13,h0]
    have hm7 : x 6 * (-((1 : ℚ)) + x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6) = 0 := by rw [hm0, mul_zero]
    have ub6 : x 6 ≤ 1 := by linarith only [hm0,h0,h1,h2,h3,h4,h5]
    have half6 : x 6 ≤ 1/2 := by linarith only [h14,h1]
    by_cases hs24 : 0 ≤ (1 : ℚ) - 2 * x 0 - 2 * x 1 - 2 * x 3 - 2 * x 5
    · have h24 : 0 ≤ (1 : ℚ) - 2 * x 0 - 2 * x 1 - 2 * x 3 - 2 * x 5 := by exact hs24
      by_cases hs25 : 0 ≤ (1 : ℚ) - 2 * x 1 - 2 * x 4 - 2 * x 6
      · have h25 : 0 ≤ (1 : ℚ) - 2 * x 1 - 2 * x 4 - 2 * x 6 := by exact hs25
        have c77 := cut 2 ![false,true,false,false,true,false,true] (by decide)
          (by simp [Fin.sum_univ_seven]; linarith only [h25,hm0])
          (by simp [Fin.sum_univ_seven]; linarith only [h24,h1,hm0])
        simp [Fin.sum_univ_seven,step0,step1,step2,step3,step4,step5,step6] at c77
        have impossible : (0 : ℚ) ≤ -(999999999996801/1000000000000000 : ℚ) := by
          linear_combination (6872852233677/50000000000 : ℚ)*(mul_nonneg h1 h1) + (133718213058419/1000000000000 : ℚ)*(mul_nonneg h1 h6) + (93470790378007/25000000000000 : ℚ)*(mul_nonneg h1 h7)
            + (219931271477663/1000000000000000 : ℚ)*(mul_nonneg h4 h21) + (6872852233677/50000000000 : ℚ)*(mul_nonneg h5 h6) + (93470790378007/25000000000000 : ℚ)*(mul_nonneg h6 h7)
            + (668591065292097/10000000000000 : ℚ)*(mul_nonneg h6 h10) + (65979381443299/2000000000000 : ℚ)*(mul_nonneg h8 h8) + (439862542955327/1000000000000000 : ℚ)*(mul_nonneg h8 h14)
            + (175945017182131/100000000000000 : ℚ)*(mul_nonneg h21 h22) + (93470790378007/50000000000000 : ℚ)*(mul_nonneg h1 h24) + (343642611683849/5000000000000 : ℚ)*(mul_nonneg h3 h25)
            + (65979381443299/2000000000000 : ℚ)*(mul_nonneg h8 h25) + (498281786941581/5000000000000 : ℚ)*ehi + (343642611683849/2500000000000 : ℚ)*c77
            + (-93470790378007/25000000000000 : ℚ)*hm2 + (-6872852233677/50000000000 : ℚ)*hm5 + (47/125000000000000 : ℚ)*ub0
            + (3/500000000000000 : ℚ)*ub1 + (47/125000000000000 : ℚ)*ub2 + (47/1000000000000000 : ℚ)*h4
            + (23/500000000000000 : ℚ)*ub6 + (1/4000000000000 : ℚ)*(mul_nonneg h0 h0) + (1/500000000000000 : ℚ)*(mul_nonneg h0 h1)
            + (1/2000000000000 : ℚ)*(mul_nonneg h0 h2) + (3/40000000000000 : ℚ)*(mul_nonneg h0 h4) + (1/500000000000000 : ℚ)*(mul_nonneg h0 h6)
            + (1/2500000000000 : ℚ)*(mul_le_one₀ ub1 h1 ub1) + (1/500000000000000 : ℚ)*(mul_nonneg h1 h2) + (1/2500000000000 : ℚ)*(mul_le_one₀ ub1 h4 ub4)
            + (1/3125000000000 : ℚ)*(mul_nonneg h1 h6) + (1/4000000000000 : ℚ)*(mul_nonneg h2 h2) + (1/100000000000000 : ℚ)*(mul_le_one₀ ub2 h3 ub3)
            + (3/40000000000000 : ℚ)*(mul_nonneg h2 h4) + (23/250000000000000 : ℚ)*(mul_nonneg h2 h6) + (41/100000000000000 : ℚ)*(mul_le_one₀ ub3 h4 ub4)
            + (7/40000000000000 : ℚ)*(mul_le_one₀ ub4 h4 ub4) + (41/100000000000000 : ℚ)*(mul_le_one₀ ub4 h5 ub5) + (1/3125000000000 : ℚ)*(mul_le_one₀ ub4 h6 ub6)
            + (41/100000000000000 : ℚ)*(mul_le_one₀ ub5 h6 ub6)
        norm_num at impossible
      · have h25 : 0 ≤ -((1 : ℚ)) + 2 * x 1 + 2 * x 4 + 2 * x 6 := by push Not at hs25; linarith only [hs25]
        have c37 := cut 1 ![false,false,false,false,true,false,true] (by decide)
          (by simp [Fin.sum_univ_seven]; linarith only [h12,hm0])
          (by simp [Fin.sum_univ_seven]; linarith only [h25,hm0,hm0])
        simp [Fin.sum_univ_seven,step0,step1,step2,step3,step4,step5,step6] at c37
        have c137 := cut 4 ![false,true,false,false,false,false,true] (by decide)
          (by simp [Fin.sum_univ_seven]; linarith only [h14,hm0])
          (by simp [Fin.sum_univ_seven]; linarith only [h25,hm0,hm0])
        simp [Fin.sum_univ_seven,step0,step1,step2,step3,step4,step5,step6] at c137
        have c139 := cut 4 ![false,true,false,true,false,false,true] (by decide)
          (by simp [Fin.sum_univ_seven]; linarith only [h22,hm0,h5,hm0])
          (by simp [Fin.sum_univ_seven]; linarith only [h25,hm0,h3,hm0])
        simp [Fin.sum_univ_seven,step0,step1,step2,step3,step4,step5,step6] at c139
        have c148 := cut 4 ![true,false,true,false,false,false,false] (by decide)
          (by simp [Fin.sum_univ_seven]; linarith only [h8,hm0])
          (by simp [Fin.sum_univ_seven]; linarith only [h22,hm0,hm0])
        simp [Fin.sum_univ_seven,step0,step1,step2,step3,step4,step5,step6] at c148
        have c150 := cut 4 ![true,false,true,true,false,false,false] (by decide)
          (by simp [Fin.sum_univ_seven]; linarith only [h25,hm0,h5,hm0])
          (by simp [Fin.sum_univ_seven]; linarith only [h22,hm0,h3,hm0])
        simp [Fin.sum_univ_seven,step0,step1,step2,step3,step4,step5,step6] at c150
        have impossible : (0 : ℚ) ≤ -(915738249713069575349986753478166888852195488566106361385234383751265134648556929372511834679619641188333039046575504846953699794710845218649324446941923520667247026600041200588714026210244993636910110667371/915738249721192515130991033754331209619946391042342318066609393951288201172755362587908112188926434714493338956833783714358026983552495208096947292657024111790077873832434629149681610651731010915740699201600 : ℚ) := by
          linear_combination (5602143/98644022 : ℚ)*(mul_nonneg h0 h21) + (1840594231/53946920 : ℚ)*(mul_nonneg h1 h2) + (1182908254/88044395 : ℚ)*(mul_nonneg h1 h7)
            + (1015403895/75338647 : ℚ)*(mul_nonneg h2 h12) + (1662397702/293092719 : ℚ)*(mul_nonneg h2 h22) + (1491872319/27672644 : ℚ)*(mul_nonneg h3 h3)
            + (1518562559/64036860 : ℚ)*(mul_nonneg h5 h5) + (717050613/177323014 : ℚ)*(mul_nonneg h5 h9) + (286585828/375516745 : ℚ)*(mul_nonneg h5 h21)
            + (585868522/38956135 : ℚ)*(mul_nonneg h6 h7) + (630270803/130068982 : ℚ)*(mul_nonneg h6 h10) + (218147189/22867264 : ℚ)*(mul_nonneg h7 h11)
            + (274123756/85006343 : ℚ)*(mul_nonneg h7 h12) + (362492516/1349024075 : ℚ)*(mul_nonneg h9 h21) + (520212025/697814992 : ℚ)*(mul_nonneg h12 h22)
            + (2040777077/2242222950 : ℚ)*(mul_nonneg h16 h21) + (13971667/530148930 : ℚ)*(mul_nonneg h21 h22) + (1816136855/164281506 : ℚ)*(mul_nonneg h5 h24)
            + (15896869/44566368 : ℚ)*(mul_nonneg h1 h25) + (678600941/137140742 : ℚ)*(mul_nonneg h13 h25) + (12661923/70994599 : ℚ)*(mul_nonneg h24 h25)
            + (1039562519/31961654 : ℚ)*ehi + (1299287567/38894754 : ℚ)*c37 + (1783048157/55654117 : ℚ)*c137
            + (1812168163/89403267 : ℚ)*c139 + (138440694/10539337 : ℚ)*c148 + (956203417/42334570 : ℚ)*c150
            + (-96134193/93100415 : ℚ)*hm0 + (-2469826903/94447349 : ℚ)*hm1 + (1477514190/98244299 : ℚ)*hm3
            + (953307774/86232949 : ℚ)*hm4 + (142478694/88836877 : ℚ)*hm6 + (4035811328093726730438849797465594457584356284186741482608036230627945424740323/1687669453897591298495402199490276045730411927734680148961577957417939010697766325997147200 : ℚ)*h0
            + (2574760238170271056971334751/778524572262935699415994132200156909600 : ℚ)*h1 + (174669384156519716120527232842515365840533262689/950055302309687452397876280776841628603783764399336390544560 : ℚ)*ub2 + (130800915827143554170945720795123321637823751041/1147551069145169155629039771216868960866218474013281655209100 : ℚ)*h3
            + (134640844135175064381204213380482326723783805663/320466575220030547373575553010522331676332417108614613081920 : ℚ)*ub4 + (1698729262183331982357567353397513562066275919481696821153461364483/13418133615804916669550716544482415966817457189973967386237578097853390048411060 : ℚ)*ub5 + (783335134427836310604819589350518967/384321795943106094801928760626032439670623125700 : ℚ)*h6
            + (4182547317988977811/7383222685291583913150226815462 : ℚ)*(mul_le_one₀ ub0 h0 ub0) + (2710782614512221014367624457324363222444081762797894957970908653634935671/1004757234618690855965689255858408170015103747401018223123859330448721630086472313100 : ℚ)*(mul_le_one₀ ub0 h1 ub1) + (20010095390697859200463559241264044/35432933162431245556775106175120284866331494037 : ℚ)*(mul_le_one₀ ub0 h2 ub2)
            + (43294516547640669795409941134099/160142764424430222158708351557148473166380960 : ℚ)*(mul_le_one₀ ub0 h3 ub3) + (220863832443093137226573717241600545681535587985928388417/1151749250904083907043097159622020388165989112052076412429995783175016 : ℚ)*(mul_le_one₀ ub0 h4 ub4) + (2925186400797890256128580341761156933/4620054114051143614138170515333157223153067164320 : ℚ)*(mul_nonneg h0 h5)
            + (5038821311139914942477158607890363825831276336125733982468520924257461704168737365771/31488123294152084489097251445636665529157832824680283660375957092575248537844133654277614572669400 : ℚ)*(mul_nonneg h0 h6) + (797/1581985712523216 : ℚ)*(mul_nonneg h1 h1) + (142269270622783661971131890143274795255933919578267970389/32886818965489870158960872387351704704440894311542869536589705868600 : ℚ)*(mul_nonneg h1 h2)
            + (8620516943936995622/30461356178312549279881019145789 : ℚ)*(mul_le_one₀ ub1 h3 ub3) + (149948980673455987/153386762860226530777038021840 : ℚ)*(mul_le_one₀ ub1 h4 ub4) + (1948320915529345199497077798471706728681796/5223701023871384647621893234689040544355761627217749359 : ℚ)*(mul_le_one₀ ub1 h5 ub5)
            + (797/1581985712523216 : ℚ)*(mul_nonneg h1 h6) + (597694209/339232742548341182378674 : ℚ)*(mul_nonneg h2 h2) + (28915532281155834660722116571751516812516969537981209961/1051376939637451307112359631124078185312937870292378649258342733965900 : ℚ)*(mul_nonneg h2 h3)
            + (618336053991799462830968958421939/661889698686600001577204421898131149738957448 : ℚ)*(mul_nonneg h2 h4) + (1657505836202247531953937/7133202155665287619529574493481205230 : ℚ)*(mul_nonneg h2 h5) + (7554718439812332284294571484913027/48823373929822430572522856869368195513239164248 : ℚ)*(mul_le_one₀ ub2 h6 ub6)
            + (25823062800561203/4515880498677865226165294099820 : ℚ)*(mul_le_one₀ ub3 h3 ub3) + (6024815612866886034549069366939295002572616564063836658692079/14773496153878471206612033573806584998923941640099465593375388624549837600 : ℚ)*(mul_nonneg h3 h4) + (670474279263485212670868073326119/6398746604098851633397616599960491747328893690 : ℚ)*(mul_le_one₀ ub3 h5 ub5)
            + (8620516943936995622/30461356178312549279881019145789 : ℚ)*(mul_le_one₀ ub3 h6 ub6) + (414175939703/524129093852273834825768 : ℚ)*(mul_nonneg h4 h4) + (1207382406722267568512158167453867315012002653873347970254677324090657/5207783448471834489605221186582033490030558732426751556193630165236501231130392800 : ℚ)*(mul_nonneg h4 h5)
            + (623810035605477605620640321/3369690627125900583083205843882004273320 : ℚ)*(mul_le_one₀ ub4 h6 ub6) + (14985805453/155761720759235180441220 : ℚ)*(mul_le_one₀ ub5 h5 ub5) + (370549533285376137699632030367040795793631942013780226939/994610985169693120695576415254368668854573169512540434863886430231900 : ℚ)*(mul_le_one₀ ub5 h6 ub6)
        norm_num at impossible
    · have h24 : 0 ≤ -((1 : ℚ)) + 2 * x 0 + 2 * x 1 + 2 * x 3 + 2 * x 5 := by push Not at hs24; linarith only [hs24]
      by_cases hs25 : 0 ≤ (1 : ℚ) - 2 * x 0 - 2 * x 3 - 2 * x 5
      · have h25 : 0 ≤ (1 : ℚ) - 2 * x 0 - 2 * x 3 - 2 * x 5 := by exact hs25
        by_cases hs26 : 0 ≤ (1 : ℚ) - 2 * x 1 - 2 * x 3 - 2 * x 4 - 2 * x 6
        · have h26 : 0 ≤ (1 : ℚ) - 2 * x 1 - 2 * x 3 - 2 * x 4 - 2 * x 6 := by exact hs26
          have c77 := cut 2 ![false,true,false,false,true,false,true] (by decide)
            (by simp [Fin.sum_univ_seven]; linarith only [h26,h3,hm0])
            (by simp [Fin.sum_univ_seven]; linarith only [h25,hm0])
          simp [Fin.sum_univ_seven,step0,step1,step2,step3,step4,step5,step6] at c77
          have impossible : (0 : ℚ) ≤ -(1 : ℚ) := by
            linear_combination (12800/291 : ℚ)*(mul_nonneg h1 h1) + (12800/291 : ℚ)*(mul_nonneg h1 h6) + (27200/291 : ℚ)*(mul_nonneg h1 h7)
              + (40000/291 : ℚ)*(mul_nonneg h3 h3) + (64/291 : ℚ)*(mul_nonneg h4 h21) + (40000/291 : ℚ)*(mul_nonneg h5 h6)
              + (27200/291 : ℚ)*(mul_nonneg h6 h7) + (6400/291 : ℚ)*(mul_nonneg h6 h10) + (3200/291 : ℚ)*(mul_nonneg h8 h14)
              + (256/97 : ℚ)*(mul_nonneg h8 h21) + (512/291 : ℚ)*(mul_nonneg h21 h22) + (13600/291 : ℚ)*(mul_nonneg h1 h25)
              + (20000/291 : ℚ)*(mul_nonneg h3 h26) + (29000/291 : ℚ)*ehi + (40000/291 : ℚ)*c77
              + (-27200/291 : ℚ)*hm2 + (-40000/291 : ℚ)*hm5
          norm_num at impossible
        · have h26 : 0 ≤ -((1 : ℚ)) + 2 * x 1 + 2 * x 3 + 2 * x 4 + 2 * x 6 := by push Not at hs26; linarith only [hs26]
          by_cases hs27 : 0 ≤ (1 : ℚ) - 2 * x 1 - 2 * x 4 - 2 * x 6
          · have h27 : 0 ≤ (1 : ℚ) - 2 * x 1 - 2 * x 4 - 2 * x 6 := by exact hs27
            have c77 := cut 2 ![false,true,false,false,true,false,true] (by decide)
              (by simp [Fin.sum_univ_seven]; linarith only [h27,hm0])
              (by simp [Fin.sum_univ_seven]; linarith only [h25,hm0])
            simp [Fin.sum_univ_seven,step0,step1,step2,step3,step4,step5,step6] at c77
            have impossible : (0 : ℚ) ≤ -(999999999997201/1000000000000000 : ℚ) := by
              linear_combination (133718213058419/1000000000000 : ℚ)*(mul_nonneg h1 h1) + (133718213058419/1000000000000 : ℚ)*(mul_nonneg h1 h6) + (93470790378007/25000000000000 : ℚ)*(mul_nonneg h1 h7)
                + (219931271477663/1000000000000000 : ℚ)*(mul_nonneg h4 h21) + (6872852233677/50000000000 : ℚ)*(mul_nonneg h5 h6) + (93470790378007/25000000000000 : ℚ)*(mul_nonneg h6 h7)
                + (668591065292097/10000000000000 : ℚ)*(mul_nonneg h6 h10) + (65979381443299/2000000000000 : ℚ)*(mul_nonneg h8 h8) + (439862542955327/1000000000000000 : ℚ)*(mul_nonneg h8 h14)
                + (175945017182131/100000000000000 : ℚ)*(mul_nonneg h21 h22) + (93470790378007/50000000000000 : ℚ)*(mul_nonneg h1 h25) + (343642611683849/5000000000000 : ℚ)*(mul_nonneg h3 h27)
                + (65979381443299/2000000000000 : ℚ)*(mul_nonneg h8 h27) + (498281786941581/5000000000000 : ℚ)*ehi + (343642611683849/2500000000000 : ℚ)*c77
                + (-93470790378007/25000000000000 : ℚ)*hm2 + (-6872852233677/50000000000 : ℚ)*hm5 + (47/125000000000000 : ℚ)*ub0
                + (3/500000000000000 : ℚ)*ub1 + (47/125000000000000 : ℚ)*ub2 + (47/1000000000000000 : ℚ)*h4
                + (23/500000000000000 : ℚ)*ub6 + (1/4000000000000 : ℚ)*(mul_nonneg h0 h0) + (1/500000000000000 : ℚ)*(mul_nonneg h0 h1)
                + (1/2000000000000 : ℚ)*(mul_nonneg h0 h2) + (3/40000000000000 : ℚ)*(mul_nonneg h0 h4) + (1/500000000000000 : ℚ)*(mul_nonneg h0 h6)
                + (1/3125000000000 : ℚ)*(mul_nonneg h1 h1) + (1/500000000000000 : ℚ)*(mul_nonneg h1 h2) + (1/2500000000000 : ℚ)*(mul_le_one₀ ub1 h4 ub4)
                + (1/3125000000000 : ℚ)*(mul_nonneg h1 h6) + (1/4000000000000 : ℚ)*(mul_nonneg h2 h2) + (1/100000000000000 : ℚ)*(mul_le_one₀ ub2 h3 ub3)
                + (3/40000000000000 : ℚ)*(mul_nonneg h2 h4) + (23/250000000000000 : ℚ)*(mul_nonneg h2 h6) + (41/100000000000000 : ℚ)*(mul_le_one₀ ub3 h4 ub4)
                + (7/40000000000000 : ℚ)*(mul_le_one₀ ub4 h4 ub4) + (41/100000000000000 : ℚ)*(mul_le_one₀ ub4 h5 ub5) + (1/3125000000000 : ℚ)*(mul_le_one₀ ub4 h6 ub6)
                + (41/100000000000000 : ℚ)*(mul_le_one₀ ub5 h6 ub6)
            norm_num at impossible
          · have h27 : 0 ≤ -((1 : ℚ)) + 2 * x 1 + 2 * x 4 + 2 * x 6 := by push Not at hs27; linarith only [hs27]
            have c37 := cut 1 ![false,false,false,false,true,false,true] (by decide)
              (by simp [Fin.sum_univ_seven]; linarith only [h12,hm0])
              (by simp [Fin.sum_univ_seven]; linarith only [h27,hm0,hm0])
            simp [Fin.sum_univ_seven,step0,step1,step2,step3,step4,step5,step6] at c37
            have c137 := cut 4 ![false,true,false,false,false,false,true] (by decide)
              (by simp [Fin.sum_univ_seven]; linarith only [h14,hm0])
              (by simp [Fin.sum_univ_seven]; linarith only [h27,hm0,hm0])
            simp [Fin.sum_univ_seven,step0,step1,step2,step3,step4,step5,step6] at c137
            have c139 := cut 4 ![false,true,false,true,false,false,true] (by decide)
              (by simp [Fin.sum_univ_seven]; linarith only [h22,hm0,h5,hm0])
              (by simp [Fin.sum_univ_seven]; linarith only [h26,hm0,hm0])
            simp [Fin.sum_univ_seven,step0,step1,step2,step3,step4,step5,step6] at c139
            have c148 := cut 4 ![true,false,true,false,false,false,false] (by decide)
              (by simp [Fin.sum_univ_seven]; linarith only [h8,hm0])
              (by simp [Fin.sum_univ_seven]; linarith only [h22,hm0,hm0])
            simp [Fin.sum_univ_seven,step0,step1,step2,step3,step4,step5,step6] at c148
            have c150 := cut 4 ![true,false,true,true,false,false,false] (by decide)
              (by simp [Fin.sum_univ_seven]; linarith only [h27,hm0,h5,hm0])
              (by simp [Fin.sum_univ_seven]; linarith only [h22,hm0,h3,hm0])
            simp [Fin.sum_univ_seven,step0,step1,step2,step3,step4,step5,step6] at c150
            have impossible : (0 : ℚ) ≤ -(499999999999579/500000000000000 : ℚ) := by
              linear_combination (20601982114031/1000000000000 : ℚ)*(mul_nonneg h1 h2) + (120494907358711/10000000000000 : ℚ)*(mul_nonneg h1 h7) + (6265735182653/500000000000 : ℚ)*(mul_nonneg h2 h5)
                + (826820607160189/100000000000000 : ℚ)*(mul_nonneg h2 h12) + (620416420681929/100000000000000 : ℚ)*(mul_nonneg h2 h22) + (391147573119079/10000000000000 : ℚ)*(mul_nonneg h3 h3)
                + (245022024677781/50000000000000 : ℚ)*(mul_nonneg h3 h8) + (304028631011423/10000000000000 : ℚ)*(mul_nonneg h5 h5) + (108898677634607/100000000000000 : ℚ)*(mul_nonneg h5 h6)
                + (4742243335241/7812500000000 : ℚ)*(mul_nonneg h5 h21) + (257071515413667/50000000000000 : ℚ)*(mul_nonneg h6 h7) + (462819379946917/50000000000000 : ℚ)*(mul_nonneg h6 h10)
                + (531366949273029/1000000000000000 : ℚ)*(mul_nonneg h7 h7) + (401806821679759/1000000000000000 : ℚ)*(mul_nonneg h7 h10) + (813208272455863/100000000000000 : ℚ)*(mul_nonneg h7 h11)
                + (11604714770279/2000000000000 : ℚ)*(mul_nonneg h7 h12) + (12049490735871/50000000000000 : ℚ)*(mul_nonneg h9 h21) + (481979629434841/1000000000000000 : ℚ)*(mul_nonneg h16 h21)
                + (172529271505487/1000000000000000 : ℚ)*(mul_nonneg h21 h22) + (667490296316269/1000000000000000 : ℚ)*(mul_nonneg h2 h24) + (231409689973459/25000000000000 : ℚ)*(mul_nonneg h3 h24)
                + (231409689973459/25000000000000 : ℚ)*(mul_nonneg h1 h25) + (216296154798311/500000000000000 : ℚ)*(mul_nonneg h25 h27) + (124464277212407/5000000000000 : ℚ)*ehi
                + (358406173284447/12500000000000 : ℚ)*c37 + (188112747697629/5000000000000 : ℚ)*c137 + (65117289989399/5000000000000 : ℚ)*c139
                + (195612948310949/12500000000000 : ℚ)*c148 + (543383805216133/25000000000000 : ℚ)*c150 + (-48915638299019/2000000000000 : ℚ)*hm1
                + (283639862877317/50000000000000 : ℚ)*hm3 + (114343611516297/5000000000000 : ℚ)*hm4 + (304028631011423/10000000000000 : ℚ)*hm6
                + (11/200000000000000 : ℚ)*h0 + (9/250000000000000 : ℚ)*h1 + (1/31250000000000 : ℚ)*ub2
                + (9/250000000000000 : ℚ)*h3 + (57/500000000000000 : ℚ)*h4 + (17/250000000000000 : ℚ)*h5
                + (77/1000000000000000 : ℚ)*h6 + (21/1000000000000000 : ℚ)*(mul_nonneg h0 h0) + (37/1000000000000000 : ℚ)*(mul_le_one₀ ub0 h1 ub1)
                + (1/40000000000000 : ℚ)*(mul_nonneg h0 h2) + (1/12500000000000 : ℚ)*(mul_nonneg h0 h3) + (121/1000000000000000 : ℚ)*(mul_le_one₀ ub0 h4 ub4)
                + (1/50000000000000 : ℚ)*(mul_nonneg h0 h5) + (11/500000000000000 : ℚ)*(mul_le_one₀ ub0 h6 ub6) + (157/1000000000000000 : ℚ)*(mul_nonneg h1 h2)
                + (7/62500000000000 : ℚ)*(mul_le_one₀ ub1 h3 ub3) + (1/10000000000000 : ℚ)*(mul_nonneg h1 h4) + (23/250000000000000 : ℚ)*(mul_le_one₀ ub1 h5 ub5)
                + (1/200000000000000 : ℚ)*(mul_le_one₀ ub2 h2 ub2) + (77/1000000000000000 : ℚ)*(mul_nonneg h2 h3) + (11/500000000000000 : ℚ)*(mul_nonneg h2 h4)
                + (31/500000000000000 : ℚ)*(mul_nonneg h2 h5) + (3/200000000000000 : ℚ)*(mul_nonneg h2 h6) + (1/10000000000000 : ℚ)*(mul_le_one₀ ub3 h3 ub3)
                + (23/1000000000000000 : ℚ)*(mul_nonneg h3 h4) + (7/50000000000000 : ℚ)*(mul_le_one₀ ub3 h5 ub5) + (7/62500000000000 : ℚ)*(mul_le_one₀ ub3 h6 ub6)
                + (11/500000000000000 : ℚ)*(mul_le_one₀ ub4 h4 ub4) + (3/1000000000000000 : ℚ)*(mul_nonneg h4 h5) + (1/200000000000000 : ℚ)*(mul_le_one₀ ub4 h6 ub6)
                + (7/1000000000000000 : ℚ)*(mul_le_one₀ ub5 h6 ub6)
            norm_num at impossible
      · have h25 : 0 ≤ -((1 : ℚ)) + 2 * x 0 + 2 * x 3 + 2 * x 5 := by push Not at hs25; linarith only [hs25]
        have c10 := cut 0 ![false,false,false,true,false,true,false] (by decide)
          (by simp [Fin.sum_univ_seven]; linarith only [h11,hm0])
          (by simp [Fin.sum_univ_seven]; linarith only [h25,hm0,hm0])
        simp [Fin.sum_univ_seven,step0,step1,step2,step3,step4,step5,step6] at c10
        have impossible : (0 : ℚ) ≤ -(16973417710195045790215150196434256084731093492670142528085190465816713523829829563579377388443407439955420242554743351125203986760693417819/16973417714421595042798902546639064765401336844802189174343278324633688270809270956654799590758376633592269497682296255705827949525714348000 : ℚ) := by
          linear_combination (8268270893/60311715 : ℚ)*(mul_nonneg h1 h1) + (23534674171/85835151 : ℚ)*(mul_nonneg h1 h6) + (247176526/91051181 : ℚ)*(mul_nonneg h2 h3)
            + (91664899/49656089 : ℚ)*(mul_nonneg h2 h6) + (26638104/28860427 : ℚ)*(mul_nonneg h3 h3) + (11384473731/84142088 : ℚ)*(mul_nonneg h3 h5)
            + (4590451474/68794209 : ℚ)*(mul_nonneg h3 h13) + (15005633/138188750 : ℚ)*(mul_nonneg h4 h21) + (25933052/28096555 : ℚ)*(mul_nonneg h5 h5)
            + (9397629633/69014311 : ℚ)*(mul_nonneg h5 h6) + (2063627474/30926287 : ℚ)*(mul_nonneg h5 h8) + (13105193425/95593952 : ℚ)*(mul_nonneg h6 h6)
            + (85800373/395073180 : ℚ)*(mul_nonneg h8 h14) + (378368263/211178220 : ℚ)*(mul_nonneg h21 h22) + (8936379671/90987852 : ℚ)*ehi
            + (8798688263/63751550 : ℚ)*c10 + (-8138475113/60564230 : ℚ)*hm1 + (-10873134269/80914790 : ℚ)*hm3
            + (-5433311266/39632509 : ℚ)*hm5 + (3755519058/55513715 : ℚ)*hm0 + (8268270893/60311715 : ℚ)*hm2
            + (26638104/28860427 : ℚ)*hm4 + (67719046/73368607 : ℚ)*hm6 + (1943417370/14175979 : ℚ)*hm7
            + (2669560435004866237/93502217310275961076313185740 : ℚ)*h0 + (1425148969207898701/112436936084746931376928340700 : ℚ)*h1 + (24546139337791741/1032400605995990221413232620 : ℚ)*h2
            + (1287479894284/110218608876967770737745 : ℚ)*h3 + (582737851526534489/183444893679337323601705252500 : ℚ)*h4 + (1915324391322/125961651716463701846435 : ℚ)*h5
            + (247557325546789519/396416428739022274407329631300 : ℚ)*h6 + (6737/426328209569020 : ℚ)*(mul_le_one₀ ub0 h0 ub0) + (665653793338941893517107/33577418879644614812065478538342000 : ℚ)*(mul_le_one₀ ub0 h1 ub1)
            + (4206940313/156801170674332926390 : ℚ)*(mul_le_one₀ ub0 h2 ub2) + (1678039313099/120246054120224484517890 : ℚ)*(mul_le_one₀ ub0 h3 ub3) + (3126931568688639/667114347816026598964364350 : ℚ)*(mul_le_one₀ ub0 h4 ub4)
            + (2335658685877/137421364175245746484070 : ℚ)*(mul_le_one₀ ub0 h5 ub5) + (920291783421218377430213/118383166084411358648712568623978000 : ℚ)*(mul_le_one₀ ub0 h6 ub6) + (675118651831753026430211/44859974235427071097067818119366000 : ℚ)*(mul_le_one₀ ub1 h2 ub2)
            + (133720541233/22193468154802269464550 : ℚ)*(mul_le_one₀ ub1 h3 ub3) + (20653/2390304587542935 : ℚ)*(mul_le_one₀ ub1 h4 ub4) + (566054167153/56419949816290066361550 : ℚ)*(mul_le_one₀ ub1 h5 ub5)
            + (147404792696/24462377284009200622245 : ℚ)*(mul_le_one₀ ub1 h6 ub6) + (571/51780125223860 : ℚ)*(mul_le_one₀ ub2 h2 ub2) + (54614024373439412634962609/4452568799094049071644814193951794000 : ℚ)*(mul_le_one₀ ub2 h3 ub3)
            + (7108515318423/81025049933870733584097050 : ℚ)*(mul_nonneg h2 h4) + (2243804584201/183597163272009448071110 : ℚ)*(mul_le_one₀ ub2 h5 ub5) + (1799666447676680953/225025135245912160793857867182 : ℚ)*(mul_le_one₀ ub2 h6 ub6)
            + (2999275761318193919/239523820936035259497030654000 : ℚ)*(mul_le_one₀ ub3 h4 ub4) + (58523492406986846255/12256830837218835124449925106088 : ℚ)*(mul_le_one₀ ub3 h5 ub5) + (157156207621/26082340594994332451150 : ℚ)*(mul_nonneg h3 h6)
            + (2448660629/220299786793632676900 : ℚ)*(mul_nonneg h4 h4) + (10065037269591073379/608914382500104488827579014000 : ℚ)*(mul_le_one₀ ub4 h5 ub5) + (1916/561829615301311 : ℚ)*(mul_nonneg h4 h6)
            + (12034/2061405101848885 : ℚ)*(mul_le_one₀ ub5 h5 ub5) + (35277739758754927299729179/15031311779504342278687290934899174000 : ℚ)*(mul_le_one₀ ub5 h6 ub6) + (8165/1355137856079008 : ℚ)*(mul_nonneg h6 h6)
        norm_num at impossible
