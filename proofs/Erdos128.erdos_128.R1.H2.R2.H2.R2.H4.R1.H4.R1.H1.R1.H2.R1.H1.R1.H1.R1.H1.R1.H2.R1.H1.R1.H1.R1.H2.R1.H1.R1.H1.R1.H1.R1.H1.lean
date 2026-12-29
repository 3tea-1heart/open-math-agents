import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1

/-!
For each branch, use products of nonnegative mass constraints together
with the energy bounds and the cost bounds forced by a failed cut.
All coefficients in the resulting contradictions are rational.
-/

open Finset
open scoped BigOperators

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro x
  dsimp only
  intro hp hMass ho _ hLo hHi hpair hmax hk hk2
  by_contra bad
  have cut (p : Fin 7) (a : Fin 7 → Bool) (ha : a p = false)
      (hl : (∑ i, if a i then x i else 0) ≤ 1/2)
      (hu : 1/2 ≤ (∑ i, if a i then x i else 0) + x p) :
      let v (i : Fin 7) := if i = p then 1/2 - (∑ j, if a j then x j else 0)
        else if a i then x i else 0
      0 ≤ (∑ i, (v i * v (i+1) + (x i-v i)*(x (i+1)-v (i+1)))) -
        29/100 * (∑ i, x i*x (i+1)) := by
    dsimp only
    apply sub_nonneg.mpr
    by_contra! cheap
    exact bad ⟨p,a,ha,hl,hu,cheap.le⟩
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at hMass hLo hHi
  change x 0 + (x 1 + (x 2 + (x 3 + (x 4 + (x 5 + (x 6 + 0)))))) = 1 at hMass
  change 0 ≤ x 0 * x 1 + (x 1 * x 2 + (x 2 * x 3 + (x 3 * x 4 + (x 4 * x 5 + (x 5 * x 6 + (x 6 * x 0 + 0)))))) at hLo
  change x 0 * x 1 + (x 1 * x 2 + (x 2 * x 3 + (x 3 * x 4 + (x 4 * x 5 + (x 5 * x 6 + (x 6 * x 0 + 0)))))) ≤ 1/3 at hHi
  have elo := sub_nonneg.mpr hLo
  have ehi := sub_nonneg.mpr hHi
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
  change x 0 + x 2 + x 4 ≤ 21/25 at hk
  change x 0 + x 2 + x 4 ≤ 1/2 at hk2
  have h21 : 0 ≤ (21 : ℚ) - 25 * x 0 - 25 * x 2 - 25 * x 4 := by linarith only [hk]
  have h22 : 0 ≤ (1 : ℚ) - 2 * x 0 - 2 * x 2 - 2 * x 4 := by linarith only [hk2]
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
    have ca21 : (x 2 + x 4 + x 6 : ℚ) ≤ 1/2 := by linarith only [h22,h16,hm0]
    have cb21 : (1/2 : ℚ) ≤ (x 2 + x 4 + x 6) + x 0 := by linarith only [h22,h15,hm0]
    have c21 := cut 0 ![false,false,true,false,true,false,true] (by decide)
      (by simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; change 0 + (0 + (x 2 + (0 + (x 4 + (0 + (x 6 + 0)))))) ≤ 1/2; linarith only [ca21])
      (by simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; change 1/2 ≤ (0 + (0 + (x 2 + (0 + (x 4 + (0 + (x 6 + 0))))))) + x 0; linarith only [cb21])
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at c21
    change 0 ≤ (((1/2 - (0 + (0 + (x 2 + (0 + (x 4 + (0 + (x 6 + 0)))))))) * 0 + (x 0 - (1/2 - (0 + (0 + (x 2 + (0 + (x 4 + (0 + (x 6 + 0))))))))) * (x 1 - 0)) + ((0 * x 2 + (x 1 - 0) * (x 2 - x 2)) + ((x 2 * 0 + (x 2 - x 2) * (x 3 - 0)) + ((0 * x 4 + (x 3 - 0) * (x 4 - x 4)) + ((x 4 * 0 + (x 4 - x 4) * (x 5 - 0)) + ((0 * x 6 + (x 5 - 0) * (x 6 - x 6)) + ((x 6 * (1/2 - (0 + (0 + (x 2 + (0 + (x 4 + (0 + (x 6 + 0)))))))) + (x 6 - x 6) * (x 0 - (1/2 - (0 + (0 + (x 2 + (0 + (x 4 + (0 + (x 6 + 0)))))))))) + 0))))))) - 29/100 * (x 0 * x 1 + (x 1 * x 2 + (x 2 * x 3 + (x 3 * x 4 + (x 4 * x 5 + (x 5 * x 6 + (x 6 * x 0 + 0))))))) at c21
    have ca58 : (x 0 + x 3 + x 5 : ℚ) ≤ 1/2 := by linarith only [h22,h17,hm0]
    have cb58 : (1/2 : ℚ) ≤ (x 0 + x 3 + x 5) + x 1 := by linarith only [h22,h16,hm0]
    have c58 := cut 1 ![true,false,false,true,false,true,false] (by decide)
      (by simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; change x 0 + (0 + (0 + (x 3 + (0 + (x 5 + (0 + 0)))))) ≤ 1/2; linarith only [ca58])
      (by simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; change 1/2 ≤ (x 0 + (0 + (0 + (x 3 + (0 + (x 5 + (0 + 0))))))) + x 1; linarith only [cb58])
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at c58
    change 0 ≤ ((x 0 * (1/2 - (x 0 + (0 + (0 + (x 3 + (0 + (x 5 + (0 + 0)))))))) + (x 0 - x 0) * (x 1 - (1/2 - (x 0 + (0 + (0 + (x 3 + (0 + (x 5 + (0 + 0)))))))))) + (((1/2 - (x 0 + (0 + (0 + (x 3 + (0 + (x 5 + (0 + 0)))))))) * 0 + (x 1 - (1/2 - (x 0 + (0 + (0 + (x 3 + (0 + (x 5 + (0 + 0))))))))) * (x 2 - 0)) + ((0 * x 3 + (x 2 - 0) * (x 3 - x 3)) + ((x 3 * 0 + (x 3 - x 3) * (x 4 - 0)) + ((0 * x 5 + (x 4 - 0) * (x 5 - x 5)) + ((x 5 * 0 + (x 5 - x 5) * (x 6 - 0)) + ((0 * x 0 + (x 6 - 0) * (x 0 - x 0)) + 0))))))) - 29/100 * (x 0 * x 1 + (x 1 * x 2 + (x 2 * x 3 + (x 3 * x 4 + (x 4 * x 5 + (x 5 * x 6 + (x 6 * x 0 + 0))))))) at c58
    have ca77 : (x 1 + x 4 + x 6 : ℚ) ≤ 1/2 := by linarith only [h22,h18,hm0]
    have cb77 : (1/2 : ℚ) ≤ (x 1 + x 4 + x 6) + x 2 := by linarith only [h22,h17,hm0]
    have c77 := cut 2 ![false,true,false,false,true,false,true] (by decide)
      (by simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; change 0 + (x 1 + (0 + (0 + (x 4 + (0 + (x 6 + 0)))))) ≤ 1/2; linarith only [ca77])
      (by simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; change 1/2 ≤ (0 + (x 1 + (0 + (0 + (x 4 + (0 + (x 6 + 0))))))) + x 2; linarith only [cb77])
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at c77
    change 0 ≤ ((0 * x 1 + (x 0 - 0) * (x 1 - x 1)) + ((x 1 * (1/2 - (0 + (x 1 + (0 + (0 + (x 4 + (0 + (x 6 + 0)))))))) + (x 1 - x 1) * (x 2 - (1/2 - (0 + (x 1 + (0 + (0 + (x 4 + (0 + (x 6 + 0)))))))))) + (((1/2 - (0 + (x 1 + (0 + (0 + (x 4 + (0 + (x 6 + 0)))))))) * 0 + (x 2 - (1/2 - (0 + (x 1 + (0 + (0 + (x 4 + (0 + (x 6 + 0))))))))) * (x 3 - 0)) + ((0 * x 4 + (x 3 - 0) * (x 4 - x 4)) + ((x 4 * 0 + (x 4 - x 4) * (x 5 - 0)) + ((0 * x 6 + (x 5 - 0) * (x 6 - x 6)) + ((x 6 * 0 + (x 6 - x 6) * (x 0 - 0)) + 0))))))) - 29/100 * (x 0 * x 1 + (x 1 * x 2 + (x 2 * x 3 + (x 3 * x 4 + (x 4 * x 5 + (x 5 * x 6 + (x 6 * x 0 + 0))))))) at c77
    have ca118 : (x 0 + x 2 + x 5 : ℚ) ≤ 1/2 := by linarith only [h22,h19,hm0]
    have cb118 : (1/2 : ℚ) ≤ (x 0 + x 2 + x 5) + x 3 := by linarith only [h22,h18,hm0]
    have c118 := cut 3 ![true,false,true,false,false,true,false] (by decide)
      (by simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; change x 0 + (0 + (x 2 + (0 + (0 + (x 5 + (0 + 0)))))) ≤ 1/2; linarith only [ca118])
      (by simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; change 1/2 ≤ (x 0 + (0 + (x 2 + (0 + (0 + (x 5 + (0 + 0))))))) + x 3; linarith only [cb118])
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at c118
    change 0 ≤ ((x 0 * 0 + (x 0 - x 0) * (x 1 - 0)) + ((0 * x 2 + (x 1 - 0) * (x 2 - x 2)) + ((x 2 * (1/2 - (x 0 + (0 + (x 2 + (0 + (0 + (x 5 + (0 + 0)))))))) + (x 2 - x 2) * (x 3 - (1/2 - (x 0 + (0 + (x 2 + (0 + (0 + (x 5 + (0 + 0)))))))))) + (((1/2 - (x 0 + (0 + (x 2 + (0 + (0 + (x 5 + (0 + 0)))))))) * 0 + (x 3 - (1/2 - (x 0 + (0 + (x 2 + (0 + (0 + (x 5 + (0 + 0))))))))) * (x 4 - 0)) + ((0 * x 5 + (x 4 - 0) * (x 5 - x 5)) + ((x 5 * 0 + (x 5 - x 5) * (x 6 - 0)) + ((0 * x 0 + (x 6 - 0) * (x 0 - x 0)) + 0))))))) - 29/100 * (x 0 * x 1 + (x 1 * x 2 + (x 2 * x 3 + (x 3 * x 4 + (x 4 * x 5 + (x 5 * x 6 + (x 6 * x 0 + 0))))))) at c118
    have ca139 : (x 1 + x 3 + x 6 : ℚ) ≤ 1/2 := by linarith only [h22,h20,hm0]
    have cb139 : (1/2 : ℚ) ≤ (x 1 + x 3 + x 6) + x 4 := by linarith only [h22,h19,hm0]
    have c139 := cut 4 ![false,true,false,true,false,false,true] (by decide)
      (by simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; change 0 + (x 1 + (0 + (x 3 + (0 + (0 + (x 6 + 0)))))) ≤ 1/2; linarith only [ca139])
      (by simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; change 1/2 ≤ (0 + (x 1 + (0 + (x 3 + (0 + (0 + (x 6 + 0))))))) + x 4; linarith only [cb139])
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at c139
    change 0 ≤ ((0 * x 1 + (x 0 - 0) * (x 1 - x 1)) + ((x 1 * 0 + (x 1 - x 1) * (x 2 - 0)) + ((0 * x 3 + (x 2 - 0) * (x 3 - x 3)) + ((x 3 * (1/2 - (0 + (x 1 + (0 + (x 3 + (0 + (0 + (x 6 + 0)))))))) + (x 3 - x 3) * (x 4 - (1/2 - (0 + (x 1 + (0 + (x 3 + (0 + (0 + (x 6 + 0)))))))))) + (((1/2 - (0 + (x 1 + (0 + (x 3 + (0 + (0 + (x 6 + 0)))))))) * 0 + (x 4 - (1/2 - (0 + (x 1 + (0 + (x 3 + (0 + (0 + (x 6 + 0))))))))) * (x 5 - 0)) + ((0 * x 6 + (x 5 - 0) * (x 6 - x 6)) + ((x 6 * 0 + (x 6 - x 6) * (x 0 - 0)) + 0))))))) - 29/100 * (x 0 * x 1 + (x 1 * x 2 + (x 2 * x 3 + (x 3 * x 4 + (x 4 * x 5 + (x 5 * x 6 + (x 6 * x 0 + 0))))))) at c139
    have ca181 : (x 0 + x 2 + x 4 : ℚ) ≤ 1/2 := by linarith only [h22,hm0]
    have cb181 : (1/2 : ℚ) ≤ (x 0 + x 2 + x 4) + x 5 := by linarith only [h22,h20,hm0]
    have c181 := cut 5 ![true,false,true,false,true,false,false] (by decide)
      (by simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; change x 0 + (0 + (x 2 + (0 + (x 4 + (0 + (0 + 0)))))) ≤ 1/2; linarith only [ca181])
      (by simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; change 1/2 ≤ (x 0 + (0 + (x 2 + (0 + (x 4 + (0 + (0 + 0))))))) + x 5; linarith only [cb181])
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at c181
    change 0 ≤ ((x 0 * 0 + (x 0 - x 0) * (x 1 - 0)) + ((0 * x 2 + (x 1 - 0) * (x 2 - x 2)) + ((x 2 * 0 + (x 2 - x 2) * (x 3 - 0)) + ((0 * x 4 + (x 3 - 0) * (x 4 - x 4)) + ((x 4 * (1/2 - (x 0 + (0 + (x 2 + (0 + (x 4 + (0 + (0 + 0)))))))) + (x 4 - x 4) * (x 5 - (1/2 - (x 0 + (0 + (x 2 + (0 + (x 4 + (0 + (0 + 0)))))))))) + (((1/2 - (x 0 + (0 + (x 2 + (0 + (x 4 + (0 + (0 + 0)))))))) * 0 + (x 5 - (1/2 - (x 0 + (0 + (x 2 + (0 + (x 4 + (0 + (0 + 0))))))))) * (x 6 - 0)) + ((0 * x 0 + (x 6 - 0) * (x 0 - x 0)) + 0))))))) - 29/100 * (x 0 * x 1 + (x 1 * x 2 + (x 2 * x 3 + (x 3 * x 4 + (x 4 * x 5 + (x 5 * x 6 + (x 6 * x 0 + 0))))))) at c181
    have ca213 : (x 1 + x 3 + x 5 : ℚ) ≤ 1/2 := by linarith only [h22,h15,hm0]
    have cb213 : (1/2 : ℚ) ≤ (x 1 + x 3 + x 5) + x 6 := by linarith only [h22,hm0]
    have c213 := cut 6 ![false,true,false,true,false,true,false] (by decide)
      (by simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; change 0 + (x 1 + (0 + (x 3 + (0 + (x 5 + (0 + 0)))))) ≤ 1/2; linarith only [ca213])
      (by simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; change 1/2 ≤ (0 + (x 1 + (0 + (x 3 + (0 + (x 5 + (0 + 0))))))) + x 6; linarith only [cb213])
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at c213
    change 0 ≤ ((0 * x 1 + (x 0 - 0) * (x 1 - x 1)) + ((x 1 * 0 + (x 1 - x 1) * (x 2 - 0)) + ((0 * x 3 + (x 2 - 0) * (x 3 - x 3)) + ((x 3 * 0 + (x 3 - x 3) * (x 4 - 0)) + ((0 * x 5 + (x 4 - 0) * (x 5 - x 5)) + ((x 5 * (1/2 - (0 + (x 1 + (0 + (x 3 + (0 + (x 5 + (0 + 0)))))))) + (x 5 - x 5) * (x 6 - (1/2 - (0 + (x 1 + (0 + (x 3 + (0 + (x 5 + (0 + 0)))))))))) + (((1/2 - (0 + (x 1 + (0 + (x 3 + (0 + (x 5 + (0 + 0)))))))) * 0 + (x 6 - (1/2 - (0 + (x 1 + (0 + (x 3 + (0 + (x 5 + (0 + 0))))))))) * (x 0 - 0)) + 0))))))) - 29/100 * (x 0 * x 1 + (x 1 * x 2 + (x 2 * x 3 + (x 3 * x 4 + (x 4 * x 5 + (x 5 * x 6 + (x 6 * x 0 + 0))))))) at c213
    have impossible : (0 : ℚ) ≤ -(1425521972911372109053705915933/1425535510835876401623255622280 : ℚ) := by
      linear_combination (21992/9925 : ℚ)*(mul_nonneg h1 h1) + (25088/1985 : ℚ)*(mul_nonneg h1 h17) + (68032/9925 : ℚ)*(mul_nonneg h3 h3)
        + (9608/1985 : ℚ)*(mul_nonneg h3 h18) + (17856/1985 : ℚ)*(mul_nonneg h4 h16) + (21992/9925 : ℚ)*(mul_nonneg h5 h5)
        + (132352/9925 : ℚ)*(mul_nonneg h5 h16) + (21992/9925 : ℚ)*(mul_nonneg h6 h7) + (284/9925 : ℚ)*(mul_nonneg h6 h19)
        + (87568/9925 : ℚ)*(mul_nonneg h6 h22) + (25088/1985 : ℚ)*(mul_nonneg h7 h7) + (6320/397 : ℚ)*(mul_nonneg h7 h17)
        + (18976/1985 : ℚ)*(mul_nonneg h7 h19) + (24928/1985 : ℚ)*(mul_nonneg h7 h22) + (5684/9925 : ℚ)*(mul_nonneg h9 h16)
        + (4/5 : ℚ)*(mul_nonneg h9 h19) + (1708/1985 : ℚ)*(mul_nonneg h14 h16) + (112188/9925 : ℚ)*(mul_nonneg h15 h19)
        + (6112/1985 : ℚ)*(mul_nonneg h18 h18) + (4884/1985 : ℚ)*(mul_nonneg h19 h23) + (854/1985 : ℚ)*(mul_nonneg h22 h23)
        + (1/6352 : ℚ)*(mul_nonneg h18 h24) + (1/66203 : ℚ)*(mul_nonneg h24 h24) + (2675/4998 : ℚ)*c21
        + (12464/1985 : ℚ)*c58 + (108100/7297 : ℚ)*c77 + (6112/1985 : ℚ)*c118
        + (182200/48779 : ℚ)*c139 + (2724000/95231 : ℚ)*c181 + (1038400/48023 : ℚ)*c213
        + (-4804/1985 : ℚ)*hm0 + (-18896/1985 : ℚ)*hm2 + (-49868/9925 : ℚ)*hm5
        + (-80428/9925 : ℚ)*hm6 + (6192/1985 : ℚ)*hm4 + (42328/9925 : ℚ)*hm7
        + (125389424/31554221689825 : ℚ)*h0 + (2539/144787511820 : ℚ)*h1 + (44702/706541620555 : ℚ)*h3
        + (12/945167675 : ℚ)*ub4 + (2503244/23249450626225 : ℚ)*ub5 + (215183/9447896079300 : ℚ)*h6
        + (208/26282591 : ℚ)*(mul_le_one₀ ub0 h0 ub0) + (114480117165651118807/1614959492963925050552757000 : ℚ)*(mul_le_one₀ ub0 h1 ub1) + (16/476628275 : ℚ)*(mul_le_one₀ ub0 h3 ub3)
        + (24/945167675 : ℚ)*(mul_nonneg h0 h4) + (16/476628275 : ℚ)*(mul_le_one₀ ub0 h5 ub5) + (188043972156783416147/1614959492963925050552757000 : ℚ)*(mul_le_one₀ ub0 h6 ub6)
        + (4/72422725 : ℚ)*(mul_le_one₀ ub1 h1 ub1) + (60267320227779984727/1614959492963925050552757000 : ℚ)*(mul_le_one₀ ub1 h2 ub2) + (89404/706541620555 : ℚ)*(mul_le_one₀ ub1 h3 ub3)
        + (2539/72393755910 : ℚ)*(mul_le_one₀ ub1 h4 ub4) + (5006488/23249450626225 : ℚ)*(mul_nonneg h1 h5) + (2539/72393755910 : ℚ)*(mul_le_one₀ ub1 h6 ub6)
        + (3627322743286909427/1614959492963925050552757000 : ℚ)*(mul_le_one₀ ub2 h3 ub3) + (24/945167675 : ℚ)*(mul_nonneg h2 h4) + (215183/4723948039650 : ℚ)*(mul_le_one₀ ub2 h6 ub6)
        + (88/484131575 : ℚ)*(mul_le_one₀ ub3 h3 ub3) + (3627322743286909427/1614959492963925050552757000 : ℚ)*(mul_le_one₀ ub3 h4 ub4) + (5006488/23249450626225 : ℚ)*(mul_nonneg h3 h5)
        + (89404/706541620555 : ℚ)*(mul_le_one₀ ub3 h6 ub6) + (24/945167675 : ℚ)*(mul_nonneg h4 h4) + (200725590529580000173/1614959492963925050552757000 : ℚ)*(mul_nonneg h4 h5)
        + (215183/4723948039650 : ℚ)*(mul_le_one₀ ub4 h6 ub6) + (16/476628275 : ℚ)*(mul_nonneg h5 h5) + (159718022395032655213/1614959492963925050552757000 : ℚ)*(mul_nonneg h5 h6)
        + (1/49605150 : ℚ)*(mul_le_one₀ ub6 h6 ub6)
    norm_num at impossible
  · have h24 : 0 ≤ -((256 : ℚ)) + 1024 * x 0 := by push Not at hs24; linarith only [hs24]
    have ca58 : (x 0 + x 3 + x 5 : ℚ) ≤ 1/2 := by linarith only [h22,h17,hm0]
    have cb58 : (1/2 : ℚ) ≤ (x 0 + x 3 + x 5) + x 1 := by linarith only [h22,h16,hm0]
    have c58 := cut 1 ![true,false,false,true,false,true,false] (by decide)
      (by simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; change x 0 + (0 + (0 + (x 3 + (0 + (x 5 + (0 + 0)))))) ≤ 1/2; linarith only [ca58])
      (by simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; change 1/2 ≤ (x 0 + (0 + (0 + (x 3 + (0 + (x 5 + (0 + 0))))))) + x 1; linarith only [cb58])
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at c58
    change 0 ≤ ((x 0 * (1/2 - (x 0 + (0 + (0 + (x 3 + (0 + (x 5 + (0 + 0)))))))) + (x 0 - x 0) * (x 1 - (1/2 - (x 0 + (0 + (0 + (x 3 + (0 + (x 5 + (0 + 0)))))))))) + (((1/2 - (x 0 + (0 + (0 + (x 3 + (0 + (x 5 + (0 + 0)))))))) * 0 + (x 1 - (1/2 - (x 0 + (0 + (0 + (x 3 + (0 + (x 5 + (0 + 0))))))))) * (x 2 - 0)) + ((0 * x 3 + (x 2 - 0) * (x 3 - x 3)) + ((x 3 * 0 + (x 3 - x 3) * (x 4 - 0)) + ((0 * x 5 + (x 4 - 0) * (x 5 - x 5)) + ((x 5 * 0 + (x 5 - x 5) * (x 6 - 0)) + ((0 * x 0 + (x 6 - 0) * (x 0 - x 0)) + 0))))))) - 29/100 * (x 0 * x 1 + (x 1 * x 2 + (x 2 * x 3 + (x 3 * x 4 + (x 4 * x 5 + (x 5 * x 6 + (x 6 * x 0 + 0))))))) at c58
    have ca77 : (x 1 + x 4 + x 6 : ℚ) ≤ 1/2 := by linarith only [h22,h18,hm0]
    have cb77 : (1/2 : ℚ) ≤ (x 1 + x 4 + x 6) + x 2 := by linarith only [h22,h17,hm0]
    have c77 := cut 2 ![false,true,false,false,true,false,true] (by decide)
      (by simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; change 0 + (x 1 + (0 + (0 + (x 4 + (0 + (x 6 + 0)))))) ≤ 1/2; linarith only [ca77])
      (by simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; change 1/2 ≤ (0 + (x 1 + (0 + (0 + (x 4 + (0 + (x 6 + 0))))))) + x 2; linarith only [cb77])
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at c77
    change 0 ≤ ((0 * x 1 + (x 0 - 0) * (x 1 - x 1)) + ((x 1 * (1/2 - (0 + (x 1 + (0 + (0 + (x 4 + (0 + (x 6 + 0)))))))) + (x 1 - x 1) * (x 2 - (1/2 - (0 + (x 1 + (0 + (0 + (x 4 + (0 + (x 6 + 0)))))))))) + (((1/2 - (0 + (x 1 + (0 + (0 + (x 4 + (0 + (x 6 + 0)))))))) * 0 + (x 2 - (1/2 - (0 + (x 1 + (0 + (0 + (x 4 + (0 + (x 6 + 0))))))))) * (x 3 - 0)) + ((0 * x 4 + (x 3 - 0) * (x 4 - x 4)) + ((x 4 * 0 + (x 4 - x 4) * (x 5 - 0)) + ((0 * x 6 + (x 5 - 0) * (x 6 - x 6)) + ((x 6 * 0 + (x 6 - x 6) * (x 0 - 0)) + 0))))))) - 29/100 * (x 0 * x 1 + (x 1 * x 2 + (x 2 * x 3 + (x 3 * x 4 + (x 4 * x 5 + (x 5 * x 6 + (x 6 * x 0 + 0))))))) at c77
    have ca118 : (x 0 + x 2 + x 5 : ℚ) ≤ 1/2 := by linarith only [h22,h19,hm0]
    have cb118 : (1/2 : ℚ) ≤ (x 0 + x 2 + x 5) + x 3 := by linarith only [h22,h18,hm0]
    have c118 := cut 3 ![true,false,true,false,false,true,false] (by decide)
      (by simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; change x 0 + (0 + (x 2 + (0 + (0 + (x 5 + (0 + 0)))))) ≤ 1/2; linarith only [ca118])
      (by simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; change 1/2 ≤ (x 0 + (0 + (x 2 + (0 + (0 + (x 5 + (0 + 0))))))) + x 3; linarith only [cb118])
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at c118
    change 0 ≤ ((x 0 * 0 + (x 0 - x 0) * (x 1 - 0)) + ((0 * x 2 + (x 1 - 0) * (x 2 - x 2)) + ((x 2 * (1/2 - (x 0 + (0 + (x 2 + (0 + (0 + (x 5 + (0 + 0)))))))) + (x 2 - x 2) * (x 3 - (1/2 - (x 0 + (0 + (x 2 + (0 + (0 + (x 5 + (0 + 0)))))))))) + (((1/2 - (x 0 + (0 + (x 2 + (0 + (0 + (x 5 + (0 + 0)))))))) * 0 + (x 3 - (1/2 - (x 0 + (0 + (x 2 + (0 + (0 + (x 5 + (0 + 0))))))))) * (x 4 - 0)) + ((0 * x 5 + (x 4 - 0) * (x 5 - x 5)) + ((x 5 * 0 + (x 5 - x 5) * (x 6 - 0)) + ((0 * x 0 + (x 6 - 0) * (x 0 - x 0)) + 0))))))) - 29/100 * (x 0 * x 1 + (x 1 * x 2 + (x 2 * x 3 + (x 3 * x 4 + (x 4 * x 5 + (x 5 * x 6 + (x 6 * x 0 + 0))))))) at c118
    have ca139 : (x 1 + x 3 + x 6 : ℚ) ≤ 1/2 := by linarith only [h22,h20,hm0]
    have cb139 : (1/2 : ℚ) ≤ (x 1 + x 3 + x 6) + x 4 := by linarith only [h22,h19,hm0]
    have c139 := cut 4 ![false,true,false,true,false,false,true] (by decide)
      (by simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; change 0 + (x 1 + (0 + (x 3 + (0 + (0 + (x 6 + 0)))))) ≤ 1/2; linarith only [ca139])
      (by simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; change 1/2 ≤ (0 + (x 1 + (0 + (x 3 + (0 + (0 + (x 6 + 0))))))) + x 4; linarith only [cb139])
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at c139
    change 0 ≤ ((0 * x 1 + (x 0 - 0) * (x 1 - x 1)) + ((x 1 * 0 + (x 1 - x 1) * (x 2 - 0)) + ((0 * x 3 + (x 2 - 0) * (x 3 - x 3)) + ((x 3 * (1/2 - (0 + (x 1 + (0 + (x 3 + (0 + (0 + (x 6 + 0)))))))) + (x 3 - x 3) * (x 4 - (1/2 - (0 + (x 1 + (0 + (x 3 + (0 + (0 + (x 6 + 0)))))))))) + (((1/2 - (0 + (x 1 + (0 + (x 3 + (0 + (0 + (x 6 + 0)))))))) * 0 + (x 4 - (1/2 - (0 + (x 1 + (0 + (x 3 + (0 + (0 + (x 6 + 0))))))))) * (x 5 - 0)) + ((0 * x 6 + (x 5 - 0) * (x 6 - x 6)) + ((x 6 * 0 + (x 6 - x 6) * (x 0 - 0)) + 0))))))) - 29/100 * (x 0 * x 1 + (x 1 * x 2 + (x 2 * x 3 + (x 3 * x 4 + (x 4 * x 5 + (x 5 * x 6 + (x 6 * x 0 + 0))))))) at c139
    have ca181 : (x 0 + x 2 + x 4 : ℚ) ≤ 1/2 := by linarith only [h22,hm0]
    have cb181 : (1/2 : ℚ) ≤ (x 0 + x 2 + x 4) + x 5 := by linarith only [h22,h20,hm0]
    have c181 := cut 5 ![true,false,true,false,true,false,false] (by decide)
      (by simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; change x 0 + (0 + (x 2 + (0 + (x 4 + (0 + (0 + 0)))))) ≤ 1/2; linarith only [ca181])
      (by simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; change 1/2 ≤ (x 0 + (0 + (x 2 + (0 + (x 4 + (0 + (0 + 0))))))) + x 5; linarith only [cb181])
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at c181
    change 0 ≤ ((x 0 * 0 + (x 0 - x 0) * (x 1 - 0)) + ((0 * x 2 + (x 1 - 0) * (x 2 - x 2)) + ((x 2 * 0 + (x 2 - x 2) * (x 3 - 0)) + ((0 * x 4 + (x 3 - 0) * (x 4 - x 4)) + ((x 4 * (1/2 - (x 0 + (0 + (x 2 + (0 + (x 4 + (0 + (0 + 0)))))))) + (x 4 - x 4) * (x 5 - (1/2 - (x 0 + (0 + (x 2 + (0 + (x 4 + (0 + (0 + 0)))))))))) + (((1/2 - (x 0 + (0 + (x 2 + (0 + (x 4 + (0 + (0 + 0)))))))) * 0 + (x 5 - (1/2 - (x 0 + (0 + (x 2 + (0 + (x 4 + (0 + (0 + 0))))))))) * (x 6 - 0)) + ((0 * x 0 + (x 6 - 0) * (x 0 - x 0)) + 0))))))) - 29/100 * (x 0 * x 1 + (x 1 * x 2 + (x 2 * x 3 + (x 3 * x 4 + (x 4 * x 5 + (x 5 * x 6 + (x 6 * x 0 + 0))))))) at c181
    have ca213 : (x 1 + x 3 + x 5 : ℚ) ≤ 1/2 := by linarith only [h22,h15,hm0]
    have cb213 : (1/2 : ℚ) ≤ (x 1 + x 3 + x 5) + x 6 := by linarith only [h22,hm0]
    have c213 := cut 6 ![false,true,false,true,false,true,false] (by decide)
      (by simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; change 0 + (x 1 + (0 + (x 3 + (0 + (x 5 + (0 + 0)))))) ≤ 1/2; linarith only [ca213])
      (by simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; change 1/2 ≤ (0 + (x 1 + (0 + (x 3 + (0 + (x 5 + (0 + 0))))))) + x 6; linarith only [cb213])
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at c213
    change 0 ≤ ((0 * x 1 + (x 0 - 0) * (x 1 - x 1)) + ((x 1 * 0 + (x 1 - x 1) * (x 2 - 0)) + ((0 * x 3 + (x 2 - 0) * (x 3 - x 3)) + ((x 3 * 0 + (x 3 - x 3) * (x 4 - 0)) + ((0 * x 5 + (x 4 - 0) * (x 5 - x 5)) + ((x 5 * (1/2 - (0 + (x 1 + (0 + (x 3 + (0 + (x 5 + (0 + 0)))))))) + (x 5 - x 5) * (x 6 - (1/2 - (0 + (x 1 + (0 + (x 3 + (0 + (x 5 + (0 + 0)))))))))) + (((1/2 - (0 + (x 1 + (0 + (x 3 + (0 + (x 5 + (0 + 0)))))))) * 0 + (x 6 - (1/2 - (0 + (x 1 + (0 + (x 3 + (0 + (x 5 + (0 + 0))))))))) * (x 0 - 0)) + 0))))))) - 29/100 * (x 0 * x 1 + (x 1 * x 2 + (x 2 * x 3 + (x 3 * x 4 + (x 4 * x 5 + (x 5 * x 6 + (x 6 * x 0 + 0))))))) at c213
    have impossible : (0 : ℚ) ≤ -(30359926385267/30362425136550 : ℚ) := by
      linear_combination (104/45 : ℚ)*(mul_nonneg h1 h4) + (668/45 : ℚ)*(mul_nonneg h2 h2) + (65/9 : ℚ)*(mul_nonneg h3 h3)
        + (29/3 : ℚ)*(mul_nonneg h4 h4) + (28/15 : ℚ)*(mul_nonneg h4 h8) + (13/15 : ℚ)*(mul_nonneg h4 h16)
        + (364/45 : ℚ)*(mul_nonneg h5 h5) + (11/30 : ℚ)*(mul_nonneg h6 h13) + (16/45 : ℚ)*(mul_nonneg h6 h22)
        + (13/45 : ℚ)*(mul_nonneg h9 h17) + (13/6 : ℚ)*(mul_nonneg h12 h17) + (11/9 : ℚ)*(mul_nonneg h13 h15)
        + (13/10 : ℚ)*(mul_nonneg h13 h17) + (13/45 : ℚ)*(mul_nonneg h17 h17) + (13/9 : ℚ)*(mul_nonneg h19 h19)
        + (26/45 : ℚ)*(mul_nonneg h20 h20) + (529/180 : ℚ)*(mul_nonneg h22 h23) + (143/6683 : ℚ)*(mul_nonneg h0 h24)
        + (1/4608 : ℚ)*(mul_nonneg h10 h24) + (49/9216 : ℚ)*(mul_nonneg h23 h24) + (902/45 : ℚ)*c58
        + (22800/6071 : ℚ)*c77 + (668/45 : ℚ)*c118 + (26/3 : ℚ)*c139
        + (344/45 : ℚ)*c181 + (80600/4989 : ℚ)*c213 + (-227/90 : ℚ)*hm0
        + (-143/45 : ℚ)*hm2 + (-58/45 : ℚ)*hm6 + (13/15 : ℚ)*hm3
        + (26/45 : ℚ)*hm7 + (502/100024461 : ℚ)*ub0 + (1/546390 : ℚ)*ub1
        + (1/546390 : ℚ)*h3 + (1/149670 : ℚ)*h5 + (2/300735 : ℚ)*(mul_le_one₀ ub0 h0 ub0)
        + (13313/1262009125 : ℚ)*(mul_nonneg h0 h1) + (1/74835 : ℚ)*(mul_nonneg h0 h3) + (1/74835 : ℚ)*(mul_nonneg h0 h5)
        + (13313/1262009125 : ℚ)*(mul_nonneg h0 h6) + (1/273195 : ℚ)*(mul_nonneg h1 h1) + (31958/11358082125 : ℚ)*(mul_le_one₀ ub1 h2 ub2)
        + (1/273195 : ℚ)*(mul_le_one₀ ub1 h3 ub3) + (1/273195 : ℚ)*(mul_nonneg h1 h4) + (1/74835 : ℚ)*(mul_le_one₀ ub1 h5 ub5)
        + (1/273195 : ℚ)*(mul_nonneg h1 h6) + (24511/3786027375 : ℚ)*(mul_le_one₀ ub2 h3 ub3) + (24511/3786027375 : ℚ)*(mul_le_one₀ ub3 h4 ub4)
        + (1/74835 : ℚ)*(mul_le_one₀ ub3 h5 ub5) + (1/273195 : ℚ)*(mul_le_one₀ ub3 h6 ub6) + (31958/11358082125 : ℚ)*(mul_le_one₀ ub4 h5 ub5)
        + (1/74835 : ℚ)*(mul_le_one₀ ub5 h5 ub5) + (31958/11358082125 : ℚ)*(mul_le_one₀ ub5 h6 ub6)
    norm_num at impossible
