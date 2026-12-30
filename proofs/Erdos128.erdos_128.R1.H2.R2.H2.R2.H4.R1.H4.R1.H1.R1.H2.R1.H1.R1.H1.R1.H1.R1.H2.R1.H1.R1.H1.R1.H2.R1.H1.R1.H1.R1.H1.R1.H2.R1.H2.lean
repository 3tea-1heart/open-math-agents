import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1

/-!
For each branch, use products of nonnegative mass constraints together
with the energy bounds and the cost bounds forced by a failed cut.
All coefficients in the resulting contradictions are rational.
-/

open Finset
open scoped BigOperators

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro x
  dsimp only
  intro hp hMass ho _ hLo hHi hpair hmax hk hk2 hBand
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
  change 1/2 ≤ x 0 + x 2 + x 4 at hk2
  change 3/5 ≤ x 0 + x 2 + x 4 at hBand
  have h21 : 0 ≤ (21 : ℚ) - 25 * x 0 - 25 * x 2 - 25 * x 4 := by linarith only [hk]
  have h22 : 0 ≤ -((1 : ℚ)) + 2 * x 0 + 2 * x 2 + 2 * x 4 := by linarith only [hk2]
  have h23 : 0 ≤ -((3 : ℚ)) + 5 * x 0 + 5 * x 2 + 5 * x 4 := by linarith only [hBand]
  have h24 : 0 ≤ (1 : ℚ) := by norm_num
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
  have cut4 (ha : x 4 ≤ 1/2) (hb : x 1 + x 2 + x 3 + x 5 + x 6 ≤ 1/2) : 0 ≤ -(50 * (x 1)) - 50 * (x 6) + 71 * (x 0 * x 1) + 71 * (x 0 * x 6) + 71 * (x 1 * x 2) + 100 * (x 1 * x 4) + 71 * (x 2 * x 3) - 29 * (x 3 * x 4) - 29 * (x 4 * x 5) + 100 * (x 4 * x 6) + 71 * (x 5 * x 6) := by
    have c := cut 0 ![false,false,false,false,true,false,false] (by decide)
      (by simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; change 0 + (0 + (0 + (0 + (x 4 + (0 + (0 + 0)))))) ≤ 1/2; linarith only [ha])
      (by simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; change 1/2 ≤ (0 + (0 + (0 + (0 + (x 4 + (0 + (0 + 0))))))) + x 0; linarith only [hb,hm0])
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at c
    change 0 ≤ (((1/2 - (0 + (0 + (0 + (0 + (x 4 + (0 + (0 + 0)))))))) * 0 + (x 0 - (1/2 - (0 + (0 + (0 + (0 + (x 4 + (0 + (0 + 0))))))))) * (x 1 - 0)) + ((0 * 0 + (x 1 - 0) * (x 2 - 0)) + ((0 * 0 + (x 2 - 0) * (x 3 - 0)) + ((0 * x 4 + (x 3 - 0) * (x 4 - x 4)) + ((x 4 * 0 + (x 4 - x 4) * (x 5 - 0)) + ((0 * 0 + (x 5 - 0) * (x 6 - 0)) + ((0 * (1/2 - (0 + (0 + (0 + (0 + (x 4 + (0 + (0 + 0)))))))) + (x 6 - 0) * (x 0 - (1/2 - (0 + (0 + (0 + (0 + (x 4 + (0 + (0 + 0)))))))))) + 0))))))) - 29/100 * (x 0 * x 1 + (x 1 * x 2 + (x 2 * x 3 + (x 3 * x 4 + (x 4 * x 5 + (x 5 * x 6 + (x 6 * x 0 + 0))))))) at c
    linear_combination (100 : ℚ) * c
  have cut10 (ha : x 3 + x 5 ≤ 1/2) (hb : x 1 + x 2 + x 4 + x 6 ≤ 1/2) : 0 ≤ -(50 * (x 1)) - 50 * (x 6) + 71 * (x 0 * x 1) + 71 * (x 0 * x 6) + 71 * (x 1 * x 2) + 100 * (x 1 * x 3) + 100 * (x 1 * x 5) - 29 * (x 2 * x 3) - 29 * (x 3 * x 4) + 100 * (x 3 * x 6) - 29 * (x 4 * x 5) + 71 * (x 5 * x 6) := by
    have c := cut 0 ![false,false,false,true,false,true,false] (by decide)
      (by simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; change 0 + (0 + (0 + (x 3 + (0 + (x 5 + (0 + 0)))))) ≤ 1/2; linarith only [ha])
      (by simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; change 1/2 ≤ (0 + (0 + (0 + (x 3 + (0 + (x 5 + (0 + 0))))))) + x 0; linarith only [hb,hm0])
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at c
    change 0 ≤ (((1/2 - (0 + (0 + (0 + (x 3 + (0 + (x 5 + (0 + 0)))))))) * 0 + (x 0 - (1/2 - (0 + (0 + (0 + (x 3 + (0 + (x 5 + (0 + 0))))))))) * (x 1 - 0)) + ((0 * 0 + (x 1 - 0) * (x 2 - 0)) + ((0 * x 3 + (x 2 - 0) * (x 3 - x 3)) + ((x 3 * 0 + (x 3 - x 3) * (x 4 - 0)) + ((0 * x 5 + (x 4 - 0) * (x 5 - x 5)) + ((x 5 * 0 + (x 5 - x 5) * (x 6 - 0)) + ((0 * (1/2 - (0 + (0 + (0 + (x 3 + (0 + (x 5 + (0 + 0)))))))) + (x 6 - 0) * (x 0 - (1/2 - (0 + (0 + (0 + (x 3 + (0 + (x 5 + (0 + 0)))))))))) + 0))))))) - 29/100 * (x 0 * x 1 + (x 1 * x 2 + (x 2 * x 3 + (x 3 * x 4 + (x 4 * x 5 + (x 5 * x 6 + (x 6 * x 0 + 0))))))) at c
    linear_combination (100 : ℚ) * c
  have cut11 (ha : x 3 + x 5 + x 6 ≤ 1/2) (hb : x 1 + x 2 + x 4 ≤ 1/2) : 0 ≤ -(50 * (x 1)) + 50 * (x 6) + 71 * (x 0 * x 1) - 29 * (x 0 * x 6) + 71 * (x 1 * x 2) + 100 * (x 1 * x 3) + 100 * (x 1 * x 5) + 100 * (x 1 * x 6) - 29 * (x 2 * x 3) - 29 * (x 3 * x 4) - 100 * (x 3 * x 6) - 29 * (x 4 * x 5) - 29 * (x 5 * x 6) - 100 * (x 6 * x 6) := by
    have c := cut 0 ![false,false,false,true,false,true,true] (by decide)
      (by simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; change 0 + (0 + (0 + (x 3 + (0 + (x 5 + (x 6 + 0)))))) ≤ 1/2; linarith only [ha])
      (by simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; change 1/2 ≤ (0 + (0 + (0 + (x 3 + (0 + (x 5 + (x 6 + 0))))))) + x 0; linarith only [hb,hm0])
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at c
    change 0 ≤ (((1/2 - (0 + (0 + (0 + (x 3 + (0 + (x 5 + (x 6 + 0)))))))) * 0 + (x 0 - (1/2 - (0 + (0 + (0 + (x 3 + (0 + (x 5 + (x 6 + 0))))))))) * (x 1 - 0)) + ((0 * 0 + (x 1 - 0) * (x 2 - 0)) + ((0 * x 3 + (x 2 - 0) * (x 3 - x 3)) + ((x 3 * 0 + (x 3 - x 3) * (x 4 - 0)) + ((0 * x 5 + (x 4 - 0) * (x 5 - x 5)) + ((x 5 * x 6 + (x 5 - x 5) * (x 6 - x 6)) + ((x 6 * (1/2 - (0 + (0 + (0 + (x 3 + (0 + (x 5 + (x 6 + 0)))))))) + (x 6 - x 6) * (x 0 - (1/2 - (0 + (0 + (0 + (x 3 + (0 + (x 5 + (x 6 + 0)))))))))) + 0))))))) - 29/100 * (x 0 * x 1 + (x 1 * x 2 + (x 2 * x 3 + (x 3 * x 4 + (x 4 * x 5 + (x 5 * x 6 + (x 6 * x 0 + 0))))))) at c
    linear_combination (100 : ℚ) * c
  have cut18 (ha : x 2 + x 5 ≤ 1/2) (hb : x 1 + x 3 + x 4 + x 6 ≤ 1/2) : 0 ≤ -(50 * (x 1)) - 50 * (x 6) + 71 * (x 0 * x 1) + 71 * (x 0 * x 6) + 71 * (x 1 * x 2) + 100 * (x 1 * x 5) - 29 * (x 2 * x 3) + 100 * (x 2 * x 6) + 71 * (x 3 * x 4) - 29 * (x 4 * x 5) + 71 * (x 5 * x 6) := by
    have c := cut 0 ![false,false,true,false,false,true,false] (by decide)
      (by simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; change 0 + (0 + (x 2 + (0 + (0 + (x 5 + (0 + 0)))))) ≤ 1/2; linarith only [ha])
      (by simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; change 1/2 ≤ (0 + (0 + (x 2 + (0 + (0 + (x 5 + (0 + 0))))))) + x 0; linarith only [hb,hm0])
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at c
    change 0 ≤ (((1/2 - (0 + (0 + (x 2 + (0 + (0 + (x 5 + (0 + 0)))))))) * 0 + (x 0 - (1/2 - (0 + (0 + (x 2 + (0 + (0 + (x 5 + (0 + 0))))))))) * (x 1 - 0)) + ((0 * x 2 + (x 1 - 0) * (x 2 - x 2)) + ((x 2 * 0 + (x 2 - x 2) * (x 3 - 0)) + ((0 * 0 + (x 3 - 0) * (x 4 - 0)) + ((0 * x 5 + (x 4 - 0) * (x 5 - x 5)) + ((x 5 * 0 + (x 5 - x 5) * (x 6 - 0)) + ((0 * (1/2 - (0 + (0 + (x 2 + (0 + (0 + (x 5 + (0 + 0)))))))) + (x 6 - 0) * (x 0 - (1/2 - (0 + (0 + (x 2 + (0 + (0 + (x 5 + (0 + 0)))))))))) + 0))))))) - 29/100 * (x 0 * x 1 + (x 1 * x 2 + (x 2 * x 3 + (x 3 * x 4 + (x 4 * x 5 + (x 5 * x 6 + (x 6 * x 0 + 0))))))) at c
    linear_combination (100 : ℚ) * c
  have cut20 (ha : x 2 + x 4 ≤ 1/2) (hb : x 1 + x 3 + x 5 + x 6 ≤ 1/2) : 0 ≤ -(50 * (x 1)) - 50 * (x 6) + 71 * (x 0 * x 1) + 71 * (x 0 * x 6) + 71 * (x 1 * x 2) + 100 * (x 1 * x 4) - 29 * (x 2 * x 3) + 100 * (x 2 * x 6) - 29 * (x 3 * x 4) - 29 * (x 4 * x 5) + 100 * (x 4 * x 6) + 71 * (x 5 * x 6) := by
    have c := cut 0 ![false,false,true,false,true,false,false] (by decide)
      (by simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; change 0 + (0 + (x 2 + (0 + (x 4 + (0 + (0 + 0)))))) ≤ 1/2; linarith only [ha])
      (by simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; change 1/2 ≤ (0 + (0 + (x 2 + (0 + (x 4 + (0 + (0 + 0))))))) + x 0; linarith only [hb,hm0])
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at c
    change 0 ≤ (((1/2 - (0 + (0 + (x 2 + (0 + (x 4 + (0 + (0 + 0)))))))) * 0 + (x 0 - (1/2 - (0 + (0 + (x 2 + (0 + (x 4 + (0 + (0 + 0))))))))) * (x 1 - 0)) + ((0 * x 2 + (x 1 - 0) * (x 2 - x 2)) + ((x 2 * 0 + (x 2 - x 2) * (x 3 - 0)) + ((0 * x 4 + (x 3 - 0) * (x 4 - x 4)) + ((x 4 * 0 + (x 4 - x 4) * (x 5 - 0)) + ((0 * 0 + (x 5 - 0) * (x 6 - 0)) + ((0 * (1/2 - (0 + (0 + (x 2 + (0 + (x 4 + (0 + (0 + 0)))))))) + (x 6 - 0) * (x 0 - (1/2 - (0 + (0 + (x 2 + (0 + (x 4 + (0 + (0 + 0)))))))))) + 0))))))) - 29/100 * (x 0 * x 1 + (x 1 * x 2 + (x 2 * x 3 + (x 3 * x 4 + (x 4 * x 5 + (x 5 * x 6 + (x 6 * x 0 + 0))))))) at c
    linear_combination (100 : ℚ) * c
  have cut21 (ha : x 2 + x 4 + x 6 ≤ 1/2) (hb : x 1 + x 3 + x 5 ≤ 1/2) : 0 ≤ -(50 * (x 1)) + 50 * (x 6) + 71 * (x 0 * x 1) - 29 * (x 0 * x 6) + 71 * (x 1 * x 2) + 100 * (x 1 * x 4) + 100 * (x 1 * x 6) - 29 * (x 2 * x 3) - 100 * (x 2 * x 6) - 29 * (x 3 * x 4) - 29 * (x 4 * x 5) - 100 * (x 4 * x 6) - 29 * (x 5 * x 6) - 100 * (x 6 * x 6) := by
    have c := cut 0 ![false,false,true,false,true,false,true] (by decide)
      (by simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; change 0 + (0 + (x 2 + (0 + (x 4 + (0 + (x 6 + 0)))))) ≤ 1/2; linarith only [ha])
      (by simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; change 1/2 ≤ (0 + (0 + (x 2 + (0 + (x 4 + (0 + (x 6 + 0))))))) + x 0; linarith only [hb,hm0])
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at c
    change 0 ≤ (((1/2 - (0 + (0 + (x 2 + (0 + (x 4 + (0 + (x 6 + 0)))))))) * 0 + (x 0 - (1/2 - (0 + (0 + (x 2 + (0 + (x 4 + (0 + (x 6 + 0))))))))) * (x 1 - 0)) + ((0 * x 2 + (x 1 - 0) * (x 2 - x 2)) + ((x 2 * 0 + (x 2 - x 2) * (x 3 - 0)) + ((0 * x 4 + (x 3 - 0) * (x 4 - x 4)) + ((x 4 * 0 + (x 4 - x 4) * (x 5 - 0)) + ((0 * x 6 + (x 5 - 0) * (x 6 - x 6)) + ((x 6 * (1/2 - (0 + (0 + (x 2 + (0 + (x 4 + (0 + (x 6 + 0)))))))) + (x 6 - x 6) * (x 0 - (1/2 - (0 + (0 + (x 2 + (0 + (x 4 + (0 + (x 6 + 0)))))))))) + 0))))))) - 29/100 * (x 0 * x 1 + (x 1 * x 2 + (x 2 * x 3 + (x 3 * x 4 + (x 4 * x 5 + (x 5 * x 6 + (x 6 * x 0 + 0))))))) at c
    linear_combination (100 : ℚ) * c
  have cut27 (ha : x 2 + x 3 + x 5 + x 6 ≤ 1/2) (hb : x 1 + x 4 ≤ 1/2) : 0 ≤ -(50 * (x 1)) + 50 * (x 6) + 71 * (x 0 * x 1) - 29 * (x 0 * x 6) + 71 * (x 1 * x 2) + 100 * (x 1 * x 3) + 100 * (x 1 * x 5) + 100 * (x 1 * x 6) + 71 * (x 2 * x 3) - 100 * (x 2 * x 6) - 29 * (x 3 * x 4) - 100 * (x 3 * x 6) - 29 * (x 4 * x 5) - 29 * (x 5 * x 6) - 100 * (x 6 * x 6) := by
    have c := cut 0 ![false,false,true,true,false,true,true] (by decide)
      (by simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; change 0 + (0 + (x 2 + (x 3 + (0 + (x 5 + (x 6 + 0)))))) ≤ 1/2; linarith only [ha])
      (by simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; change 1/2 ≤ (0 + (0 + (x 2 + (x 3 + (0 + (x 5 + (x 6 + 0))))))) + x 0; linarith only [hb,hm0])
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at c
    change 0 ≤ (((1/2 - (0 + (0 + (x 2 + (x 3 + (0 + (x 5 + (x 6 + 0)))))))) * 0 + (x 0 - (1/2 - (0 + (0 + (x 2 + (x 3 + (0 + (x 5 + (x 6 + 0))))))))) * (x 1 - 0)) + ((0 * x 2 + (x 1 - 0) * (x 2 - x 2)) + ((x 2 * x 3 + (x 2 - x 2) * (x 3 - x 3)) + ((x 3 * 0 + (x 3 - x 3) * (x 4 - 0)) + ((0 * x 5 + (x 4 - 0) * (x 5 - x 5)) + ((x 5 * x 6 + (x 5 - x 5) * (x 6 - x 6)) + ((x 6 * (1/2 - (0 + (0 + (x 2 + (x 3 + (0 + (x 5 + (x 6 + 0)))))))) + (x 6 - x 6) * (x 0 - (1/2 - (0 + (0 + (x 2 + (x 3 + (0 + (x 5 + (x 6 + 0)))))))))) + 0))))))) - 29/100 * (x 0 * x 1 + (x 1 * x 2 + (x 2 * x 3 + (x 3 * x 4 + (x 4 * x 5 + (x 5 * x 6 + (x 6 * x 0 + 0))))))) at c
    linear_combination (100 : ℚ) * c
  have cut37 (ha : x 4 + x 6 ≤ 1/2) (hb : x 0 + x 2 + x 3 + x 5 ≤ 1/2) : 0 ≤ -(50 * (x 0)) - 50 * (x 2) + 71 * (x 0 * x 1) + 100 * (x 0 * x 4) + 71 * (x 0 * x 6) + 71 * (x 1 * x 2) + 71 * (x 2 * x 3) + 100 * (x 2 * x 4) + 100 * (x 2 * x 6) - 29 * (x 3 * x 4) - 29 * (x 4 * x 5) - 29 * (x 5 * x 6) := by
    have c := cut 1 ![false,false,false,false,true,false,true] (by decide)
      (by simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; change 0 + (0 + (0 + (0 + (x 4 + (0 + (x 6 + 0)))))) ≤ 1/2; linarith only [ha])
      (by simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; change 1/2 ≤ (0 + (0 + (0 + (0 + (x 4 + (0 + (x 6 + 0))))))) + x 1; linarith only [hb,hm0])
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at c
    change 0 ≤ ((0 * (1/2 - (0 + (0 + (0 + (0 + (x 4 + (0 + (x 6 + 0)))))))) + (x 0 - 0) * (x 1 - (1/2 - (0 + (0 + (0 + (0 + (x 4 + (0 + (x 6 + 0)))))))))) + (((1/2 - (0 + (0 + (0 + (0 + (x 4 + (0 + (x 6 + 0)))))))) * 0 + (x 1 - (1/2 - (0 + (0 + (0 + (0 + (x 4 + (0 + (x 6 + 0))))))))) * (x 2 - 0)) + ((0 * 0 + (x 2 - 0) * (x 3 - 0)) + ((0 * x 4 + (x 3 - 0) * (x 4 - x 4)) + ((x 4 * 0 + (x 4 - x 4) * (x 5 - 0)) + ((0 * x 6 + (x 5 - 0) * (x 6 - x 6)) + ((x 6 * 0 + (x 6 - x 6) * (x 0 - 0)) + 0))))))) - 29/100 * (x 0 * x 1 + (x 1 * x 2 + (x 2 * x 3 + (x 3 * x 4 + (x 4 * x 5 + (x 5 * x 6 + (x 6 * x 0 + 0))))))) at c
    linear_combination (100 : ℚ) * c
  have cut58 (ha : x 0 + x 3 + x 5 ≤ 1/2) (hb : x 2 + x 4 + x 6 ≤ 1/2) : 0 ≤ 50 * (x 0) - 50 * (x 2) - 100 * (x 0 * x 0) - 29 * (x 0 * x 1) + 100 * (x 0 * x 2) - 100 * (x 0 * x 3) - 100 * (x 0 * x 5) - 29 * (x 0 * x 6) + 71 * (x 1 * x 2) + 71 * (x 2 * x 3) + 100 * (x 2 * x 5) - 29 * (x 3 * x 4) - 29 * (x 4 * x 5) - 29 * (x 5 * x 6) := by
    have c := cut 1 ![true,false,false,true,false,true,false] (by decide)
      (by simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; change x 0 + (0 + (0 + (x 3 + (0 + (x 5 + (0 + 0)))))) ≤ 1/2; linarith only [ha])
      (by simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; change 1/2 ≤ (x 0 + (0 + (0 + (x 3 + (0 + (x 5 + (0 + 0))))))) + x 1; linarith only [hb,hm0])
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at c
    change 0 ≤ ((x 0 * (1/2 - (x 0 + (0 + (0 + (x 3 + (0 + (x 5 + (0 + 0)))))))) + (x 0 - x 0) * (x 1 - (1/2 - (x 0 + (0 + (0 + (x 3 + (0 + (x 5 + (0 + 0)))))))))) + (((1/2 - (x 0 + (0 + (0 + (x 3 + (0 + (x 5 + (0 + 0)))))))) * 0 + (x 1 - (1/2 - (x 0 + (0 + (0 + (x 3 + (0 + (x 5 + (0 + 0))))))))) * (x 2 - 0)) + ((0 * x 3 + (x 2 - 0) * (x 3 - x 3)) + ((x 3 * 0 + (x 3 - x 3) * (x 4 - 0)) + ((0 * x 5 + (x 4 - 0) * (x 5 - x 5)) + ((x 5 * 0 + (x 5 - x 5) * (x 6 - 0)) + ((0 * x 0 + (x 6 - 0) * (x 0 - x 0)) + 0))))))) - 29/100 * (x 0 * x 1 + (x 1 * x 2 + (x 2 * x 3 + (x 3 * x 4 + (x 4 * x 5 + (x 5 * x 6 + (x 6 * x 0 + 0))))))) at c
    linear_combination (100 : ℚ) * c
  have cut69 (ha : x 4 + x 6 ≤ 1/2) (hb : x 0 + x 1 + x 3 + x 5 ≤ 1/2) : 0 ≤ -(50 * (x 1)) - 50 * (x 3) + 71 * (x 0 * x 1) - 29 * (x 0 * x 6) + 71 * (x 1 * x 2) + 100 * (x 1 * x 4) + 100 * (x 1 * x 6) + 71 * (x 2 * x 3) + 71 * (x 3 * x 4) + 100 * (x 3 * x 6) - 29 * (x 4 * x 5) - 29 * (x 5 * x 6) := by
    have c := cut 2 ![false,false,false,false,true,false,true] (by decide)
      (by simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; change 0 + (0 + (0 + (0 + (x 4 + (0 + (x 6 + 0)))))) ≤ 1/2; linarith only [ha])
      (by simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; change 1/2 ≤ (0 + (0 + (0 + (0 + (x 4 + (0 + (x 6 + 0))))))) + x 2; linarith only [hb,hm0])
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at c
    change 0 ≤ ((0 * 0 + (x 0 - 0) * (x 1 - 0)) + ((0 * (1/2 - (0 + (0 + (0 + (0 + (x 4 + (0 + (x 6 + 0)))))))) + (x 1 - 0) * (x 2 - (1/2 - (0 + (0 + (0 + (0 + (x 4 + (0 + (x 6 + 0)))))))))) + (((1/2 - (0 + (0 + (0 + (0 + (x 4 + (0 + (x 6 + 0)))))))) * 0 + (x 2 - (1/2 - (0 + (0 + (0 + (0 + (x 4 + (0 + (x 6 + 0))))))))) * (x 3 - 0)) + ((0 * x 4 + (x 3 - 0) * (x 4 - x 4)) + ((x 4 * 0 + (x 4 - x 4) * (x 5 - 0)) + ((0 * x 6 + (x 5 - 0) * (x 6 - x 6)) + ((x 6 * 0 + (x 6 - x 6) * (x 0 - 0)) + 0))))))) - 29/100 * (x 0 * x 1 + (x 1 * x 2 + (x 2 * x 3 + (x 3 * x 4 + (x 4 * x 5 + (x 5 * x 6 + (x 6 * x 0 + 0))))))) at c
    linear_combination (100 : ℚ) * c
  have cut77 (ha : x 1 + x 4 + x 6 ≤ 1/2) (hb : x 0 + x 3 + x 5 ≤ 1/2) : 0 ≤ 50 * (x 1) - 50 * (x 3) - 29 * (x 0 * x 1) - 29 * (x 0 * x 6) - 100 * (x 1 * x 1) - 29 * (x 1 * x 2) + 100 * (x 1 * x 3) - 100 * (x 1 * x 4) - 100 * (x 1 * x 6) + 71 * (x 2 * x 3) + 71 * (x 3 * x 4) + 100 * (x 3 * x 6) - 29 * (x 4 * x 5) - 29 * (x 5 * x 6) := by
    have c := cut 2 ![false,true,false,false,true,false,true] (by decide)
      (by simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; change 0 + (x 1 + (0 + (0 + (x 4 + (0 + (x 6 + 0)))))) ≤ 1/2; linarith only [ha])
      (by simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; change 1/2 ≤ (0 + (x 1 + (0 + (0 + (x 4 + (0 + (x 6 + 0))))))) + x 2; linarith only [hb,hm0])
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at c
    change 0 ≤ ((0 * x 1 + (x 0 - 0) * (x 1 - x 1)) + ((x 1 * (1/2 - (0 + (x 1 + (0 + (0 + (x 4 + (0 + (x 6 + 0)))))))) + (x 1 - x 1) * (x 2 - (1/2 - (0 + (x 1 + (0 + (0 + (x 4 + (0 + (x 6 + 0)))))))))) + (((1/2 - (0 + (x 1 + (0 + (0 + (x 4 + (0 + (x 6 + 0)))))))) * 0 + (x 2 - (1/2 - (0 + (x 1 + (0 + (0 + (x 4 + (0 + (x 6 + 0))))))))) * (x 3 - 0)) + ((0 * x 4 + (x 3 - 0) * (x 4 - x 4)) + ((x 4 * 0 + (x 4 - x 4) * (x 5 - 0)) + ((0 * x 6 + (x 5 - 0) * (x 6 - x 6)) + ((x 6 * 0 + (x 6 - x 6) * (x 0 - 0)) + 0))))))) - 29/100 * (x 0 * x 1 + (x 1 * x 2 + (x 2 * x 3 + (x 3 * x 4 + (x 4 * x 5 + (x 5 * x 6 + (x 6 * x 0 + 0))))))) at c
    linear_combination (100 : ℚ) * c
  have cut114 (ha : x 0 + x 5 ≤ 1/2) (hb : x 1 + x 2 + x 4 + x 6 ≤ 1/2) : 0 ≤ -(50 * (x 2)) - 50 * (x 4) - 29 * (x 0 * x 1) + 100 * (x 0 * x 2) + 100 * (x 0 * x 4) - 29 * (x 0 * x 6) + 71 * (x 1 * x 2) + 71 * (x 2 * x 3) + 100 * (x 2 * x 5) + 71 * (x 3 * x 4) + 71 * (x 4 * x 5) - 29 * (x 5 * x 6) := by
    have c := cut 3 ![true,false,false,false,false,true,false] (by decide)
      (by simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; change x 0 + (0 + (0 + (0 + (0 + (x 5 + (0 + 0)))))) ≤ 1/2; linarith only [ha])
      (by simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; change 1/2 ≤ (x 0 + (0 + (0 + (0 + (0 + (x 5 + (0 + 0))))))) + x 3; linarith only [hb,hm0])
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at c
    change 0 ≤ ((x 0 * 0 + (x 0 - x 0) * (x 1 - 0)) + ((0 * 0 + (x 1 - 0) * (x 2 - 0)) + ((0 * (1/2 - (x 0 + (0 + (0 + (0 + (0 + (x 5 + (0 + 0)))))))) + (x 2 - 0) * (x 3 - (1/2 - (x 0 + (0 + (0 + (0 + (0 + (x 5 + (0 + 0)))))))))) + (((1/2 - (x 0 + (0 + (0 + (0 + (0 + (x 5 + (0 + 0)))))))) * 0 + (x 3 - (1/2 - (x 0 + (0 + (0 + (0 + (0 + (x 5 + (0 + 0))))))))) * (x 4 - 0)) + ((0 * x 5 + (x 4 - 0) * (x 5 - x 5)) + ((x 5 * 0 + (x 5 - x 5) * (x 6 - 0)) + ((0 * x 0 + (x 6 - 0) * (x 0 - x 0)) + 0))))))) - 29/100 * (x 0 * x 1 + (x 1 * x 2 + (x 2 * x 3 + (x 3 * x 4 + (x 4 * x 5 + (x 5 * x 6 + (x 6 * x 0 + 0))))))) at c
    linear_combination (100 : ℚ) * c
  have cut118 (ha : x 0 + x 2 + x 5 ≤ 1/2) (hb : x 1 + x 4 + x 6 ≤ 1/2) : 0 ≤ 50 * (x 2) - 50 * (x 4) - 29 * (x 0 * x 1) - 100 * (x 0 * x 2) + 100 * (x 0 * x 4) - 29 * (x 0 * x 6) - 29 * (x 1 * x 2) - 100 * (x 2 * x 2) - 29 * (x 2 * x 3) + 100 * (x 2 * x 4) - 100 * (x 2 * x 5) + 71 * (x 3 * x 4) + 71 * (x 4 * x 5) - 29 * (x 5 * x 6) := by
    have c := cut 3 ![true,false,true,false,false,true,false] (by decide)
      (by simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; change x 0 + (0 + (x 2 + (0 + (0 + (x 5 + (0 + 0)))))) ≤ 1/2; linarith only [ha])
      (by simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; change 1/2 ≤ (x 0 + (0 + (x 2 + (0 + (0 + (x 5 + (0 + 0))))))) + x 3; linarith only [hb,hm0])
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at c
    change 0 ≤ ((x 0 * 0 + (x 0 - x 0) * (x 1 - 0)) + ((0 * x 2 + (x 1 - 0) * (x 2 - x 2)) + ((x 2 * (1/2 - (x 0 + (0 + (x 2 + (0 + (0 + (x 5 + (0 + 0)))))))) + (x 2 - x 2) * (x 3 - (1/2 - (x 0 + (0 + (x 2 + (0 + (0 + (x 5 + (0 + 0)))))))))) + (((1/2 - (x 0 + (0 + (x 2 + (0 + (0 + (x 5 + (0 + 0)))))))) * 0 + (x 3 - (1/2 - (x 0 + (0 + (x 2 + (0 + (0 + (x 5 + (0 + 0))))))))) * (x 4 - 0)) + ((0 * x 5 + (x 4 - 0) * (x 5 - x 5)) + ((x 5 * 0 + (x 5 - x 5) * (x 6 - 0)) + ((0 * x 0 + (x 6 - 0) * (x 0 - x 0)) + 0))))))) - 29/100 * (x 0 * x 1 + (x 1 * x 2 + (x 2 * x 3 + (x 3 * x 4 + (x 4 * x 5 + (x 5 * x 6 + (x 6 * x 0 + 0))))))) at c
    linear_combination (100 : ℚ) * c
  have cut137 (ha : x 1 + x 6 ≤ 1/2) (hb : x 0 + x 2 + x 3 + x 5 ≤ 1/2) : 0 ≤ -(50 * (x 3)) - 50 * (x 5) - 29 * (x 0 * x 1) - 29 * (x 0 * x 6) - 29 * (x 1 * x 2) + 100 * (x 1 * x 3) + 100 * (x 1 * x 5) + 71 * (x 2 * x 3) + 71 * (x 3 * x 4) + 100 * (x 3 * x 6) + 71 * (x 4 * x 5) + 71 * (x 5 * x 6) := by
    have c := cut 4 ![false,true,false,false,false,false,true] (by decide)
      (by simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; change 0 + (x 1 + (0 + (0 + (0 + (0 + (x 6 + 0)))))) ≤ 1/2; linarith only [ha])
      (by simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; change 1/2 ≤ (0 + (x 1 + (0 + (0 + (0 + (0 + (x 6 + 0))))))) + x 4; linarith only [hb,hm0])
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at c
    change 0 ≤ ((0 * x 1 + (x 0 - 0) * (x 1 - x 1)) + ((x 1 * 0 + (x 1 - x 1) * (x 2 - 0)) + ((0 * 0 + (x 2 - 0) * (x 3 - 0)) + ((0 * (1/2 - (0 + (x 1 + (0 + (0 + (0 + (0 + (x 6 + 0)))))))) + (x 3 - 0) * (x 4 - (1/2 - (0 + (x 1 + (0 + (0 + (0 + (0 + (x 6 + 0)))))))))) + (((1/2 - (0 + (x 1 + (0 + (0 + (0 + (0 + (x 6 + 0)))))))) * 0 + (x 4 - (1/2 - (0 + (x 1 + (0 + (0 + (0 + (0 + (x 6 + 0))))))))) * (x 5 - 0)) + ((0 * x 6 + (x 5 - 0) * (x 6 - x 6)) + ((x 6 * 0 + (x 6 - x 6) * (x 0 - 0)) + 0))))))) - 29/100 * (x 0 * x 1 + (x 1 * x 2 + (x 2 * x 3 + (x 3 * x 4 + (x 4 * x 5 + (x 5 * x 6 + (x 6 * x 0 + 0))))))) at c
    linear_combination (100 : ℚ) * c
  have cut139 (ha : x 1 + x 3 + x 6 ≤ 1/2) (hb : x 0 + x 2 + x 5 ≤ 1/2) : 0 ≤ 50 * (x 3) - 50 * (x 5) - 29 * (x 0 * x 1) - 29 * (x 0 * x 6) - 29 * (x 1 * x 2) - 100 * (x 1 * x 3) + 100 * (x 1 * x 5) - 29 * (x 2 * x 3) - 100 * (x 3 * x 3) - 29 * (x 3 * x 4) + 100 * (x 3 * x 5) - 100 * (x 3 * x 6) + 71 * (x 4 * x 5) + 71 * (x 5 * x 6) := by
    have c := cut 4 ![false,true,false,true,false,false,true] (by decide)
      (by simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; change 0 + (x 1 + (0 + (x 3 + (0 + (0 + (x 6 + 0)))))) ≤ 1/2; linarith only [ha])
      (by simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; change 1/2 ≤ (0 + (x 1 + (0 + (x 3 + (0 + (0 + (x 6 + 0))))))) + x 4; linarith only [hb,hm0])
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at c
    change 0 ≤ ((0 * x 1 + (x 0 - 0) * (x 1 - x 1)) + ((x 1 * 0 + (x 1 - x 1) * (x 2 - 0)) + ((0 * x 3 + (x 2 - 0) * (x 3 - x 3)) + ((x 3 * (1/2 - (0 + (x 1 + (0 + (x 3 + (0 + (0 + (x 6 + 0)))))))) + (x 3 - x 3) * (x 4 - (1/2 - (0 + (x 1 + (0 + (x 3 + (0 + (0 + (x 6 + 0)))))))))) + (((1/2 - (0 + (x 1 + (0 + (x 3 + (0 + (0 + (x 6 + 0)))))))) * 0 + (x 4 - (1/2 - (0 + (x 1 + (0 + (x 3 + (0 + (0 + (x 6 + 0))))))))) * (x 5 - 0)) + ((0 * x 6 + (x 5 - 0) * (x 6 - x 6)) + ((x 6 * 0 + (x 6 - x 6) * (x 0 - 0)) + 0))))))) - 29/100 * (x 0 * x 1 + (x 1 * x 2 + (x 2 * x 3 + (x 3 * x 4 + (x 4 * x 5 + (x 5 * x 6 + (x 6 * x 0 + 0))))))) at c
    linear_combination (100 : ℚ) * c
  have cut146 (ha : x 0 + x 3 ≤ 1/2) (hb : x 1 + x 2 + x 5 + x 6 ≤ 1/2) : 0 ≤ 50 * (x 3) - 50 * (x 5) - 29 * (x 0 * x 1) - 100 * (x 0 * x 3) + 100 * (x 0 * x 5) - 29 * (x 0 * x 6) + 71 * (x 1 * x 2) - 29 * (x 2 * x 3) - 100 * (x 3 * x 3) - 29 * (x 3 * x 4) + 100 * (x 3 * x 5) + 71 * (x 4 * x 5) + 71 * (x 5 * x 6) := by
    have c := cut 4 ![true,false,false,true,false,false,false] (by decide)
      (by simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; change x 0 + (0 + (0 + (x 3 + (0 + (0 + (0 + 0)))))) ≤ 1/2; linarith only [ha])
      (by simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; change 1/2 ≤ (x 0 + (0 + (0 + (x 3 + (0 + (0 + (0 + 0))))))) + x 4; linarith only [hb,hm0])
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at c
    change 0 ≤ ((x 0 * 0 + (x 0 - x 0) * (x 1 - 0)) + ((0 * 0 + (x 1 - 0) * (x 2 - 0)) + ((0 * x 3 + (x 2 - 0) * (x 3 - x 3)) + ((x 3 * (1/2 - (x 0 + (0 + (0 + (x 3 + (0 + (0 + (0 + 0)))))))) + (x 3 - x 3) * (x 4 - (1/2 - (x 0 + (0 + (0 + (x 3 + (0 + (0 + (0 + 0)))))))))) + (((1/2 - (x 0 + (0 + (0 + (x 3 + (0 + (0 + (0 + 0)))))))) * 0 + (x 4 - (1/2 - (x 0 + (0 + (0 + (x 3 + (0 + (0 + (0 + 0))))))))) * (x 5 - 0)) + ((0 * 0 + (x 5 - 0) * (x 6 - 0)) + ((0 * x 0 + (x 6 - 0) * (x 0 - x 0)) + 0))))))) - 29/100 * (x 0 * x 1 + (x 1 * x 2 + (x 2 * x 3 + (x 3 * x 4 + (x 4 * x 5 + (x 5 * x 6 + (x 6 * x 0 + 0))))))) at c
    linear_combination (100 : ℚ) * c
  have cut148 (ha : x 0 + x 2 ≤ 1/2) (hb : x 1 + x 3 + x 5 + x 6 ≤ 1/2) : 0 ≤ -(50 * (x 3)) - 50 * (x 5) - 29 * (x 0 * x 1) + 100 * (x 0 * x 3) + 100 * (x 0 * x 5) - 29 * (x 0 * x 6) - 29 * (x 1 * x 2) + 71 * (x 2 * x 3) + 100 * (x 2 * x 5) + 71 * (x 3 * x 4) + 71 * (x 4 * x 5) + 71 * (x 5 * x 6) := by
    have c := cut 4 ![true,false,true,false,false,false,false] (by decide)
      (by simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; change x 0 + (0 + (x 2 + (0 + (0 + (0 + (0 + 0)))))) ≤ 1/2; linarith only [ha])
      (by simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; change 1/2 ≤ (x 0 + (0 + (x 2 + (0 + (0 + (0 + (0 + 0))))))) + x 4; linarith only [hb,hm0])
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at c
    change 0 ≤ ((x 0 * 0 + (x 0 - x 0) * (x 1 - 0)) + ((0 * x 2 + (x 1 - 0) * (x 2 - x 2)) + ((x 2 * 0 + (x 2 - x 2) * (x 3 - 0)) + ((0 * (1/2 - (x 0 + (0 + (x 2 + (0 + (0 + (0 + (0 + 0)))))))) + (x 3 - 0) * (x 4 - (1/2 - (x 0 + (0 + (x 2 + (0 + (0 + (0 + (0 + 0)))))))))) + (((1/2 - (x 0 + (0 + (x 2 + (0 + (0 + (0 + (0 + 0)))))))) * 0 + (x 4 - (1/2 - (x 0 + (0 + (x 2 + (0 + (0 + (0 + (0 + 0))))))))) * (x 5 - 0)) + ((0 * 0 + (x 5 - 0) * (x 6 - 0)) + ((0 * x 0 + (x 6 - 0) * (x 0 - x 0)) + 0))))))) - 29/100 * (x 0 * x 1 + (x 1 * x 2 + (x 2 * x 3 + (x 3 * x 4 + (x 4 * x 5 + (x 5 * x 6 + (x 6 * x 0 + 0))))))) at c
    linear_combination (100 : ℚ) * c
  have cut150 (ha : x 0 + x 2 + x 3 ≤ 1/2) (hb : x 1 + x 5 + x 6 ≤ 1/2) : 0 ≤ 50 * (x 3) - 50 * (x 5) - 29 * (x 0 * x 1) - 100 * (x 0 * x 3) + 100 * (x 0 * x 5) - 29 * (x 0 * x 6) - 29 * (x 1 * x 2) - 29 * (x 2 * x 3) + 100 * (x 2 * x 5) - 100 * (x 3 * x 3) - 29 * (x 3 * x 4) + 100 * (x 3 * x 5) + 71 * (x 4 * x 5) + 71 * (x 5 * x 6) := by
    have c := cut 4 ![true,false,true,true,false,false,false] (by decide)
      (by simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; change x 0 + (0 + (x 2 + (x 3 + (0 + (0 + (0 + 0)))))) ≤ 1/2; linarith only [ha])
      (by simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; change 1/2 ≤ (x 0 + (0 + (x 2 + (x 3 + (0 + (0 + (0 + 0))))))) + x 4; linarith only [hb,hm0])
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at c
    change 0 ≤ ((x 0 * 0 + (x 0 - x 0) * (x 1 - 0)) + ((0 * x 2 + (x 1 - 0) * (x 2 - x 2)) + ((x 2 * x 3 + (x 2 - x 2) * (x 3 - x 3)) + ((x 3 * (1/2 - (x 0 + (0 + (x 2 + (x 3 + (0 + (0 + (0 + 0)))))))) + (x 3 - x 3) * (x 4 - (1/2 - (x 0 + (0 + (x 2 + (x 3 + (0 + (0 + (0 + 0)))))))))) + (((1/2 - (x 0 + (0 + (x 2 + (x 3 + (0 + (0 + (0 + 0)))))))) * 0 + (x 4 - (1/2 - (x 0 + (0 + (x 2 + (x 3 + (0 + (0 + (0 + 0))))))))) * (x 5 - 0)) + ((0 * 0 + (x 5 - 0) * (x 6 - 0)) + ((0 * x 0 + (x 6 - 0) * (x 0 - x 0)) + 0))))))) - 29/100 * (x 0 * x 1 + (x 1 * x 2 + (x 2 * x 3 + (x 3 * x 4 + (x 4 * x 5 + (x 5 * x 6 + (x 6 * x 0 + 0))))))) at c
    linear_combination (100 : ℚ) * c
  have cut178 (ha : x 0 + x 3 ≤ 1/2) (hb : x 1 + x 2 + x 4 + x 6 ≤ 1/2) : 0 ≤ -(50 * (x 4)) - 50 * (x 6) - 29 * (x 0 * x 1) + 100 * (x 0 * x 4) + 71 * (x 0 * x 6) + 71 * (x 1 * x 2) - 29 * (x 2 * x 3) + 71 * (x 3 * x 4) + 100 * (x 3 * x 6) + 71 * (x 4 * x 5) + 71 * (x 5 * x 6) := by
    have c := cut 5 ![true,false,false,true,false,false,false] (by decide)
      (by simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; change x 0 + (0 + (0 + (x 3 + (0 + (0 + (0 + 0)))))) ≤ 1/2; linarith only [ha])
      (by simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; change 1/2 ≤ (x 0 + (0 + (0 + (x 3 + (0 + (0 + (0 + 0))))))) + x 5; linarith only [hb,hm0])
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at c
    change 0 ≤ ((x 0 * 0 + (x 0 - x 0) * (x 1 - 0)) + ((0 * 0 + (x 1 - 0) * (x 2 - 0)) + ((0 * x 3 + (x 2 - 0) * (x 3 - x 3)) + ((x 3 * 0 + (x 3 - x 3) * (x 4 - 0)) + ((0 * (1/2 - (x 0 + (0 + (0 + (x 3 + (0 + (0 + (0 + 0)))))))) + (x 4 - 0) * (x 5 - (1/2 - (x 0 + (0 + (0 + (x 3 + (0 + (0 + (0 + 0)))))))))) + (((1/2 - (x 0 + (0 + (0 + (x 3 + (0 + (0 + (0 + 0)))))))) * 0 + (x 5 - (1/2 - (x 0 + (0 + (0 + (x 3 + (0 + (0 + (0 + 0))))))))) * (x 6 - 0)) + ((0 * x 0 + (x 6 - 0) * (x 0 - x 0)) + 0))))))) - 29/100 * (x 0 * x 1 + (x 1 * x 2 + (x 2 * x 3 + (x 3 * x 4 + (x 4 * x 5 + (x 5 * x 6 + (x 6 * x 0 + 0))))))) at c
    linear_combination (100 : ℚ) * c
  have cut180 (ha : x 0 + x 2 ≤ 1/2) (hb : x 1 + x 3 + x 4 + x 6 ≤ 1/2) : 0 ≤ -(50 * (x 4)) - 50 * (x 6) - 29 * (x 0 * x 1) + 100 * (x 0 * x 4) + 71 * (x 0 * x 6) - 29 * (x 1 * x 2) - 29 * (x 2 * x 3) + 100 * (x 2 * x 4) + 100 * (x 2 * x 6) + 71 * (x 3 * x 4) + 71 * (x 4 * x 5) + 71 * (x 5 * x 6) := by
    have c := cut 5 ![true,false,true,false,false,false,false] (by decide)
      (by simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; change x 0 + (0 + (x 2 + (0 + (0 + (0 + (0 + 0)))))) ≤ 1/2; linarith only [ha])
      (by simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; change 1/2 ≤ (x 0 + (0 + (x 2 + (0 + (0 + (0 + (0 + 0))))))) + x 5; linarith only [hb,hm0])
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at c
    change 0 ≤ ((x 0 * 0 + (x 0 - x 0) * (x 1 - 0)) + ((0 * x 2 + (x 1 - 0) * (x 2 - x 2)) + ((x 2 * 0 + (x 2 - x 2) * (x 3 - 0)) + ((0 * 0 + (x 3 - 0) * (x 4 - 0)) + ((0 * (1/2 - (x 0 + (0 + (x 2 + (0 + (0 + (0 + (0 + 0)))))))) + (x 4 - 0) * (x 5 - (1/2 - (x 0 + (0 + (x 2 + (0 + (0 + (0 + (0 + 0)))))))))) + (((1/2 - (x 0 + (0 + (x 2 + (0 + (0 + (0 + (0 + 0)))))))) * 0 + (x 5 - (1/2 - (x 0 + (0 + (x 2 + (0 + (0 + (0 + (0 + 0))))))))) * (x 6 - 0)) + ((0 * x 0 + (x 6 - 0) * (x 0 - x 0)) + 0))))))) - 29/100 * (x 0 * x 1 + (x 1 * x 2 + (x 2 * x 3 + (x 3 * x 4 + (x 4 * x 5 + (x 5 * x 6 + (x 6 * x 0 + 0))))))) at c
    linear_combination (100 : ℚ) * c
  have cut202 (ha : x 2 + x 4 ≤ 1/2) (hb : x 0 + x 1 + x 3 + x 5 ≤ 1/2) : 0 ≤ -(50 * (x 0)) - 50 * (x 5) + 71 * (x 0 * x 1) + 100 * (x 0 * x 2) + 100 * (x 0 * x 4) + 71 * (x 0 * x 6) - 29 * (x 1 * x 2) - 29 * (x 2 * x 3) + 100 * (x 2 * x 5) - 29 * (x 3 * x 4) + 71 * (x 4 * x 5) + 71 * (x 5 * x 6) := by
    have c := cut 6 ![false,false,true,false,true,false,false] (by decide)
      (by simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; change 0 + (0 + (x 2 + (0 + (x 4 + (0 + (0 + 0)))))) ≤ 1/2; linarith only [ha])
      (by simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; change 1/2 ≤ (0 + (0 + (x 2 + (0 + (x 4 + (0 + (0 + 0))))))) + x 6; linarith only [hb,hm0])
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at c
    change 0 ≤ ((0 * 0 + (x 0 - 0) * (x 1 - 0)) + ((0 * x 2 + (x 1 - 0) * (x 2 - x 2)) + ((x 2 * 0 + (x 2 - x 2) * (x 3 - 0)) + ((0 * x 4 + (x 3 - 0) * (x 4 - x 4)) + ((x 4 * 0 + (x 4 - x 4) * (x 5 - 0)) + ((0 * (1/2 - (0 + (0 + (x 2 + (0 + (x 4 + (0 + (0 + 0)))))))) + (x 5 - 0) * (x 6 - (1/2 - (0 + (0 + (x 2 + (0 + (x 4 + (0 + (0 + 0)))))))))) + (((1/2 - (0 + (0 + (x 2 + (0 + (x 4 + (0 + (0 + 0)))))))) * 0 + (x 6 - (1/2 - (0 + (0 + (x 2 + (0 + (x 4 + (0 + (0 + 0))))))))) * (x 0 - 0)) + 0))))))) - 29/100 * (x 0 * x 1 + (x 1 * x 2 + (x 2 * x 3 + (x 3 * x 4 + (x 4 * x 5 + (x 5 * x 6 + (x 6 * x 0 + 0))))))) at c
    linear_combination (100 : ℚ) * c
  by_cases hs25 : 0 ≤ (1 : ℚ) - 2 * x 2 - 2 * x 4 - 2 * x 6
  · have h25 : 0 ≤ (1 : ℚ) - 2 * x 2 - 2 * x 4 - 2 * x 6 := by exact hs25
    by_cases hs26 : 0 ≤ (1 : ℚ) - 2 * x 0 - 2 * x 3 - 2 * x 5
    · have h26 : 0 ≤ (1 : ℚ) - 2 * x 0 - 2 * x 3 - 2 * x 5 := by exact hs26
      by_cases hs27 : 0 ≤ (1 : ℚ) - 2 * x 1 - 2 * x 4 - 2 * x 6
      · have h27 : 0 ≤ (1 : ℚ) - 2 * x 1 - 2 * x 4 - 2 * x 6 := by exact hs27
        have c21 := cut21 (by linarith only [h25,hm0]) (by linarith only [h22,hm0,h6])
        have c58 := cut58 (by linarith only [h26,hm0]) (by linarith only [h25,hm0])
        have c77 := cut77 (by linarith only [h27,hm0]) (by linarith only [h26,hm0])
        have c148 := cut148 (by linarith only [h8,hm0]) (by linarith only [h22,hm0])
        have impossible : (0 : ℚ) ≤ -(1 : ℚ) := by
          linear_combination (1018692912175/1616241293 : ℚ)*(mul_nonneg h1 h6) + (508405384170/1616241293 : ℚ)*(mul_nonneg h1 h8) + (392803183650/1616241293 : ℚ)*(mul_nonneg h3 h5)
            + (2605139645360/1616241293 : ℚ)*(mul_nonneg h5 h6) + (632036521745/1616241293 : ℚ)*(mul_nonneg h5 h8) + (49166343470/1616241293 : ℚ)*(mul_nonneg h5 h13)
            + (319119158720/1616241293 : ℚ)*(mul_nonneg h5 h19) + (2185169302105/3232482586 : ℚ)*(mul_nonneg h6 h6) + (192071562015/1616241293 : ℚ)*(mul_nonneg h6 h23)
            + (285705871755/1616241293 : ℚ)*(mul_nonneg h7 h8) + (15150842750/1616241293 : ℚ)*(mul_nonneg h8 h9) + (30293650145/3232482586 : ℚ)*(mul_nonneg h8 h10)
            + (23838833710/1616241293 : ℚ)*(mul_nonneg h19 h21) + (4485101066/1616241293 : ℚ)*(mul_nonneg h21 h23) + (381892799085/1616241293 : ℚ)*(mul_nonneg h3 h25)
            + (46809296265/1616241293 : ℚ)*(mul_nonneg h8 h25) + (207411919225/1616241293 : ℚ)*(mul_nonneg h6 h26) + (20708012675/1616241293 : ℚ)*(mul_nonneg h8 h26)
            + (261182793160/1616241293 : ℚ)*(mul_nonneg h3 h27) + (102070147047/8081206465 : ℚ)*c21 + (23005591084/8081206465 : ℚ)*c58
            + (38452518958/1616241293 : ℚ)*c77 + (50659919729/8081206465 : ℚ)*c148 + (57137316380/1616241293 : ℚ)*(sq_nonneg (-(x 0) + 3 * x 1 - 2 * x 3 + x 5 - x 6))
            + (3390972440/1616241293 : ℚ)*(sq_nonneg (-((2 : ℚ)) - 3 * x 1 + 7 * x 2 - 11 * x 3 + 8 * x 4 - 5 * x 5 + 2 * x 6)) + (51489759580/1616241293 : ℚ)*(sq_nonneg (-(x 0) - 3 * x 1 + x 2 + 2 * x 3 + 2 * x 5)) + (164886303620/1616241293 : ℚ)*(sq_nonneg (x 0 - 3 * x 1 + 2 * x 3 + x 5))
            + (185802542305/3232482586 : ℚ)*(sq_nonneg (-(x 0) + x 1 - x 2 + 2 * x 3 + x 4 + 2 * x 5 - 2 * x 6)) + (4528935215/3232482586 : ℚ)*(sq_nonneg ((1 : ℚ) - 11 * x 0 - 3 * x 1 + x 2 + 9 * x 4 - 2 * x 5 + 7 * x 6)) + (-868913916500/1616241293 : ℚ)*hm1
            + (-1239831248000/1616241293 : ℚ)*hm2 + (-663263092480/1616241293 : ℚ)*hm5 + (-395553086370/1616241293 : ℚ)*hm7
            + (167301791735/1616241293 : ℚ)*hm0 + (1875966268170/1616241293 : ℚ)*hm4 + (475968078700/1616241293 : ℚ)*hm6
        norm_num at impossible
      · have h27 : 0 ≤ -((1 : ℚ)) + 2 * x 1 + 2 * x 4 + 2 * x 6 := by push Not at hs27; linarith only [hs27]
        have c37 := cut37 (by linarith only [h12,hm0]) (by linarith only [h27,hm0])
        have c137 := cut137 (by linarith only [h14,hm0]) (by linarith only [h27,hm0])
        have c139 := cut139 (by linarith only [h22,hm0,h5]) (by linarith only [h27,hm0,h3])
        have c148 := cut148 (by linarith only [h8,hm0]) (by linarith only [h22,hm0])
        have c150 := cut150 (by linarith only [h27,hm0,h5]) (by linarith only [h22,hm0,h3])
        have impossible : (0 : ℚ) ≤ -(1 : ℚ) := by
          linear_combination (5 : ℚ)*(mul_nonneg h2 h5) + (895/61 : ℚ)*(mul_nonneg h2 h7) + (15695/976 : ℚ)*(mul_nonneg h2 h12)
            + (1905/244 : ℚ)*(mul_nonneg h2 h23) + (45/2 : ℚ)*(mul_nonneg h3 h3) + (1905/244 : ℚ)*(mul_nonneg h3 h8)
            + (5485/244 : ℚ)*(mul_nonneg h3 h10) + (7629/610 : ℚ)*(mul_nonneg h5 h5) + (2667/1220 : ℚ)*(mul_nonneg h5 h9)
            + (18671/1220 : ℚ)*(mul_nonneg h5 h12) + (381/305 : ℚ)*(mul_nonneg h5 h21) + (210/61 : ℚ)*(mul_nonneg h6 h10)
            + (4265/488 : ℚ)*(mul_nonneg h7 h7) + (1905/122 : ℚ)*(mul_nonneg h7 h11) + (210/61 : ℚ)*(mul_nonneg h7 h12)
            + (1/8 : ℚ)*(mul_nonneg h21 h23) + (4725/976 : ℚ)*(mul_nonneg h2 h25) + (210/61 : ℚ)*(mul_nonneg h3 h25)
            + (210/61 : ℚ)*(mul_nonneg h1 h26) + (1905/244 : ℚ)*(mul_nonneg h2 h26) + (1675/488 : ℚ)*(mul_nonneg h26 h27)
            + (381/610 : ℚ)*c37 + (74321/244000 : ℚ)*c137 + (17163/244000 : ℚ)*c139
            + (2217/4000 : ℚ)*c148 + (30879/244000 : ℚ)*c150 + (-420/61 : ℚ)*hm1
            + (2515/244 : ℚ)*hm0 + (1675/122 : ℚ)*hm3 + (3429/1220 : ℚ)*hm4
            + (7629/610 : ℚ)*hm6
        norm_num at impossible
    · have h26 : 0 ≤ -((1 : ℚ)) + 2 * x 0 + 2 * x 3 + 2 * x 5 := by push Not at hs26; linarith only [hs26]
      by_cases hs27 : 0 ≤ (1 : ℚ) - 2 * x 1 - 2 * x 2 - 2 * x 3 - 2 * x 5 - 2 * x 6
      · have h27 : 0 ≤ (1 : ℚ) - 2 * x 1 - 2 * x 2 - 2 * x 3 - 2 * x 5 - 2 * x 6 := by exact hs27
        by_cases hs28 : 0 ≤ (1 : ℚ) - 2 * x 1 - 2 * x 3 - 2 * x 4 - 2 * x 6
        · have h28 : 0 ≤ (1 : ℚ) - 2 * x 1 - 2 * x 3 - 2 * x 4 - 2 * x 6 := by exact hs28
          by_cases hs29 : 0 ≤ (1 : ℚ) - 2 * x 1 - 2 * x 2 - 2 * x 4 - 2 * x 5 - 2 * x 6
          · have h29 : 0 ≤ (1 : ℚ) - 2 * x 1 - 2 * x 2 - 2 * x 4 - 2 * x 5 - 2 * x 6 := by exact hs29
            have c10 := cut10 (by linarith only [h11,hm0]) (by linarith only [h26,hm0])
            have c11 := cut11 (by linarith only [h22,hm0,h1]) (by linarith only [h26,hm0,h6])
            have c20 := cut20 (by linarith only [h10,hm0]) (by linarith only [h22,hm0])
            have c21 := cut21 (by linarith only [h25,hm0]) (by linarith only [h22,hm0,h6])
            have impossible : (0 : ℚ) ≤ -(1 : ℚ) := by
              linear_combination (451612352516/921907839 : ℚ)*(mul_nonneg h1 h1) + (739390055016/307302613 : ℚ)*(mul_nonneg h1 h8) + (111216550440/307302613 : ℚ)*(mul_nonneg h1 h13)
                + (10886581440/307302613 : ℚ)*(mul_nonneg h2 h6) + (189058687600/307302613 : ℚ)*(mul_nonneg h5 h8) + (792841967780/921907839 : ℚ)*(mul_nonneg h6 h6)
                + (216409374660/307302613 : ℚ)*(mul_nonneg h6 h8) + (455621658684/307302613 : ℚ)*(mul_nonneg h6 h13) + (58011677230/307302613 : ℚ)*(mul_nonneg h7 h8)
                + (42701445035/307302613 : ℚ)*(mul_nonneg h8 h10) + (29945994464/307302613 : ℚ)*(mul_nonneg h17 h21) + (306835226976/307302613 : ℚ)*(mul_nonneg h2 h27)
                + (6081442420/307302613 : ℚ)*(mul_nonneg h5 h27) + (12542111030/307302613 : ℚ)*(mul_nonneg h8 h27) + (60931558454/307302613 : ℚ)*(mul_nonneg h8 h28)
                + (26167992112/307302613 : ℚ)*(mul_nonneg h23 h28) + (21954409238/307302613 : ℚ)*(mul_nonneg h26 h28) + (279430524604/307302613 : ℚ)*(mul_nonneg h5 h29)
                + (14633530152/307302613 : ℚ)*(mul_nonneg h17 h29) + (59344165126/307302613 : ℚ)*(mul_nonneg h28 h29) + (3464500546681/46095391950 : ℚ)*c10
                + (574050363047/46095391950 : ℚ)*c11 + (1093128935029/46095391950 : ℚ)*c20 + (334917481643/46095391950 : ℚ)*c21
                + (3494111732/307302613 : ℚ)*(sq_nonneg (-((2 : ℚ)) + 5 * x 0 + 9 * x 1 - 7 * x 2 - 7 * x 3 + x 4 - 7 * x 5 + 3 * x 6)) + (2218807500/307302613 : ℚ)*(sq_nonneg (-((2 : ℚ)) + 2 * x 0 + x 1 - 4 * x 2 + 5 * x 3 + 7 * x 4 - 2 * x 5 - 12 * x 6)) + (40023546468/307302613 : ℚ)*(sq_nonneg (3 * x 1 - 2 * x 3 - 2 * x 4 - x 5 + 2 * x 6))
                + (70490982952/921907839 : ℚ)*(sq_nonneg (2 * x 1 - 3 * x 3 + 2 * x 6)) + (2199481240/307302613 : ℚ)*(sq_nonneg (-((1 : ℚ)) + 3 * x 0 + 4 * x 1 + 8 * x 2 + 2 * x 3 - 3 * x 4 - 12 * x 5 - 2 * x 6)) + (4921323848/307302613 : ℚ)*(sq_nonneg (-(3 * x 1) + x 2 - x 5 + 3 * x 6))
                + (-100419354852/307302613 : ℚ)*hm0 + (-818212633520/307302613 : ℚ)*hm3 + (-510114986256/307302613 : ℚ)*hm5
                + (1206839479088/307302613 : ℚ)*hm2 + (519229085104/307302613 : ℚ)*hm4 + (1661418124876/921907839 : ℚ)*hm7
            norm_num at impossible
          · have h29 : 0 ≤ -((1 : ℚ)) + 2 * x 1 + 2 * x 2 + 2 * x 4 + 2 * x 5 + 2 * x 6 := by push Not at hs29; linarith only [hs29]
            have c10 := cut10 (by linarith only [h11,hm0]) (by linarith only [h26,hm0])
            have c11 := cut11 (by linarith only [h22,hm0,h1]) (by linarith only [h26,hm0,h6])
            have c18 := cut18 (by linarith only [h27,h1,h3,h6,hm0]) (by linarith only [h28,hm0])
            have c20 := cut20 (by linarith only [h10,hm0]) (by linarith only [h22,hm0])
            have c21 := cut21 (by linarith only [h25,hm0]) (by linarith only [h22,hm0,h6])
            have c146 := cut146 (by linarith only [h29,hm0]) (by linarith only [h27,h3,hm0])
            have c148 := cut148 (by linarith only [h8,hm0]) (by linarith only [h22,hm0])
            have c178 := cut178 (by linarith only [h29,hm0]) (by linarith only [h26,hm0])
            have c180 := cut180 (by linarith only [h8,hm0]) (by linarith only [h28,hm0])
            have impossible : (0 : ℚ) ≤ -(1 : ℚ) := by
              linear_combination (1339501/11727 : ℚ)*(mul_nonneg h1 h8) + (34526402/691893 : ℚ)*(mul_nonneg h1 h13) + (1163704/3909 : ℚ)*(mul_nonneg h6 h6)
                + (113556961/691893 : ℚ)*(mul_nonneg h6 h13) + (181496/11727 : ℚ)*(mul_nonneg h6 h17) + (20954510/691893 : ℚ)*(mul_nonneg h7 h13)
                + (228032/11727 : ℚ)*(mul_nonneg h8 h17) + (5387950/691893 : ℚ)*(mul_nonneg h10 h13) + (28803055/1383786 : ℚ)*(mul_nonneg h11 h13)
                + (4442204/691893 : ℚ)*(mul_nonneg h13 h13) + (35972134/691893 : ℚ)*(mul_nonneg h13 h19) + (2410468/691893 : ℚ)*(mul_nonneg h19 h21)
                + (158834/230631 : ℚ)*(mul_nonneg h21 h27) + (218525/3909 : ℚ)*(mul_nonneg h1 h29) + (238036/1303 : ℚ)*(mul_nonneg h6 h29)
                + (1907395/23454 : ℚ)*(mul_nonneg h8 h29) + (21406225/691893 : ℚ)*(mul_nonneg h19 h29) + (94509541/1383786 : ℚ)*(mul_nonneg h27 h29)
                + (147875/23454 : ℚ)*(mul_nonneg h29 h29) + (119065/23454 : ℚ)*c10 + (413702/293175 : ℚ)*c11
                + (130288/58635 : ℚ)*c18 + (159691/293175 : ℚ)*c20 + (10084/19545 : ℚ)*c21
                + (272669/586350 : ℚ)*c146 + (202307/586350 : ℚ)*c148 + (1899701/586350 : ℚ)*c178
                + (409156/293175 : ℚ)*c180 + (206476/11727 : ℚ)*(sq_nonneg (-(x 0) - 3 * x 1 + 2 * x 2 + x 3 + x 5 - x 6)) + (22520/1303 : ℚ)*(sq_nonneg (x 0 + 2 * x 1 - 2 * x 2 - 2 * x 3 - 2 * x 5 + x 6))
                + (-5138378/11727 : ℚ)*hm3 + (-2349508/230631 : ℚ)*hm6 + (64230494/691893 : ℚ)*hm0
                + (7028806/76877 : ℚ)*hm2 + (157286/3909 : ℚ)*hm4 + (178009180/691893 : ℚ)*hm7
            norm_num at impossible
        · have h28 : 0 ≤ -((1 : ℚ)) + 2 * x 1 + 2 * x 3 + 2 * x 4 + 2 * x 6 := by push Not at hs28; linarith only [hs28]
          have c4 := cut4 (by linarith only [h10,h2,hm0]) (by linarith only [h27,hm0])
          have c10 := cut10 (by linarith only [h11,hm0]) (by linarith only [h26,hm0])
          have c21 := cut21 (by linarith only [h25,hm0]) (by linarith only [h22,hm0,h6])
          have c27 := cut27 (by linarith only [h27,h1,hm0]) (by linarith only [h26,hm0,h2,h6])
          have c118 := cut118 (by linarith only [h28,hm0]) (by linarith only [h26,hm0,h2])
          have c139 := cut139 (by linarith only [h22,hm0,h5]) (by linarith only [h28,hm0])
          have impossible : (0 : ℚ) ≤ -(1 : ℚ) := by
            linear_combination (2652150797/186705356 : ℚ)*(mul_nonneg h2 h23) + (49561814785/186705356 : ℚ)*(mul_nonneg h3 h5) + (26005555921/93352678 : ℚ)*(mul_nonneg h4 h5)
              + (1436231624/46676339 : ℚ)*(mul_nonneg h5 h8) + (27332044649/186705356 : ℚ)*(mul_nonneg h5 h19) + (4615679925/46676339 : ℚ)*(mul_nonneg h6 h8)
              + (124750274197/373410712 : ℚ)*(mul_nonneg h6 h13) + (18953279519/186705356 : ℚ)*(mul_nonneg h6 h17) + (2146737293/93352678 : ℚ)*(mul_nonneg h7 h17)
              + (854611391/186705356 : ℚ)*(mul_nonneg h17 h21) + (10663060119/373410712 : ℚ)*(mul_nonneg h17 h26) + (23297149617/373410712 : ℚ)*(mul_nonneg h2 h27)
              + (4885261963/46676339 : ℚ)*(mul_nonneg h5 h27) + (21147429492/46676339 : ℚ)*(mul_nonneg h1 h28) + (74725571115/373410712 : ℚ)*(mul_nonneg h2 h28)
              + (7728921401/186705356 : ℚ)*(mul_nonneg h5 h28) + (18701915907/373410712 : ℚ)*(mul_nonneg h6 h28) + (2322012612/46676339 : ℚ)*(mul_nonneg h7 h28)
              + (169368525761/37341071200 : ℚ)*c4 + (417377211323/37341071200 : ℚ)*c10 + (3275295461/1493642848 : ℚ)*c21
              + (37994404999/37341071200 : ℚ)*c27 + (1367594317/18670535600 : ℚ)*c118 + (65900956579/18670535600 : ℚ)*c139
              + (51358539/93352678 : ℚ)*(sq_nonneg (x 1 - x 2 + 2 * x 3 - 3 * x 4 + x 6)) + (3190781405/93352678 : ℚ)*(sq_nonneg (-(x 2) + x 3 + 2 * x 5 - 3 * x 6)) + (159107868/46676339 : ℚ)*(sq_nonneg ((2 : ℚ) + x 0 - 2 * x 1 + 6 * x 2 - 8 * x 3 - 7 * x 4 + 9 * x 5 + 3 * x 6))
              + (1309945057/93352678 : ℚ)*(sq_nonneg (3 * x 1 - 2 * x 3 - x 4)) + (1182385129/93352678 : ℚ)*(sq_nonneg (-((1 : ℚ)) + x 0 - 3 * x 1 + 2 * x 3 + x 4 - x 6)) + (49609733/2745667 : ℚ)*(sq_nonneg (x 0 + 3 * x 1 - x 2 - 2 * x 3 - x 4 + x 6))
              + (-2548600751/93352678 : ℚ)*hm0 + (-3767142211/186705356 : ℚ)*hm5 + (3187331787/93352678 : ℚ)*hm1
              + (123525489423/93352678 : ℚ)*hm2 + (1098129374/46676339 : ℚ)*hm4 + (27766417863/186705356 : ℚ)*hm7
          norm_num at impossible
      · have h27 : 0 ≤ -((1 : ℚ)) + 2 * x 1 + 2 * x 2 + 2 * x 3 + 2 * x 5 + 2 * x 6 := by push Not at hs27; linarith only [hs27]
        have c10 := cut10 (by linarith only [h11,hm0]) (by linarith only [h26,hm0])
        have c20 := cut20 (by linarith only [h10,hm0]) (by linarith only [h22,hm0])
        have c21 := cut21 (by linarith only [h25,hm0]) (by linarith only [h22,hm0,h6])
        have c114 := cut114 (by linarith only [h13,hm0]) (by linarith only [h26,hm0])
        have c148 := cut148 (by linarith only [h8,hm0]) (by linarith only [h22,hm0])
        have impossible : (0 : ℚ) ≤ -(1 : ℚ) := by
          linear_combination (1156398/25313 : ℚ)*(mul_nonneg h1 h8) + (49052/25313 : ℚ)*(mul_nonneg h3 h3) + (163402/25313 : ℚ)*(mul_nonneg h3 h13)
            + (240512/25313 : ℚ)*(mul_nonneg h3 h23) + (615084/25313 : ℚ)*(mul_nonneg h5 h19) + (1513636/25313 : ℚ)*(mul_nonneg h6 h6)
            + (451298/25313 : ℚ)*(mul_nonneg h6 h8) + (1427408/25313 : ℚ)*(mul_nonneg h6 h17) + (343624/25313 : ℚ)*(mul_nonneg h6 h19)
            + (72632/25313 : ℚ)*(mul_nonneg h8 h8) + (54590/25313 : ℚ)*(mul_nonneg h8 h10) + (412903/25313 : ℚ)*(mul_nonneg h8 h13)
            + (120497/25313 : ℚ)*(mul_nonneg h8 h24) + (209116/25313 : ℚ)*(mul_nonneg h13 h23) + (353000/25313 : ℚ)*(mul_nonneg h19 h23)
            + (383626/25313 : ℚ)*(mul_nonneg h19 h26) + (67672/25313 : ℚ)*(mul_nonneg h1 h27) + (444910/25313 : ℚ)*(mul_nonneg h7 h27)
            + (40625/25313 : ℚ)*(mul_nonneg h10 h27) + (540334/25313 : ℚ)*(mul_nonneg h13 h27) + (121348/25313 : ℚ)*(mul_nonneg h16 h27)
            + (635278/25313 : ℚ)*(mul_nonneg h19 h27) + (608343/632825 : ℚ)*c10 + (29523/37225 : ℚ)*c20
            + (31604/37225 : ℚ)*c21 + (388152/632825 : ℚ)*c114 + (184846/632825 : ℚ)*c148
            + (149020/25313 : ℚ)*(sq_nonneg (x 0 + 3 * x 1 - x 2 - x 3 - x 4 - 2 * x 5)) + (90208/25313 : ℚ)*(sq_nonneg (-(x 1) + x 2 - x 3 - 2 * x 5 + 3 * x 6)) + (-3857316/25313 : ℚ)*hm6
            + (-66260/25313 : ℚ)*hm7 + (522372/25313 : ℚ)*hm0 + (1566732/25313 : ℚ)*hm2
            + (34448/1489 : ℚ)*hm3 + (288280/25313 : ℚ)*hm4 + (1914020/25313 : ℚ)*hm5
        norm_num at impossible
  · have h25 : 0 ≤ -((1 : ℚ)) + 2 * x 2 + 2 * x 4 + 2 * x 6 := by push Not at hs25; linarith only [hs25]
    by_cases hs26 : 0 ≤ (1 : ℚ) - 2 * x 1 - 2 * x 4 - 2 * x 6
    · have h26 : 0 ≤ (1 : ℚ) - 2 * x 1 - 2 * x 4 - 2 * x 6 := by exact hs26
      have c20 := cut20 (by linarith only [h10,hm0]) (by linarith only [h22,hm0])
      have c69 := cut69 (by linarith only [h12,hm0]) (by linarith only [h25,hm0])
      have c77 := cut77 (by linarith only [h26,hm0]) (by linarith only [h25,hm0,h1])
      have c148 := cut148 (by linarith only [h8,hm0]) (by linarith only [h22,hm0])
      have c202 := cut202 (by linarith only [h10,hm0]) (by linarith only [h25,hm0])
      have impossible : (0 : ℚ) ≤ -(1 : ℚ) := by
        linear_combination (1060289/9468 : ℚ)*(mul_nonneg h0 h7) + (439027/9468 : ℚ)*(mul_nonneg h1 h1) + (1212191/4734 : ℚ)*(mul_nonneg h1 h6)
          + (95024/263 : ℚ)*(mul_nonneg h1 h8) + (883741/4734 : ℚ)*(mul_nonneg h3 h5) + (242371/1578 : ℚ)*(mul_nonneg h3 h7)
          + (1925641/9468 : ℚ)*(mul_nonneg h3 h10) + (300967/2104 : ℚ)*(mul_nonneg h3 h16) + (10014487/37872 : ℚ)*(mul_nonneg h5 h8)
          + (3703435/18936 : ℚ)*(mul_nonneg h5 h19) + (5197877/18936 : ℚ)*(mul_nonneg h6 h10) + (4 : ℚ)*(mul_nonneg h7 h19)
          + (27685/37872 : ℚ)*(mul_nonneg h8 h10) + (229747/18936 : ℚ)*(mul_nonneg h8 h12) + (393937/473400 : ℚ)*(mul_nonneg h8 h21)
          + (637469/105200 : ℚ)*(mul_nonneg h8 h24) + (267619/37872 : ℚ)*(mul_nonneg h16 h21) + (494851/37872 : ℚ)*(mul_nonneg h1 h25)
          + (1832585/75744 : ℚ)*(mul_nonneg h16 h25) + (4036033/757440 : ℚ)*c20 + (9941929/3787200 : ℚ)*c69
          + (13662817/946800 : ℚ)*c77 + (19155403/3787200 : ℚ)*c148 + (879607/757440 : ℚ)*c202
          + (1593793/18936 : ℚ)*(sq_nonneg (2 * x 1 - 3 * x 3 - x 5 + x 6)) + (248683/18936 : ℚ)*(sq_nonneg (x 0 - 3 * x 1 - x 2 + 2 * x 3 + x 4 + x 5)) + (78853/3156 : ℚ)*(sq_nonneg (3 * x 1 - x 3 - 2 * x 5))
          + (7857/1052 : ℚ)*(sq_nonneg (-(x 1) - 2 * x 3 - x 5 + 3 * x 6)) + (-236059/6312 : ℚ)*hm0 + (-376205/37872 : ℚ)*hm1
          + (-13434773/18936 : ℚ)*hm2 + (1091927/18936 : ℚ)*hm3 + (16377691/18936 : ℚ)*hm4
          + (172939/18936 : ℚ)*hm5 + (172939/18936 : ℚ)*hm6 + (1300223/12624 : ℚ)*hm7
      norm_num at impossible
    · have h26 : 0 ≤ -((1 : ℚ)) + 2 * x 1 + 2 * x 4 + 2 * x 6 := by push Not at hs26; linarith only [hs26]
      have c37 := cut37 (by linarith only [h12,hm0]) (by linarith only [h26,hm0])
      have c137 := cut137 (by linarith only [h14,hm0]) (by linarith only [h26,hm0])
      have c139 := cut139 (by linarith only [h22,hm0,h5]) (by linarith only [h26,hm0,h3])
      have c148 := cut148 (by linarith only [h8,hm0]) (by linarith only [h22,hm0])
      have c150 := cut150 (by linarith only [h26,hm0,h5]) (by linarith only [h22,hm0,h3])
      have c202 := cut202 (by linarith only [h10,hm0]) (by linarith only [h25,hm0])
      have impossible : (0 : ℚ) ≤ -(1 : ℚ) := by
        linear_combination (1246725/72866 : ℚ)*(mul_nonneg h1 h2) + (55750/36433 : ℚ)*(mul_nonneg h1 h7) + (1643675/291464 : ℚ)*(mul_nonneg h2 h2)
          + (548100/36433 : ℚ)*(mul_nonneg h2 h7) + (631725/36433 : ℚ)*(mul_nonneg h2 h12) + (1170905/145732 : ℚ)*(mul_nonneg h2 h23)
          + (1437950/36433 : ℚ)*(mul_nonneg h3 h3) + (3821575/145732 : ℚ)*(mul_nonneg h3 h10) + (438117/72866 : ℚ)*(mul_nonneg h5 h5)
          + (719491/145732 : ℚ)*(mul_nonneg h5 h9) + (2277783/145732 : ℚ)*(mul_nonneg h5 h12) + (48308/36433 : ℚ)*(mul_nonneg h5 h21)
          + (55750/36433 : ℚ)*(mul_nonneg h6 h7) + (3439125/291464 : ℚ)*(mul_nonneg h7 h7) + (603850/36433 : ℚ)*(mul_nonneg h7 h11)
          + (68295/72866 : ℚ)*(mul_nonneg h7 h24) + (1115/36433 : ℚ)*(mul_nonneg h9 h21) + (2230/36433 : ℚ)*(mul_nonneg h16 h21)
          + (27513/291464 : ℚ)*(mul_nonneg h21 h23) + (1629175/291464 : ℚ)*(mul_nonneg h13 h26) + (24469/36433 : ℚ)*c37
          + (3645929/14573200 : ℚ)*c137 + (1927637/14573200 : ℚ)*c139 + (8208963/14573200 : ℚ)*c148
          + (2105871/14573200 : ℚ)*c150 + (1745/72866 : ℚ)*c202 + (-55750/36433 : ℚ)*hm1
          + (1441855/145732 : ℚ)*hm0 + (1239200/36433 : ℚ)*hm3 + (429573/36433 : ℚ)*hm4
          + (438117/72866 : ℚ)*hm6
      norm_num at impossible
