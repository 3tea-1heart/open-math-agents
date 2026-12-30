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

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  change x 0 + x 2 + x 4 ≤ 3/5 at hBand
  have h21 : 0 ≤ (21 : ℚ) - 25 * x 0 - 25 * x 2 - 25 * x 4 := by linarith only [hk]
  have h22 : 0 ≤ -((1 : ℚ)) + 2 * x 0 + 2 * x 2 + 2 * x 4 := by linarith only [hk2]
  have h23 : 0 ≤ (3 : ℚ) - 5 * x 0 - 5 * x 2 - 5 * x 4 := by linarith only [hBand]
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
  have cut10 (ha : x 3 + x 5 ≤ 1/2) (hb : x 1 + x 2 + x 4 + x 6 ≤ 1/2) : 0 ≤ -(50 * (x 1)) - 50 * (x 6) + 71 * (x 0 * x 1) + 71 * (x 0 * x 6) + 71 * (x 1 * x 2) + 100 * (x 1 * x 3) + 100 * (x 1 * x 5) - 29 * (x 2 * x 3) - 29 * (x 3 * x 4) + 100 * (x 3 * x 6) - 29 * (x 4 * x 5) + 71 * (x 5 * x 6) := by
    have c := cut 0 ![false,false,false,true,false,true,false] (by decide)
      (by simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; change 0 + (0 + (0 + (x 3 + (0 + (x 5 + (0 + 0)))))) ≤ 1/2; linarith only [ha])
      (by simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; change 1/2 ≤ (0 + (0 + (0 + (x 3 + (0 + (x 5 + (0 + 0))))))) + x 0; linarith only [hb,hm0])
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at c
    change 0 ≤ (((1/2 - (0 + (0 + (0 + (x 3 + (0 + (x 5 + (0 + 0)))))))) * 0 + (x 0 - (1/2 - (0 + (0 + (0 + (x 3 + (0 + (x 5 + (0 + 0))))))))) * (x 1 - 0)) + ((0 * 0 + (x 1 - 0) * (x 2 - 0)) + ((0 * x 3 + (x 2 - 0) * (x 3 - x 3)) + ((x 3 * 0 + (x 3 - x 3) * (x 4 - 0)) + ((0 * x 5 + (x 4 - 0) * (x 5 - x 5)) + ((x 5 * 0 + (x 5 - x 5) * (x 6 - 0)) + ((0 * (1/2 - (0 + (0 + (0 + (x 3 + (0 + (x 5 + (0 + 0)))))))) + (x 6 - 0) * (x 0 - (1/2 - (0 + (0 + (0 + (x 3 + (0 + (x 5 + (0 + 0)))))))))) + 0))))))) - 29/100 * (x 0 * x 1 + (x 1 * x 2 + (x 2 * x 3 + (x 3 * x 4 + (x 4 * x 5 + (x 5 * x 6 + (x 6 * x 0 + 0))))))) at c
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
  have cut84 (ha : x 0 + x 4 ≤ 1/2) (hb : x 1 + x 3 + x 5 + x 6 ≤ 1/2) : 0 ≤ -(50 * (x 1)) - 50 * (x 3) + 71 * (x 0 * x 1) + 100 * (x 0 * x 3) - 29 * (x 0 * x 6) + 71 * (x 1 * x 2) + 100 * (x 1 * x 4) + 71 * (x 2 * x 3) + 71 * (x 3 * x 4) - 29 * (x 4 * x 5) + 71 * (x 5 * x 6) := by
    have c := cut 2 ![true,false,false,false,true,false,false] (by decide)
      (by simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; change x 0 + (0 + (0 + (0 + (x 4 + (0 + (0 + 0)))))) ≤ 1/2; linarith only [ha])
      (by simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; change 1/2 ≤ (x 0 + (0 + (0 + (0 + (x 4 + (0 + (0 + 0))))))) + x 2; linarith only [hb,hm0])
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at c
    change 0 ≤ ((x 0 * 0 + (x 0 - x 0) * (x 1 - 0)) + ((0 * (1/2 - (x 0 + (0 + (0 + (0 + (x 4 + (0 + (0 + 0)))))))) + (x 1 - 0) * (x 2 - (1/2 - (x 0 + (0 + (0 + (0 + (x 4 + (0 + (0 + 0)))))))))) + (((1/2 - (x 0 + (0 + (0 + (0 + (x 4 + (0 + (0 + 0)))))))) * 0 + (x 2 - (1/2 - (x 0 + (0 + (0 + (0 + (x 4 + (0 + (0 + 0))))))))) * (x 3 - 0)) + ((0 * x 4 + (x 3 - 0) * (x 4 - x 4)) + ((x 4 * 0 + (x 4 - x 4) * (x 5 - 0)) + ((0 * 0 + (x 5 - 0) * (x 6 - 0)) + ((0 * x 0 + (x 6 - 0) * (x 0 - x 0)) + 0))))))) - 29/100 * (x 0 * x 1 + (x 1 * x 2 + (x 2 * x 3 + (x 3 * x 4 + (x 4 * x 5 + (x 5 * x 6 + (x 6 * x 0 + 0))))))) at c
    linear_combination (100 : ℚ) * c
  have cut114 (ha : x 0 + x 5 ≤ 1/2) (hb : x 1 + x 2 + x 4 + x 6 ≤ 1/2) : 0 ≤ -(50 * (x 2)) - 50 * (x 4) - 29 * (x 0 * x 1) + 100 * (x 0 * x 2) + 100 * (x 0 * x 4) - 29 * (x 0 * x 6) + 71 * (x 1 * x 2) + 71 * (x 2 * x 3) + 100 * (x 2 * x 5) + 71 * (x 3 * x 4) + 71 * (x 4 * x 5) - 29 * (x 5 * x 6) := by
    have c := cut 3 ![true,false,false,false,false,true,false] (by decide)
      (by simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; change x 0 + (0 + (0 + (0 + (0 + (x 5 + (0 + 0)))))) ≤ 1/2; linarith only [ha])
      (by simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; change 1/2 ≤ (x 0 + (0 + (0 + (0 + (0 + (x 5 + (0 + 0))))))) + x 3; linarith only [hb,hm0])
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at c
    change 0 ≤ ((x 0 * 0 + (x 0 - x 0) * (x 1 - 0)) + ((0 * 0 + (x 1 - 0) * (x 2 - 0)) + ((0 * (1/2 - (x 0 + (0 + (0 + (0 + (0 + (x 5 + (0 + 0)))))))) + (x 2 - 0) * (x 3 - (1/2 - (x 0 + (0 + (0 + (0 + (0 + (x 5 + (0 + 0)))))))))) + (((1/2 - (x 0 + (0 + (0 + (0 + (0 + (x 5 + (0 + 0)))))))) * 0 + (x 3 - (1/2 - (x 0 + (0 + (0 + (0 + (0 + (x 5 + (0 + 0))))))))) * (x 4 - 0)) + ((0 * x 5 + (x 4 - 0) * (x 5 - x 5)) + ((x 5 * 0 + (x 5 - x 5) * (x 6 - 0)) + ((0 * x 0 + (x 6 - 0) * (x 0 - x 0)) + 0))))))) - 29/100 * (x 0 * x 1 + (x 1 * x 2 + (x 2 * x 3 + (x 3 * x 4 + (x 4 * x 5 + (x 5 * x 6 + (x 6 * x 0 + 0))))))) at c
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
  have cut148 (ha : x 0 + x 2 ≤ 1/2) (hb : x 1 + x 3 + x 5 + x 6 ≤ 1/2) : 0 ≤ -(50 * (x 3)) - 50 * (x 5) - 29 * (x 0 * x 1) + 100 * (x 0 * x 3) + 100 * (x 0 * x 5) - 29 * (x 0 * x 6) - 29 * (x 1 * x 2) + 71 * (x 2 * x 3) + 100 * (x 2 * x 5) + 71 * (x 3 * x 4) + 71 * (x 4 * x 5) + 71 * (x 5 * x 6) := by
    have c := cut 4 ![true,false,true,false,false,false,false] (by decide)
      (by simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; change x 0 + (0 + (x 2 + (0 + (0 + (0 + (0 + 0)))))) ≤ 1/2; linarith only [ha])
      (by simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; change 1/2 ≤ (x 0 + (0 + (x 2 + (0 + (0 + (0 + (0 + 0))))))) + x 4; linarith only [hb,hm0])
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at c
    change 0 ≤ ((x 0 * 0 + (x 0 - x 0) * (x 1 - 0)) + ((0 * x 2 + (x 1 - 0) * (x 2 - x 2)) + ((x 2 * 0 + (x 2 - x 2) * (x 3 - 0)) + ((0 * (1/2 - (x 0 + (0 + (x 2 + (0 + (0 + (0 + (0 + 0)))))))) + (x 3 - 0) * (x 4 - (1/2 - (x 0 + (0 + (x 2 + (0 + (0 + (0 + (0 + 0)))))))))) + (((1/2 - (x 0 + (0 + (x 2 + (0 + (0 + (0 + (0 + 0)))))))) * 0 + (x 4 - (1/2 - (x 0 + (0 + (x 2 + (0 + (0 + (0 + (0 + 0))))))))) * (x 5 - 0)) + ((0 * 0 + (x 5 - 0) * (x 6 - 0)) + ((0 * x 0 + (x 6 - 0) * (x 0 - x 0)) + 0))))))) - 29/100 * (x 0 * x 1 + (x 1 * x 2 + (x 2 * x 3 + (x 3 * x 4 + (x 4 * x 5 + (x 5 * x 6 + (x 6 * x 0 + 0))))))) at c
    linear_combination (100 : ℚ) * c
  by_cases hs25 : 0 ≤ (1 : ℚ) - 2 * x 1 - 2 * x 2 - 2 * x 3 - 2 * x 5
  · have h25 : 0 ≤ (1 : ℚ) - 2 * x 1 - 2 * x 2 - 2 * x 3 - 2 * x 5 := by exact hs25
    by_cases hs26 : 0 ≤ (1 : ℚ) - 2 * x 0 - 2 * x 3 - 2 * x 5
    · have h26 : 0 ≤ (1 : ℚ) - 2 * x 0 - 2 * x 3 - 2 * x 5 := by exact hs26
      by_cases hs27 : 0 ≤ (1 : ℚ) - 2 * x 1 - 2 * x 4 - 2 * x 6
      · have h27 : 0 ≤ (1 : ℚ) - 2 * x 1 - 2 * x 4 - 2 * x 6 := by exact hs27
        have c77 := cut77 (by linarith only [h27,hm0]) (by linarith only [h26,hm0])
        have c148 := cut148 (by linarith only [h8,hm0]) (by linarith only [h22,hm0])
        have impossible : (0 : ℚ) ≤ -(1 : ℚ) := by
          linear_combination (2950965/850838 : ℚ)*(mul_nonneg h0 h23) + (44236400/425419 : ℚ)*(mul_nonneg h1 h1) + (4811225/425419 : ℚ)*(mul_nonneg h1 h19)
            + (695300/425419 : ℚ)*(mul_nonneg h1 h23) + (52581175/425419 : ℚ)*(mul_nonneg h3 h5) + (8809025/425419 : ℚ)*(mul_nonneg h3 h7)
            + (24095475/425419 : ℚ)*(mul_nonneg h3 h16) + (39257775/850838 : ℚ)*(mul_nonneg h3 h23) + (16456700/425419 : ℚ)*(mul_nonneg h5 h19)
            + (42686025/850838 : ℚ)*(mul_nonneg h5 h23) + (40791925/850838 : ℚ)*(mul_nonneg h6 h16) + (18241325/425419 : ℚ)*(mul_nonneg h7 h19)
            + (99352125/6806704 : ℚ)*(mul_nonneg h8 h8) + (76702325/3403352 : ℚ)*(mul_nonneg h8 h16) + (2107255/850838 : ℚ)*(mul_nonneg h10 h23)
            + (14914575/1701676 : ℚ)*(mul_nonneg h16 h23) + (1157149/850838 : ℚ)*(mul_nonneg h23 h24) + (307023375/3403352 : ℚ)*(mul_nonneg h1 h25)
            + (5931100/425419 : ℚ)*(mul_nonneg h2 h25) + (14495275/850838 : ℚ)*(mul_nonneg h5 h25) + (78927625/3403352 : ℚ)*(mul_nonneg h6 h25)
            + (51261925/3403352 : ℚ)*(mul_nonneg h7 h25) + (54770025/3403352 : ℚ)*(mul_nonneg h17 h25) + (40203675/6806704 : ℚ)*(mul_nonneg h24 h25)
            + (106933625/850838 : ℚ)*(mul_nonneg h1 h26) + (73943725/850838 : ℚ)*(mul_nonneg h3 h27) + (3667831/850838 : ℚ)*c77
            + (2937969/850838 : ℚ)*c148 + (18080975/1701676 : ℚ)*(sq_nonneg (x 0 + 2 * x 1 + x 2 - 3 * x 3 - x 4 - x 5 + x 6)) + (12739225/1701676 : ℚ)*(sq_nonneg (x 0 - x 1 - x 2 + 2 * x 3 - x 4 - 2 * x 5 + 2 * x 6))
            + (-28088525/850838 : ℚ)*hm0 + (-50612525/1701676 : ℚ)*hm1 + (-389290425/850838 : ℚ)*hm2
            + (-12545975/1701676 : ℚ)*hm7 + (17524650/425419 : ℚ)*hm3 + (67113925/425419 : ℚ)*hm4
        norm_num at impossible
      · have h27 : 0 ≤ -((1 : ℚ)) + 2 * x 1 + 2 * x 4 + 2 * x 6 := by push Not at hs27; linarith only [hs27]
        have c20 := cut20 (by linarith only [h10,hm0]) (by linarith only [h22,hm0])
        have c37 := cut37 (by linarith only [h12,hm0]) (by linarith only [h27,hm0])
        have c137 := cut137 (by linarith only [h14,hm0]) (by linarith only [h27,hm0])
        have c139 := cut139 (by linarith only [h22,hm0,h5]) (by linarith only [h27,hm0,h3])
        have c148 := cut148 (by linarith only [h8,hm0]) (by linarith only [h22,hm0])
        have impossible : (0 : ℚ) ≤ -(1 : ℚ) := by
          linear_combination (5551/842 : ℚ)*(mul_nonneg h0 h7) + (901/842 : ℚ)*(mul_nonneg h1 h2) + (14147/1684 : ℚ)*(mul_nonneg h1 h7)
            + (30223/3368 : ℚ)*(mul_nonneg h2 h12) + (10779/1684 : ℚ)*(mul_nonneg h2 h16) + (9340/421 : ℚ)*(mul_nonneg h3 h3)
            + (4905/842 : ℚ)*(mul_nonneg h3 h23) + (10280/421 : ℚ)*(mul_nonneg h5 h5) + (3965/842 : ℚ)*(mul_nonneg h5 h12)
            + (14147/1684 : ℚ)*(mul_nonneg h6 h7) + (1/4 : ℚ)*(mul_nonneg h7 h10) + (4083/3368 : ℚ)*(mul_nonneg h7 h11)
            + (3025/1684 : ℚ)*(mul_nonneg h7 h13) + (3/2 : ℚ)*(mul_nonneg h7 h24) + (1/2 : ℚ)*(mul_nonneg h16 h23)
            + (1/4 : ℚ)*(mul_nonneg h23 h25) + (3847/3368 : ℚ)*(mul_nonneg h2 h26) + (519/1684 : ℚ)*(mul_nonneg h17 h26)
            + (1/4 : ℚ)*(mul_nonneg h20 h26) + (18925/3368 : ℚ)*(mul_nonneg h3 h27) + (17397/6736 : ℚ)*(mul_nonneg h13 h27)
            + (4161/6736 : ℚ)*(mul_nonneg h24 h27) + (10779/168400 : ℚ)*c20 + (30223/168400 : ℚ)*c37
            + (19473/168400 : ℚ)*c137 + (981/4210 : ℚ)*c139 + (9577/33680 : ℚ)*c148
            + (4885/3368 : ℚ)*hm0 + (5/2 : ℚ)*hm3 + (1/2 : ℚ)*hm5
            + (21079/842 : ℚ)*hm6
        norm_num at impossible
    · have h26 : 0 ≤ -((1 : ℚ)) + 2 * x 0 + 2 * x 3 + 2 * x 5 := by push Not at hs26; linarith only [hs26]
      have c10 := cut10 (by linarith only [h11,hm0]) (by linarith only [h26,hm0])
      have c20 := cut20 (by linarith only [h10,hm0]) (by linarith only [h22,hm0])
      have c21 := cut21 (by linarith only [h26,hm0,h1]) (by linarith only [h22,hm0,h6])
      have c114 := cut114 (by linarith only [h13,hm0]) (by linarith only [h26,hm0])
      have c148 := cut148 (by linarith only [h8,hm0]) (by linarith only [h22,hm0])
      have impossible : (0 : ℚ) ≤ -(1 : ℚ) := by
        linear_combination (38479177/2471707 : ℚ)*(mul_nonneg h1 h8) + (120982087/2471707 : ℚ)*(mul_nonneg h1 h19) + (58934166/2471707 : ℚ)*(mul_nonneg h1 h23)
          + (68304865/2471707 : ℚ)*(mul_nonneg h2 h13) + (72615283/4943414 : ℚ)*(mul_nonneg h2 h19) + (26910229/2471707 : ℚ)*(mul_nonneg h3 h17)
          + (133418617/2471707 : ℚ)*(mul_nonneg h5 h8) + (49122144/2471707 : ℚ)*(mul_nonneg h5 h13) + (16022690/2471707 : ℚ)*(mul_nonneg h5 h19)
          + (216058960/2471707 : ℚ)*(mul_nonneg h6 h17) + (76832505/2471707 : ℚ)*(mul_nonneg h6 h19) + (67345442/2471707 : ℚ)*(mul_nonneg h6 h23)
          + (10021929/4943414 : ℚ)*(mul_nonneg h7 h19) + (67316164/2471707 : ℚ)*(mul_nonneg h7 h23) + (64686933/2471707 : ℚ)*(mul_nonneg h8 h13)
          + (67146462/2471707 : ℚ)*(mul_nonneg h13 h17) + (114356951/2471707 : ℚ)*(mul_nonneg h17 h18) + (758407/2471707 : ℚ)*(mul_nonneg h17 h24)
          + (3626251/148302420 : ℚ)*(mul_nonneg h19 h21) + (205737829/21186060 : ℚ)*(mul_nonneg h19 h23) + (8992791/2471707 : ℚ)*(mul_nonneg h6 h25)
          + (5179700/2471707 : ℚ)*(mul_nonneg h23 h25) + (20655959/61792675 : ℚ)*c10 + (248498911/123585350 : ℚ)*c20
          + (3306314/12358535 : ℚ)*c21 + (1009783/504430 : ℚ)*c114 + (6388598/61792675 : ℚ)*c148
          + (12171494/2471707 : ℚ)*(sq_nonneg (2 * x 0 + 2 * x 1 - 2 * x 2 - 2 * x 3 - x 4)) + (7286778/2471707 : ℚ)*(sq_nonneg (-(2 * x 0) + x 1 - x 3 + 2 * x 4 + 2 * x 5 - 2 * x 6)) + (-82697740/2471707 : ℚ)*hm0
          + (-36979168/2471707 : ℚ)*hm7 + (55972754/2471707 : ℚ)*hm2 + (214839927/2471707 : ℚ)*hm3
          + (29062525/2471707 : ℚ)*hm4 + (251363790/2471707 : ℚ)*hm5 + (49173058/2471707 : ℚ)*hm6
      norm_num at impossible
  · have h25 : 0 ≤ -((1 : ℚ)) + 2 * x 1 + 2 * x 2 + 2 * x 3 + 2 * x 5 := by push Not at hs25; linarith only [hs25]
    by_cases hs26 : 0 ≤ (1 : ℚ) - 2 * x 0 - 2 * x 3 - 2 * x 5
    · have h26 : 0 ≤ (1 : ℚ) - 2 * x 0 - 2 * x 3 - 2 * x 5 := by exact hs26
      by_cases hs27 : 0 ≤ (1 : ℚ) - 2 * x 0 - 2 * x 1 - 2 * x 3 - 2 * x 5
      · have h27 : 0 ≤ (1 : ℚ) - 2 * x 0 - 2 * x 1 - 2 * x 3 - 2 * x 5 := by exact hs27
        have c69 := cut69 (by linarith only [h12,hm0]) (by linarith only [h27,hm0])
        have c84 := cut84 (by linarith only [h25,hm0,h6]) (by linarith only [h22,hm0])
        have c148 := cut148 (by linarith only [h8,hm0]) (by linarith only [h22,hm0])
        have impossible : (0 : ℚ) ≤ -(1 : ℚ) := by
          linear_combination (90452/853 : ℚ)*(mul_nonneg h1 h23) + (71408/853 : ℚ)*(mul_nonneg h2 h19) + (127755/853 : ℚ)*(mul_nonneg h3 h8)
            + (13543/8530 : ℚ)*(mul_nonneg h3 h21) + (585349/8530 : ℚ)*(mul_nonneg h3 h23) + (112080/853 : ℚ)*(mul_nonneg h5 h16)
            + (708284/2559 : ℚ)*(mul_nonneg h7 h7) + (353728/853 : ℚ)*(mul_nonneg h7 h19) + (70580/2559 : ℚ)*(mul_nonneg h7 h23)
            + (7659/853 : ℚ)*(mul_nonneg h8 h8) + (88018/853 : ℚ)*(mul_nonneg h8 h16) + (8330/853 : ℚ)*(mul_nonneg h13 h23)
            + (4447/853 : ℚ)*(mul_nonneg h3 h25) + (166664/2559 : ℚ)*(mul_nonneg h7 h25) + (66754/853 : ℚ)*(mul_nonneg h16 h25)
            + (34048/853 : ℚ)*(mul_nonneg h19 h25) + (10350/853 : ℚ)*(mul_nonneg h23 h25) + (28848/853 : ℚ)*(mul_nonneg h25 h25)
            + (4447/853 : ℚ)*(mul_nonneg h3 h27) + (130196/2559 : ℚ)*(mul_nonneg h7 h27) + (10036/853 : ℚ)*(mul_nonneg h16 h27)
            + (51072/853 : ℚ)*(mul_nonneg h19 h27) + (57207/21325 : ℚ)*c69 + (125171/21325 : ℚ)*c84
            + (30222/21325 : ℚ)*c148 + (-31300/853 : ℚ)*hm0 + (-50508/853 : ℚ)*hm1
            + (115392/853 : ℚ)*hm2 + (42528/853 : ℚ)*hm3 + (115392/853 : ℚ)*hm4
            + (149440/853 : ℚ)*hm6
        norm_num at impossible
      · have h27 : 0 ≤ -((1 : ℚ)) + 2 * x 0 + 2 * x 1 + 2 * x 3 + 2 * x 5 := by push Not at hs27; linarith only [hs27]
        have c21 := cut21 (by linarith only [h27,hm0]) (by linarith only [h22,hm0,h6])
        have c58 := cut58 (by linarith only [h26,hm0]) (by linarith only [h27,hm0])
        have c84 := cut84 (by linarith only [h25,hm0,h6]) (by linarith only [h22,hm0])
        have c148 := cut148 (by linarith only [h8,hm0]) (by linarith only [h22,hm0])
        have impossible : (0 : ℚ) ≤ -(1 : ℚ) := by
          linear_combination (2096/23 : ℚ)*(mul_nonneg h3 h6) + (368/5 : ℚ)*(mul_nonneg h3 h23) + (74512/345 : ℚ)*(mul_nonneg h6 h7)
            + (27040/23 : ℚ)*(mul_nonneg h6 h19) + (7376/69 : ℚ)*(mul_nonneg h6 h23) + (10384/69 : ℚ)*(mul_nonneg h7 h7)
            + (368/5 : ℚ)*(mul_nonneg h7 h19) + (34688/345 : ℚ)*(mul_nonneg h7 h23) + (2845/23 : ℚ)*(mul_nonneg h8 h8)
            + (3552/115 : ℚ)*(mul_nonneg h18 h23) + (2596/69 : ℚ)*(mul_nonneg h1 h25) + (41858/345 : ℚ)*(mul_nonneg h8 h25)
            + (10536/115 : ℚ)*(mul_nonneg h13 h25) + (6248/115 : ℚ)*(mul_nonneg h19 h25) + (592/23 : ℚ)*(mul_nonneg h23 h25)
            + (641/115 : ℚ)*(mul_nonneg h25 h25) + (25544/115 : ℚ)*(mul_nonneg h7 h26) + (2522/345 : ℚ)*(mul_nonneg h25 h26)
            + (368/5 : ℚ)*(mul_nonneg h5 h27) + (12574/345 : ℚ)*(mul_nonneg h8 h27) + (25331/345 : ℚ)*(mul_nonneg h27 h27)
            + (5624/2875 : ℚ)*c21 + (6008/2875 : ℚ)*c58 + (22124/2875 : ℚ)*c84
            + (20644/2875 : ℚ)*c148 + (-178432/345 : ℚ)*hm1 + (-26224/69 : ℚ)*hm3
            + (-4736/115 : ℚ)*hm6 + (-22496/115 : ℚ)*hm7 + (14976/115 : ℚ)*hm0
            + (44992/115 : ℚ)*hm2 + (32976/115 : ℚ)*hm4 + (66656/115 : ℚ)*hm5
        norm_num at impossible
    · have h26 : 0 ≤ -((1 : ℚ)) + 2 * x 0 + 2 * x 3 + 2 * x 5 := by push Not at hs26; linarith only [hs26]
      have c10 := cut10 (by linarith only [h11,hm0]) (by linarith only [h26,hm0])
      have c20 := cut20 (by linarith only [h10,hm0]) (by linarith only [h22,hm0])
      have c21 := cut21 (by linarith only [h26,hm0,h1]) (by linarith only [h22,hm0,h6])
      have c114 := cut114 (by linarith only [h13,hm0]) (by linarith only [h26,hm0])
      have c148 := cut148 (by linarith only [h8,hm0]) (by linarith only [h22,hm0])
      have impossible : (0 : ℚ) ≤ -(1 : ℚ) := by
        linear_combination (148284/2377 : ℚ)*(mul_nonneg h1 h1) + (57352/7131 : ℚ)*(mul_nonneg h1 h7) + (304/2377 : ℚ)*(mul_nonneg h1 h23)
          + (7956/2377 : ℚ)*(mul_nonneg h5 h8) + (473984/7131 : ℚ)*(mul_nonneg h6 h6) + (213884/7131 : ℚ)*(mul_nonneg h6 h13)
          + (42568/7131 : ℚ)*(mul_nonneg h6 h17) + (518548/7131 : ℚ)*(mul_nonneg h6 h19) + (304/7131 : ℚ)*(mul_nonneg h7 h7)
          + (47648/2377 : ℚ)*(mul_nonneg h7 h23) + (185317/7131 : ℚ)*(mul_nonneg h8 h8) + (7956/2377 : ℚ)*(mul_nonneg h9 h19)
          + (3978/2377 : ℚ)*(mul_nonneg h13 h13) + (41504/7131 : ℚ)*(mul_nonneg h15 h19) + (49580/7131 : ℚ)*(mul_nonneg h17 h23)
          + (248204/7131 : ℚ)*(mul_nonneg h18 h19) + (15510/2377 : ℚ)*(mul_nonneg h3 h25) + (130625/7131 : ℚ)*(mul_nonneg h8 h25)
          + (19846/2377 : ℚ)*(mul_nonneg h13 h25) + (19857/2377 : ℚ)*(mul_nonneg h14 h25) + (7283/7131 : ℚ)*(mul_nonneg h25 h25)
          + (6968/2377 : ℚ)*(mul_nonneg h1 h26) + (124102/7131 : ℚ)*(mul_nonneg h5 h26) + (18891/2377 : ℚ)*(mul_nonneg h8 h26)
          + (61096/7131 : ℚ)*(mul_nonneg h17 h26) + (70213/178275 : ℚ)*c10 + (6697/7131 : ℚ)*c20
          + (118496/178275 : ℚ)*c21 + (48283/178275 : ℚ)*c114 + (177383/178275 : ℚ)*c148
          + (-152104/7131 : ℚ)*hm1 + (94742/7131 : ℚ)*hm0 + (235700/7131 : ℚ)*hm2
          + (508628/7131 : ℚ)*hm5 + (6232/7131 : ℚ)*hm6
      norm_num at impossible
