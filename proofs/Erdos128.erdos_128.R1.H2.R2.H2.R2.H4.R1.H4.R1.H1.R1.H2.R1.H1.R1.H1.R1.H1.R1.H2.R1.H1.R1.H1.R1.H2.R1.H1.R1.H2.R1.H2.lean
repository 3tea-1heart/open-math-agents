import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1

/-!
For each branch, use products of nonnegative mass constraints together
with squares of linear expressions, the energy bounds, and the cost
bounds forced by feasible cuts. Each contradiction uses rational coefficients.
-/

open Finset
open scoped BigOperators

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro x
  dsimp only
  intro hp hMass ho _ hLo hHi hpair hmax hk 
  by_contra bad
  have cut (p : Fin 7) (a : Fin 7 → Bool) (ha : a p = false)
      (hl : (∑ i, if a i then x i else 0) ≤ 1/2)
      (hu : 1/2 ≤ (∑ i, if a i then x i else 0) + x p) :
      let v (i : Fin 7) := if i = p then 1/2 - (∑ j, if a j then x j else 0)
        else if a i then x i else 0
      0 ≤ (∑ i, (v i * v (i+1) + (x i-v i)*(x (i+1)-v (i+1)))) -
        6/25 * (∑ i, x i*x (i+1)) := by
    dsimp only
    apply sub_nonneg.mpr
    by_contra! cheap
    exact bad ⟨p,a,ha,hl,hu,cheap.le⟩
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at hMass hLo hHi
  change x 0 + (x 1 + (x 2 + (x 3 + (x 4 + (x 5 + (x 6 + 0)))))) = 1 at hMass
  change 17/200 ≤ x 0 * x 1 + (x 1 * x 2 + (x 2 * x 3 + (x 3 * x 4 + (x 4 * x 5 + (x 5 * x 6 + (x 6 * x 0 + 0)))))) at hLo
  change x 0 * x 1 + (x 1 * x 2 + (x 2 * x 3 + (x 3 * x 4 + (x 4 * x 5 + (x 5 * x 6 + (x 6 * x 0 + 0)))))) ≤ 1/10 at hHi
  have elo := sub_nonneg.mpr hLo
  have ehi := sub_nonneg.mpr hHi
  have h0 : 0 ≤ x 0 := by exact (hp 0).le
  have h1 : 0 ≤ x 1 := by exact (hp 1).le
  have h2 : 0 ≤ x 2 := by exact (hp 2).le
  have h3 : 0 ≤ x 3 := by exact (hp 3).le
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
  change x 0 + x 2 + x 4 ≤ 13/20 at hk
  have h21 : 0 ≤ (13 : ℚ) - 20 * x 0 - 20 * x 2 - 20 * x 4 := by linarith only [hk]
  have hm0 : -((1 : ℚ)) + x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6 = 0 := by linarith only [hMass]
  have hm1 : x 0 * (-((1 : ℚ)) + x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6) = 0 := by rw [hm0, mul_zero]
  have hm2 : x 1 * (-((1 : ℚ)) + x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6) = 0 := by rw [hm0, mul_zero]
  have hm3 : x 2 * (-((1 : ℚ)) + x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6) = 0 := by rw [hm0, mul_zero]
  have hm4 : x 3 * (-((1 : ℚ)) + x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6) = 0 := by rw [hm0, mul_zero]
  have hm5 : x 4 * (-((1 : ℚ)) + x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6) = 0 := by rw [hm0, mul_zero]
  have hm6 : x 5 * (-((1 : ℚ)) + x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6) = 0 := by rw [hm0, mul_zero]
  have hm7 : x 6 * (-((1 : ℚ)) + x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6) = 0 := by rw [hm0, mul_zero]
  have cut10 (ha : x 3 + x 5 ≤ 1/2) (hb : x 1 + x 2 + x 4 + x 6 ≤ 1/2) : 0 ≤ -(25 * (x 1)) - 25 * (x 6) + 38 * (x 0 * x 1) + 38 * (x 0 * x 6) + 38 * (x 1 * x 2) + 50 * (x 1 * x 3) + 50 * (x 1 * x 5) - 12 * (x 2 * x 3) - 12 * (x 3 * x 4) + 50 * (x 3 * x 6) - 12 * (x 4 * x 5) + 38 * (x 5 * x 6) := by
    have c := cut 0 ![false,false,false,true,false,true,false] (by decide)
      (by simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; change 0 + (0 + (0 + (x 3 + (0 + (x 5 + (0 + 0)))))) ≤ 1/2; linarith only [ha])
      (by simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; change 1/2 ≤ (0 + (0 + (0 + (x 3 + (0 + (x 5 + (0 + 0))))))) + x 0; linarith only [hb,hm0])
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at c
    change 0 ≤ (((1/2 - (0 + (0 + (0 + (x 3 + (0 + (x 5 + (0 + 0)))))))) * 0 + (x 0 - (1/2 - (0 + (0 + (0 + (x 3 + (0 + (x 5 + (0 + 0))))))))) * (x 1 - 0)) + ((0 * 0 + (x 1 - 0) * (x 2 - 0)) + ((0 * x 3 + (x 2 - 0) * (x 3 - x 3)) + ((x 3 * 0 + (x 3 - x 3) * (x 4 - 0)) + ((0 * x 5 + (x 4 - 0) * (x 5 - x 5)) + ((x 5 * 0 + (x 5 - x 5) * (x 6 - 0)) + ((0 * (1/2 - (0 + (0 + (0 + (x 3 + (0 + (x 5 + (0 + 0)))))))) + (x 6 - 0) * (x 0 - (1/2 - (0 + (0 + (0 + (x 3 + (0 + (x 5 + (0 + 0)))))))))) + 0))))))) - 6/25 * (x 0 * x 1 + (x 1 * x 2 + (x 2 * x 3 + (x 3 * x 4 + (x 4 * x 5 + (x 5 * x 6 + (x 6 * x 0 + 0))))))) at c
    linear_combination (50 : ℚ) * c
  have cut37 (ha : x 4 + x 6 ≤ 1/2) (hb : x 0 + x 2 + x 3 + x 5 ≤ 1/2) : 0 ≤ -(25 * (x 0)) - 25 * (x 2) + 38 * (x 0 * x 1) + 50 * (x 0 * x 4) + 38 * (x 0 * x 6) + 38 * (x 1 * x 2) + 38 * (x 2 * x 3) + 50 * (x 2 * x 4) + 50 * (x 2 * x 6) - 12 * (x 3 * x 4) - 12 * (x 4 * x 5) - 12 * (x 5 * x 6) := by
    have c := cut 1 ![false,false,false,false,true,false,true] (by decide)
      (by simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; change 0 + (0 + (0 + (0 + (x 4 + (0 + (x 6 + 0)))))) ≤ 1/2; linarith only [ha])
      (by simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; change 1/2 ≤ (0 + (0 + (0 + (0 + (x 4 + (0 + (x 6 + 0))))))) + x 1; linarith only [hb,hm0])
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at c
    change 0 ≤ ((0 * (1/2 - (0 + (0 + (0 + (0 + (x 4 + (0 + (x 6 + 0)))))))) + (x 0 - 0) * (x 1 - (1/2 - (0 + (0 + (0 + (0 + (x 4 + (0 + (x 6 + 0)))))))))) + (((1/2 - (0 + (0 + (0 + (0 + (x 4 + (0 + (x 6 + 0)))))))) * 0 + (x 1 - (1/2 - (0 + (0 + (0 + (0 + (x 4 + (0 + (x 6 + 0))))))))) * (x 2 - 0)) + ((0 * 0 + (x 2 - 0) * (x 3 - 0)) + ((0 * x 4 + (x 3 - 0) * (x 4 - x 4)) + ((x 4 * 0 + (x 4 - x 4) * (x 5 - 0)) + ((0 * x 6 + (x 5 - 0) * (x 6 - x 6)) + ((x 6 * 0 + (x 6 - x 6) * (x 0 - 0)) + 0))))))) - 6/25 * (x 0 * x 1 + (x 1 * x 2 + (x 2 * x 3 + (x 3 * x 4 + (x 4 * x 5 + (x 5 * x 6 + (x 6 * x 0 + 0))))))) at c
    linear_combination (50 : ℚ) * c
  have cut77 (ha : x 1 + x 4 + x 6 ≤ 1/2) (hb : x 0 + x 3 + x 5 ≤ 1/2) : 0 ≤ 25 * (x 1) - 25 * (x 3) - 12 * (x 0 * x 1) - 12 * (x 0 * x 6) - 50 * (x 1 * x 1) - 12 * (x 1 * x 2) + 50 * (x 1 * x 3) - 50 * (x 1 * x 4) - 50 * (x 1 * x 6) + 38 * (x 2 * x 3) + 38 * (x 3 * x 4) + 50 * (x 3 * x 6) - 12 * (x 4 * x 5) - 12 * (x 5 * x 6) := by
    have c := cut 2 ![false,true,false,false,true,false,true] (by decide)
      (by simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; change 0 + (x 1 + (0 + (0 + (x 4 + (0 + (x 6 + 0)))))) ≤ 1/2; linarith only [ha])
      (by simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; change 1/2 ≤ (0 + (x 1 + (0 + (0 + (x 4 + (0 + (x 6 + 0))))))) + x 2; linarith only [hb,hm0])
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at c
    change 0 ≤ ((0 * x 1 + (x 0 - 0) * (x 1 - x 1)) + ((x 1 * (1/2 - (0 + (x 1 + (0 + (0 + (x 4 + (0 + (x 6 + 0)))))))) + (x 1 - x 1) * (x 2 - (1/2 - (0 + (x 1 + (0 + (0 + (x 4 + (0 + (x 6 + 0)))))))))) + (((1/2 - (0 + (x 1 + (0 + (0 + (x 4 + (0 + (x 6 + 0)))))))) * 0 + (x 2 - (1/2 - (0 + (x 1 + (0 + (0 + (x 4 + (0 + (x 6 + 0))))))))) * (x 3 - 0)) + ((0 * x 4 + (x 3 - 0) * (x 4 - x 4)) + ((x 4 * 0 + (x 4 - x 4) * (x 5 - 0)) + ((0 * x 6 + (x 5 - 0) * (x 6 - x 6)) + ((x 6 * 0 + (x 6 - x 6) * (x 0 - 0)) + 0))))))) - 6/25 * (x 0 * x 1 + (x 1 * x 2 + (x 2 * x 3 + (x 3 * x 4 + (x 4 * x 5 + (x 5 * x 6 + (x 6 * x 0 + 0))))))) at c
    linear_combination (50 : ℚ) * c
  have cut137 (ha : x 1 + x 6 ≤ 1/2) (hb : x 0 + x 2 + x 3 + x 5 ≤ 1/2) : 0 ≤ -(25 * (x 3)) - 25 * (x 5) - 12 * (x 0 * x 1) - 12 * (x 0 * x 6) - 12 * (x 1 * x 2) + 50 * (x 1 * x 3) + 50 * (x 1 * x 5) + 38 * (x 2 * x 3) + 38 * (x 3 * x 4) + 50 * (x 3 * x 6) + 38 * (x 4 * x 5) + 38 * (x 5 * x 6) := by
    have c := cut 4 ![false,true,false,false,false,false,true] (by decide)
      (by simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; change 0 + (x 1 + (0 + (0 + (0 + (0 + (x 6 + 0)))))) ≤ 1/2; linarith only [ha])
      (by simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; change 1/2 ≤ (0 + (x 1 + (0 + (0 + (0 + (0 + (x 6 + 0))))))) + x 4; linarith only [hb,hm0])
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at c
    change 0 ≤ ((0 * x 1 + (x 0 - 0) * (x 1 - x 1)) + ((x 1 * 0 + (x 1 - x 1) * (x 2 - 0)) + ((0 * 0 + (x 2 - 0) * (x 3 - 0)) + ((0 * (1/2 - (0 + (x 1 + (0 + (0 + (0 + (0 + (x 6 + 0)))))))) + (x 3 - 0) * (x 4 - (1/2 - (0 + (x 1 + (0 + (0 + (0 + (0 + (x 6 + 0)))))))))) + (((1/2 - (0 + (x 1 + (0 + (0 + (0 + (0 + (x 6 + 0)))))))) * 0 + (x 4 - (1/2 - (0 + (x 1 + (0 + (0 + (0 + (0 + (x 6 + 0))))))))) * (x 5 - 0)) + ((0 * x 6 + (x 5 - 0) * (x 6 - x 6)) + ((x 6 * 0 + (x 6 - x 6) * (x 0 - 0)) + 0))))))) - 6/25 * (x 0 * x 1 + (x 1 * x 2 + (x 2 * x 3 + (x 3 * x 4 + (x 4 * x 5 + (x 5 * x 6 + (x 6 * x 0 + 0))))))) at c
    linear_combination (50 : ℚ) * c
  by_cases hs23 : 0 ≤ (1 : ℚ) - 2 * x 1 - 2 * x 2 - 2 * x 4 - 2 * x 6
  · have h23 : 0 ≤ (1 : ℚ) - 2 * x 1 - 2 * x 2 - 2 * x 4 - 2 * x 6 := by exact hs23
    have c10 := cut10 (by linarith only [h11,hm0]) (by linarith only [h23,hm0])
    have impossible : (0 : ℚ) ≤ -(1 : ℚ) := by
      linear_combination (51189895000/437307453 : ℚ)*(mul_nonneg h1 h6) + (1045343736025/2623844718 : ℚ)*(mul_nonneg h2 h13) + (471512039525/1311922359 : ℚ)*(mul_nonneg h2 h19)
        + (1272031577000/437307453 : ℚ)*(mul_nonneg h5 h6) + (312389199950/437307453 : ℚ)*(mul_nonneg h5 h8) + (36626800525/238531338 : ℚ)*(mul_nonneg h5 h13)
        + (138465112975/1311922359 : ℚ)*(mul_nonneg h5 h19) + (19647882250/1311922359 : ℚ)*(mul_nonneg h6 h8) + (57532008250/1311922359 : ℚ)*(mul_nonneg h6 h12)
        + (45692057500/437307453 : ℚ)*(mul_nonneg h6 h17) + (113012590000/1311922359 : ℚ)*(mul_nonneg h6 h20) + (91833221725/2623844718 : ℚ)*(mul_nonneg h7 h8)
        + (299152749425/874614906 : ℚ)*(mul_nonneg h7 h13) + (16740846500/437307453 : ℚ)*(mul_nonneg h7 h17) + (100824865925/5247689436 : ℚ)*(mul_nonneg h8 h21)
        + (74184976075/5247689436 : ℚ)*(mul_nonneg h13 h21) + (1003807735000/437307453 : ℚ)*(mul_nonneg h17 h19) + (140136379000/1311922359 : ℚ)*(mul_nonneg h17 h21)
        + (179364139250/1311922359 : ℚ)*(mul_nonneg h19 h21) + (294315404875/1311922359 : ℚ)*(mul_nonneg h8 h23) + (110172587750/437307453 : ℚ)*(mul_nonneg h17 h23)
        + (996523496720/437307453 : ℚ)*ehi + (90186168320/1311922359 : ℚ)*c10 + (4569287500/1311922359 : ℚ)*(mul_self_nonneg (-(x 0) - 2 * x 1 - x 2 + 3 * x 4 + 2 * x 5))
        + (115021448750/1311922359 : ℚ)*(mul_self_nonneg (x 0 + 2 * x 1 - x 2 - 2 * x 3 - x 5 + x 6)) + (4913629750/1311922359 : ℚ)*(mul_self_nonneg (-(x 0) - 3 * x 1 + 2 * x 3 + x 4 + x 5)) + (14134396250/1311922359 : ℚ)*(mul_self_nonneg (-((1 : ℚ)) - x 0 - 8 * x 1 + x 2 + 7 * x 3 + 6 * x 4 + 2 * x 5 - 10 * x 6))
        + (12805500/48589717 : ℚ)*(mul_self_nonneg (-(2 * x 0) + 6 * x 1 + 9 * x 2 + x 3 + 2 * x 4 - 11 * x 5 - 4 * x 6)) + (-392500253000/437307453 : ℚ)*hm0 + (-372174022250/437307453 : ℚ)*hm3
        + (-3533586749750/1311922359 : ℚ)*hm5 + (81893518750/119265669 : ℚ)*hm1 + (1439633918750/1311922359 : ℚ)*hm2
        + (1172671478750/1311922359 : ℚ)*hm4 + (902216222750/437307453 : ℚ)*hm6 + (1305916443250/1311922359 : ℚ)*hm7
    norm_num at impossible
  · have h23 : 0 ≤ -((1 : ℚ)) + 2 * x 1 + 2 * x 2 + 2 * x 4 + 2 * x 6 := by push Not at hs23; linarith only [hs23]
    by_cases hs24 : 0 ≤ (1 : ℚ) - 2 * x 1 - 2 * x 4 - 2 * x 6
    · have h24 : 0 ≤ (1 : ℚ) - 2 * x 1 - 2 * x 4 - 2 * x 6 := by exact hs24
      have c77 := cut77 (by linarith only [h24,hm0]) (by linarith only [h23,hm0])
      have impossible : (0 : ℚ) ≤ -(1 : ℚ) := by
        linear_combination (127312167075625/106219012113 : ℚ)*(mul_nonneg h1 h6) + (405838839491500/106219012113 : ℚ)*(mul_nonneg h1 h7) + (116297052695125/35406337371 : ℚ)*(mul_nonneg h1 h19)
          + (225727879338125/212438024226 : ℚ)*(mul_nonneg h2 h8) + (18886210081625/70812674742 : ℚ)*(mul_nonneg h5 h8) + (185843922579375/11802112457 : ℚ)*(mul_nonneg h5 h19)
          + (28488056144725/141625349484 : ℚ)*(mul_nonneg h5 h21) + (7719051324125/11802112457 : ℚ)*(mul_nonneg h6 h8) + (954425774015375/106219012113 : ℚ)*(mul_nonneg h6 h16)
          + (147641874809125/106219012113 : ℚ)*(mul_nonneg h7 h7) + (55510425236750/11802112457 : ℚ)*(mul_nonneg h7 h19) + (45166094467175/424876048452 : ℚ)*(mul_nonneg h7 h21)
          + (74261290618775/283250698968 : ℚ)*(mul_nonneg h9 h21) + (86642468652125/70812674742 : ℚ)*(mul_nonneg h13 h16) + (5194797241675/849752096904 : ℚ)*(mul_nonneg h14 h21)
          + (1140209605325/424876048452 : ℚ)*(mul_nonneg h16 h21) + (5674015144825/47208449828 : ℚ)*(mul_nonneg h18 h21) + (357179395952875/212438024226 : ℚ)*(mul_nonneg h1 h23)
          + (181041014397875/70812674742 : ℚ)*(mul_nonneg h7 h23) + (156911421141625/212438024226 : ℚ)*(mul_nonneg h16 h23) + (320187527630875/424876048452 : ℚ)*(mul_nonneg h8 h24)
          + (3183655900300/106219012113 : ℚ)*(mul_nonneg h21 h24) + (678950619547540/35406337371 : ℚ)*ehi + (19714058142785/70812674742 : ℚ)*c77
          + (10822955925250/106219012113 : ℚ)*(mul_self_nonneg (2 * x 0 + x 1 - 2 * x 2 - 2 * x 3 + 2 * x 6)) + (41864764081750/106219012113 : ℚ)*(mul_self_nonneg (-(x 0) + x 1 + x 2 + 3 * x 3 + x 4 - 2 * x 5 - 2 * x 6)) + (5121576407500/106219012113 : ℚ)*(mul_self_nonneg ((1 : ℚ) - 11 * x 0 + 5 * x 1 - 4 * x 2 - x 3 + 8 * x 4 - x 5 + 6 * x 6))
          + (86027476605625/106219012113 : ℚ)*(mul_self_nonneg (3 * x 1 - 2 * x 3 - x 4 - x 5 + x 6)) + (1149668752000/35406337371 : ℚ)*(mul_self_nonneg ((1 : ℚ) - 2 * x 1 - 8 * x 2 - 2 * x 3 - 5 * x 4 + 10 * x 5 + 8 * x 6)) + (-2817046933742975/424876048452 : ℚ)*hm0
          + (-152604520086875/106219012113 : ℚ)*hm2 + (-93220350168500/106219012113 : ℚ)*hm3 + (-356362189424750/35406337371 : ℚ)*hm6
          + (-45493965274375/11802112457 : ℚ)*hm7 + (105719600063375/106219012113 : ℚ)*hm1 + (87011356476750/11802112457 : ℚ)*hm4
      norm_num at impossible
    · have h24 : 0 ≤ -((1 : ℚ)) + 2 * x 1 + 2 * x 4 + 2 * x 6 := by push Not at hs24; linarith only [hs24]
      have c37 := cut37 (by linarith only [h12,hm0]) (by linarith only [h24,hm0])
      have c137 := cut137 (by linarith only [h14,hm0]) (by linarith only [h24,hm0])
      have impossible : (0 : ℚ) ≤ -(1 : ℚ) := by
        linear_combination (16892000/1145701 : ℚ)*(mul_nonneg h0 h5) + (19113750/1145701 : ℚ)*(mul_nonneg h1 h2) + (36038750/1145701 : ℚ)*(mul_nonneg h1 h7)
          + (14516125/1145701 : ℚ)*(mul_nonneg h2 h12) + (73108750/1145701 : ℚ)*(mul_nonneg h2 h16) + (81398250/1145701 : ℚ)*(mul_nonneg h3 h3)
          + (85113500/1145701 : ℚ)*(mul_nonneg h3 h5) + (74556750/1145701 : ℚ)*(mul_nonneg h3 h16) + (149318750/1145701 : ℚ)*(mul_nonneg h5 h6)
          + (24499125/1145701 : ℚ)*(mul_nonneg h5 h10) + (31411000/1145701 : ℚ)*(mul_nonneg h5 h14) + (3715250/1145701 : ℚ)*(mul_nonneg h5 h15)
          + (33437250/1145701 : ℚ)*(mul_nonneg h6 h16) + (1062344250/14894113 : ℚ)*(mul_nonneg h7 h7) + (2166625/1145701 : ℚ)*(mul_nonneg h7 h9)
          + (257105375/14894113 : ℚ)*(mul_nonneg h7 h11) + (14264875/14894113 : ℚ)*(mul_nonneg h7 h21) + (1960625/2291402 : ℚ)*(mul_nonneg h9 h21)
          + (15023750/1145701 : ℚ)*(mul_nonneg h12 h18) + (1227125/2291402 : ℚ)*(mul_nonneg h14 h21) + (1466000/1145701 : ℚ)*(mul_nonneg h15 h21)
          + (818250/1145701 : ℚ)*(mul_nonneg h18 h21) + (30010625/1145701 : ℚ)*(mul_nonneg h1 h23) + (273307375/14894113 : ℚ)*(mul_nonneg h7 h23)
          + (640849875/14894113 : ℚ)*(mul_nonneg h7 h24) + (194220490/1145701 : ℚ)*ehi + (1512870/1145701 : ℚ)*c37
          + (3125610/1145701 : ℚ)*c137 + (3715250/1145701 : ℚ)*(mul_self_nonneg (-(x 0) + 2 * x 1 + 2 * x 2 - x 4 - x 5 - x 6)) + (-41288125/1145701 : ℚ)*hm0
          + (-30824000/1145701 : ℚ)*hm3 + (-813534500/14894113 : ℚ)*hm5 + (231440000/14894113 : ℚ)*hm1
          + (74882250/1145701 : ℚ)*hm2 + (81398250/1145701 : ℚ)*hm4 + (325500/1145701 : ℚ)*hm7
      norm_num at impossible
