import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1

/-!
For each branch, use products of nonnegative mass constraints together
with the energy bounds and the cost bounds forced by a failed cut.
All coefficients in the resulting contradictions are rational.
-/

open Finset
open scoped BigOperators

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
        1/5 * (∑ i, x i*x (i+1)) := by
    dsimp only
    apply sub_nonneg.mpr
    by_contra! cheap
    exact bad ⟨p,a,ha,hl,hu,cheap.le⟩
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at hMass hLo hHi
  change x 0 + (x 1 + (x 2 + (x 3 + (x 4 + (x 5 + (x 6 + 0)))))) = 1 at hMass
  change 11/200 ≤ x 0 * x 1 + (x 1 * x 2 + (x 2 * x 3 + (x 3 * x 4 + (x 4 * x 5 + (x 5 * x 6 + (x 6 * x 0 + 0)))))) at hLo
  change x 0 * x 1 + (x 1 * x 2 + (x 2 * x 3 + (x 3 * x 4 + (x 4 * x 5 + (x 5 * x 6 + (x 6 * x 0 + 0)))))) ≤ 17/200 at hHi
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
  change x 0 + x 2 + x 4 ≤ 13/20 at hk
  have h21 : 0 ≤ (13 : ℚ) - 20 * x 0 - 20 * x 2 - 20 * x 4 := by linarith only [hk]
  change x 0 + x 2 + x 4 ≤ 1/2 at hk2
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
  have p {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) := mul_nonneg ha hb
  have c58 (ha : (x 0 + x 3 + x 5 : ℚ) ≤ 1/2) (hb : (x 2 + x 4 + x 6 : ℚ) ≤ 1/2) :=
    cut 1 ![true,false,false,true,false,true,false] (by decide)
      (by simpa [Fin.sum_univ_succ, add_assoc] using ha)
      (by simp [Fin.sum_univ_succ]; linarith only [hb, hm0])
  have c77 (ha : (x 1 + x 4 + x 6 : ℚ) ≤ 1/2) (hb : (x 0 + x 3 + x 5 : ℚ) ≤ 1/2) :=
    cut 2 ![false,true,false,false,true,false,true] (by decide)
      (by simpa [Fin.sum_univ_succ, add_assoc] using ha)
      (by simp [Fin.sum_univ_succ]; linarith only [hb, hm0])
  have c118 (ha : (x 0 + x 2 + x 5 : ℚ) ≤ 1/2) (hb : (x 1 + x 4 + x 6 : ℚ) ≤ 1/2) :=
    cut 3 ![true,false,true,false,false,true,false] (by decide)
      (by simpa [Fin.sum_univ_succ, add_assoc] using ha)
      (by simp [Fin.sum_univ_succ]; linarith only [hb, hm0])
  have c139 (ha : (x 1 + x 3 + x 6 : ℚ) ≤ 1/2) (hb : (x 0 + x 2 + x 5 : ℚ) ≤ 1/2) :=
    cut 4 ![false,true,false,true,false,false,true] (by decide)
      (by simpa [Fin.sum_univ_succ, add_assoc] using ha)
      (by simp [Fin.sum_univ_succ]; linarith only [hb, hm0])
  have c181 (ha : (x 0 + x 2 + x 4 : ℚ) ≤ 1/2) (hb : (x 1 + x 3 + x 6 : ℚ) ≤ 1/2) :=
    cut 5 ![true,false,true,false,true,false,false] (by decide)
      (by simpa [Fin.sum_univ_succ, add_assoc] using ha)
      (by simp [Fin.sum_univ_succ]; linarith only [hb, hm0])
  have c213 (ha : (x 1 + x 3 + x 5 : ℚ) ≤ 1/2) (hb : (x 0 + x 2 + x 4 : ℚ) ≤ 1/2) :=
    cut 6 ![false,true,false,true,false,true,false] (by decide)
      (by simpa [Fin.sum_univ_succ, add_assoc] using ha)
      (by simp [Fin.sum_univ_succ]; linarith only [hb, hm0])
  simp [Fin.sum_univ_succ] at c58 c77 c118 c139 c181 c213
  by_cases hs24 : x 0 ≤ (256/1024 : ℚ)
  · have h24 : 0 ≤ (256 : ℚ) - 1024 * x 0 := by linarith only [hs24]
    have c77 := c77 (by linarith only [h22,h18,hm0]) (by linarith only [h22,h17,hm0])
    have c181 := c181 (by linarith only [h22,hm0]) (by linarith only [h22,h20,hm0])
    have c213 := c213 (by linarith only [h22,h15,hm0]) (by linarith only [h22,hm0])
    linarith only [p h1 h1, p h1 h17, p h3 h18, p h4 h16, p h5 h16, p h6 h19, p h6 h22, p h7 h7, p h7 h17, p h7 h19, p h7 h22, p h9 h16, p h9 h22, p h14 h16, p h15 h19, p h18 h19, p h19 h23, p h22 h23, p h3 h24, p h16 h24, p h24 h24, ehi, c77, c181, c213, hm0, hm2, hm5, hm6, hm1, hm7]
  · have h24 : 0 ≤ -((256 : ℚ)) + 1024 * x 0 := by push_neg at hs24; linarith only [hs24]
    have c58 := c58 (by linarith only [h22,h17,hm0]) (by linarith only [h22,h16,hm0])
    have c77 := c77 (by linarith only [h22,h18,hm0]) (by linarith only [h22,h17,hm0])
    have c118 := c118 (by linarith only [h22,h19,hm0]) (by linarith only [h22,h18,hm0])
    have c139 := c139 (by linarith only [h22,h20,hm0]) (by linarith only [h22,h19,hm0])
    have c181 := c181 (by linarith only [h22,hm0]) (by linarith only [h22,h20,hm0])
    have c213 := c213 (by linarith only [h22,h15,hm0]) (by linarith only [h22,hm0])
    linarith only [p h1 h7, p h1 h17, p h2 h13, p h2 h17, p h3 h3, p h3 h18, p h4 h4, p h5 h5, p h5 h8, p h7 h17, p h12 h17, p h13 h17, p h18 h18, p h18 h19, p h19 h23, p h22 h23, p h6 h24, p h7 h24, p h9 h24, p h10 h24, p h11 h24, p h15 h24, ehi, c58, c77, c118, c139, c181, c213, hm0, hm2, hm5, hm6, hm7]
