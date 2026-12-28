import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1

-- Step g-gasca-maeztu-7.R1.H3.R1.H3.R1.H1.R1.H2.R1.H1.R1.H4.R1.H3.R1.H1.R1.H1: hypothesis H1 of reduction g-gasca-maeztu-7.R1.H3.R1.H3.R1.H1.R1.H2.R1.H1.R1.H4.R1.H3.R1.H1.R1
-- Credit: @damred

open Finset in
set_option maxHeartbeats 2400000 in
theorem OMA.solution : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1.H1 := by
  intro X Y P S u v L T A B G w m a b hg hs hab hw
  -- Subtract a combination of the three pure moments. These have the
  -- same sum on every matching, since P and S are permutations.
  let base (n : ℕ) (q x y : ℚ) :=
    (u^n-q)*x^n + (v^n-q)*y^n + q*(x+y)^n
  let C (n : ℕ) (q : ℚ) := ∑ i, base n q (X i) (Y i)
  have fixed (j : Fin 6) (n : ℕ) (q : ℚ) :
      (∑ i, base n q (X i) (Y (P j i))) = C n q := by
    have e := Equiv.sum_comp (P j) (fun i => (v^n-q)*Y i^n)
    have f := Equiv.sum_comp (S j) (fun i => q*(X i+Y i)^n)
    unfold C base
    simp only [hs j, sum_add_distrib]
    rw [e, f]
  have first : (∑ i, w i i) = (∑ j, T j)+L := by
    have e : (∑ i, w i (P 0 i)) = ∑ i, w i i := by
      unfold w
      rw [sum_add_distrib, sum_add_distrib, Equiv.sum_comp (P 0) (fun i => v*Y i)]
    have r := hw 0 (fun z => z)
    rw [e] at r
    linarith only [r, (hab 0).1]
  have second : (∑ i, (w i i)^2) = (∑ j, T j^2)+L^2+2*G := by
    have sq (i l : Fin 7) : w i l ^ 2 = base 2 (u*v) (X i) (Y l) := by
      unfold w base
      ring
    have r := hw 0 (fun z => z^2)
    simp only [sq] at r ⊢
    rw [fixed 0 2 (u*v)] at r
    have e : A 0^2+B 0^2=T 0^2+L^2+2*G := by
      calc
        _ = (A 0+B 0)^2-2*(A 0*B 0) := by ring
        _ = _ := by rw [(hab 0).1, (hab 0).2]; ring
    unfold C at r
    linarith only [r, e]
  -- At degree three only the mixed moment X²Y remains.
  have third (j : Fin 6) :
      (∑ i, w i (P j i)^3) = C 3 (u*v^2) + 3*G*m j := by
    rw [← fixed j]
    unfold m
    rw [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    unfold base w G
    ring
  have shift (j : Fin 6) :
      3*G*(T j-m j) = C 3 (u*v^2) - (∑ l, T l^3) - L^3 - 3*G*L := by
    have r := hw j (fun z => z^3)
    rw [third] at r
    have e : A j^3+B j^3=T j^3+L^3+3*G*(T j+L) := by
      calc
        _ = (A j+B j)^3-3*(A j*B j)*(A j+B j) := by ring
        _ = _ := by rw [(hab j).1, (hab j).2]; ring
    linarith only [r, e]
  let c := T 0-m 0
  have hc (j : Fin 6) : T j=m j+c := by
    have e : T j-m j=c :=
      mul_left_cancel₀ (mul_ne_zero (by decide : (3:ℚ) ≠ 0) hg.ne') ((shift j).trans (shift 0).symm)
    linarith only [e]
  -- At degree four the residual is proportional to u X³Y - v XY³.
  have fourth (j : Fin 6) :
      (∑ i, w i (P j i)^4) = C 4 (u^2*v^2) + 4*G*(u*a j+v*b j) := by
    rw [← fixed j]
    unfold a b
    rw [mul_sum _ _ u, mul_sum _ _ v, ← sum_add_distrib, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    unfold base w G
    ring
  let offset (j : Fin 6) := u*a j+v*b j - (m j^2+(2*c+L)*m j)
  have level (j : Fin 6) :
      4*G*offset j = (∑ l, T l^4) + L^4 + 4*G*(c^2+c*L+L^2) + 2*G^2 - C 4 (u^2*v^2) := by
    have r := hw j (fun z => z^4)
    rw [fourth] at r
    have e : A j^4+B j^4=T j^4+L^4+4*G*(T j^2+T j*L+L^2)+2*G^2 := by
      calc
        _ = (A j+B j)^4-4*(A j*B j)*(A j+B j)^2+2*(A j*B j)^2 := by ring
        _ = _ := by rw [(hab j).1, (hab j).2]; ring
    rw [hc j] at r e
    unfold offset
    linarith only [r, e]
  refine ⟨c, offset 0, hc, ?_, ?_, second⟩
  · intro j
    have e : offset j = offset 0 :=
      mul_left_cancel₀ (mul_ne_zero (by decide : (4:ℚ) ≠ 0) hg.ne') ((level j).trans (level 0).symm)
    rw [← e]
    unfold offset
    ring
  · rw [first]
    simp only [hc, sum_add_distrib]
    simp
