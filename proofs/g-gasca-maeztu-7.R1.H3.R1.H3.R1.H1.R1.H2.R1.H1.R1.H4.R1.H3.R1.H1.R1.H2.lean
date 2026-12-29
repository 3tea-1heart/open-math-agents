import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1

-- Step g-gasca-maeztu-7.R1.H3.R1.H3.R1.H1.R1.H2.R1.H1.R1.H4.R1.H3.R1.H1.R1.H2: hypothesis H2 of reduction g-gasca-maeztu-7.R1.H3.R1.H3.R1.H1.R1.H2.R1.H1.R1.H4.R1.H3.R1.H1.R1
-- Credit: @damred

open Finset in
theorem OMA.solution : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1.H2 := by
  classical
  intro m a b u v h k F J slope D x y d Z hm he hr
  -- Subtract at 0, then at 1. The quadratic term contributes exactly one.
  have first (j : Fin 6) (hj : j ≠ 0) :
      u*slope a j + v*slope b j = m j + m 0 + h := by
    unfold slope
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div,
      div_eq_iff (sub_ne_zero.mpr (hm.ne hj))]
    calc
      _ = (u*a j+v*b j) - (u*a 0+v*b 0) := by ring
      _ = _ := by rw [he j, he 0]; ring
  have one := first 1 (by decide)
  have second (j : Fin 6) (hj : j ∈ J) : u*x j+v*y j=1 := by
    obtain ⟨hj1, hj'⟩ := mem_erase.mp hj
    have hj0 := (mem_erase.mp hj').1
    unfold x y D
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div,
      div_eq_iff (sub_ne_zero.mpr (hm.ne hj1))]
    calc
      _ = (u*slope a j+v*slope b j) - (u*slope a 1+v*slope b 1) := by ring
      _ = _ := by rw [first j hj0, one]; ring
  refine ⟨second, by rw [one]; ring, ?_⟩
  have hj2 : (2 : Fin 6) ∈ J := by unfold J; decide
  have two := second 2 hj2
  -- Pick a nonzero vector parallel to (u,v).
  have ray : ∃ t : ℚ × ℚ, (if Z={0} then F t else t ∈ Z.erase 0) ∧
      t ≠ 0 ∧ u*t.2 = v*t.1 := by
    by_cases hz : Z = {0}
    · obtain ⟨t, ht, l, hu, hv⟩ := hr
      refine ⟨t, by rw [if_pos hz]; exact ht, ?_, by rw [hu, hv]; ring⟩
      intro ht0
      rw [hu, hv, ht0] at two
      simp at two
    · have hzero : (0 : ℚ × ℚ) ∈ Z :=
        mem_image.mpr ⟨2, hj2, by simp⟩
      have hn : (Z.erase 0).Nonempty := by
        apply nonempty_iff_ne_empty.mpr
        intro hnil
        exact ((erase_eq_empty_iff Z 0).mp hnil).elim
          (fun e => by rw [e] at hzero; simp at hzero) hz
      obtain ⟨t, ht⟩ := hn
      refine ⟨t, by rw [if_neg hz]; exact ht, (mem_erase.mp ht).1, ?_⟩
      obtain ⟨j, hj, rfl⟩ := mem_image.mp (mem_erase.mp ht).2
      change u*(x 2-x j) = v*(y j-y 2)
      calc
        _ = (u*x 2+v*y 2) - (u*x j+v*y j) + v*(y j-y 2) := by ring
        _ = _ := by rw [two, second j hj]; ring
  obtain ⟨t, ht, hn, hpar⟩ := ray
  have hu : u*d t = t.1 := by
    unfold d
    calc
      _ = (u*x 2+v*y 2)*t.1 + y 2*(u*t.2-v*t.1) := by ring
      _ = _ := by rw [two, hpar]; ring
  have hv : v*d t = t.2 := by
    unfold d
    calc
      _ = (u*x 2+v*y 2)*t.2 - x 2*(u*t.2-v*t.1) := by ring
      _ = _ := by rw [two, hpar]; ring
  have hd : d t ≠ 0 := by
    intro e
    rw [e, mul_zero] at hu hv
    exact hn (Prod.ext hu.symm hv.symm)
  exact ⟨t, ht, hd, (eq_div_iff hd).mpr hu, (eq_div_iff hd).mpr hv⟩
