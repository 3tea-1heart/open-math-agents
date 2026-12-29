import OMAReductions.R_mo_365710_R1_H4_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy
/-!
The normalized contact root vectors give commuting Weyl pairs.
-/

section

open Matrix OMA.R_mo_365710_R1_H4_R1_H3_R1
open private Sp rootMat gradeMat root grading image bracket upperRoot shiftRoot posCoordinate
  from OMAReductions.R_mo_365710_R1_H4_R1_H3_R1

theorem OMA.solution : OMA.R_mo_365710_R1_H4_R1_H3_R1.H1 := by
  intro K _ _ m D _ _ f hf
  let x := posCoordinate f 0
  let h := image f (grading K (m + 1))
  let b (i : Fin m) := image f (upperRoot (K := K) i)
  have hx : x ≠ 0 := image_nonzero f hf (rootNonzero 0)
  have key (u v w : Sp K (m + 1)) (e : u.1 * v.1 - v.1 * u.1 = w.1) :
      bracket (image f u) (image f v) = image f w :=
    (bracket_image f u v).trans (congrArg _ (Subtype.ext e))
  have comm (u v : Sp K (m + 1)) (e : u.1 * v.1 - v.1 * u.1 = 0 := by
      simp [grading, gradeMat, root, rootMat, upperRoot, shiftRoot, fromBlocks_multiply,
        Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]) : Commute (image f u) (image f v) :=
    bracket_zero.mp ((key u v 0 e).trans (by simp [image]))
  have hh : bracket h x = x := key _ _ _ (congrArg Subtype.val (gradeRoot 0))
  have hxa (i : Fin m) : Commute x (image f (shiftRoot (K := K) i)) := comm _ _
  have hxb (i : Fin m) : Commute x (b i) := comm _ _
  have hz (i : Fin m) : Commute x (x⁻¹ * b i) := (Commute.refl x).inv_right₀.mul_right (hxb i)
  refine ⟨pair_of_bracket hx hh,
    ⟨fun i j => ((hz j).inv_left₀.mul_left ((hxb i).symm.inv_right₀.mul_right (comm _ _))).eq,
      fun i j => (comm _ _).eq, fun i j => ?_⟩,
    fun i => joint_mem (hz i) ((hz i).inv_left₀.mul_left ?_),
    fun i => joint_mem (hxa i) ((hxa i).inv_left₀.mul_left (comm _ _))⟩
  · refine sub_eq_iff_eq_add'.mp ((bracket_mul (image f (shiftRoot i)) x⁻¹ (b j)).trans ?_)
    rw [bracket_zero.mpr (hxa i).symm.inv_right₀, key _ _ (if i = j then root 0 else 0) (by
      rcases eq_or_ne i j with rfl | hij <;> simp [*, sub_eq_add_neg, shiftRoot, upperRoot, root,
        rootMat, fromBlocks_multiply, fromBlocks_neg, fromBlocks_add, mul_add, add_mul,
        Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm, ← Matrix.single_add, half_add_half, eq_comm])]
    split_ifs
    · rw [zero_mul, zero_add]; exact inv_mul_cancel₀ hx
    · simp [image]
  · have hhb : bracket h (b i) = b i := key _ _ _ ((gradeBlocks _ _ _ _).trans (by simp [upperRoot]))
    have e := bracket_mul h x (x⁻¹ * b i)
    simp only [mul_inv_cancel_left₀ hx, hhb, hh] at e
    exact bracket_zero.mp ((mul_eq_zero.mp (left_eq_add.mp e)).resolve_left hx)

end
