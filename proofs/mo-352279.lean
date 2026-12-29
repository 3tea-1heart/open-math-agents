import OMAStatements.S_mo_352279
import Mathlib

-- Credit: @zhibuzhibu

/-! A qubit channel in the same spirit as the previous proof, defined directly in Kraus form, `A ↦ (Pᴴ A P + Qᴴ A Q) / 2`, through `LinearMap.mulLeftRight`, so linearity
is free and the adjoint is the same formula with `Pᴴ`, `Qᴴ`. Complete positivity is `conjTranspose_mul_mul_same` for `1 ⊗ₖ K`. All the other statements are
turned into equations between the four entries by one `norm_num` call, and `grind` solves the fixed-point and eigenvalue systems. -/

open OMA.S_mo_352279 Matrix ComplexOrder Kronecker
theorem OMA.solution : type_of% @OMA.S_mo_352279.main := by
  let F (P Q : Matrix (Fin 2) (Fin 2) ℂ) := (1 / 2 : ℂ) • (LinearMap.mulLeftRight ℂ (Pᴴ, P) + .mulLeftRight ℂ (Qᴴ, Q))
  have p : (0 : ℂ) < 1 / 2 := by simp
  refine ⟨F !![1, 1; 0, 0] !![0, 0; 1, -1], F !![1, 0; 1, 0] !![0, 1; 0, -1], (1 / 2 : ℂ) • 1, !![1, 0; 0, -1], fun k M h ↦ ?_, ?_, fun A B ↦ ?_, ⟨?_, .smul .one p, ?_, fun B h ↦ ⟨B 0 0 + B 1 1, ?_⟩⟩, fun μ A a h i ↦ ?_, ?_⟩
  · have G (K : Matrix _ (Fin 2) ℂ) := h.conjTranspose_mul_mul_same ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ K)
    convert ((G !![1, 1; 0, 0]).add (G !![0, 0; 1, -1])).smul p.le
    ext ⟨i, r⟩ ⟨j, c⟩
    simp [F, mul_apply, Fintype.sum_prod_type, one_apply, apply_ite, Finset.sum_add_distrib]
    ring
  all_goals norm_num [F, ← Matrix.ext_iff, Fin.forall_fin_two, mul_apply, trace] at *
  · ring
  · grind
  have : μ ≠ 0 := by rintro rfl; norm_num at i
  grind
