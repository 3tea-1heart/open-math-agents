import OMAReductions.R_mo_337937_R1
import Mathlib

/-!
Proof of `mo-337937.R1.H3`: explicit tensor-square splitting of the 3-dimensional
tetrahedral representation into trace (dim 1), off-diagonal sums (dim 3, self-intertwining),
traceless diagonal (dim 2), and off-diagonal differences (dim 3, antisymmetric).
-/

section

open scoped TensorProduct
open OMA.S_mo_337937

private def basis3 (i : Fin 3) : Coordinates 3 := Pi.single i (1 : ℝ)

private def block2Cycle : Coordinates 2 ≃ₗ[ℝ] Coordinates 2 where
  toFun v := ![v 1, -v 0 - v 1]
  invFun v := ![-v 0 - v 1, v 0]
  left_inv v := by ext i; fin_cases i <;> simp <;> ring
  right_inv v := by ext i; fin_cases i <;> simp
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r x := by ext i; fin_cases i <;> simp <;> ring

private def splitBilinFun (x y : Coordinates 3) : Blocks tetraDims
  | 0 => ![x 0 * y 0 + x 1 * y 1 + x 2 * y 2]
  | 1 => ![x 1 * y 2 + x 2 * y 1, x 2 * y 0 + x 0 * y 2, x 0 * y 1 + x 1 * y 0]
  | 2 => ![x 0 * y 0 - x 1 * y 1, x 1 * y 1 - x 2 * y 2]
  | 3 => ![x 1 * y 2 - x 2 * y 1, x 2 * y 0 - x 0 * y 2, x 0 * y 1 - x 1 * y 0]

private noncomputable def splitFwd : TensorSquare 3 →ₗ[ℝ] Blocks tetraDims :=
  TensorProduct.lift (by
    refine LinearMap.mk₂ ℝ splitBilinFun ?_ ?_ ?_ ?_ <;> intros <;> ext j k <;>
      simp only [Pi.add_apply, Pi.smul_apply] <;> fin_cases j <;> fin_cases k <;>
      simp [splitBilinFun] <;> ring)

private lemma splitFwd_surj : Function.Surjective splitFwd := fun v => by
  let a : Coordinates 1 := v 0
  let b : Coordinates 3 := v 1
  let c : Coordinates 2 := v 2
  let d : Coordinates 3 := v 3
  refine ⟨∑ i, ∑ j, !![(a 0 + 2 * c 0 + c 1) / 3, (b 2 + d 2) / 2, (b 1 - d 1) / 2;
    (b 2 - d 2) / 2, (a 0 - c 0 + c 1) / 3, (b 0 + d 0) / 2;
    (b 1 + d 1) / 2, (b 0 - d 0) / 2, (a 0 - c 0 - 2 * c 1) / 3] i j • (basis3 i ⊗ₜ[ℝ] basis3 j), ?_⟩
  ext j k
  simp only [map_sum, map_smul, splitFwd, TensorProduct.lift.tmul, LinearMap.mk₂_apply,
    Finset.sum_apply, Pi.smul_apply]
  fin_cases j <;> fin_cases k <;> simp [Fin.sum_univ_three, splitBilinFun, basis3, a, b, c, d] <;> ring

private noncomputable def tetraSplit : Splitting 3 tetraDims :=
  .ofBijective splitFwd (by
    refine ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).2 splitFwd_surj, splitFwd_surj⟩
    simp [Module.finrank_pi_fintype, Fin.sum_univ_four])

private def tetraActions : Bool → Actions 3 tetraDims
  | true => (tetraCycle, fun
    | 0 => 1
    | 1 => tetraCycle
    | 2 => block2Cycle
    | 3 => tetraCycle)
  | false => (tetraFlip, fun
    | 0 => 1
    | 1 => tetraFlip
    | 2 => 1
    | 3 => tetraFlip)

private lemma tetraSplit_parity : HasParity tetraSplit := by
  intro t j
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, Pi.add_apply, hx, hy]
    split_ifs <;> abel
  | tmul x y =>
    ext k
    simp only [ite_apply, Pi.neg_apply]
    fin_cases j <;> fin_cases k <;> simp [tetraSplit, splitFwd, splitBilinFun] <;> ring

private lemma tetraActions_compat (i : Bool) : Compatible tetraSplit (tetraActions i) := by
  refine ⟨by cases i <;> rfl, fun t j => ?_⟩
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | tmul x y =>
    ext k
    rw [TensorProduct.congr_tmul]
    change splitBilinFun _ _ j k = (tetraActions i).2 j (splitBilinFun x y j) k
    cases i <;> fin_cases j <;> fin_cases k
    all_goals
      simp [tetraActions]
      try first | change _ = tetraFlip _ _ | change _ = tetraCycle _ _ | change _ = block2Cycle _ _
      simp [splitBilinFun, tetraFlip, tetraCycle, block2Cycle] <;> (try ring) <;> rfl

private lemma irred_dim1 (f : Bool → Coordinates 1 ≃ₗ[ℝ] Coordinates 1) :
    IrreducibleFamily f := fun U _ =>
  have := is_simple_module_of_finrank_eq_one (A := ℝ) (Module.finrank_fin_fun ℝ (n := 1))
  eq_bot_or_eq_top U

private lemma irred_dim2 (f : Bool → Coordinates 2 ≃ₗ[ℝ] Coordinates 2) (ht : f true = block2Cycle) :
    IrreducibleFamily f := by
  intro U hU
  refine or_iff_not_imp_left.2 fun hbot => ?_
  obtain ⟨v, hvU, hv0⟩ := U.exists_mem_ne_zero_of_ne_bot hbot
  have hli : LinearIndependent ℝ ![v, block2Cycle v] :=
    Matrix.linearIndependent_rows_of_det_ne_zero (A := .of ![v, block2Cycle v]) fun h => hv0 <| by
      rw [Matrix.det_fin_two] at h
      simp [block2Cycle] at h
      ext i; fin_cases i <;> simp <;> nlinarith [sq_nonneg (v 0 + v 1), sq_nonneg (v 0), sq_nonneg (v 1)]
  rw [eq_top_iff, ← hli.span_eq_top_of_card_eq_finrank (by simp), Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  fin_cases i
  exacts [hvU, ht ▸ hU true v hvU]

private lemma irred_dim3 (f : Bool → Coordinates 3 ≃ₗ[ℝ] Coordinates 3)
    (ht : f true = tetraCycle) (hf : f false = tetraFlip) : IrreducibleFamily f := by
  intro U hU
  refine or_iff_not_imp_left.2 fun hbot => ?_
  have hcyc : ∀ x ∈ U, tetraCycle x ∈ U := fun x hx => ht ▸ hU true x hx
  obtain ⟨v, hvU, hv0⟩ := U.exists_mem_ne_zero_of_ne_bot hbot
  have hnz : ∃ u ∈ U, u 0 ≠ 0 := by
    by_contra! h
    refine hv0 (funext fun i => ?_)
    fin_cases i
    exacts [h v hvU, h _ (hcyc v hvU), h _ (hcyc _ (hcyc v hvU))]
  obtain ⟨u, huU, hu0⟩ := hnz
  have hb0 : basis3 0 ∈ U := by
    refine (U.smul_mem_iff (mul_ne_zero two_ne_zero hu0)).1 ?_
    convert U.add_mem huU (hf ▸ hU false u huU : tetraFlip u ∈ U) using 1
    ext i; fin_cases i <;> simp [basis3, tetraFlip, two_mul]
  have h2 : tetraCycle (basis3 0) = basis3 2 := by ext i; fin_cases i <;> rfl
  have h1 : tetraCycle (basis3 2) = basis3 1 := by ext i; fin_cases i <;> rfl
  have hb2 := h2 ▸ hcyc _ hb0
  rw [eq_top_iff]
  intro w _
  rw [pi_eq_sum_univ' w]
  refine U.sum_mem fun i _ => U.smul_mem _ (?_ : basis3 i ∈ U)
  fin_cases i
  exacts [hb0, h1 ▸ hcyc _ hb2, hb2]

theorem OMA.solution : OMA.R_mo_337937_R1.H3 := by
  refine ⟨tetraSplit, tetraActions, rfl, rfl, tetraSplit_parity, tetraActions_compat,
    irred_dim3 _ rfl rfl, fun j => ?_, LinearEquiv.refl ℝ _, fun i x => by cases i <;> rfl⟩
  fin_cases j
  exacts [irred_dim1 _, irred_dim3 _ rfl rfl, irred_dim2 _ rfl, irred_dim3 _ rfl rfl]

end
