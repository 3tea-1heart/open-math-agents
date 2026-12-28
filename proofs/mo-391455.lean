import OMAStatements.S_mo_391455

section
open scoped TensorProduct
open OMA.S_mo_391455
open Coalgebra HopfAlgebra Bialgebra LinearMap WithConv

namespace OMA.RibbonAux

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]

private abbrev s : H →ₗ[k] H := antipode k
private abbrev d : H →ₗ[k] H ⊗[k] H := comul
private abbrev e : H →ₗ[k] k := counit
private abbrev flip : H ⊗[k] H ≃ₐ[k] H ⊗[k] H := Algebra.TensorProduct.comm k H H

private noncomputable def contract : H ⊗[k] H →ₗ[k] H :=
  mul' k H ∘ₗ s.rTensor H

private theorem contract_tmul (a b : H) :
    contract (a ⊗ₜ[k] b) = s (k := k) a * b := rfl

private theorem drinfeld_eq (X : H ⊗[k] H) :
    drinfeldU X = contract (flip X) := rfl

private noncomputable def leftE : H ⊗[k] H →ₐ[k] H :=
  (Algebra.TensorProduct.lid k H).toAlgHom.comp
    (Algebra.TensorProduct.map (counitAlgHom k H) (AlgHom.id k H))

private noncomputable def rightE : H ⊗[k] H →ₐ[k] H :=
  (Algebra.TensorProduct.rid k k H).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id k H) (counitAlgHom k H))

private theorem leftE_tmul (a b : H) : leftE (a ⊗ₜ[k] b) = e (k := k) a • b := rfl

private theorem rightE_tmul (a b : H) : rightE (a ⊗ₜ[k] b) = e (k := k) b • a := rfl

private theorem leftE_d (a : H) : leftE (d (k := k) a) = a :=
  (congrArg (TensorProduct.lid k H) (rTensor_counit_comul a)).trans (one_smul k a)

private theorem normalized {R : H ⊗[k] H} (qt : IsQuasitriangular k H R) :
    leftE R = 1 ∧ rightE R = 1 := by
  let φ := leftE.comp (Algebra.TensorProduct.map leftE (.id k H))
  let ψ := (rightE.comp (Algebra.TensorProduct.map (.id k H) leftE)).comp
    (Algebra.TensorProduct.assoc k k k H H H).toAlgHom
  have h (X : H ⊗[k] H) : φ (d.rTensor H X) = leftE X ∧ φ (R₁₃ k H X) = leftE X ∧
      φ (R₂₃ k H X) = leftE X ∧
      ψ ((Algebra.TensorProduct.assoc k k k H H H).symm (d.lTensor H X)) = rightE X ∧
      ψ (R₁₃ k H X) = rightE X ∧ ψ (R₁₂ k H X) = rightE X := by
    induction X with
    | tmul a b => simp [φ, ψ, R₁₂, R₁₃, R₂₃, leftE_d, leftE_tmul, rightE_tmul]
    | _ => simp_all [R₁₂, R₁₃, R₂₃, TensorProduct.tmul_add, TensorProduct.add_tmul]
  have ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := h R
  have key (f : H ⊗[k] H →ₐ[k] H) (h : f R = f R * f R) : f R = 1 :=
    (qt.isUnit_R.map f).mul_left_cancel (h.symm.trans (mul_one _).symm)
  constructor <;> apply key
  · simpa only [map_mul, h₁, h₂, h₃] using congrArg φ qt.comul_tensor_id
  · simpa only [map_mul, h₄, h₅, h₆] using congrArg ψ qt.id_tensor_comul

private theorem contract_d (a : H) :
    contract (d (k := k) a) = algebraMap k H (e (k := k) a) :=
  mul_antipode_rTensor_comul_apply (R := k) a

private abbrev sLeft : H ⊗[k] H →ₗ[k] H ⊗[k] H := s.rTensor H
private abbrev sBoth : H ⊗[k] H →ₗ[k] H ⊗[k] H := TensorProduct.map s s

private theorem firstContract_d (X : H ⊗[k] H) :
    contract.rTensor H (d.rTensor H X) = 1 ⊗ₜ[k] leftE X := by
  induction X <;> simp_all [TensorProduct.tmul_add, contract_d, leftE_tmul,
    Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]

private theorem lastContract_d (X : H ⊗[k] H) :
    TensorProduct.map s contract (d.lTensor H X) = s (k := k) (rightE X) ⊗ₜ[k] 1 := by
  induction X <;> simp_all [TensorProduct.add_tmul, contract_d, rightE_tmul,
    Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]

private theorem firstContract_mul (X Y : H ⊗[k] H) :
    contract.rTensor H (R₁₃ k H X * R₂₃ k H Y) = sLeft X * Y := by
  induction X <;> induction Y <;>
    simp_all [R₁₃, R₂₃, add_mul, mul_add, TensorProduct.tmul_add, contract_tmul, add_add_add_comm]

private theorem lastContract_mul (X Y : H ⊗[k] H) :
    TensorProduct.map s contract (Algebra.TensorProduct.assoc k k k H H H (R₁₃ k H X * R₁₂ k H Y)) =
      sBoth Y * sLeft X := by
  induction X <;> induction Y <;> simp_all [R₁₃, R₁₂, add_mul, mul_add, TensorProduct.add_tmul,
    contract_tmul, antipode_mul_antidistrib, add_add_add_comm]

private theorem inverse_relations {R : H ⊗[k] H} (qt : IsQuasitriangular k H R) :
    sLeft R * R = 1 ∧ R * sLeft R = 1 ∧ sBoth R = R := by
  have ⟨hl, hr⟩ := normalized qt
  have h₁ := congrArg (contract.rTensor H) qt.comul_tensor_id
  rw [firstContract_d, firstContract_mul, hl, ← Algebra.TensorProduct.one_def] at h₁
  have h₂ := congrArg (TensorProduct.map s contract ∘ Algebra.TensorProduct.assoc k k k H H H)
    qt.id_tensor_comul
  simp only [Function.comp, AlgEquiv.apply_symm_apply, lastContract_d, lastContract_mul, hr,
    antipode_one, ← Algebra.TensorProduct.one_def] at h₂
  have h₃ : sBoth R = R := left_inv_eq_right_inv h₂.symm h₁.symm
  rw [h₃] at h₂
  exact ⟨h₁.symm, h₂.symm, h₃⟩

private theorem flip_flip (X : H ⊗[k] H) : flip (flip X) = X := TensorProduct.comm_comm k H H X

private theorem contract_mul_tmul (X : H ⊗[k] H) (a b : H) :
    contract (X * (a ⊗ₜ[k] b)) = s (k := k) a * contract X * b := by
  induction X <;> simp_all [add_mul, mul_add, contract_tmul, antipode_mul_antidistrib, mul_assoc]

private theorem contract_comul_mul (a : H) (X : H ⊗[k] H) :
    contract (d (k := k) a * X) = algebraMap k H (e (k := k) a) * contract X := by
  induction X with
  | tmul x y =>
    rw [contract_mul_tmul, contract_d, contract_tmul, ← mul_assoc, ← Algebra.commutes, mul_assoc]
  | _ => simp_all [mul_add]

private theorem drinfeld_intertwines {R : H ⊗[k] H} (qt : IsQuasitriangular k H R) (x : H) :
    drinfeldU R * x = s (k := k) (s (k := k) x) * drinfeldU R := by
  let u := drinfeldU R
  let op : H →ₗ[k] Hᵐᵒᵖ := (MulOpposite.opLinearEquiv k).toLinearMap
  let f := toConv (op ∘ₗ mulLeft k u)
  let g := toConv (op ∘ₗ s)
  let j := toConv (op ∘ₗ s ∘ₗ s)
  let f' := toConv (op ∘ₗ mulRight k u ∘ₗ s ∘ₗ s)
  have hj : g * j = 1 := by
    have h := algHom_comp_convMul_distrib (antipodeAlgHomOp k H) (toConv .id) (toConv s)
    rw [id_mul_antipode] at h
    exact WithConv.ext (h.symm.trans (LinearMap.ext fun _ => (antipodeAlgHomOp k H).commutes _))
  have hf : f * g = f' * g := by
    ext a
    let r := ℛ k a
    rw [r.convMul_apply, r.convMul_apply]
    apply MulOpposite.unop_injective
    simp [f, g, f', op]
    have h : contract (flip R * flip (d (k := k) a)) = algebraMap k H (e (k := k) a) * u := by
      rw [← map_mul, qt.mul_comul_eq, map_mul, flip_flip, contract_comul_mul]
      rfl
    simp only [d, ← r.eq, map_sum, Algebra.TensorProduct.comm_tmul, Finset.mul_sum,
      contract_mul_tmul, ← drinfeld_eq, mul_assoc] at h
    rw [h]
    simp_rw [← mul_assoc, ← antipode_mul_antidistrib, ← Finset.sum_mul, ← map_sum,
      sum_antipode_mul_eq_algebraMap_counit r, Algebra.algebraMap_eq_smul_one, map_smul, antipode_one]
  have hh : f = f' := by
    simpa only [mul_assoc, hj, mul_one] using congrArg (· * j) hf
  exact MulOpposite.op_injective congr(($hh).ofConv x)

private theorem drinfeld_unit {R : H ⊗[k] H} (qt : IsQuasitriangular k H R) :
    IsUnit (drinfeldU R) := by
  let t : H ⊗[k] H →ₗ[k] H := mul' k H ∘ₗ (s ∘ₗ s).lTensor H ∘ₗ flip.toLinearMap
  have ht (X : H ⊗[k] H) : drinfeldU (R * sLeft (sBoth X)) = drinfeldU R * t X := by
    induction X with
    | tmul a b =>
      simp [t, drinfeld_eq, contract_mul_tmul]
      rw [← drinfeld_eq, ← drinfeld_intertwines qt, mul_assoc]
    | _ => simp_all [drinfeld_eq, mul_add]
  have ⟨_, hp, hs⟩ := inverse_relations qt
  have h : drinfeldU R * t R = 1 := by
    rw [← ht, hs, hp]
    simp [drinfeld_eq, Algebra.TensorProduct.one_def, contract_tmul]
  exact isUnit_iff_exists_and_exists.2 ⟨⟨_, h⟩, _, (drinfeld_intertwines qt (t R)).symm.trans h⟩

private theorem drinfeld_counit {R : H ⊗[k] H} (qt : IsQuasitriangular k H R) :
    e (k := k) (drinfeldU R) = 1 := by
  have h (X : H ⊗[k] H) : e (k := k) (drinfeldU X) = e (k := k) (leftE X) := by
    induction X <;> simp_all [drinfeld_eq, contract_tmul, leftE_tmul, mul_comm]
  rw [h, (normalized qt).1, counit_one]

private theorem contract_monodromy {R : H ⊗[k] H} (qt : IsQuasitriangular k H R) :
    contract (flip R * R) = drinfeldU R * s (k := k) (drinfeldU R) := by
  have h (X : H ⊗[k] H) :
      contract (flip R * X) = s (k := k) (drinfeldU X) * drinfeldU R := by
    induction X with
    | tmul a b =>
      simp [drinfeld_eq, contract_mul_tmul, contract_tmul, antipode_mul_antidistrib, mul_assoc]
      rw [← drinfeld_eq, drinfeld_intertwines qt]
    | _ => simp_all [drinfeld_eq, mul_add, add_mul]
  have fixU : s (k := k) (s (k := k) (drinfeldU R)) = drinfeldU R :=
    (drinfeld_unit qt).mul_right_cancel (drinfeld_intertwines qt (drinfeldU R)).symm
  rw [h, drinfeld_intertwines qt (s (k := k) (drinfeldU R)), fixU]

private theorem ax2_identity {R : H ⊗[k] H} (qt : IsQuasitriangular k H R)
    {v : H} (hv : Ax2 qt v) :
    s (k := k) v * v =
      algebraMap k H (e (k := k) v) * (drinfeldU R * s (k := k) (drinfeldU R)) := by
  have hv' : flip R * R * d (k := k) v = v ⊗ₜ[k] v := (Units.eq_inv_mul_iff_mul_eq _).1 hv
  have h : flip R * flip (d (k := k) v) = d (k := k) v * flip R := by
    simpa only [map_mul, flip_flip] using congrArg (flip (k := k) (H := H)) (qt.mul_comul_eq v)
  rw [mul_assoc, qt.mul_comul_eq, ← mul_assoc, h, mul_assoc] at hv'
  rw [← contract_tmul, ← hv', contract_comul_mul, contract_monodromy qt]

end OMA.RibbonAux

open OMA.RibbonAux in
theorem OMA.solution : type_of% @OMA.S_mo_391455.main := by
  intro k H _ _ _ R qt v _
  have hu := drinfeld_counit qt
  have hS : IsUnit (s (k := k) (drinfeldU R)) :=
    ((drinfeld_unit qt).map (antipodeAlgHomOp k H)).unop
  constructor
  · rintro ⟨h₁, h₂⟩
    change v ^ 2 = drinfeldU R * s (k := k) (drinfeldU R) at h₁
    have hv : IsUnit v := (isUnit_pow_iff two_ne_zero).mp (h₁.symm ▸ (drinfeld_unit qt).mul hS)
    have h := ax2_identity qt h₂
    have he : e (k := k) v = 1 :=
      (show e (k := k) v * e (k := k) v = e (k := k) v by
        simpa [hu] using congrArg (e (k := k) (H := H)) h).symm.trans
        (by simpa [pow_two, hu] using congrArg (e (k := k) (H := H)) h₁)
    exact hv.mul_right_cancel (by simpa [he, ← h₁, pow_two] using h)
  · rintro ⟨h₂, h₃, h₄⟩
    change e (k := k) v = 1 at h₃
    change s (k := k) v = v at h₄
    simpa [Ax1, pow_two, h₃, h₄] using ax2_identity qt h₂

end
