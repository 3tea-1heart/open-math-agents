import OMAStatements.S_mo_220235

open scoped TensorProduct
open OMA.S_mo_220235

namespace OMA.HodgeTensor

private theorem contraction_complexify {V W : Type} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W] (t : Module.Dual ℚ V ⊗[ℚ] W) :
    dualTensorHom ℂ (ℂ ⊗[ℚ] V) (ℂ ⊗[ℚ] W) (complexify t) =
      (dualTensorHom ℚ V W t).baseChange ℂ := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add, LinearMap.baseChange_add, hs, ht]
  | tmul φ y =>
    apply LinearMap.ext
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x x' hx hx' => rw [map_add, map_add, hx, hx']
    | tmul z v =>
      change (φ v • z) • ((1 : ℂ) ⊗ₜ[ℚ] y) = z ⊗ₜ[ℚ] (φ v • y)
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, TensorProduct.smul_tmul]

private theorem typeZero_iff {U T : Type} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ U]
    {P : ℤ × ℤ → Submodule ℂ U} (hP : DirectSum.IsInternal P)
    (Q : ℤ × ℤ → Submodule ℂ T) (t : Module.Dual ℂ U ⊗[ℂ] T) :
    t ∈ typeZero P Q ↔ ∀ a, ∀ x ∈ P a, dualTensorHom ℂ U T t x ∈ Q a := by
  classical
  constructor
  · intro ht a x hx
    induction ht using Submodule.span_induction with
    | mem s hs =>
      obtain ⟨b, φ, y, hφ, hy, rfl⟩ := hs
      rw [dualTensorHom_apply]
      by_cases hab : a = b
      · subst b
        exact (Q a).smul_mem _ hy
      · rw [hφ a hab x hx, zero_smul]
        exact (Q a).zero_mem
    | zero => simp
    | add s r _ _ hs hr =>
      rw [map_add, LinearMap.add_apply]
      exact (Q a).add_mem hs hr
    | smul c s _ hs =>
      rw [map_smul, LinearMap.smul_apply]
      exact (Q a).smul_mem c hs
  · intro ht
    -- 拼接各分量的基。即使双次数的指标集无限，整体基仍是有限的。
    let b := fun i => Module.Free.chooseBasis ℂ (P i)
    let B := hP.collectedBasis b
    let _ := FiniteDimensional.fintypeBasisIndex B
    let F := dualTensorHom ℂ U T t
    have expansion : (∑ i, B.coord i ⊗ₜ[ℂ] F (B i)) = t := by
      apply (dualTensorHom_bijective (R := ℂ) (M := U) (N := T)).injective
      apply LinearMap.ext
      intro x
      rw [map_sum, LinearMap.sum_apply]
      simp only [dualTensorHom_apply, Module.Basis.coord_apply, ← F.map_smul,
        ← map_sum F, B.sum_repr]
      rfl
    rw [← expansion]
    apply Submodule.sum_mem
    intro i _
    refine Submodule.subset_span ⟨i.1, B.coord i, F (B i), ?_, ?_, rfl⟩
    · intro a ha x hx
      exact hP.collectedBasis_repr_of_mem_ne b ha hx
    · exact ht i.1 (B i) (hP.collectedBasis_mem b i)

end OMA.HodgeTensor

open OMA.HodgeTensor

theorem OMA.solution : type_of% @OMA.S_mo_220235.main := by
  intro V W _ _ _ _ _ P Q hP
  have htype (t : Module.Dual ℚ V ⊗[ℚ] W) :
      complexify t ∈ typeZero P Q ↔ preserves P Q (dualTensorHom ℚ V W t) := by
    rw [typeZero_iff hP Q, contraction_complexify]
    rfl
  refine ⟨htype, ?_⟩
  intro Z _ _ cl
  have bij := dualTensorHom_bijective (R := ℚ) (M := V) (N := W)
  -- 通过第一同构定理把模核的对应与像中的张量逐一配对。
  have hquot (t : Module.Dual ℚ V ⊗[ℚ] W) :
      t ∈ LinearMap.range cl ↔ ∃! z : Z ⧸ LinearMap.ker cl,
        dualTensorHom ℚ V W (cl.quotKerEquivRange z).val = dualTensorHom ℚ V W t := by
    constructor
    · intro ht
      obtain ⟨z, hz⟩ := cl.quotKerEquivRange.surjective ⟨t, ht⟩
      refine ⟨z, congrArg (fun u : LinearMap.range cl => dualTensorHom ℚ V W u.val) hz, ?_⟩
      intro z' hz'
      apply cl.quotKerEquivRange.injective
      rw [hz]
      exact Subtype.ext (bij.injective hz')
    · rintro ⟨z, hz, _⟩
      rw [← bij.injective hz]
      exact (cl.quotKerEquivRange z).property
  constructor
  · intro h f
    obtain ⟨t, rfl⟩ := bij.surjective f
    exact (htype t).symm.trans ((h t).trans (hquot t))
  · intro h t
    exact (htype t).trans ((h _).trans (hquot t).symm)
