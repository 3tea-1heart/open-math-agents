import OMAStatements.S_mo_310963
import Mathlib

open OMA.S_mo_310963 in
theorem OMA.solution : type_of% @OMA.S_mo_310963.main := by
  intro G X _ _ _ _ F
  let := F.instAdd; let := F.instMod; let := singChainZGModule G X
  refine ⟨fun A _ n c => ?_,
    fun _ _ _ p φ => LinearMap.ext fun x => (congrArg φ (F.d_sq p x)).trans φ.map_zero,
    fun _ _ _ _ _ => rfl, fun p q hP A₁ A₂ A₃ _ _ _ i π hinj hsurj hexact => ?_⟩
  · have h : ∀ m x, singDiff G X A m x = ∑ k : Fin (m + 2), (-1 : ℤ) ^ k.val •
        Finsupp.mapDomain (fun σ : SingSimp X (m + 1) => σ.comp (faceMap m k)) x :=
      fun _ _ => AddMonoidHom.finsetSum_apply _ _ _
    simp only [h, Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_smul, Finset.smul_sum, smul_smul, ← pow_add,
      ← Finsupp.mapDomain_comp, Function.comp_def, ContinuousMap.comp_assoc]
    rw [← Fintype.sum_prod_type']
    refine Finset.sum_ninvolution (fun g => (g.1.predAbove g.2, g.2.succAbove g.1)) (fun ⟨i, j⟩ => ?_)
      (fun _ _ e => Fin.succAbove_ne _ _ (congrArg Prod.snd e)) (by simp)
      (fun _ => by simp [Fin.succAbove_succAbove_predAbove, Fin.predAbove_predAbove_succAbove])
    have key : (faceMap (n + 1) j).comp (faceMap n i) =
        (faceMap (n + 1) (j.succAbove i)).comp (faceMap n (i.predAbove j)) := by
      refine ContinuousMap.ext fun t => Subtype.ext ?_
      change Fin.insertNth (α := fun _ => ℝ) j 0 (Fin.insertNth (α := fun _ => ℝ) i 0 t.1) =
        Fin.insertNth (α := fun _ => ℝ) (j.succAbove i) 0 (Fin.insertNth (α := fun _ => ℝ) (i.predAbove j) 0 t.1)
      have := Fin.insertNth_apply_succAbove (α := fun _ => ℝ) (j.succAbove i) 0
        (Fin.insertNth (i.predAbove j) 0 t.1) (i.predAbove j)
      rw [Fin.succAbove_succAbove_predAbove, Fin.insertNth_apply_same] at this
      rw [Fin.insertNth_eq_iff, Fin.insertNth_eq_iff, Fin.removeNth_removeNth_eq_swap, Fin.removeNth_insertNth,
        Fin.removeNth_insertNth]
      exact ⟨this.symm, (Fin.insertNth_apply_same (α := fun _ => ℝ) (j.succAbove i) _ _).symm, rfl⟩
    rw [key, add_comm (i.predAbove j).val, Fin.neg_one_pow_succAbove_add_predAbove, add_comm j.val, neg_smul,
      add_neg_cancel]
  · have hmi : Function.Injective (mapCoeff G X i q) := Finsupp.mapRange_injective _ i.map_zero hinj
    refine ⟨fun _ _ e => LinearMap.ext fun x => hmi (LinearMap.congr_fun e x),
      fun ψ => Module.projective_lifting_property (mapCoeff G X π q) ψ
        (Finsupp.mapRange_surjective _ π.map_zero hsurj),
      le_antisymm ?_ fun ψ hψ => ?_⟩
    · rintro _ ⟨φ, rfl⟩
      exact LinearMap.ext fun x => Finsupp.ext fun σ => hexact.le ⟨φ x σ, rfl⟩
    · have hc : ∀ x, ψ x ∈ LinearMap.range (mapCoeff G X i q) := fun x =>
        (Finsupp.range_mapRange i i.map_zero).ge fun σ => hexact.ge (congrArg (fun θ => θ x σ) hψ :)
      exact ⟨(LinearEquiv.ofInjective _ hmi).symm.toLinearMap ∘ₗ ψ.codRestrict _ hc,
        LinearMap.ext fun _ => by simp⟩
