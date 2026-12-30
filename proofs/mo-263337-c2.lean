import OMAStatements.S_mo_263337_c2

open scoped ComplexOrder

theorem OMA.solution : type_of% @OMA.S_mo_263337_c2.main := by
  intro X _ _ _ H K _ _ _ _ _ _ _ _ _ _ _ _ T hc
  let e₀ : (H ⧸ T.ker) ≃ₗ[C(X, ℂ)] T.range := (T : H →ₗ[C(X, ℂ)] K).quotKerEquivRange
  have he : ∀ x : H, (e₀ (Submodule.Quotient.mk x) : K) = T x := fun x =>
    (T : H →ₗ[C(X, ℂ)] K).quotKerEquivRange_apply_mk x
  let S : H →L[ℂ] K := T.restrictScalars ℂ
  have hS : ∀ x, S x = T x := fun _ => rfl
  -- the map onto the range, over the complex numbers
  let R : H →L[ℂ] S.range := S.rangeRestrict
  have : CompleteSpace S.range := hc
  have hR : Function.Surjective R := by
    rintro ⟨y, x, rfl⟩
    exact ⟨x, rfl⟩
  obtain ⟨C, hC, hpre⟩ := R.exists_preimage_norm_le hR
  have up : ∀ q : H ⧸ T.ker, ‖(e₀ q : K)‖ ≤ (‖S‖ + 1) * ‖q‖ := by
    intro q
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hp : 0 < ‖S‖ + 1 := by positivity
    obtain ⟨x, rfl, hx⟩ := Submodule.Quotient.norm_mk_lt q (div_pos hε hp)
    rw [he, ← hS]
    calc ‖S x‖ ≤ ‖S‖ * ‖x‖ := S.le_opNorm x
      _ ≤ (‖S‖ + 1) * ‖x‖ := by gcongr; linarith
      _ ≤ (‖S‖ + 1) * (‖(Submodule.Quotient.mk x : H ⧸ T.ker)‖ + ε / (‖S‖ + 1)) := by gcongr
      _ = _ := by field_simp
  have low : ∀ q : H ⧸ T.ker, ‖q‖ ≤ C * ‖(e₀ q : K)‖ := by
    intro q
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨z, hz, hzn⟩ := hpre (R x)
    have h1 : T z = T x := congrArg Subtype.val hz
    have h2 : (Submodule.Quotient.mk x : H ⧸ T.ker) = Submodule.Quotient.mk z := by
      rw [Submodule.Quotient.eq]
      simp [h1]
    rw [he, h2]
    exact (Submodule.Quotient.norm_mk_le _ z).trans hzn
  refine ⟨⟨⟨e₀, ?_, ?_⟩, he⟩, ?_⟩
  · exact AddMonoidHomClass.continuous_of_bound e₀.toAddEquiv.toAddMonoidHom (‖S‖ + 1) up
  · refine AddMonoidHomClass.continuous_of_bound e₀.symm.toAddEquiv.toAddMonoidHom C fun y => ?_
    have := low (e₀.symm y)
    rw [e₀.apply_symm_apply] at this
    exact this
  · have hz : ∀ (z : ℂ) (q : H ⧸ T.ker), (e₀ (z • q) : K) = z • (e₀ q : K) := by
      intro z q
      rw [← algebraMap_smul C(X, ℂ) z q, map_smul, Submodule.coe_smul, algebraMap_smul]
    refine ⟨fun q => ‖(e₀ q : K)‖, ?_, C⁻¹, ‖S‖ + 1, inv_pos.2 hC, by positivity, fun q => ⟨?_, up q⟩⟩
    · exact
        letI : Norm (H ⧸ T.ker) := ⟨fun q => ‖(e₀ q : K)‖⟩
        { inner := fun p q => inner C(X, ℂ) (e₀ p : K) (e₀ q : K)
          inner_add_right := by intro x y z; simp
          inner_self_nonneg := CStarModule.inner_self_nonneg
          inner_self := by intro x; simp [CStarModule.inner_self]
          inner_op_smul_right := by intro a x y; simp
          inner_smul_right_complex := by
            intro z x y
            rw [hz, CStarModule.inner_smul_right_complex]
          star_inner := fun x y => CStarModule.star_inner _ _
          norm_eq_sqrt_norm_inner_self := fun x =>
            CStarModule.norm_eq_sqrt_norm_inner_self (A := C(X, ℂ)) (e₀ x : K) }
    · rw [inv_mul_le_iff₀ hC]
      exact low q
