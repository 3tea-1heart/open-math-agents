import OMAStatements.S_mo_235577
import Mathlib

-- Credit: @pankajarm

namespace OMA.S_mo_235577

open IsLocalRing Submodule Submodule.Quotient Pointwise

theorem not_serre {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] :
    ¬ IsSerreSubcategory R (WeaklyFinite R) := by
  intro h
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hϖ0 : algebraMap R (FractionRing R) ϖ ≠ 0 := by simpa using hϖ.ne_zero
  let N := LinearMap.range (Algebra.linearMap R (FractionRing R))
  have hS : WeaklyFiniteClass R {M | Module.Finite R M.carrier ∨
      mTorsion R M.carrier = ⊤ ∧ Module.Finite R (ResidueField R →ₗ[R] M.carrier)} := by
    refine ⟨fun M h => h.elim (fun _ => inferInstance) (·.2), ?_, fun M _ => ?_, ?_⟩
    · rintro M (hf | ⟨ht, -⟩) hnt r hr hreg
      · rw [← Submodule.map_top]
        have := nontrivial_quotSMulTop_of_mem_maximalIdeal M.carrier hr
        exact ⟨Or.inl inferInstance, this, Module.supportDim_quotSMulTop_succ_eq_supportDim
          (.of_right_eq_zero_of_smul hreg) hr⟩
      · obtain ⟨x, hx⟩ := exists_ne (0 : M.carrier)
        obtain ⟨n, hn⟩ : x ∈ mTorsion R M.carrier := ht ▸ trivial
        exact (hx ((IsSMulRegular.pow n (.of_right_eq_zero_of_smul hreg)).right_eq_zero_of_smul
          (hn _ (Ideal.pow_mem_pow hr n)))).elim
    · exact (Set.toFinite {⊥, maximalIdeal R}).subset fun p hp =>
        or_iff_not_imp_left.2 fun h => eq_maximalIdeal (hp.isPrime.isMaximal h)
    · rintro M (hf | ⟨ht, -⟩)
      · exact Or.inl inferInstance
      · have := Submodule.Quotient.subsingleton_iff.2 ht
        exact Or.inl inferInstance
  have htor : mTorsion R (FractionRing R ⧸ N) = ⊤ := by
    refine eq_top_iff.2 fun x _ => ?_
    obtain ⟨z, rfl⟩ := mk_surjective _ x
    obtain ⟨⟨a, b, hb⟩, e⟩ := IsLocalization.surj (nonZeroDivisors R) z
    obtain ⟨n, hn⟩ := exists_maximalIdeal_pow_eq_of_principal R inferInstance (Ideal.span {b})
      (by simpa using nonZeroDivisors.ne_zero hb)
    refine ⟨n, fun c hc => ?_⟩
    obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton.1 (hn ▸ hc)
    rw [← mk_smul, Quotient.mk_eq_zero]
    exact ⟨d * a, by simp [Algebra.smul_def, ← e]; ring⟩
  have hfin : Module.Finite R (ResidueField R →ₗ[R] FractionRing R ⧸ N) := by
    refine .of_surjective ((span R {mk (p := N) (algebraMap R _ ϖ)⁻¹}).subtype.compRight R)
      fun φ => ⟨φ.codRestrict _ fun y => ?_, rfl⟩
    obtain ⟨r, rfl⟩ := residue_surjective y
    change φ (algebraMap R _ r) ∈ _
    rw [Algebra.algebraMap_eq_smul_one r, map_smul]
    refine smul_mem _ _ ?_
    have h1 : ϖ • φ 1 = 0 := by
      rw [← map_smul, ← Algebra.algebraMap_eq_smul_one]
      exact (congrArg φ ((residue_eq_zero_iff ϖ).2 hϖ.not_isUnit)).trans (map_zero _)
    obtain ⟨z, hz⟩ := mk_surjective _ (φ 1)
    rw [← hz, ← mk_smul, Quotient.mk_eq_zero] at h1
    obtain ⟨c, hc⟩ := h1
    change algebraMap R _ c = ϖ • z at hc
    refine mem_span_singleton.2 ⟨c, ?_⟩
    rw [← hz, ← mk_smul, Algebra.smul_def, hc, Algebra.smul_def, mul_comm, inv_mul_cancel_left₀ hϖ0]
  obtain ⟨S, hS, hK⟩ := (h (.mk R) (.mk (FractionRing R)) (.mk (FractionRing R ⧸ N))
    (Algebra.linearMap R _) N.mkQ (IsFractionRing.injective R _) (mkQ_surjective _) (ker_mkQ _)).2
    ⟨⟨_, hS, .inl (.self R)⟩, ⟨_, hS, .inr ⟨htor, hfin⟩⟩⟩
  obtain ⟨-, hnt, -⟩ := hS.2.1 _ hK (inferInstanceAs (Nontrivial (FractionRing R))) ϖ hϖ.not_isUnit
    fun (x : FractionRing R) hx => (smul_eq_zero.1 hx).resolve_left hϖ.ne_zero
  refine Quotient.nontrivial_iff.1 hnt (LinearMap.range_eq_top.2 fun x : FractionRing R =>
    ⟨((algebraMap R _ ϖ)⁻¹ * x : FractionRing R), ?_⟩)
  change ϖ • (_ : FractionRing R) = x
  rw [Algebra.smul_def, mul_inv_cancel_left₀ hϖ0]

end OMA.S_mo_235577

theorem OMA.solution : type_of% @OMA.S_mo_235577.main :=
  ⟨PowerSeries ℚ, inferInstance, inferInstance, inferInstance, inferInstance,
    OMA.S_mo_235577.not_serre⟩
