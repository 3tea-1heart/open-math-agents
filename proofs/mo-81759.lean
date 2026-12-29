import OMAStatements.S_mo_81759

open AlgebraicGeometry CategoryTheory Opposite OMA.S_mo_81759

-- 对每个环 R，用 Γ 与 Spec 的伴随将 Hom(R, Γ(-)) 表示为仿射概形。
private theorem functions_sheaf :
    Presheaf.IsSheaf Scheme.etaleTopology.{0} Scheme.Γ := by
  have hle : Scheme.etaleTopology.{0} ≤ Scheme.fppfTopology := by
    apply Scheme.grothendieckTopology_monotone (Q := @Flat ⊓ @LocallyOfFinitePresentation)
    intro X Y f hf
    exact ⟨inferInstance, inferInstance⟩
  have : Scheme.etaleTopology.{0}.Subcanonical := .of_le hle
  intro R
  let rep : (Scheme.Γ ⋙ coyoneda.obj (op R)).RepresentableBy (Spec R) :=
    { homEquiv := fun {X} =>
        (ΓSpec.adjunction.homEquiv X (op R)).symm.trans (opEquiv _ _)
      homEquiv_comp := by
        intro X Y f g
        exact congrArg Quiver.Hom.unop
          (ΓSpec.adjunction.homEquiv_naturality_left_symm (Y := op R) f g) }
  have := rep.isRepresentable
  exact GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _

private theorem closure_galois (k : Type) [Field k] [CharZero k] :
    IsGalois k (AlgebraicClosure k) := ⟨⟩

private theorem rational_closure_galois : IsGalois ℚ Ω := closure_galois ℚ

-- 在有限组元素中加入一个高阶本原单位根，再取 Galois 闭包。
private theorem large_extension (s : Finset Ω) (n : ℕ) :
    ∃ L : FiniteGaloisIntermediateField ℚ Ω,
      n < Module.finrank ℚ L ∧ ∀ x ∈ s, x ∈ L.toIntermediateField := by
  classical
  obtain ⟨p, hnp, hp⟩ := Nat.exists_infinite_primes (n + 2)
  have : NeZero p := ⟨hp.ne_zero⟩
  have := rational_closure_galois
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω p
  let t := insert z s
  let L := FiniteGaloisIntermediateField.adjoin ℚ (t : Set Ω)
  have hmem : ∀ x ∈ t, x ∈ L.toIntermediateField :=
    fun _ h => FiniteGaloisIntermediateField.subset_adjoin ℚ (t : Set Ω) h
  refine ⟨L, ?_, fun x hx => hmem x (Finset.mem_insert_of_mem hx)⟩
  let w : L := ⟨z, hmem z (Finset.mem_insert_self _ _)⟩
  have hw : IsPrimitiveRoot w p :=
    IsPrimitiveRoot.of_map_of_injective (f := L.toIntermediateField.val) hz
      L.toIntermediateField.val.injective
  have hdeg := hw.lcm_totient_le_finrank (IsPrimitiveRoot.one (M := L))
    (Polynomial.cyclotomic.irreducible_rat (Nat.lcm_pos hp.pos Nat.one_pos))
  rw [Nat.lcm_one_right, Nat.totient_prime hp] at hdeg
  exact lt_of_lt_of_le (by omega) hdeg

theorem OMA.solution : type_of% @OMA.S_mo_81759.main := by
  classical
  have := rational_closure_galois
  let e : geometricH0 ≃+* Ω := (Scheme.ΓSpecIso (.of Ω)).commRingCatIsoToRingEquiv
  have he (σ : Ω ≃ₐ[ℚ] Ω) (x : geometricH0) : e (pull σ x) = σ (e x) :=
    ConcreteCategory.congr_hom
      (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom σ.toRingEquiv.toRingHom)) x
  refine ⟨functions_sheaf, e, he, ?_, ?_, ?_, ?_, ?_⟩
  · intro K x
    have h : e x ∈ K ↔ ∀ σ ∈ K.fixingSubgroup, σ (e x) = e x := by
      rw [← IntermediateField.mem_fixedField_iff, InfiniteGalois.fixedField_fixingSubgroup]
    simp only [h, ← he, e.injective.eq_iff]
  · intro L _ _
    refine ⟨IsGalois.normalBasis ℚ L, ?_⟩
    intro σ τ
    apply e.injective
    rw [he, e.apply_symm_apply, e.apply_symm_apply, IsGalois.normalBasis_apply τ,
      IsGalois.normalBasis_apply (σ.restrictNormal L * τ), AlgEquiv.mul_apply]
    exact (AlgEquiv.restrictNormal_commutes σ L (τ (IsGalois.normalBasis ℚ L 1))).symm
  · intro s n
    obtain ⟨L, hn, hs⟩ := large_extension (s.image e) n
    exact ⟨L, hn, fun x hx => hs _ (Finset.mem_image_of_mem e hx)⟩
  · intro x
    obtain ⟨E, -, hs⟩ := large_extension {e x} 0
    let L := E.toIntermediateField
    have : IsGalois ℚ L := E.isGalois
    have : FiniteDimensional ℚ L := E.finiteDimensional
    let y : L := ⟨e x, hs (e x) (Finset.mem_singleton_self _)⟩
    refine (Set.finite_range (fun τ : L ≃ₐ[ℚ] L => e.symm (τ y : Ω))).subset ?_
    rintro _ ⟨σ, rfl⟩
    refine ⟨σ.restrictNormal L, ?_⟩
    apply e.injective
    rw [e.apply_symm_apply, he]
    exact AlgEquiv.restrictNormal_apply L σ y
  · intro n
    obtain ⟨E, hn, -⟩ := large_extension ∅ n
    let L := E.toIntermediateField
    have : IsGalois ℚ L := E.isGalois
    have : FiniteDimensional ℚ L := E.finiteDimensional
    have hc : Fintype.card (Fin n) ≤ Fintype.card (L ≃ₐ[ℚ] L) := by
      rw [Fintype.card_fin, Fintype.card_eq_nat_card, IsGalois.card_aut_eq_finrank]
      exact hn.le
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hc
    obtain ⟨y, hy⟩ := exists_linearIndependent_algEquiv_apply ℚ L
    -- 将有限 Galois 群中选出的 n 个自同构提升到绝对 Galois 群。
    refine ⟨e.symm (algebraMap L Ω y), fun i => (f i).liftNormal Ω, ?_⟩
    simp only [he, e.apply_symm_apply, AlgEquiv.liftNormal_commutes]
    exact (hy.comp f f.injective).map' L.val.toLinearMap
      (LinearMap.ker_eq_bot_of_injective L.val.injective)
