import OMAStatements.S_mo_21751_c2

namespace OMA.P_mo_21751_c2
open CategoryTheory AlgebraicGeometry Opposite TensorProduct OMA.S_mo_21751_c2 Limits

lemma amalg {k K L : Type} [Field k] [Field K] [Field L] (i : k →+* K) (j : k →+* L) :
    ∃ (Ω : Type) (_ : Field Ω) (a : K →+* Ω) (b : L →+* Ω), a.comp i = b.comp j := by
  let := i.toAlgebra
  let := j.toAlgebra
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (K ⊗[k] L)
  refine ⟨(K ⊗[k] L) ⧸ m, Ideal.Quotient.field m,
    (Ideal.Quotient.mk m).comp (Algebra.TensorProduct.includeLeft : K →ₐ[k] K ⊗[k] L).toRingHom,
    (Ideal.Quotient.mk m).comp (Algebra.TensorProduct.includeRight : L →ₐ[k] K ⊗[k] L).toRingHom,
    ?_⟩
  ext x
  have h1 := (Algebra.TensorProduct.includeLeft : K →ₐ[k] K ⊗[k] L).commutes x
  have h2 := (Algebra.TensorProduct.includeRight : L →ₐ[k] K ⊗[k] L).commutes x
  exact congrArg (Ideal.Quotient.mk m) (h1.trans h2.symm)

variable {X : Scheme.{0}ᵒᵖ ⥤ Type}

lemma map_comp_field {k K L : Type} [Field k] [Field K] [Field L] (i : k →+* K) (a : K →+* L)
    (x : X.obj (op (Spec (CommRingCat.of k)))) :
    X.map (Spec.map (CommRingCat.ofHom (a.comp i))).op x =
      X.map (Spec.map (CommRingCat.ofHom a)).op (X.map (Spec.map (CommRingCat.ofHom i)).op x) := by
  rw [CommRingCat.ofHom_comp, Spec.map_comp, op_comp, X.map_comp]
  rfl

lemma samePoint_equiv : Equivalence (SamePoint (X := X)) := by
  refine ⟨fun p => ?_, ?_, ?_⟩
  · let := p.field
    exact ⟨p.K, p.field, RingHom.id _, RingHom.id _, rfl⟩
  · rintro p q ⟨Ω, hΩ, i, j, h⟩
    exact ⟨Ω, hΩ, j, i, h.symm⟩
  · rintro p q r ⟨Ω, hΩ, i, j, h⟩ ⟨Ω', hΩ', i', j', h'⟩
    let := p.field
    let := q.field
    let := r.field
    obtain ⟨Ω'', hΩ'', a, b, hab⟩ := amalg j i'
    refine ⟨Ω'', hΩ'', a.comp i, b.comp j', ?_⟩
    rw [map_comp_field, map_comp_field, h, ← h', ← map_comp_field, ← map_comp_field, hab]

lemma nat_apply {U A B : Scheme.{0}} (π : yoneda.obj U ⟶ X) (g : B ⟶ A) (f : A ⟶ U) :
    X.map g.op (π.app (op A) f) = π.app (op B) (g ≫ f) :=
  (NatTrans.naturality_apply π g.op f).symm

lemma onPoints_eq_iff {R U : Scheme.{0}} {s t : R ⟶ U} {π : yoneda.obj U ⟶ X}
    (h : IsPresentation s t π) (u v : U) :
    onPoints π u = onPoints π v ↔ ∃ r : R, s r = u ∧ t r = v := by
  have hq : onPoints π u = onPoints π v ↔ SamePoint
      ⟨U.residueField u, π.app _ (U.fromSpecResidueField u)⟩
      ⟨U.residueField v, π.app _ (U.fromSpecResidueField v)⟩ :=
    Quot.eq.trans samePoint_equiv.eqvGen_iff
  rw [hq]
  constructor
  · rintro ⟨Ω, hΩ, i, j, e⟩
    have e' : π.app (op (Spec (CommRingCat.of Ω)))
        (Spec.map (CommRingCat.ofHom i) ≫ U.fromSpecResidueField u) =
        π.app (op (Spec (CommRingCat.of Ω)))
        (Spec.map (CommRingCat.ofHom j) ≫ U.fromSpecResidueField v) := by
      rw [← nat_apply, ← nat_apply]; exact e
    obtain ⟨g, h1, h2⟩ := Types.exists_of_isPullback
      (h.isPullback.map ((evaluation _ _).obj (op (Spec (CommRingCat.of Ω))))) _ _ e'
    change (Spec (CommRingCat.of Ω) ⟶ R) at g
    change g ≫ s = _ at h1
    change g ≫ t = _ at h2
    obtain ⟨c⟩ : Nonempty (Spec (CommRingCat.of Ω)) := ⟨IsLocalRing.closedPoint Ω⟩
    refine ⟨g c, ?_, ?_⟩
    · rw [← Scheme.Hom.comp_apply, h1, Scheme.Hom.comp_apply]
      exact Scheme.fromSpecResidueField_apply _ _
    · rw [← Scheme.Hom.comp_apply, h2, Scheme.Hom.comp_apply]
      exact Scheme.fromSpecResidueField_apply _ _
  · rintro ⟨r, rfl, rfl⟩
    refine ⟨R.residueField r, inferInstance, (s.residueFieldMap r).hom, (t.residueFieldMap r).hom, ?_⟩
    change X.map (Spec.map (s.residueFieldMap r)).op _ = X.map (Spec.map (t.residueFieldMap r)).op _
    refine (nat_apply π (Spec.map (s.residueFieldMap r)) (U.fromSpecResidueField (s r))).trans
      (Eq.trans ?_
        (nat_apply π (Spec.map (t.residueFieldMap r)) (U.fromSpecResidueField (t r))).symm)
    rw [Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField,
      Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h.isPullback.w
      (op (Spec (R.residueField r)))) (R.fromSpecResidueField r)

lemma cover_exists {T : Scheme.{0}} {S : Sieve T} (hS : S ∈ Scheme.etaleTopology T) (x : T) :
    ∃ (V : Scheme.{0}) (g : V ⟶ T) (y : V), S.arrows g ∧ g y = x := by
  have h1 : ∃ 𝒰 : Scheme.Cover.{0} (Scheme.precoverage @Etale) T,
      Presieve.ofArrows 𝒰.X 𝒰.f ≤ S.arrows := Scheme.mem_grothendieckTopology_iff.1 hS
  obtain ⟨𝒰, hle⟩ := h1
  have h2 : ∃ i, ∃ y : 𝒰.X i, 𝒰.f i y = x :=
    ((Scheme.ofArrows_mem_precoverage_iff (P := @Etale)).1 𝒰.mem₀).1 x
  obtain ⟨i, y, hy⟩ := h2
  exact ⟨𝒰.X i, 𝒰.f i, y, hle _ _ (Presieve.ofArrows.mk i), hy⟩

lemma onPoints_surjective {R U : Scheme.{0}} {s t : R ⟶ U} {π : yoneda.obj U ⟶ X}
    (h : IsPresentation s t π) : Function.Surjective (onPoints π) := by
  rintro ⟨p⟩
  let := p.field
  obtain ⟨V, g, y, ⟨f, hf⟩, -⟩ :=
    cover_exists (h.surjective.imageSieve_mem p.x) (IsLocalRing.closedPoint p.K)
  change V ⟶ U at f
  refine ⟨f y, Quot.sound ⟨V.residueField y, inferInstance, (f.residueFieldMap y).hom,
    (Spec.preimage (V.fromSpecResidueField y ≫ g)).hom, ?_⟩⟩
  have e1 : X.map (Spec.map (f.residueFieldMap y)).op
      (π.app (op (Spec (U.residueField (f y)))) (U.fromSpecResidueField (f y))) =
      π.app (op (Spec (V.residueField y))) (V.fromSpecResidueField y ≫ f) := by
    refine (nat_apply π (Spec.map (f.residueFieldMap y)) (U.fromSpecResidueField (f y))).trans ?_
    rw [Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]
  have e2 : X.map (Spec.map (Spec.preimage (V.fromSpecResidueField y ≫ g))).op p.x =
      π.app (op (Spec (V.residueField y))) (V.fromSpecResidueField y ≫ f) := by
    rw [Spec.map_preimage, op_comp, X.map_comp]
    refine Eq.trans ?_ (nat_apply π (V.fromSpecResidueField y) f)
    exact congrArg (X.map (V.fromSpecResidueField y).op) hf.symm
  exact e1.trans e2.symm

/-- An étale surjection of schemes gives a presentation of its target. -/
lemma presentation_of_etale {U S : Scheme.{0}} (f : U ⟶ S) [Etale f] [Surjective f] :
    IsPresentation (pullback.fst f f) (pullback.snd f f) (yoneda.map f) where
  isSheaf := by
    have : Scheme.etaleTopology.{0}.Subcanonical :=
      .of_le Scheme.etaleTopology_le_proetaleTopology
    rw [isSheaf_iff_isSheaf_of_type]
    exact GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _
  surjective := ⟨fun {T} x => by
    change T ⟶ S at x
    refine (Scheme.mem_grothendieckTopology_iff (P := @Etale)).2 ⟨(pullback.snd f x).cover (P := @Etale) inferInstance, ?_⟩
    rintro _ _ ⟨i⟩
    exact ⟨pullback.fst f x, show pullback.fst f x ≫ f = pullback.snd f x ≫ x from pullback.condition⟩⟩
  isPullback := (IsPullback.of_hasPullback f f).map yoneda
  etale_s := inferInstance
  etale_t := inferInstance

noncomputable abbrev f : Spec (CommRingCat.of ℂ) ⟶ Spec (CommRingCat.of ℝ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ))

instance : Etale f := by
  apply HasRingHomProperty.Spec_iff.mpr
  exact RingHom.etale_algebraMap.2 ⟨(Algebra.FormallyEtale.iff_isSeparable ℝ ℂ).2 inferInstance,
    Algebra.FinitePresentation.of_finiteType.1 inferInstance⟩

instance : Surjective f := ⟨fun _ => ⟨IsLocalRing.closedPoint ℂ, Subsingleton.elim (α := PrimeSpectrum ℝ) _ _⟩⟩

lemma two_primes : ∃ p q : PrimeSpectrum (ℂ ⊗[ℝ] ℂ), p ≠ q := by
  let m₁ : ℂ ⊗[ℝ] ℂ →ₐ[ℝ] ℂ := Algebra.TensorProduct.lift (AlgHom.id ℝ ℂ) (AlgHom.id ℝ ℂ)
    (fun _ _ => Commute.all _ _)
  let m₂ : ℂ ⊗[ℝ] ℂ →ₐ[ℝ] ℂ := Algebra.TensorProduct.lift (AlgHom.id ℝ ℂ)
    (Complex.conjAe : ℂ →ₐ[ℝ] ℂ) (fun _ _ => Commute.all _ _)
  refine ⟨⟨RingHom.ker m₁, RingHom.ker_isPrime _⟩, ⟨RingHom.ker m₂, RingHom.ker_isPrime _⟩, ?_⟩
  intro h
  have h' : RingHom.ker m₁ = RingHom.ker m₂ := congrArg PrimeSpectrum.asIdeal h
  have hz : (Complex.I ⊗ₜ[ℝ] (1 : ℂ) - (1 : ℂ) ⊗ₜ[ℝ] Complex.I) ∈ RingHom.ker m₁ := by
    simp [m₁, RingHom.mem_ker]
  rw [h', RingHom.mem_ker] at hz
  simp [m₂] at hz

lemma not_inj : ¬ Function.Injective
    (fun r : (pullback f f : Scheme.{0}) => (pullback.fst f f r, pullback.snd f f r)) := by
  intro h
  obtain ⟨p, q, hpq⟩ := two_primes
  let e := (pullbackSpecIso ℝ ℂ ℂ).inv
  have he : Function.Injective e := e.homeomorph.injective
  apply hpq
  apply he
  apply h
  exact Prod.ext (Subsingleton.elim (α := PrimeSpectrum ℂ) _ _)
    (Subsingleton.elim (α := PrimeSpectrum ℂ) _ _)

end OMA.P_mo_21751_c2

theorem OMA.solution : type_of% @OMA.S_mo_21751_c2.main := by
  refine ⟨fun R U s t X π h => ?_, fun H => ?_⟩
  · have key := OMA.P_mo_21751_c2.onPoints_eq_iff h
    refine ⟨OMA.P_mo_21751_c2.onPoints_surjective h, key, fun u => (key u u).1 rfl,
      fun {u v} h1 => (key v u).1 ((key u v).2 h1).symm,
      fun {u v w} h1 h2 => (key u w).1 (((key u v).2 h1).trans ((key v w).2 h2))⟩
  · exact OMA.P_mo_21751_c2.not_inj
      (H _ _ _ _ _ _ (OMA.P_mo_21751_c2.presentation_of_etale OMA.P_mo_21751_c2.f))
