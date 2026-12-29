import OMAReductions.R_mo_330708_R1_H4_R1_H1_R1

/-!
# Extending a divisorial specialization

Credit: @PythonProgrammer77. We normalize after adjoining a finite set of
fractions. A nonzero kernel contributes at least one to the drop in
transcendence degree. Applied twice along a chain of primes, this rules
out any intermediate prime in the resulting local ring.
-/

noncomputable section
namespace DivRank
open MvPolynomial IsLocalRing
variable {k A B E I : Type} [Field k] [CommRing A] [CommRing B] [Field E]
  [Algebra k A] [Algebra k B] [Algebra k E]
lemma independent_step [IsDomain A] (f : A →ₐ[k] B) (x : I → A)
    (hi : AlgebraicIndependent k (f ∘ x)) (y : A) (hy : y ≠ 0) (hz : f y = 0) :
    AlgebraicIndependent k (fun o : Option I => o.elim y x) := by
  apply ((hi.of_comp f).option_iff_transcendental y).mpr
  intro h
  obtain ⟨b,hb,t,ht⟩ := h.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero hy)
  have h₁ : f b.val = 0 := by
    change f (algebraMap (Algebra.adjoin k (Set.range x)) A b) = 0
    rw [ht,map_mul,hz,zero_mul]
  have he : f.comp (aeval x) = aeval (f ∘ x) := by ext;simp
  have hm : b.val ∈ (aeval (R := k) x).range := by
    exact (show Algebra.adjoin k (Set.range x) ≤ (aeval (R := k) x).range from
      (Algebra.adjoin_range_eq_range_aeval k x).le) b.property
  obtain ⟨p,hp⟩ := hm
  change aeval x p = b.val at hp
  have hp' : p = 0 := by
    apply algebraicIndependent_iff_injective_aeval.mp hi
    rw [map_zero,← he,AlgHom.comp_apply,hp,h₁]
  apply hb
  exact Subtype.ext (hp.symm.trans (by rw [hp',map_zero];rfl))

lemma no_extra [IsDomain A] [Finite I] (f : A →ₐ[k] E) (hf : Function.Injective f)
    {c : I → E} (hc : IsTranscendenceBasis k c) (a : I)
    (g : A →ₐ[k] B) (h : ∃ y, y ≠ 0 ∧ g y = 0)
    (v : Option {i // i ≠ a} → A) (hv : AlgebraicIndependent k (g ∘ v)) : False := by
  classical
  let _ := Fintype.ofFinite I
  obtain ⟨y,hy,hz⟩ := h
  have he := ((independent_step g v hv y hy hz).map' hf).cardinalMk_le_trdeg
  rw [← hc.cardinalMk_eq_trdeg,Cardinal.mk_fintype,Cardinal.mk_fintype,Nat.cast_le,
    Fintype.card_option,Fintype.card_option,Fintype.card_subtype_compl (fun i => i = a),
    Fintype.card_subtype_eq] at he
  omega

lemma dimension [IsDomain A] [IsLocalRing A] [Finite I]
    (f : A →ₐ[k] E) (hf : Function.Injective f) (x : I → A)
    (hc : IsTranscendenceBasis k (f ∘ x)) (a : I)
    (hi : AlgebraicIndependent k (fun i : {j // j ≠ a} => residue A (x i))) :
    ∀ p : Ideal A, p ≠ ⊥ → p.IsPrime → p = maximalIdeal A := by
  intro p hp hp'
  have hle := le_maximalIdeal hp'.ne_top
  by_contra hne
  obtain ⟨b,hb,hb'⟩ := SetLike.exists_of_lt (lt_of_le_of_ne hle hne)
  obtain ⟨y,hy,hy'⟩ := SetLike.exists_of_lt (bot_lt_iff_ne_bot.mpr hp)
  let g := Ideal.Quotient.mkₐ k p
  let r := IsScalarTower.toAlgHom k A (ResidueField A)
  let s := Ideal.Quotient.liftₐ p r (fun t ht => (residue_eq_zero_iff t).mpr (hle ht))
  let u := fun i : {j // j ≠ a} => x i
  have hs (t : A) : s (g t) = residue A t := rfl
  have hi' : AlgebraicIndependent k (s ∘ (g ∘ u)) := by
    rw [show s ∘ (g ∘ u) = residue A ∘ u by funext i; exact hs _]
    exact hi
  have hb₁ : g b ≠ 0 := fun h => hb' (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hz := independent_step s _ hi' (g b) hb₁ ((hs b).trans ((residue_eq_zero_iff b).mpr hb))
  apply no_extra f hf hc a g ⟨y,hy',Ideal.Quotient.eq_zero_iff_mem.mpr hy⟩ (fun o => o.elim b u)
  convert hz using 1
  funext i
  cases i <;> rfl
end DivRank
namespace DivRank
open IsLocalRing
variable {k A E I : Type} [Field k] [CommRing A] [Field E] [Algebra k A] [Algebra k E]
lemma alg_residue [IsDomain A] [IsLocalRing A] [Finite I]
    (f : A →ₐ[k] E) (hf : Function.Injective f) (x : I → A)
    (hc : IsTranscendenceBasis k (f ∘ x)) (a : I)
    (hi : AlgebraicIndependent k (fun i : {j // j ≠ a} => residue A (x i)))
    (hn : ∃ y : A, y ≠ 0 ∧ residue A y = 0) :
    Algebra.IsAlgebraic (IntermediateField.adjoin k (Set.range (residue A ∘ x))) (ResidueField A) := by
  let u := fun i : {j // j ≠ a} => x i
  let r := IsScalarTower.toAlgHom k A (ResidueField A)
  constructor
  intro z
  obtain ⟨t,rfl⟩ := residue_surjective z
  apply IntermediateField.isAlgebraic_adjoin_iff.mpr
  have hh : IsAlgebraic (Algebra.adjoin k (Set.range (residue A ∘ u))) (residue A t) := by
    by_contra h
    have he := (hi.option_iff_transcendental (residue A t)).mpr h
    apply no_extra f hf hc a r hn (fun o => o.elim t u)
    convert he using 1
    funext i
    cases i <;> rfl
  apply hh.adjoin_of_forall_isAlgebraic
  rintro _ ⟨⟨i,rfl⟩,h⟩
  exact (h ⟨i.val,rfl⟩).elim
end DivRank
end

noncomputable section
namespace DivRank
open IsLocalRing
variable {k E R I : Type} [Field k] [Field E] [Algebra k E]
  [CommRing R] [Algebra k R] [IsDomain R] [IsLocalRing R] [Finite I]

lemma make_dvr [IsNoetherianRing R] [IsIntegrallyClosed R]
    (f : R →ₐ[k] E) (hf : Function.Injective f) (x : I → R)
    (hc : IsTranscendenceBasis k (f ∘ x)) (a : I)
    (hi : AlgebraicIndependent k (fun i : {j // j ≠ a} => residue R (x i)))
    (hn : ∃ y : R, y ≠ 0 ∧ residue R y = 0) :
    IsDiscreteValuationRing R := by
  obtain ⟨y,hy,hz⟩ := hn
  have hnf : ¬ IsField R := by
    intro h
    apply ((residue_ne_zero_iff_isUnit y).mpr (isUnit_iff_exists_inv.mpr (h.mul_inv_cancel hy))) hz
  apply ((IsDiscreteValuationRing.TFAE R hnf).out 0 3).mpr
  refine ⟨inferInstance,maximalIdeal R,⟨?_,inferInstance⟩,fun p hp =>
    dimension f hf x hc a hi p hp.1 hp.2⟩
  intro he
  have h := (residue_eq_zero_iff y).mp hz
  rw [he] at h
  exact hy h

omit [IsDomain R] [Finite I] in
lemma transfer {A : Type} [CommRing A] [Algebra k A]
    (p : Ideal A) (s : A →ₐ[k] R) (hp : RingHom.ker ((residue R).comp s.toRingHom) = p)
    (x : I → A) (a : I)
    (hi : AlgebraicIndependent k (fun i : {j // j ≠ a} => Ideal.Quotient.mk p (x i))) :
    AlgebraicIndependent k (fun i : {j // j ≠ a} => residue R ((s ∘ x) i)) :=
  OMA.R_mo_330708_R1_H4_R1_H1_R1.independent_lift p (fun i : {j // j ≠ a} => x i)
    ((IsScalarTower.toAlgHom k R (ResidueField R)).comp s) hp hi

end DivRank
end

noncomputable section
namespace DivRank
variable {A L : Type} [CommRing A] [IsDomain A] [Field L] [Algebra A L]
    [Algebra (FractionRing A) L] [IsScalarTower A (FractionRing A) L]
    [FiniteDimensional (FractionRing A) L]

lemma finite_aux (B : Type) [CommRing B] [IsDomain B] [IsNoetherianRing B]
    [IsIntegrallyClosed B] [CharZero B] [Algebra B A] [Module.Finite B A] [FaithfulSMul B A] :
    Module.Finite A (integralClosure A L) := by
  let C := integralClosure A L
  let : Algebra (FractionRing B) (FractionRing A) := FractionRing.liftAlgebra B _
  have : FiniteDimensional (FractionRing B) (FractionRing A) := by infer_instance
  let : Algebra (FractionRing B) L :=
    ((algebraMap (FractionRing A) L).comp (algebraMap (FractionRing B) (FractionRing A))).toAlgebra
  have : IsScalarTower (FractionRing B) (FractionRing A) L := IsScalarTower.of_algebraMap_eq' rfl
  have : FiniteDimensional (FractionRing B) L := Module.Finite.trans (FractionRing A) L
  let : Algebra B L := ((algebraMap A L).comp (algebraMap B A)).toAlgebra
  have : IsScalarTower B A L := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower B (FractionRing A) L := by
    apply IsScalarTower.of_algebraMap_eq
    intro x
    rw [IsScalarTower.algebraMap_apply B A L,IsScalarTower.algebraMap_apply B A (FractionRing A),
      ← IsScalarTower.algebraMap_apply A (FractionRing A) L]
  have : IsScalarTower B (FractionRing B) L := by
    apply IsScalarTower.of_algebraMap_eq
    intro x
    rw [IsScalarTower.algebraMap_apply B (FractionRing A) L,
      IsScalarTower.algebraMap_apply B (FractionRing B) (FractionRing A),
      ← IsScalarTower.algebraMap_apply (FractionRing B) (FractionRing A) L]
  let : Algebra B C := ((algebraMap A C).comp (algebraMap B A)).toAlgebra
  have : IsScalarTower B A C := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower B C L := IsScalarTower.of_algebraMap_eq' rfl
  have : IsIntegralClosure C B L := {
    algebraMap_injective := IsIntegralClosure.algebraMap_injective C A L
    isIntegral_iff := by
      intro x
      constructor
      · intro h;exact ⟨⟨x,h.tower_top⟩,rfl⟩
      · rintro ⟨y,rfl⟩;exact isIntegral_trans (R := B) _ y.property }
  have : Module.Finite B C := IsIntegralClosure.finite B (FractionRing B) L C
  exact Module.Finite.of_restrictScalars_finite B A C

lemma finite_normalization (k : Type) [Field k] [CharZero k] [Algebra k A] [Algebra.FiniteType k A] :
    Module.Finite A (integralClosure A L) := by
  obtain ⟨n,g,hg,hfin⟩ := exists_finite_inj_algHom_of_fg k A
  let B := MvPolynomial (Fin n) k
  let : Algebra B A := g.toAlgebra
  have : Module.Finite B A := hfin
  have : FaithfulSMul B A := (faithfulSMul_iff_algebraMap_injective B A).mpr hg
  exact finite_aux B
end DivRank
end

noncomputable section
namespace DivRank
open IsLocalRing
variable {k A L : Type} [Field k] [CharZero k] [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra.FiniteType k A] [Field L] [Algebra A L] [Algebra k L] [IsScalarTower k A L]
    [Algebra (FractionRing A) L] [IsScalarTower A (FractionRing A) L]
    [FiniteDimensional (FractionRing A) L]

lemma place (L : Type) [Field L] [Algebra A L] [Algebra k L] [IsScalarTower k A L]
    [Algebra (FractionRing A) L] [IsScalarTower A (FractionRing A) L]
    [FiniteDimensional (FractionRing A) L] (p : Ideal A) [p.IsPrime] :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : IsLocalRing R)
      (_ : IsNoetherianRing R) (_ : IsIntegrallyClosed R)
      (_ : Algebra k R) (_ : Algebra.EssFiniteType k R)
      (_ : Algebra R L) (_ : IsFractionRing R L) (_ : IsScalarTower k R L) (g : A →ₐ[k] R),
      (IsScalarTower.toAlgHom k R L).comp g = IsScalarTower.toAlgHom k A L ∧
       RingHom.ker ((residue R).comp g.toRingHom) = p := by
  let B := integralClosure A L
  have : Module.Finite A B := finite_normalization k
  have : IsIntegrallyClosed B := integralClosure.isIntegrallyClosedOfFiniteExtension (FractionRing A)
  have : IsFractionRing B L := IsIntegralClosure.isFractionRing_of_finite_extension A (FractionRing A) L B
  have : Algebra.IsIntegral A B := IsIntegralClosure.isIntegral_algebra A L
  have : Algebra.FiniteType k B := Algebra.FiniteType.trans
    (inferInstance : Algebra.FiniteType k A) (inferInstance : Algebra.FiniteType A B)
  have hinj : Function.Injective (algebraMap A B) := by
    intro x y h
    apply IsFractionRing.injective A (FractionRing A)
    apply (algebraMap (FractionRing A) L).injective
    rw [← IsScalarTower.algebraMap_apply,← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply A B L,h,← IsScalarTower.algebraMap_apply]
  obtain ⟨q,_,hq,hqp⟩ := p.exists_ideal_over_prime_of_isIntegral (⊥ : Ideal B)
    (by rw [Ideal.comap_bot_of_injective _ hinj];exact bot_le)
  let R := Localization.AtPrime q
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
  have : IsNoetherianRing R := IsLocalization.isNoetherianRing q.primeCompl R inferInstance
  have : IsIntegrallyClosed R := isIntegrallyClosed_of_isLocalization R q.primeCompl
    q.primeCompl_le_nonZeroDivisors
  have : Algebra.EssFiniteType B R := Algebra.EssFiniteType.of_isLocalization R q.primeCompl
  have : Algebra.EssFiniteType k R := Algebra.EssFiniteType.comp k B R
  have hm (x : q.primeCompl) : IsUnit (algebraMap B L x.val) :=
    isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (IsFractionRing.injective B L)).mpr
      (fun e => x.property (e.symm ▸ q.zero_mem)))
  let w : R →+* L := IsLocalization.lift hm
  let : Algebra R L := w.toAlgebra
  have : IsScalarTower B R L := IsScalarTower.of_algebraMap_eq (fun x =>
    (IsLocalization.lift_eq (S := R) hm x).symm)
  have : IsScalarTower k R L := by
    apply IsScalarTower.of_algebraMap_eq
    intro x
    rw [IsScalarTower.algebraMap_apply k B L,IsScalarTower.algebraMap_apply k B R,
      ← IsScalarTower.algebraMap_apply B R L]
  have : IsFractionRing R L := IsFractionRing.isFractionRing_of_isLocalization
    q.primeCompl R L q.primeCompl_le_nonZeroDivisors
  let g := (IsScalarTower.toAlgHom k B R).comp (IsScalarTower.toAlgHom k A B)
  refine ⟨R,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,g,?_,?_⟩
  · ext x
    change algebraMap R L (algebraMap B R (algebraMap A B x)) = algebraMap A L x
    rw [← IsScalarTower.algebraMap_apply,← IsScalarTower.algebraMap_apply]
  · have he : Ideal.comap (algebraMap B R) (maximalIdeal R) = q :=
      IsLocalization.AtPrime.under_maximalIdeal R q
    apply Ideal.ext
    intro x
    change residue R (algebraMap B R (algebraMap A B x)) = 0 ↔ x ∈ p
    rw [residue_eq_zero_iff,← hqp]
    change algebraMap A B x ∈ Ideal.comap (algebraMap B R) (maximalIdeal R) ↔ _
    rw [he]
    rfl
end DivRank
end

noncomputable section
namespace DivRank
open IsLocalRing
variable {k A E I : Type} [Field k] [Field E] [CommRing A] [Algebra k A] [Algebra k E]
lemma over_basis {K : Type} [Field K] [Algebra k K] (j : K →ₐ[k] E)
    {x : I → E} (hx : IsTranscendenceBasis k x) (h : ∀ i, x i ∈ j.range) :
    let _ := j.toAlgebra
    Algebra.IsAlgebraic K E := by
  let _ := j.toAlgebra
  let B := Algebra.adjoin k (Set.range x)
  have hle : B ≤ j.range := Algebra.adjoin_le (by rintro _ ⟨i,rfl⟩;exact h i)
  let e := AlgEquiv.ofInjective j j.injective
  let t := e.symm.toAlgHom.comp (Subalgebra.inclusion hle)
  let _ := t.toAlgebra
  have : IsScalarTower B K E := by
    apply IsScalarTower.of_algebraMap_eq
    intro b
    exact congrArg Subtype.val (e.apply_symm_apply (Subalgebra.inclusion hle b)).symm
  have : Algebra.IsAlgebraic B E := hx.isAlgebraic
  exact Algebra.IsAlgebraic.extendScalars
    (show Function.Injective (algebraMap B K) from e.symm.injective.comp (Subalgebra.inclusion_injective hle))

lemma extension [IsDomain A] (f : A →ₐ[k] E) (hf : Function.Injective f)
    (c : I → A) (hc : IsTranscendenceBasis k (f ∘ c)) (S : Set E) (hs : S.Finite) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra A L) (_ : Algebra k L) (_ : IsScalarTower k A L)
      (_ : Algebra (FractionRing A) L) (_ : IsScalarTower A (FractionRing A) L)
      (_ : FiniteDimensional (FractionRing A) L) (i : L →ₐ[k] E),
      i.comp (IsScalarTower.toAlgHom k A L) = f ∧ S ⊆ i.range := by
  let K := FractionRing A
  let j : K →ₐ[k] E := IsFractionRing.liftAlgHom hf
  have hj (x : A) : j (algebraMap A K x) = f x := IsFractionRing.lift_algebraMap hf x
  let _ := j.toAlgebra
  have : IsScalarTower k K E := IsScalarTower.of_algebraMap_eq (fun x => (j.commutes x).symm)
  have : Algebra.IsAlgebraic K E := over_basis j hc (fun i => ⟨_,hj (c i)⟩)
  let L := IntermediateField.adjoin K S
  have : Finite S := hs
  have : FiniteDimensional K L := IntermediateField.finiteDimensional_adjoin
    fun x _ => (Algebra.IsAlgebraic.isAlgebraic (R := K) x).isIntegral
  let _ : Algebra A L := ((algebraMap K L).comp (algebraMap A K)).toAlgebra
  have : IsScalarTower A K L := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower k A L := by
    apply IsScalarTower.of_algebraMap_eq
    intro x
    rw [IsScalarTower.algebraMap_apply k K L, IsScalarTower.algebraMap_apply k A K,
      ← IsScalarTower.algebraMap_apply A K L]
  let i := L.val.restrictScalars k
  refine ⟨L,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,i,?_,?_⟩
  · ext x;exact hj x
  · exact fun x hx => ⟨⟨x,IntermediateField.subset_adjoin K S hx⟩,rfl⟩
end DivRank
end

open DivRank IsLocalRing
theorem OMA.solution : OMA.R_mo_330708_R1_H4_R1_H1_R1.H2 := by
  intro k E I _ _ _ _ _ A _ _ _ f p c a hf hc hp hne hi S hs
  have : IsDomain A := Function.Injective.isDomain f hf
  obtain ⟨L,_,_,_,_,_,_,_,i,he,hs'⟩ := extension f hf c hc S hs
  obtain ⟨R,_,_,_,_,_,_,_,_,_,_,g,hg,hp'⟩ := place (k := k) L p
  let h := i.comp (IsScalarTower.toAlgHom k R L)
  have hh : Function.Injective h := i.injective.comp (IsFractionRing.injective R L)
  have hcomp : h.comp g = f := by
    rw [show h.comp g = i.comp ((IsScalarTower.toAlgHom k R L).comp g) from rfl,hg,he]
  have hc' : IsTranscendenceBasis k (h ∘ (g ∘ c)) := by
    rw [show h ∘ (g ∘ c) = h.comp g ∘ c from rfl,hcomp]
    exact hc
  have hi' := transfer p g hp' c a hi
  have hn : ∃ y : R, y ≠ 0 ∧ residue R y = 0 := by
    obtain ⟨b,hb,hb'⟩ := SetLike.exists_of_lt (bot_lt_iff_ne_bot.mpr hne)
    refine ⟨g b,?_,?_⟩
    · intro e
      apply hb'
      change b = 0
      apply hf
      rw [← hcomp,AlgHom.comp_apply,e,map_zero,map_zero]
    · rw [← hp'] at hb
      exact hb
  have : IsDiscreteValuationRing R := make_dvr h hh _ hc' a hi' hn
  refine ⟨R,inferInstance,inferInstance,inferInstance,Algebra.charZero_of_charZero k _,
    inferInstance,inferInstance,g,h,hh,hcomp,hp',alg_residue h hh _ hc' a hi' hn,?_⟩
  intro x hx
  obtain ⟨t,rfl⟩ := hs' hx
  rcases ValuationRing.isInteger_or_isInteger R t with ⟨r,hr⟩|⟨r,hr⟩
  · exact Or.inl ⟨r,congrArg i hr⟩
  · exact Or.inr ⟨r,(congrArg i hr).trans (map_inv₀ i t)⟩
