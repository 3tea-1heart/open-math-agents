import OMAReductions.R_wp_nagata_biran_conjecture_R2
/-!
Adapted under Apache License 2.0 from:
OpenAI, openai/math (https://github.com/openai/math,
commit 0364b3e0, license Apache-2.0),
paths lean/OAI/AlgebraicGeometry/Seshadri/*.lean.
-/

namespace OAI_H
section -- MOD 28: OAI.AlgebraicGeometry.Seshadri.Geometry.GeneratedEtaleCoordinates
section
noncomputable section
namespace MaximalSeshadri.AlgebraicJets
noncomputable section
open KaehlerDifferential
section CoordinateBasis
variable {R S ι : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [Algebra (MvPolynomial ι R) S] [IsScalarTower R (MvPolynomial ι R) S]
theorem formallyUnramified_polynomial_of_basis
    (b : Module.Basis ι S Ω[S⁄R])
    (hb : ∀ i, b i = D R S (algebraMap (MvPolynomial ι R) S (MvPolynomial.X i))) :
    Algebra.FormallyUnramified (MvPolynomial ι R) S := by
  have hz : KaehlerDifferential.map R (MvPolynomial ι R) S S = 0 := by
    apply b.ext
    intro i
    rw [hb, KaehlerDifferential.map_D]
    change D (MvPolynomial ι R) S
      (algebraMap (MvPolynomial ι R) S (MvPolynomial.X i)) = 0
    exact Derivation.map_algebraMap _ _
  constructor
  constructor
  intro x y
  obtain ⟨x, rfl⟩ := KaehlerDifferential.map_surjective R (MvPolynomial ι R) S x
  obtain ⟨y, rfl⟩ := KaehlerDifferential.map_surjective R (MvPolynomial ι R) S y
  rw [hz]
  rfl
theorem formallySmooth_polynomial_of_basis [Algebra.FormallySmooth R S]
    (b : Module.Basis ι S Ω[S⁄R])
    (hb : ∀ i, b i = D R S (algebraMap (MvPolynomial ι R) S (MvPolynomial.X i))) :
    Algebra.FormallySmooth (MvPolynomial ι R) S := by
  classical
  apply Algebra.FormallySmooth.of_comp_surjective
  intro B _ _ I hI f
  let : Algebra R B := Algebra.compHom B (algebraMap R (MvPolynomial ι R))
  let : IsScalarTower R (MvPolynomial ι R) B := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨g, hg⟩ := Algebra.FormallySmooth.comp_surjective R S I hI (f.restrictScalars R)
  let : Algebra S B := g.toRingHom.toAlgebra
  let : IsScalarTower R S B := IsScalarTower.of_algebraMap_eq' g.comp_algebraMap.symm
  let correction (i : ι) : I := ⟨algebraMap (MvPolynomial ι R) B (MvPolynomial.X i) -
      g (algebraMap (MvPolynomial ι R) S (MvPolynomial.X i)), by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_sub, sub_eq_zero]
    change _ = (Ideal.Quotient.mkₐ R I) (g _)
    rw [← AlgHom.comp_apply, hg]
    exact (f.commutes _).symm⟩
  let d : Derivation R S I := (b.constr S correction).compDer (D R S)
  let g' : S →ₐ[R] B := liftOfDerivationToSquareZero I hI d
  have hcoords (i : ι) : g' (algebraMap (MvPolynomial ι R) S (MvPolynomial.X i)) =
      algebraMap (MvPolynomial ι R) B (MvPolynomial.X i) := by
    change ((b.constr S correction) (D R S (algebraMap _ _ (MvPolynomial.X i))) : B) +
      g (algebraMap _ _ (MvPolynomial.X i)) = _
    rw [← hb, b.constr_basis]
    exact sub_add_cancel _ _
  have hcomm : g'.comp (IsScalarTower.toAlgHom R (MvPolynomial ι R) S) =
      IsScalarTower.toAlgHom R (MvPolynomial ι R) B := by
    apply MvPolynomial.algHom_ext
    exact hcoords
  let lift : S →ₐ[MvPolynomial ι R] B :=
    { g'.toRingHom with commutes' := fun p => AlgHom.congr_fun hcomm p }
  refine ⟨lift, ?_⟩
  ext s
  change Ideal.Quotient.mk I (g' s) = f s
  rw [liftOfDerivationToSquareZero_mk_apply]
  exact AlgHom.congr_fun hg s
theorem formallyEtale_polynomial_of_basis [Algebra.FormallySmooth R S]
    (b : Module.Basis ι S Ω[S⁄R])
    (hb : ∀ i, b i = D R S (algebraMap (MvPolynomial ι R) S (MvPolynomial.X i))) :
    Algebra.FormallyEtale (MvPolynomial ι R) S := by
  let := formallySmooth_polynomial_of_basis b hb
  let := formallyUnramified_polynomial_of_basis b hb
  constructor <;> infer_instance
end CoordinateBasis
variable {R S ι : Type*} [CommRing R] [CommRing S] [Algebra R S]
theorem presentation_coordinate_formallyEtale {σ : Type*} [Finite σ] [Finite ι]
    (P : Algebra.SubmersivePresentation R S ι σ) :
    (MvPolynomial.aeval (R := R) (fun i : ((Set.range P.map)ᶜ : Set ι) => P.val i)).toRingHom.FormallyEtale := by
  let φ := MvPolynomial.aeval (R := R) (fun i : ((Set.range P.map)ᶜ : Set ι) => P.val i)
  let : Algebra (MvPolynomial ((Set.range P.map)ᶜ : Set ι) R) S := φ.toRingHom.toAlgebra
  let : IsScalarTower R (MvPolynomial ((Set.range P.map)ᶜ : Set ι) R) S :=
    IsScalarTower.of_algebraMap_eq' φ.comp_algebraMap.symm
  let := P.isStandardSmooth
  change Algebra.FormallyEtale (MvPolynomial ((Set.range P.map)ᶜ : Set ι) R) S
  apply formallyEtale_polynomial_of_basis P.basisKaehler
  intro i
  rw [P.basisKaehler_apply]
  change D R S (P.val i) = D R S (φ (MvPolynomial.X i))
  simp only [φ, MvPolynomial.aeval_X]
theorem exists_formallyEtale_coordinates (n : ℕ)
    [Algebra.IsStandardSmoothOfRelativeDimension n R S] :
    ∃ (κ : Type) (_ : Finite κ) (x : κ → S), Nat.card κ = n ∧
      (MvPolynomial.aeval (R := R) x).toRingHom.FormallyEtale := by
  classical
  obtain ⟨κ, σ, hσ, hκ, P, hP⟩ :=
    Algebra.IsStandardSmoothOfRelativeDimension.out (n := n) (R := R) (S := S)
  let : Fintype κ := Fintype.ofFinite κ
  let : Fintype σ := Fintype.ofFinite σ
  refine ⟨((Set.range P.map)ᶜ : Set κ), inferInstance, (fun i => P.val i), ?_,
    presentation_coordinate_formallyEtale P⟩
  rw [← hP]
  simp only [Algebra.Presentation.dimension, Nat.card_eq_fintype_card,
    Fintype.card_compl_set, Set.card_range_of_injective P.map_inj]
end
noncomputable section
variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
theorem presentation_coordinate_etale {ι σ : Type*} [Finite σ] [Finite ι]
    (P : Algebra.SubmersivePresentation R S ι σ) :
    (MvPolynomial.aeval (R := R)
      (fun i : ((Set.range P.map)ᶜ : Set ι) => P.val i)).toRingHom.Etale := by
  let φ := MvPolynomial.aeval (R := R)
    (fun i : ((Set.range P.map)ᶜ : Set ι) => P.val i)
  have hφ := presentation_coordinate_formallyEtale P
  let : Algebra (MvPolynomial ((Set.range P.map)ᶜ : Set ι) R) S := φ.toRingHom.toAlgebra
  let : IsScalarTower R (MvPolynomial ((Set.range P.map)ᶜ : Set ι) R) S :=
    IsScalarTower.of_algebraMap_eq' φ.comp_algebraMap.symm
  let : Algebra.FinitePresentation R S := P.finitePresentation_of_isFinite
  let : Algebra.FinitePresentation (MvPolynomial ((Set.range P.map)ᶜ : Set ι) R) S :=
    Algebra.FinitePresentation.of_restrict_scalars_finitePresentation R _ S
  let : Algebra.FormallyEtale (MvPolynomial ((Set.range P.map)ᶜ : Set ι) R) S := hφ
  change Algebra.Etale (MvPolynomial ((Set.range P.map)ᶜ : Set ι) R) S
  constructor <;> infer_instance
theorem exists_etale_coordinates (n : ℕ)
    [Algebra.IsStandardSmoothOfRelativeDimension n R S] :
    ∃ (κ : Type) (_ : Finite κ) (x : κ → S), Nat.card κ = n ∧
      (MvPolynomial.aeval (R := R) x).toRingHom.Etale := by
  classical
  obtain ⟨κ, σ, hσ, hκ, P, hP⟩ :=
    Algebra.IsStandardSmoothOfRelativeDimension.out (n := n) (R := R) (S := S)
  let : Fintype κ := Fintype.ofFinite κ
  let : Fintype σ := Fintype.ofFinite σ
  refine ⟨((Set.range P.map)ᶜ : Set κ), inferInstance, (fun i => P.val i), ?_,
    presentation_coordinate_etale P⟩
  rw [← hP]
  simp only [Algebra.Presentation.dimension, Nat.card_eq_fintype_card,
    Fintype.card_compl_set, Set.card_range_of_injective P.map_inj]
end
noncomputable section
open KaehlerDifferential
universe u v w
variable {R : Type u} {S : Type v} {ι : Type w}
  [CommRing R] [CommRing S] [Algebra R S]
lemma differentials_span_of_generators (v : ι → S)
    (hv : Function.Surjective (MvPolynomial.aeval (R := R) v)) :
    Submodule.span S (Set.range (fun i => D R S (v i))) = ⊤ := by
  apply top_unique
  rw [← span_range_derivation R S, Submodule.span_le]
  rintro _ ⟨s, rfl⟩
  obtain ⟨q, rfl⟩ := hv s
  induction q using MvPolynomial.induction_on with
  | C c =>
      simp only [MvPolynomial.aeval_C, Derivation.map_algebraMap]
      exact Submodule.zero_mem _
  | add f g hf hg =>
      simp only [map_add]
      exact Submodule.add_mem _ hf hg
  | mul_X f i hf =>
      simp only [map_mul, MvPolynomial.aeval_X, Derivation.leibniz]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i)))
        (Submodule.smul_mem _ _ hf)
theorem exists_local_differential_basis [Algebra.Smooth R S]
    (v : ι → S)
    (hv : Submodule.span S (Set.range (fun i => D R S (v i))) = ⊤)
    (p : Ideal S) [p.IsPrime] :
    ∃ g : S, g ∉ p ∧ ∃ (κ : Type w) (_ : Finite κ) (a : κ → ι)
      (b : Module.Basis κ (Localization.Away g) Ω[Localization.Away g⁄R]),
      ∀ i, b i = D R (Localization.Away g) (algebraMap S (Localization.Away g) (v (a i))) := by
  let w : ι → Ω[Localization.AtPrime p⁄R] :=
    fun i => map R R S (Localization.AtPrime p) (D R S (v i))
  have hw : Submodule.span (Localization.AtPrime p) (Set.range w) = ⊤ := by
    have hh := span_eq_top_of_isLocalizedModule (Localization.AtPrime p) p.primeCompl
      (map R R S (Localization.AtPrime p)) hv
    simpa only [← Set.range_comp, Function.comp_def, w] using hh
  obtain ⟨κ, a, b, hb⟩ := Module.exists_basis_of_span_of_flat w hw
  let e : (κ →₀ S) →ₗ[S] Ω[S⁄R] :=
    Finsupp.linearCombination S fun i : κ => D R S (v (a i))
  let l₁ : (κ →₀ S) →ₗ[S] (κ →₀ Localization.AtPrime p) :=
    Finsupp.mapRange.linearMap (Algebra.linearMap S (Localization.AtPrime p))
  let l₂ : Ω[S⁄R] →ₗ[S] Ω[Localization.AtPrime p⁄R] := map R R S (Localization.AtPrime p)
  let eₚ : (κ →₀ Localization.AtPrime p) →ₗ[Localization.AtPrime p]
      Ω[Localization.AtPrime p⁄R] :=
    IsLocalizedModule.mapExtendScalars p.primeCompl l₁ l₂ (Localization.AtPrime p) e
  have he : eₚ = b.repr.symm := by
    ext i
    trans IsLocalizedModule.map p.primeCompl l₁ l₂ e (l₁ (Finsupp.single i 1))
    · simp [eₚ, -IsLocalizedModule.map_apply, l₁]
    · simp [l₂, e, hb, w]
  have heₚ : Function.Bijective eₚ := he ▸ b.repr.symm.bijective
  have : Finite κ := Module.Finite.finite_basis b
  obtain ⟨g, hg, h⟩ := Module.FinitePresentation.exists_notMem_bijective e p l₁ l₂ heₚ
  let l₁ₜ : (κ →₀ S) →ₗ[S] (κ →₀ Localization.Away g) :=
    Finsupp.mapRange.linearMap (Algebra.linearMap S _)
  let l₂ₜ : Ω[S⁄R] →ₗ[S] Ω[Localization.Away g⁄R] := map R R S (Localization.Away g)
  rw [← IsLocalizedModule.map_bijective_iff_localizedModuleMap_bijective l₁ₜ l₂ₜ] at h
  let eₜ : (κ →₀ Localization.Away g) →ₗ[Localization.Away g]
      Ω[Localization.Away g⁄R] :=
    IsLocalizedModule.mapExtendScalars (Submonoid.powers g) l₁ₜ l₂ₜ (Localization.Away g) e
  refine ⟨g, hg, κ, inferInstance, a, .ofRepr (LinearEquiv.ofBijective eₜ h).symm, ?_⟩
  intro i
  change eₜ (Finsupp.single i 1) = _
  trans IsLocalizedModule.map (Submonoid.powers g) l₁ₜ l₂ₜ e (l₁ₜ (Finsupp.single i 1))
  · simp [eₜ, -IsLocalizedModule.map_apply, l₁ₜ]
  · simp [l₂ₜ, e]
theorem exists_local_generator_basis [Algebra.Smooth R S]
    (v : ι → S) (hv : Function.Surjective (MvPolynomial.aeval (R := R) v))
    (p : Ideal S) [p.IsPrime] :
    ∃ (g : S), g ∉ p ∧ ∃ (κ : Type w) (_ : Finite κ) (a : κ → ι)
      (b : Module.Basis κ (Localization.Away g) Ω[Localization.Away g⁄R]),
      ∀ i, b i = D R (Localization.Away g) (algebraMap S (Localization.Away g) (v (a i))) :=
  exists_local_differential_basis v (differentials_span_of_generators v hv) p
theorem coordinate_map_etale [Algebra.Smooth R S] [Finite ι]
    (v : ι → S) (b : Module.Basis ι S Ω[S⁄R])
    (hb : ∀ i, b i = D R S (v i)) :
    (MvPolynomial.aeval (R := R) v).toRingHom.Etale := by
  let φ := MvPolynomial.aeval (R := R) v
  let : Algebra (MvPolynomial ι R) S := φ.toRingHom.toAlgebra
  let : IsScalarTower R (MvPolynomial ι R) S :=
    IsScalarTower.of_algebraMap_eq' φ.comp_algebraMap.symm
  let : Algebra.FinitePresentation (MvPolynomial ι R) S :=
    Algebra.FinitePresentation.of_restrict_scalars_finitePresentation R _ S
  let : Algebra.FormallyEtale (MvPolynomial ι R) S :=
    formallyEtale_polynomial_of_basis b (by
      intro i
      change b i = D R S (φ (MvPolynomial.X i))
      simpa only [φ, MvPolynomial.aeval_X] using hb i)
  change Algebra.Etale (MvPolynomial ι R) S
  constructor <;> infer_instance
theorem exists_local_etale_from_spanning (n : ℕ)
    [IsDomain S] [Algebra.IsStandardSmoothOfRelativeDimension n R S]
    (v : ι → S)
    (hv : Submodule.span S (Set.range (fun i => D R S (v i))) = ⊤)
    (p : Ideal S) [p.IsPrime] :
    ∃ (g : S), g ∉ p ∧ ∃ (κ : Type w) (_ : Finite κ) (a : κ → ι),
      Nat.card κ = n ∧
      (MvPolynomial.aeval (R := R)
        (fun i => algebraMap S (Localization.Away g) (v (a i)))).toRingHom.Etale := by
  let : Algebra.IsStandardSmooth R S :=
    Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth n
  obtain ⟨g, hg, κ, hκ, a, b, hb⟩ := exists_local_differential_basis v hv p
  let : Finite κ := hκ
  let : Fintype κ := Fintype.ofFinite κ
  have hg0 : g ≠ 0 := fun h => hg (h ▸ Ideal.zero_mem p)
  let : IsDomain (Localization.Away g) := Localization.Away.isDomain hg0
  let : Algebra.IsStandardSmoothOfRelativeDimension 0 S (Localization.Away g) :=
    Algebra.IsStandardSmoothOfRelativeDimension.localization_away g
  let : Algebra.IsStandardSmoothOfRelativeDimension n R (Localization.Away g) := by
    simpa using (Algebra.IsStandardSmoothOfRelativeDimension.trans (R := R) (S := S)
      (T := Localization.Away g) (n := n) (m := 0))
  let : Algebra.IsStandardSmooth R (Localization.Away g) :=
    Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth n
  refine ⟨g, hg, κ, hκ, a, ?_, coordinate_map_etale _ b hb⟩
  have hr := Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential
    (R := R) (S := Localization.Away g) n
  rw [rank_eq_card_basis b] at hr
  rw [Nat.card_eq_fintype_card]
  exact_mod_cast hr
end
noncomputable section
open KaehlerDifferential TensorProduct
variable {R S T ι : Type*} [CommRing R] [CommRing S] [CommRing T]
 [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
lemma differentials_span_of_formallyEtale [Algebra.FormallyEtale S T]
    (v : ι → S) (hv : Submodule.span S (Set.range (fun i => D R S (v i))) = ⊤) :
    Submodule.span T (Set.range (fun i => D R T (algebraMap S T (v i)))) = ⊤ := by
  let M := Submodule.span T (Set.range (fun i => D R T (algebraMap S T (v i))))
  have hmem (s : Ω[S⁄R]) : map R R S T s ∈ M := by
    have hh : Submodule.span S (Set.range (fun i => D R S (v i))) ≤
        (M.restrictScalars S).comap (map R R S T) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      change map R R S T (D R S (v i)) ∈ M
      rw [map_D]
      exact Submodule.subset_span (Set.mem_range_self i)
    rw [hv] at hh
    exact hh (Submodule.mem_top)
  apply Submodule.eq_top_iff'.mpr
  intro x
  obtain ⟨z, rfl⟩ := (tensorKaehlerEquivOfFormallyEtale R S T).surjective x
  induction z using TensorProduct.induction_on with
  | zero => first | exact Submodule.zero_mem _ | simp
  | tmul t s =>
      rw [tensorKaehlerEquivOfFormallyEtale_apply, mapBaseChange_tmul]
      exact M.smul_mem t (hmem s)
  | add x y hx hy =>
      rw [map_add]
      exact M.add_mem hx hy
end
end MaximalSeshadri.AlgebraicJets
end
end
end
section -- MOD 29: OAI.AlgebraicGeometry.Seshadri.Jets.PolynomialJets
section
noncomputable section
section
namespace MaximalSeshadri.AlgebraicJets
noncomputable section
open MvPolynomial
variable {σ R : Type*} [CommRing R]
abbrev JetIndex (σ : Type*) (n : ℕ) := {d : σ →₀ ℕ // d.degree < n}
instance jetIndexFinite [Finite σ] (n : ℕ) : Finite (JetIndex σ n) :=
  (Finsupp.finite_of_degree_lt n).to_subtype
def polynomialJetCoeffs (n : ℕ) : MvPolynomial σ R →ₗ[R] (JetIndex σ n → R) where
  toFun polynomial index := polynomial.coeff index.val
  map_add' := by intros; rfl
  map_smul' := by intros; rfl
lemma polynomialJetCoeffs_ker (n : ℕ) :
    (polynomialJetCoeffs (σ := σ) (R := R) n).ker =
      ((idealOfVars σ R) ^ n).restrictScalars R := by
  ext p
  rw [LinearMap.mem_ker, funext_iff]
  change (∀ index : JetIndex σ n, p.coeff index.val = 0) ↔ _
  rw [Submodule.restrictScalars_mem, mem_pow_idealOfVars_iff']
  exact ⟨fun h d hd => h ⟨d, hd⟩, fun h d => h d.val d.property⟩
lemma polynomialJetCoeffs_surjective [Finite σ] (n : ℕ) :
    Function.Surjective (polynomialJetCoeffs (σ := σ) (R := R) n) := by
  classical
  let : Fintype (JetIndex σ n) := Fintype.ofFinite _
  intro a
  refine ⟨∑ d : JetIndex σ n, monomial d.val (a d), ?_⟩
  ext e
  change (∑ index : JetIndex σ n, monomial index.val (a index)).coeff e.val = a e
  simp only [coeff_sum, coeff_monomial]
  rw [Finset.sum_eq_single e]
  · simp
  · intro d _ hde
    rw [if_neg (fun equality => hde (Subtype.ext equality))]
  · simp
def polynomialJetEquiv [Finite σ] (n : ℕ) :
    (MvPolynomial σ R ⧸ (idealOfVars σ R) ^ n) ≃ₗ[R] (JetIndex σ n → R) := by
  let e := LinearMap.quotKerEquivOfSurjective
    (polynomialJetCoeffs (σ := σ) (R := R) n) (polynomialJetCoeffs_surjective n)
  exact (Submodule.quotEquivOfEq _ _ (polynomialJetCoeffs_ker n).symm).trans e
def polynomialTranslate (x : σ → R) : MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R :=
  AlgEquiv.ofAlgHom (aeval (fun i => X i + C (x i)))
    (aeval (fun i => X i - C (x i)))
    (by ext i; simp)
    (by ext i; simp)
lemma polynomialTranslate_constantCoeff (x : σ → R) (p : MvPolynomial σ R) :
    constantCoeff (polynomialTranslate x p) = eval x p := by
  have h : (constantCoeff : MvPolynomial σ R →+* R).comp
      (polynomialTranslate x).toRingHom = eval x := by
    apply ringHom_ext
    · intro c; simp [polynomialTranslate]
    · intro i; simp [polynomialTranslate]
  exact RingHom.congr_fun h p
lemma idealOfVars_eq_ker_constantCoeff :
    idealOfVars σ R = RingHom.ker (constantCoeff : MvPolynomial σ R →+* R) := by
  ext p
  rw [← pow_one (idealOfVars σ R), mem_pow_idealOfVars_iff']
  change (∀ index, index.degree < 1 → p.coeff index = 0) ↔ p.coeff 0 = 0
  constructor
  · exact fun h => h 0 (by simp)
  · intro h d hd
    have hd0 : d = 0 := (Finsupp.degree_eq_zero_iff d).mp (by omega)
    simpa [hd0] using h
theorem mem_rationalPoint_pow_iff (x : σ → R) (n : ℕ) (p : MvPolynomial σ R) :
    p ∈ (RingHom.ker (eval x)) ^ n ↔
      ∀ index : σ →₀ ℕ, index.degree < n → (polynomialTranslate x p).coeff index = 0 := by
  have heq : RingHom.ker (eval x) =
      (idealOfVars σ R).map (polynomialTranslate x).symm.toRingHom := by
    simp only [RingEquiv.toRingHom_eq_coe]
    rw [Ideal.map_comap_of_equiv ((polynomialTranslate x).symm.toRingEquiv)]
    ext f
    change eval x f = 0 ↔ polynomialTranslate x f ∈ idealOfVars σ R
    rw [idealOfVars_eq_ker_constantCoeff]
    change eval x f = 0 ↔ constantCoeff (polynomialTranslate x f) = 0
    rw [polynomialTranslate_constantCoeff]
  rw [heq, ← Ideal.map_pow]
  simp only [RingEquiv.toRingHom_eq_coe]
  rw [Ideal.map_comap_of_equiv ((polynomialTranslate x).symm.toRingEquiv)]
  change polynomialTranslate x p ∈ (idealOfVars σ R) ^ n ↔ _
  exact mem_pow_idealOfVars_iff' n _
end
noncomputable section
open MvPolynomial
variable {σ R : Type*} [CommRing R]
def polynomialJetCoeffsAt (x : σ → R) (n : ℕ) :
    MvPolynomial σ R →ₗ[R] (JetIndex σ n → R) :=
  (polynomialJetCoeffs n).comp (polynomialTranslate x).toLinearMap
lemma polynomialJetCoeffsAt_ker (x : σ → R) (n : ℕ) :
    (polynomialJetCoeffsAt x n).ker =
      ((RingHom.ker (eval x)) ^ n).restrictScalars R := by
  ext p
  rw [LinearMap.mem_ker, funext_iff]
  change (∀ index : JetIndex σ n, (polynomialTranslate x p).coeff index.val = 0) ↔ _
  rw [Submodule.restrictScalars_mem, mem_rationalPoint_pow_iff]
  exact ⟨fun h d hd => h ⟨d, hd⟩, fun h d => h d.val d.property⟩
lemma polynomialJetCoeffsAt_surjective [Finite σ] (x : σ → R) (n : ℕ) :
    Function.Surjective (polynomialJetCoeffsAt x n) :=
  (polynomialJetCoeffs_surjective n).comp (polynomialTranslate x).surjective
def polynomialJetEquivAt [Finite σ] (x : σ → R) (n : ℕ) :
    (MvPolynomial σ R ⧸ (RingHom.ker (eval x)) ^ n) ≃ₗ[R] (JetIndex σ n → R) := by
  let e := LinearMap.quotKerEquivOfSurjective
    (polynomialJetCoeffsAt x n) (polynomialJetCoeffsAt_surjective x n)
  exact (Submodule.quotEquivOfEq _ _ (polynomialJetCoeffsAt_ker x n).symm).trans e
@[simp] lemma polynomialJetEquivAt_mk [Finite σ] (x : σ → R) (n : ℕ)
    (p : MvPolynomial σ R) (d : JetIndex σ n) :
    polynomialJetEquivAt x n (Ideal.Quotient.mk _ p) d =
      (polynomialTranslate x p).coeff d.val := rfl
@[simp] lemma polynomialJetEquiv_mk [Finite σ] (n : ℕ)
    (p : MvPolynomial σ R) (d : JetIndex σ n) :
    polynomialJetEquiv (σ := σ) (R := R) n (Ideal.Quotient.mk _ p) d =
      p.coeff d.val := rfl
end
noncomputable section
open MvPolynomial
variable {σ R : Type*} [CommRing R]
abbrev JetAlgebra (σ R : Type*) [CommRing R] (n : ℕ) :=
  MvPolynomial σ R ⧸ (idealOfVars σ R) ^ n
def jetAugment (n : ℕ) (hn : 0 < n) : JetAlgebra σ R n →ₐ[R] R :=
  Ideal.Quotient.liftₐ _ (aeval (fun _ : σ => (0 : R))) (by
    intro p hp
    have hc := (mem_pow_idealOfVars_iff' n p).mp hp 0 (by simpa using hn)
    simpa [aeval_def, eval_zero, constantCoeff_eq] using hc)
@[simp] lemma jetAugment_mk (n : ℕ) (hn : 0 < n) (p : MvPolynomial σ R) :
    jetAugment n hn (Ideal.Quotient.mk _ p) = constantCoeff p := by
  change (aeval (fun _ : σ => (0 : R))) p = _
  simp [aeval_def]
lemma jetAugment_surjective (n : ℕ) (hn : 0 < n) :
    Function.Surjective (jetAugment (σ := σ) (R := R) n hn) :=
  fun c => ⟨algebraMap R _ c, by simp⟩
lemma jetAugment_ker (n : ℕ) (hn : 0 < n) :
    RingHom.ker (jetAugment (σ := σ) (R := R) n hn) =
      (idealOfVars σ R).map (Ideal.Quotient.mk ((idealOfVars σ R) ^ n)) := by
  ext z
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [RingHom.mem_ker, jetAugment_mk,
    Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]
  constructor
  · intro h
    exact ⟨p, by rwa [idealOfVars_eq_ker_constantCoeff, RingHom.mem_ker], rfl⟩
  · rintro ⟨f, hf, hfp⟩
    have hd : f - p ∈ (idealOfVars σ R) ^ n := Ideal.Quotient.eq.mp hfp
    have hd' := (mem_pow_idealOfVars_iff' n (f - p)).mp hd 0 (by simpa using hn)
    have hf' : constantCoeff f = 0 := by
      rwa [idealOfVars_eq_ker_constantCoeff, RingHom.mem_ker] at hf
    change constantCoeff (f - p) = 0 at hd'
    simpa [map_sub, hf'] using hd'
lemma jetAugment_ker_nilpotent (n : ℕ) (hn : 0 < n) :
    IsNilpotent (RingHom.ker (jetAugment (σ := σ) (R := R) n hn)) := by
  refine ⟨n, ?_⟩
  rw [jetAugment_ker, ← Ideal.map_pow]
  exact Ideal.map_quotient_self _
end
noncomputable section
open MvPolynomial
variable {σ F S B : Type*} [CommRing F] [CommRing S] [Algebra F S]
  [Algebra (MvPolynomial σ F) S] [IsScalarTower F (MvPolynomial σ F) S]
lemma exists_lift_with_coordinates [CommRing B] [Algebra F B]
    [Algebra.FormallySmooth (MvPolynomial σ F) S]
    (β : MvPolynomial σ F →ₐ[F] B) (α : B →ₐ[F] S)
    (hαβ : α.comp β = IsScalarTower.toAlgHom F (MvPolynomial σ F) S)
    (hα : Function.Surjective α) (hnil : IsNilpotent (RingHom.ker α)) :
    ∃ τ : S →ₐ[F] B, α.comp τ = AlgHom.id F S ∧
      τ.comp (IsScalarTower.toAlgHom F (MvPolynomial σ F) S) = β := by
  let : Algebra (MvPolynomial σ F) B := β.toRingHom.toAlgebra
  let : IsScalarTower F (MvPolynomial σ F) B :=
    IsScalarTower.of_algebraMap_eq' β.comp_algebraMap.symm
  let ap : B →ₐ[MvPolynomial σ F] S :=
    { α.toRingHom with
      commutes' := fun p => AlgHom.congr_fun hαβ p }
  let τ := Algebra.FormallySmooth.liftOfSurjective
    (AlgHom.id (MvPolynomial σ F) S) ap hα hnil
  have hτ := Algebra.FormallySmooth.comp_liftOfSurjective
    (AlgHom.id (MvPolynomial σ F) S) ap hα hnil
  refine ⟨τ.restrictScalars F, ?_, ?_⟩
  · ext s
    exact AlgHom.congr_fun hτ s
  · ext i
    exact τ.commutes (X i)
theorem exists_regular_taylor [Algebra.FormallySmooth (MvPolynomial σ F) S]
    (n : ℕ) (hn : 0 < n) :
    ∃ τ : S →ₐ[F] JetAlgebra σ S n,
      (∀ s, jetAugment n hn (τ s) = s) ∧
      (∀ i, τ (algebraMap (MvPolynomial σ F) S (X i)) =
        algebraMap S (JetAlgebra σ S n) (algebraMap (MvPolynomial σ F) S (X i)) +
          Ideal.Quotient.mk _ (X i)) := by
  let T := JetAlgebra σ S n
  let x : σ → S := fun i => algebraMap (MvPolynomial σ F) S (X i)
  let β : MvPolynomial σ F →ₐ[F] T :=
    aeval (fun i => algebraMap S T (x i) + Ideal.Quotient.mk _ (X i))
  let α := (jetAugment (σ := σ) (R := S) n hn).restrictScalars F
  have hαβ : α.comp β = IsScalarTower.toAlgHom F (MvPolynomial σ F) S := by
    ext i
    change jetAugment n hn (β (X i)) = x i
    simp only [β, aeval_X, map_add, jetAugment_mk, constantCoeff_X, add_zero]
    exact (jetAugment (σ := σ) (R := S) n hn).commutes (x i)
  obtain ⟨τ, hτ, hcoord⟩ := exists_lift_with_coordinates β α hαβ
    (jetAugment_surjective n hn) (jetAugment_ker_nilpotent n hn)
  refine ⟨τ, fun s => AlgHom.congr_fun hτ s, ?_⟩
  intro i
  have hi := AlgHom.congr_fun hcoord (X i)
  exact hi.trans (aeval_X _ _)
end
noncomputable section
open MvPolynomial
variable {σ F R S : Type*} [CommRing F] [CommRing R] [CommRing S]
  [Algebra F R] [Algebra F S]
lemma map_idealOfVars (φ : R →ₐ[F] S) :
    (idealOfVars σ R).map (MvPolynomial.map φ.toRingHom) = idealOfVars σ S := by
  rw [idealOfVars, Ideal.map_span]
  congr 1
  ext z
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, (MvPolynomial.map_X φ.toRingHom i).symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨X i, ⟨i, rfl⟩, MvPolynomial.map_X φ.toRingHom i⟩
def mapJetAlgebra (φ : R →ₐ[F] S) (n : ℕ) :
    JetAlgebra σ R n →ₐ[F] JetAlgebra σ S n :=
  Ideal.quotientMapₐ _ (MvPolynomial.mapAlgHom φ) (by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
    change ((idealOfVars σ R).map (MvPolynomial.map φ.toRingHom)) ^ n ≤ _
    rw [map_idealOfVars])
@[simp] lemma mapJetAlgebra_mk (φ : R →ₐ[F] S) (n : ℕ) (p : MvPolynomial σ R) :
    mapJetAlgebra (σ := σ) φ n (Ideal.Quotient.mk _ p) =
      Ideal.Quotient.mk _ (MvPolynomial.map φ.toRingHom p) := rfl
lemma jetAugment_map (φ : R →ₐ[F] S) (n : ℕ) (hn : 0 < n)
    (z : JetAlgebra σ R n) :
    jetAugment n hn (mapJetAlgebra φ n z) = φ (jetAugment n hn z) := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
  simp [MvPolynomial.constantCoeff_map]
lemma jetAugment_ker_pow (n : ℕ) (hn : 0 < n) :
    RingHom.ker (jetAugment (σ := σ) (R := S) n hn) ^ n = 0 := by
  rw [jetAugment_ker, ← Ideal.map_pow]
  exact Ideal.map_quotient_self _
end
end MaximalSeshadri.AlgebraicJets
end
end
end
end
section -- MOD 30: OAI.AlgebraicGeometry.Seshadri.Geometry.EtalePointChart
section
namespace MaximalSeshadri.AlgebraicJets
noncomputable section
open MvPolynomial
variable {K S : Type} [Field K] [CommRing S] [Algebra K S]
lemma etale_aeval_reindex {ι κ : Type} (x : ι → S) (h : (aeval (R := K) x).toRingHom.Etale)
    (e : κ ≃ ι) : (aeval (R := K) (fun i => x (e i))).toRingHom.Etale := by
  have he := RingHom.Etale.respectsIso.2 (aeval (R := K) x).toRingHom
    (renameEquiv K e).toRingEquiv h
  convert he using 1
  apply RingHom.ext
  intro p
  change aeval (fun i => x (e i)) p = aeval x (rename e p)
  exact (aeval_rename e x p).symm
lemma etale_aeval_center {ι : Type} (x : ι → S)
    (h : (aeval (R := K) x).toRingHom.Etale) (ρ : S →ₐ[K] K) :
    (aeval (R := K) (fun i => x i - algebraMap K S (ρ (x i)))).toRingHom.Etale := by
  have he := RingHom.Etale.respectsIso.2 (aeval (R := K) x).toRingHom
    (polynomialTranslate (fun i => ρ (x i))).symm.toRingEquiv h
  convert he using 1
  apply ringHom_ext
  · intro c; simp [polynomialTranslate]
  · intro i; simp [polynomialTranslate]
theorem exists_centered_etale_coordinates (n : ℕ)
    [Algebra.IsStandardSmoothOfRelativeDimension n K S] (ρ : S →ₐ[K] K) :
    ∃ x : Fin n → S, (∀ i, ρ (x i) = 0) ∧
      (aeval (R := K) x).toRingHom.Etale := by
  obtain ⟨κ, hκ, x, hcard, hx⟩ := exists_etale_coordinates (R := K) (S := S) n
  let : Fintype κ := Fintype.ofFinite κ
  let e : κ ≃ Fin n := Fintype.equivFinOfCardEq (by simpa using hcard)
  let y := fun i : Fin n => x (e.symm i)
  refine ⟨fun i => y i - algebraMap K S (ρ (y i)), ?_,
    etale_aeval_center y (etale_aeval_reindex x hx e.symm) ρ⟩
  intro i
  simp
end
noncomputable section
variable {R : Type*} [CommRing R]
lemma exists_away_map_le (I J p : Ideal R) [p.IsPrime] (hI : I.FG)
    (hle : I.map (algebraMap R (Localization.AtPrime p)) ≤
      J.map (algebraMap R (Localization.AtPrime p))) :
    ∃ s : R, s ∉ p ∧ I.map (algebraMap R (Localization.Away s)) ≤
      J.map (algebraMap R (Localization.Away s)) := by
  classical
  obtain ⟨t, ht⟩ := hI
  have hden : ∀ x : t, ∃ s : p.primeCompl, s.val * x.val ∈ J := by
    intro x
    have hx : algebraMap R (Localization.AtPrime p) x.val ∈
        J.map (algebraMap R (Localization.AtPrime p)) :=
      hle (Ideal.mem_map_of_mem _ (ht ▸ Ideal.subset_span x.property))
    obtain ⟨s, hs, h⟩ :=
      (IsLocalization.algebraMap_mem_map_algebraMap_iff p.primeCompl _ J x.val).mp hx
    exact ⟨⟨s, hs⟩, h⟩
  choose d hd using hden
  let s : p.primeCompl := ∏ x : t, d x
  refine ⟨s.val, s.property, Ideal.map_le_iff_le_comap.mpr ?_⟩
  rw [← ht, Ideal.span_le]
  intro x hx
  have hdiv : d ⟨x, hx⟩ ∣ s := Finset.dvd_prod_of_mem d (Finset.mem_univ _)
  obtain ⟨c, hc⟩ := hdiv
  have hmul : s.val * x ∈ J := by
    have h := J.mul_mem_left c.val (hd ⟨x, hx⟩)
    simpa only [hc, Submonoid.coe_mul, mul_assoc, mul_left_comm] using h
  change algebraMap R (Localization.Away s.val) x ∈
    J.map (algebraMap R (Localization.Away s.val))
  apply (IsLocalization.algebraMap_mem_map_algebraMap_iff
    (Submonoid.powers s.val) _ J x).mpr
  exact ⟨s.val, Submonoid.mem_powers _, hmul⟩
lemma exists_away_map_eq_of_le (I J p : Ideal R) [p.IsPrime] (hI : I.FG)
    (hJI : J ≤ I)
    (heq : I.map (algebraMap R (Localization.AtPrime p)) =
      J.map (algebraMap R (Localization.AtPrime p))) :
    ∃ s : R, s ∉ p ∧ I.map (algebraMap R (Localization.Away s)) =
      J.map (algebraMap R (Localization.Away s)) := by
  obtain ⟨s, hs, hle⟩ := exists_away_map_le I J p hI heq.le
  exact ⟨s, hs, le_antisymm hle (Ideal.map_mono hJI)⟩
end
noncomputable section
open IsLocalRing
variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
lemma unramified_map_under_local [Algebra.EssFiniteType R S]
    [Algebra.FormallyUnramified R S] (q : Ideal S) [q.IsPrime] :
    (q.under R).map (algebraMap R (Localization.AtPrime q)) =
      q.map (algebraMap S (Localization.AtPrime q)) := by
  let p := q.under R
  let Rp := Localization.AtPrime p
  let Sq := Localization.AtPrime q
  let : Algebra Rp Sq := Localization.AtPrime.algebraOfLiesOver p q
  let : Algebra.EssFiniteType Rp Sq := Algebra.EssFiniteType.of_comp R Rp Sq
  let : Algebra.FormallyUnramified R Sq := Algebra.FormallyUnramified.comp R S Sq
  let : Algebra.FormallyUnramified Rp Sq :=
    Algebra.FormallyUnramified.of_restrictScalars R Rp Sq
  have hmax : (maximalIdeal Rp).map (algebraMap Rp Sq) = maximalIdeal Sq :=
    Algebra.FormallyUnramified.map_maximalIdeal
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal p Rp,
    Ideal.map_map, ← IsScalarTower.algebraMap_eq,
    ← IsLocalization.AtPrime.map_eq_maximalIdeal q Sq] at hmax
  exact hmax
theorem exists_unramified_fiber_neighborhood [IsNoetherianRing S]
    [Algebra.EssFiniteType R S] [Algebra.FormallyUnramified R S]
    (q : Ideal S) [q.IsPrime] :
    ∃ s : S, s ∉ q ∧ q.map (algebraMap S (Localization.Away s)) =
      ((q.under R).map (algebraMap R S)).map
        (algebraMap S (Localization.Away s)) := by
  apply exists_away_map_eq_of_le q ((q.under R).map (algebraMap R S)) q
    (Ideal.fg_of_isNoetherianRing q) Ideal.map_comap_le
  rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq]
  exact (unramified_map_under_local (R := R) q).symm
end
noncomputable section
open MvPolynomial
variable {K S : Type} [Field K] [CommRing S] [Algebra K S]
theorem exists_centered_etale_point_chart (n : ℕ)
    [Algebra.IsStandardSmoothOfRelativeDimension n K S] (ρ : S →ₐ[K] K) :
    ∃ (x : Fin n → S) (s : S), ρ s ≠ 0 ∧ (∀ i, ρ (x i) = 0) ∧
      ((algebraMap S (Localization.Away s)).comp (aeval (R := K) x).toRingHom).Etale ∧
      (RingHom.ker ρ).map (algebraMap S (Localization.Away s)) =
        (idealOfVars (Fin n) K).map
          ((algebraMap S (Localization.Away s)).comp (aeval (R := K) x).toRingHom) := by
  obtain ⟨x, hx, he⟩ := exists_centered_etale_coordinates n ρ
  let φ := aeval (R := K) x
  let : Algebra (MvPolynomial (Fin n) K) S := φ.toRingHom.toAlgebra
  let : IsScalarTower K (MvPolynomial (Fin n) K) S :=
    IsScalarTower.of_algebraMap_eq' φ.comp_algebraMap.symm
  let : Algebra.Etale (MvPolynomial (Fin n) K) S := he
  let : Algebra.IsStandardSmooth K S :=
    Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth n (R := K) (S := S)
  let : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing K S
  let q := RingHom.ker ρ
  let : q.IsMaximal := RingHom.ker_isMaximal_of_surjective ρ
    (fun c => ⟨algebraMap K S c, by simp⟩)
  have hp : q.under (MvPolynomial (Fin n) K) = idealOfVars (Fin n) K := by
    rw [idealOfVars_eq_ker_constantCoeff]
    have hc : ρ.toRingHom.comp φ.toRingHom = constantCoeff := by
      apply ringHom_ext
      · intro c; simp [φ]
      · intro i; simpa [φ] using hx i
    change RingHom.ker (ρ.toRingHom.comp φ.toRingHom) = _
    rw [hc]
  obtain ⟨s, hs, hI⟩ :=
    exists_unramified_fiber_neighborhood (R := MvPolynomial (Fin n) K) q
  refine ⟨x, s, hs, hx, ?_, ?_⟩
  · change (algebraMap (MvPolynomial (Fin n) K) (Localization.Away s)).Etale
    exact RingHom.etale_algebraMap.mpr inferInstance
  · rw [hp, Ideal.map_map] at hI
    change Ideal.map (algebraMap S (Localization.Away s)) q = Ideal.map ((algebraMap S (Localization.Away s)).comp (algebraMap (MvPolynomial (Fin n) K) S)) (idealOfVars (Fin n) K)
    exact hI
end
end MaximalSeshadri.AlgebraicJets
namespace MaximalSeshadri.PointBlowup
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MaximalSeshadri.AlgebraicJets
variable {K S : Type} [Field K] [CommRing S] [Algebra K S]
end
end MaximalSeshadri.PointBlowup
end
end
section -- MOD 121: OAI.AlgebraicGeometry.Seshadri.Analytic.ConvergentSeries
section
noncomputable section
section
namespace MaximalSeshadri
open scoped BigOperators Topology
open Filter Set
abbrev Exponent := ℕ × ℕ
noncomputable def monomialDeriv (n a : ℕ) (x : ℂ) : ℂ :=
  (n.descFactorial a : ℂ) * x ^ (n - a)
lemma monomialDeriv_eq (n a : ℕ) :
    monomialDeriv n a = iteratedDeriv a (fun x : ℂ => x ^ n) := by
  ext x
  simp only [monomialDeriv, iteratedDeriv_pow]
lemma deriv_monomialDeriv (n a : ℕ) :
    deriv (monomialDeriv n a) = monomialDeriv n (a + 1) := by
  simp only [monomialDeriv_eq, iteratedDeriv_succ]
lemma differentiable_monomialDeriv (n a : ℕ) :
    Differentiable ℂ (monomialDeriv n a) := by
  unfold monomialDeriv
  fun_prop
noncomputable def seriesPartial (c : Exponent → ℂ) (a b : ℕ) (x z : ℂ) : ℂ :=
  ∑' p : Exponent, c p * monomialDeriv p.1 a x * monomialDeriv p.2 b z
noncomputable def seriesEval (c : Exponent → ℂ) (x z : ℂ) : ℂ :=
  ∑' p : Exponent, c p * x ^ p.1 * z ^ p.2
lemma seriesPartial_zero (c : Exponent → ℂ) : seriesPartial c 0 0 = seriesEval c := by
  ext x z
  simp [seriesPartial, seriesEval, monomialDeriv]
noncomputable def derivativeMajorant (c : Exponent → ℂ) (R : ℝ) (a b : ℕ)
    (p : Exponent) : ℝ :=
  ‖c p‖ * ((p.1.descFactorial a : ℝ) * R ^ (p.1 - a)) *
    ((p.2.descFactorial b : ℝ) * R ^ (p.2 - b))
def DerivativeSummable (c : Exponent → ℂ) (R : ℝ) : Prop :=
  ∀ a b : ℕ, Summable (derivativeMajorant c R a b)
lemma norm_monomialDeriv_le (n a : ℕ) (x : ℂ) (R : ℝ) (hx : ‖x‖ ≤ R) :
    ‖monomialDeriv n a x‖ ≤ (n.descFactorial a : ℝ) * R ^ (n - a) := by
  simp only [monomialDeriv, norm_mul, norm_natCast, norm_pow]
  gcongr
lemma norm_seriesTerm_le (c : Exponent → ℂ) (R : ℝ) (a b : ℕ) (p : Exponent)
    (x z : ℂ) (hx : ‖x‖ ≤ R) (hz : ‖z‖ ≤ R) :
    ‖c p * monomialDeriv p.1 a x * monomialDeriv p.2 b z‖ ≤
      derivativeMajorant c R a b p := by
  rw [norm_mul, norm_mul]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (norm_monomialDeriv_le _ _ _ _ hx)
    (norm_nonneg _)) (norm_monomialDeriv_le _ _ _ _ hz) (norm_nonneg _)
    (mul_nonneg (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg
      ((norm_nonneg x).trans hx) _)))
lemma summable_seriesPartial (c : Exponent → ℂ) (R : ℝ) (hs : DerivativeSummable c R)
    (a b : ℕ) (x z : ℂ) (hx : ‖x‖ ≤ R) (hz : ‖z‖ ≤ R) :
    Summable (fun p : Exponent => c p * monomialDeriv p.1 a x * monomialDeriv p.2 b z) :=
  (hs a b).of_norm_bounded (fun p => norm_seriesTerm_le c R a b p x z hx hz)
lemma deriv_seriesPartial_left (c : Exponent → ℂ) (R : ℝ)
    (hs : DerivativeSummable c R) (a b : ℕ) (x z : ℂ)
    (hx : ‖x‖ < R) (hz : ‖z‖ ≤ R) :
    deriv (fun w => seriesPartial c a b w z) x = seriesPartial c (a + 1) b x z := by
  have hsum := Complex.hasSum_deriv_of_summable_norm (hs a b)
    (U := Metric.ball (0 : ℂ) R)
    (F := fun p : Exponent => fun w : ℂ => c p * monomialDeriv p.1 a w *
      monomialDeriv p.2 b z)
    (fun p => ((differentiable_monomialDeriv p.1 a).const_mul (c p)).mul_const
      (monomialDeriv p.2 b z) |>.differentiableOn)
    Metric.isOpen_ball
    (fun p w hw => norm_seriesTerm_le c R a b p w z
      (by simpa only [dist_zero_right] using (Metric.mem_ball.mp hw).le) hz)
    (by simpa only [Metric.mem_ball, dist_zero_right] using hx)
  have he (p : Exponent) :
      deriv (fun w : ℂ => c p * monomialDeriv p.1 a w * monomialDeriv p.2 b z) x =
        c p * monomialDeriv p.1 (a + 1) x * monomialDeriv p.2 b z := by
    rw [deriv_mul_const_field, deriv_const_mul_field, deriv_monomialDeriv]
  simpa only [seriesPartial, he] using hsum.tsum_eq.symm
lemma deriv_seriesPartial_right (c : Exponent → ℂ) (R : ℝ)
    (hs : DerivativeSummable c R) (a b : ℕ) (x z : ℂ)
    (hx : ‖x‖ ≤ R) (hz : ‖z‖ < R) :
    deriv (fun w => seriesPartial c a b x w) z = seriesPartial c a (b + 1) x z := by
  have hsum := Complex.hasSum_deriv_of_summable_norm (hs a b)
    (U := Metric.ball (0 : ℂ) R)
    (F := fun p : Exponent => fun w : ℂ => c p * monomialDeriv p.1 a x *
      monomialDeriv p.2 b w)
    (fun p => ((differentiable_monomialDeriv p.2 b).const_mul
      (c p * monomialDeriv p.1 a x)).differentiableOn)
    Metric.isOpen_ball
    (fun p w hw => norm_seriesTerm_le c R a b p x w hx
      (by simpa only [dist_zero_right] using (Metric.mem_ball.mp hw).le))
    (by simpa only [Metric.mem_ball, dist_zero_right] using hz)
  have he (p : Exponent) :
      deriv (fun w : ℂ => c p * monomialDeriv p.1 a x * monomialDeriv p.2 b w) z =
        c p * monomialDeriv p.1 a x * monomialDeriv p.2 (b + 1) z := by
    rw [deriv_const_mul_field, deriv_monomialDeriv]
  simpa only [seriesPartial, he] using hsum.tsum_eq.symm
lemma iteratedDeriv_series_left (c : Exponent → ℂ) (R : ℝ)
    (hs : DerivativeSummable c R) (a : ℕ) (x z : ℂ)
    (hx : ‖x‖ < R) (hz : ‖z‖ < R) :
    iteratedDeriv a (fun w => seriesEval c w z) x = seriesPartial c a 0 x z := by
  induction a generalizing x with
  | zero => simp [← seriesPartial_zero]
  | succ a ih =>
    rw [iteratedDeriv_succ]
    have he : iteratedDeriv a (fun w => seriesEval c w z) =ᶠ[𝓝 x]
        (fun w => seriesPartial c a 0 w z) := by
      filter_upwards [((continuous_norm.tendsto x).eventually (gt_mem_nhds hx))] with w hw
      exact ih w hw
    rw [he.deriv_eq]
    exact deriv_seriesPartial_left c R hs a 0 x z hx hz.le
lemma iteratedDeriv_series_right (c : Exponent → ℂ) (R : ℝ)
    (hs : DerivativeSummable c R) (a b : ℕ) (x z : ℂ)
    (hx : ‖x‖ < R) (hz : ‖z‖ < R) :
    iteratedDeriv b (fun w => seriesPartial c a 0 x w) z = seriesPartial c a b x z := by
  induction b generalizing z with
  | zero => rfl
  | succ b ih =>
    rw [iteratedDeriv_succ]
    have he : iteratedDeriv b (fun w => seriesPartial c a 0 x w) =ᶠ[𝓝 z]
        (fun w => seriesPartial c a b x w) := by
      filter_upwards [((continuous_norm.tendsto z).eventually (gt_mem_nhds hz))] with w hw
      exact ih w hw
    rw [he.deriv_eq]
    exact deriv_seriesPartial_right c R hs a b x z hx.le hz
theorem mixedDeriv_seriesEval (c : Exponent → ℂ) (R : ℝ)
    (hs : DerivativeSummable c R) (a b : ℕ) (x z : ℂ)
    (hx : ‖x‖ < R) (hz : ‖z‖ < R) :
    iteratedDeriv b (fun v => iteratedDeriv a (fun u => seriesEval c u v) x) z =
      seriesPartial c a b x z := by
  have he : (fun v => iteratedDeriv a (fun u => seriesEval c u v) x) =ᶠ[𝓝 z]
      (fun v => seriesPartial c a 0 x v) := by
    filter_upwards [((continuous_norm.tendsto z).eventually (gt_mem_nhds hz))] with v hv
    exact iteratedDeriv_series_left c R hs a x v hx hv
  rw [he.iteratedDeriv_eq b]
  exact iteratedDeriv_series_right c R hs a b x z hx hz
def AbsolutelyConvergentAt (c : Exponent → ℂ) (R : ℝ) : Prop :=
  Summable (fun p : Exponent => ‖c p‖ * R ^ (p.1 + p.2))
def ConvergentSeries (c : Exponent → ℂ) : Prop :=
  ∃ R : ℝ, 0 < R ∧ AbsolutelyConvergentAt c R
lemma descFactorial_radius_le (n a : ℕ) (ρ : ℝ) (hρ : 0 < ρ) :
    (n.descFactorial a : ℝ) * ρ ^ (n - a) ≤
      (n : ℝ) ^ a * (ρ ^ n / ρ ^ a) := by
  by_cases h : a ≤ n
  · have he : ρ ^ (n - a) = ρ ^ n / ρ ^ a := by
      apply (eq_div_iff (pow_ne_zero _ hρ.ne')).2
      rw [← pow_add, Nat.sub_add_cancel h]
    rw [← he]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.descFactorial_le_pow n a)
      (pow_nonneg hρ.le _)
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega), Nat.cast_zero, zero_mul]
    positivity
theorem derivativeSummable_of_absolute (c : Exponent → ℂ) (R ρ : ℝ)
    (hR : 0 < R) (hρ : 0 < ρ) (hsmall : ρ < R)
    (hc : AbsolutelyConvergentAt c R) : DerivativeSummable c ρ := by
  let C : ℝ := ∑' p : Exponent, ‖c p‖ * R ^ (p.1 + p.2)
  have hC : 0 ≤ C := tsum_nonneg (fun p => by positivity)
  have hb (p : Exponent) : ‖c p‖ ≤ C / R ^ (p.1 + p.2) := by
    apply (le_div_iff₀ (pow_pos hR _)).2
    exact hc.le_tsum p (fun p _ => by positivity)
  have ht0 : 0 ≤ ρ / R := div_nonneg hρ.le hR.le
  have ht : ‖ρ / R‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg ht0]
    exact (div_lt_one hR).2 hsmall
  intro a b
  have hsum := ((summable_pow_mul_geometric_of_norm_lt_one a ht).mul_of_nonneg
    (summable_pow_mul_geometric_of_norm_lt_one b ht)
    (fun n => by positivity) (fun n => by positivity)).mul_left (C / (ρ ^ a * ρ ^ b))
  refine Summable.of_nonneg_of_le (fun p => by unfold derivativeMajorant; positivity)
    (fun p => ?_) hsum
  unfold derivativeMajorant
  calc
    _ ≤ (C / R ^ (p.1 + p.2)) *
        ((p.1 : ℝ) ^ a * (ρ ^ p.1 / ρ ^ a)) *
        ((p.2 : ℝ) ^ b * (ρ ^ p.2 / ρ ^ b)) := by
      apply mul_le_mul _ (descFactorial_radius_le p.2 b ρ hρ) (by positivity) (by positivity)
      exact mul_le_mul (hb p) (descFactorial_radius_le p.1 a ρ hρ)
        (by positivity) (by positivity)
    _ = C / (ρ ^ a * ρ ^ b) *
        ((p.1 : ℝ) ^ a * (ρ / R) ^ p.1 * ((p.2 : ℝ) ^ b * (ρ / R) ^ p.2)) := by
      rw [pow_add, div_pow, div_pow]
      ring
end MaximalSeshadri
end
end
end
end
section -- MOD 122: OAI.AlgebraicGeometry.Seshadri.Analytic.TaylorCoefficients
section
noncomputable section
section
namespace MaximalSeshadri.AnalyticCoordinates
noncomputable section
open scoped BigOperators NNReal ENNReal
def wordExponent {n : ℕ} (w : Fin n → Bool) : ℕ × ℕ :=
  ((Finset.univ.filter (fun i => w i = false)).card,
    (Finset.univ.filter (fun i => w i = true)).card)
lemma wordExponent_degree {n : ℕ} (w : Fin n → Bool) :
    (wordExponent w).1 + (wordExponent w).2 = n := by
  simpa [wordExponent] using
    (Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => w i = false))
def coordinateVector : Bool → ℂ × ℂ
  | false => (1, 0)
  | true => (0, 1)
@[simp] lemma norm_coordinateVector (b : Bool) : ‖coordinateVector b‖ = 1 := by
  cases b <;> simp [coordinateVector, Prod.norm_def]
lemma prod_coordinate_word {n : ℕ} (w : Fin n → Bool) (x z : ℂ) :
    (∏ i, if w i = false then x else z) = x ^ (wordExponent w).1 * z ^ (wordExponent w).2 := by
  simp [Finset.prod_ite, wordExponent]
theorem multilinear_coordinate_expansion {n : ℕ}
    (p : ContinuousMultilinearMap ℂ (fun _ : Fin n => ℂ × ℂ) ℂ) (x z : ℂ) :
    p (fun _ => (x, z)) =
      ∑ w : Fin n → Bool,
        p (fun i => coordinateVector (w i)) *
          x ^ (wordExponent w).1 * z ^ (wordExponent w).2 := by
  have h := p.map_sum (fun (_ : Fin n) (b : Bool) =>
    (if b = false then x else z) • coordinateVector b)
  have he : (fun _ : Fin n => ∑ b : Bool,
      (if b = false then x else z) • coordinateVector b) = fun _ => (x, z) := by
    ext i <;> simp [coordinateVector]
  rw [he] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro w _
  rw [p.map_smul_univ, smul_eq_mul, prod_coordinate_word]
  ring
def ordinaryCoefficient (p : FormalMultilinearSeries ℂ (ℂ × ℂ) ℂ) (a b : ℕ) : ℂ :=
  ∑ w : Fin (a + b) → Bool, if wordExponent w = (a, b) then
    p (a + b) (fun i => coordinateVector (w i)) else 0
lemma ordinaryCoefficient_norm_le (p : FormalMultilinearSeries ℂ (ℂ × ℂ) ℂ) (a b : ℕ) :
    ‖ordinaryCoefficient p a b‖ ≤ (2 : ℝ) ^ (a + b) * ‖p (a + b)‖ := by
  calc
    _ ≤ ∑ _w : Fin (a + b) → Bool, ‖p (a + b)‖ := by
      apply norm_sum_le_of_le _
      intro w _
      split_ifs
      · simpa using (p (a + b)).le_opNorm (fun i => coordinateVector (w i))
      · simp
    _ = _ := by simp
lemma ordinaryCoefficient_eq_degree (p : FormalMultilinearSeries ℂ (ℂ × ℂ) ℂ)
    {a b n : ℕ} (h : a + b = n) :
    ordinaryCoefficient p a b = ∑ w : Fin n → Bool, if wordExponent w = (a, b) then
      p n (fun i => coordinateVector (w i)) else 0 := by
  subst n
  rfl
theorem ordinaryCoefficient_homogeneous (p : FormalMultilinearSeries ℂ (ℂ × ℂ) ℂ)
    (n : ℕ) (x z : ℂ) :
    (∑ ab ∈ Finset.HasAntidiagonal.antidiagonal n,
      ordinaryCoefficient p ab.1 ab.2 * x ^ ab.1 * z ^ ab.2) =
        p n (fun _ => (x, z)) := by
  rw [multilinear_coordinate_expansion]
  have he : (∑ ab ∈ Finset.HasAntidiagonal.antidiagonal n,
      ordinaryCoefficient p ab.1 ab.2 * x ^ ab.1 * z ^ ab.2) =
      ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal n, ∑ w : Fin n → Bool,
        if wordExponent w = ab then
          p n (fun i => coordinateVector (w i)) * x ^ ab.1 * z ^ ab.2 else 0 := by
    apply Finset.sum_congr rfl
    intro ab hab
    rw [ordinaryCoefficient_eq_degree p (Finset.HasAntidiagonal.mem_antidiagonal.mp hab)]
    simp only [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro w _
    split_ifs <;> simp
  rw [he, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  simp [Finset.HasAntidiagonal.mem_antidiagonal, wordExponent_degree]
theorem ordinaryCoefficient_geometric_bound (p : FormalMultilinearSeries ℂ (ℂ × ℂ) ℂ)
    (ρ C : ℝ) (hρ : 0 < ρ)
    (hp : ∀ n, ‖p n‖ ≤ C / ρ ^ n) (a b : ℕ) :
    ‖ordinaryCoefficient p a b‖ * (ρ / 4) ^ (a + b) ≤ C * (1 / 2 : ℝ) ^ (a + b) := by
  calc
    _ ≤ ((2 : ℝ) ^ (a + b) * (C / ρ ^ (a + b))) * (ρ / 4) ^ (a + b) := by
      gcongr
      exact (ordinaryCoefficient_norm_le p a b).trans (mul_le_mul_of_nonneg_left
        (hp (a + b)) (by positivity))
    _ = _ := by
      rw [div_pow, div_pow]
      field_simp
      ring_nf
      rw [Nat.mul_comm a 2, Nat.mul_comm b 2, pow_mul, pow_mul]
      norm_num
theorem ordinaryCoefficient_absolutely_convergent
    (p : FormalMultilinearSeries ℂ (ℂ × ℂ) ℂ) (ρ : ℝ≥0)
    (hρ : 0 < ρ) (hr : (ρ : ℝ≥0∞) < p.radius) :
    Summable (fun ab : ℕ × ℕ => ‖ordinaryCoefficient p ab.1 ab.2‖ *
      ((ρ : ℝ) / 4) ^ (ab.1 + ab.2)) := by
  obtain ⟨C, _, hp⟩ := p.norm_le_div_pow_of_pos_of_lt_radius hρ hr
  have hs : Summable (fun ab : ℕ × ℕ => C * ((1 / 2 : ℝ) ^ (ab.1 + ab.2))) := by
    have h := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1))
    simpa only [pow_add] using (h.mul_of_nonneg h (fun _ => by positivity)
      (fun _ => by positivity)).mul_left C
  exact Summable.of_nonneg_of_le (fun _ => by positivity)
    (fun ab => ordinaryCoefficient_geometric_bound p ρ C hρ hp ab.1 ab.2) hs
lemma ordinary_hasSum_by_degree (c : ℕ × ℕ → ℂ) (hc : Summable c) :
    HasSum (fun n : ℕ => ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal n, c ab) (∑' ab, c ab) := by
  let e := Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)
  have hs : HasSum (fun s : Σ n : ℕ, Finset.HasAntidiagonal.antidiagonal n => c s.2.val)
      (∑' ab, c ab) := e.hasSum_iff.mpr hc.hasSum
  apply hs.sigma
  intro n
  simpa only [Finset.sum_coe_sort] using
    (hasSum_fintype (fun ab : Finset.HasAntidiagonal.antidiagonal n => c ab.val))
lemma ordinary_terms_summable (c : ℕ × ℕ → ℂ) (R : ℝ) (hR : 0 ≤ R)
    (hc : Summable (fun ab => ‖c ab‖ * R ^ (ab.1 + ab.2)))
    (x z : ℂ) (hx : ‖x‖ ≤ R) (hz : ‖z‖ ≤ R) :
    Summable (fun ab => c ab * x ^ ab.1 * z ^ ab.2) := by
  apply Summable.of_norm
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hc
  intro ab
  simp only [norm_mul, norm_pow, pow_add, ← mul_assoc]
  gcongr
theorem hasFPowerSeriesOnBall_ordinary_expansion
    (f : ℂ × ℂ → ℂ) (p : FormalMultilinearSeries ℂ (ℂ × ℂ) ℂ)
    (r : ℝ≥0∞) (hf : HasFPowerSeriesOnBall f p 0 r)
    (ρ : ℝ≥0) (hρ : 0 < ρ) (hr : (ρ : ℝ≥0∞) < r)
    (x z : ℂ) (hx : ‖x‖ < (ρ : ℝ) / 4) (hz : ‖z‖ < (ρ : ℝ) / 4) :
    f (x,z) = ∑' ab : ℕ × ℕ, ordinaryCoefficient p ab.1 ab.2 * x ^ ab.1 * z ^ ab.2 := by
  have hc := ordinaryCoefficient_absolutely_convergent p ρ hρ (hr.trans_le hf.r_le)
  have hs := ordinary_terms_summable (fun ab => ordinaryCoefficient p ab.1 ab.2)
    ((ρ : ℝ) / 4) (by positivity) hc x z hx.le hz.le
  have hh := ordinary_hasSum_by_degree _ hs
  simp_rw [ordinaryCoefficient_homogeneous] at hh
  have hnorm : ‖(x,z)‖₊ < ρ := by
    change max ‖x‖ ‖z‖ < (ρ : ℝ)
    apply max_lt
    · linarith [show (0 : ℝ) < ρ from hρ]
    · linarith [show (0 : ℝ) < ρ from hρ]
  have hm : (x,z) ∈ Metric.eball (0 : ℂ × ℂ) r := by
    rw [mem_eball_zero_iff]
    exact (ENNReal.coe_lt_coe.mpr hnorm).trans hr
  have hh' := hf.hasSum hm
  simpa only [zero_add] using hh'.unique hh
theorem analyticAt_exists_ordinary_expansion (f : ℂ × ℂ → ℂ)
    (hf : AnalyticAt ℂ f 0) :
    ∃ c : ℕ × ℕ → ℂ, ∃ R : ℝ, 0 < R ∧
      Summable (fun ab => ‖c ab‖ * R ^ (ab.1 + ab.2)) ∧
      ∀ x z : ℂ, ‖x‖ < R → ‖z‖ < R →
        f (x,z) = ∑' ab : ℕ × ℕ, c ab * x ^ ab.1 * z ^ ab.2 := by
  obtain ⟨p, r, hp⟩ := hf
  obtain ⟨ρ, hρ, hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
  have hρ' : (0 : ℝ≥0) < ρ := by exact_mod_cast hρ
  refine ⟨fun ab => ordinaryCoefficient p ab.1 ab.2, (ρ : ℝ) / 4, by positivity,
    ordinaryCoefficient_absolutely_convergent p ρ hρ' (hr.trans_le hp.r_le), ?_⟩
  intro x z hx hz
  exact hasFPowerSeriesOnBall_ordinary_expansion f p r hp ρ hρ' hr x z hx hz
end
end MaximalSeshadri.AnalyticCoordinates
namespace MaximalSeshadri.AnalyticCoordinates
noncomputable section
open scoped BigOperators Topology
open Filter Set
lemma monomialDeriv_at_zero (n a : ℕ) :
    monomialDeriv n a 0 = if n = a then (a.factorial : ℂ) else 0 := by
  by_cases h : n = a
  · subst n
    simp [monomialDeriv, Nat.descFactorial_self]
  · rw [ite_eq_right_iff.mpr (fun he => (h he).elim)]
    by_cases hn : n < a
    · simp [monomialDeriv, Nat.descFactorial_eq_zero_iff_lt.mpr hn]
    · have hd : n - a ≠ 0 := by omega
      simp [monomialDeriv, zero_pow hd]
lemma seriesPartial_at_zero (c : Exponent → ℂ) (a b : ℕ) :
    seriesPartial c a b 0 0 = c (a,b) * (a.factorial : ℂ) * (b.factorial : ℂ) := by
  unfold seriesPartial
  rw [tsum_eq_single (a,b)]
  · simp [monomialDeriv_at_zero]
  · intro p hp
    by_cases h₁ : p.1 = a
    · have h₂ : p.2 ≠ b := by intro h₂; exact hp (Prod.ext h₁ h₂)
      simp [monomialDeriv_at_zero, h₂]
    · simp [monomialDeriv_at_zero, h₁]
theorem mixedDeriv_at_zero (c : Exponent → ℂ) (hc : ConvergentSeries c) (a b : ℕ) :
    iteratedDeriv b (fun z => iteratedDeriv a (fun x => seriesEval c x z) 0) 0 =
      c (a,b) * (a.factorial : ℂ) * (b.factorial : ℂ) := by
  obtain ⟨R, hR, hconv⟩ := hc
  rw [mixedDeriv_seriesEval c (R / 2)
    (derivativeSummable_of_absolute c R (R / 2) hR (by positivity) (by linarith) hconv)
    a b 0 0 (by simpa using (show (0 : ℝ) < R / 2 by positivity))
      (by simpa using (show (0 : ℝ) < R / 2 by positivity))]
  exact seriesPartial_at_zero c a b
lemma mixedDeriv_congr_germ (f g : ℂ × ℂ → ℂ) (h : f =ᶠ[𝓝 0] g) (a b : ℕ) :
    iteratedDeriv b (fun z => iteratedDeriv a (fun x => f (x,z)) 0) 0 =
      iteratedDeriv b (fun z => iteratedDeriv a (fun x => g (x,z)) 0) 0 := by
  obtain ⟨ε, hε, hfg⟩ := Metric.eventually_nhds_iff.mp h
  have hn : ∀ᶠ z : ℂ in 𝓝 0, ‖z‖ < ε := by
    change {z : ℂ | ‖z‖ < ε} ∈ 𝓝 (0 : ℂ)
    simpa only [Metric.ball, dist_zero_right] using
      (Metric.ball_mem_nhds (0 : ℂ) hε)
  apply Filter.EventuallyEq.iteratedDeriv_eq
  filter_upwards [hn] with z hz
  apply Filter.EventuallyEq.iteratedDeriv_eq
  filter_upwards [hn] with x hx
  apply hfg
  simpa [Prod.dist_eq, dist_zero_right, max_lt_iff] using And.intro hx hz
theorem convergent_expansion_unique (c d : Exponent → ℂ)
    (hc : ConvergentSeries c) (hd : ConvergentSeries d)
    (heq : (fun q : ℂ × ℂ => seriesEval c q.1 q.2) =ᶠ[𝓝 0]
      (fun q : ℂ × ℂ => seriesEval d q.1 q.2)) : c = d := by
  ext ab
  have h := mixedDeriv_congr_germ _ _ heq ab.1 ab.2
  rw [mixedDeriv_at_zero c hc, mixedDeriv_at_zero d hd] at h
  exact mul_right_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero ab.1)
    (mul_right_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero ab.2) h)
def analyticFunctionAlgebra : Subalgebra ℂ (ℂ × ℂ → ℂ) where
  carrier := {f | AnalyticAt ℂ f 0}
  mul_mem' := fun hf hg => hf.mul hg
  add_mem' := fun hf hg => hf.add hg
  algebraMap_mem' := fun _ => analyticAt_const
def analyticCoefficients (f : analyticFunctionAlgebra) : Exponent → ℂ :=
  (analyticAt_exists_ordinary_expansion f f.property).choose
lemma analyticCoefficients_spec (f : analyticFunctionAlgebra) :
    ConvergentSeries (analyticCoefficients f) ∧
      (fun q : ℂ × ℂ => f.val q) =ᶠ[𝓝 0]
        (fun q : ℂ × ℂ => seriesEval (analyticCoefficients f) q.1 q.2) := by
  obtain ⟨R, hR, hsum, heq⟩ := (analyticAt_exists_ordinary_expansion f f.property).choose_spec
  refine ⟨⟨R, hR, hsum⟩, ?_⟩
  apply Metric.eventually_nhds_iff.mpr
  refine ⟨R, hR, ?_⟩
  intro q hq
  have hq' : ‖q.1‖ < R ∧ ‖q.2‖ < R := by
    simpa [Prod.dist_eq, dist_zero_right, Prod.norm_def, max_lt_iff] using hq
  exact heq q.1 q.2 hq'.1 hq'.2
theorem analyticCoefficients_eq_derivative (f : analyticFunctionAlgebra) (a b : ℕ) :
    analyticCoefficients f (a,b) * (a.factorial : ℂ) * (b.factorial : ℂ) =
      iteratedDeriv b (fun z => iteratedDeriv a (fun x => f.val (x,z)) 0) 0 := by
  rw [mixedDeriv_congr_germ _ _ (analyticCoefficients_spec f).2 a b]
  exact (mixedDeriv_at_zero _ (analyticCoefficients_spec f).1 a b).symm
end
end MaximalSeshadri.AnalyticCoordinates
namespace MaximalSeshadri.AnalyticCoordinates
noncomputable section
open scoped BigOperators Topology
open Filter
local instance : Finset.HasAntidiagonal Exponent :=
  Finset.HasAntidiagonal.antidiagonalOfLocallyFinite
def coeffConvolution (c d : Exponent → ℂ) (e : Exponent) : ℂ :=
  ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal e, c ab.1 * d ab.2
lemma absolute_mono {c : Exponent → ℂ} {R ρ : ℝ}
    (hR : AbsolutelyConvergentAt c R) (hρ : 0 ≤ ρ) (h : ρ ≤ R) :
    AbsolutelyConvergentAt c ρ := by
  exact Summable.of_nonneg_of_le (fun p => by positivity)
    (fun p => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ h _) (norm_nonneg _)) hR
lemma absolute_terms_summable {c : Exponent → ℂ} {R : ℝ}
    (hc : AbsolutelyConvergentAt c R) {x z : ℂ} (hx : ‖x‖ ≤ R) (hz : ‖z‖ ≤ R) :
    Summable (fun e : Exponent => ‖c e * x ^ e.1 * z ^ e.2‖) := by
  exact (ordinary_terms_summable c R ((norm_nonneg _).trans hx) hc x z hx hz).norm
lemma absolute_convolution {c d : Exponent → ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hc : AbsolutelyConvergentAt c R) (hd : AbsolutelyConvergentAt d R) :
    AbsolutelyConvergentAt (coeffConvolution c d) R := by
  have hs := hc.mul_of_nonneg hd (fun e => by positivity) (fun e => by positivity)
  have ht := (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd
    (A := Exponent)).summable_iff.mpr hs
  have hu := ht.sigma
  change Summable (fun e : Exponent => ∑' ab : Finset.HasAntidiagonal.antidiagonal e,
    (‖c ab.val.1‖ * R ^ (ab.val.1.1 + ab.val.1.2)) *
      (‖d ab.val.2‖ * R ^ (ab.val.2.1 + ab.val.2.2))) at hu
  have hu' : Summable (fun e : Exponent => ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal e,
    (‖c ab.1‖ * R ^ (ab.1.1 + ab.1.2)) *
      (‖d ab.2‖ * R ^ (ab.2.1 + ab.2.2))) := hu.congr (fun e => by
        rw [tsum_fintype]
        exact Finset.sum_coe_sort (Finset.HasAntidiagonal.antidiagonal e)
          (fun ab : Exponent × Exponent => (‖c ab.1‖ * R ^ (ab.1.1 + ab.1.2)) *
            (‖d ab.2‖ * R ^ (ab.2.1 + ab.2.2))))
  refine Summable.of_nonneg_of_le (fun e => by positivity) (fun e => ?_) hu'
  calc
    ‖coeffConvolution c d e‖ * R ^ (e.1 + e.2) ≤
      (∑ ab ∈ Finset.HasAntidiagonal.antidiagonal e, ‖c ab.1 * d ab.2‖) *
        R ^ (e.1 + e.2) := by
          exact mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg hR _)
    _ = ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal e,
      (‖c ab.1‖ * R ^ (ab.1.1 + ab.1.2)) *
        (‖d ab.2‖ * R ^ (ab.2.1 + ab.2.2)) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro ab hab
      have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
      have he₁ := congrArg Prod.fst he
      have he₂ := congrArg Prod.snd he
      simp only [Prod.fst_add, Prod.snd_add] at he₁ he₂
      rw [← he₁, ← he₂, norm_mul]
      simp only [pow_add]
      ring
lemma seriesEval_convolution {c d : Exponent → ℂ} {R : ℝ}
    (hc : AbsolutelyConvergentAt c R) (hd : AbsolutelyConvergentAt d R)
    {x z : ℂ} (hx : ‖x‖ ≤ R) (hz : ‖z‖ ≤ R) :
    seriesEval (coeffConvolution c d) x z = seriesEval c x z * seriesEval d x z := by
  have hf := absolute_terms_summable hc hx hz
  have hg := absolute_terms_summable hd hx hz
  have hs := summable_mul_of_summable_norm hf hg
  let E := Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := Exponent)
  have ht := E.summable_iff.mpr hs
  unfold seriesEval
  rw [tsum_mul_tsum_of_summable_norm hf hg, ← E.tsum_eq]
  have hsum := ht.tsum_sigma
  simp only [Function.comp_def] at hsum
  rw [hsum]
  apply tsum_congr
  intro e
  change _ = ∑' ab : Finset.HasAntidiagonal.antidiagonal e,
    (c ab.val.1 * x ^ ab.val.1.1 * z ^ ab.val.1.2) *
      (d ab.val.2 * x ^ ab.val.2.1 * z ^ ab.val.2.2)
  rw [tsum_fintype]
  have heq := Finset.sum_coe_sort (Finset.HasAntidiagonal.antidiagonal e)
    (fun ab : Exponent × Exponent =>
      (c ab.1 * x ^ ab.1.1 * z ^ ab.1.2) * (d ab.2 * x ^ ab.2.1 * z ^ ab.2.2))
  rw [heq]
  simp only [coeffConvolution, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro ab hab
  have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
  have he₁ := congrArg Prod.fst he
  have he₂ := congrArg Prod.snd he
  simp only [Prod.fst_add, Prod.snd_add] at he₁ he₂
  rw [← he₁, ← he₂]
  simp only [pow_add]
  ring
end
end MaximalSeshadri.AnalyticCoordinates
end
end
end
end
section -- MOD 123: OAI.AlgebraicGeometry.Seshadri.Analytic.FormalSeries
section
noncomputable section
section
namespace MaximalSeshadri.AnalyticCoordinates
noncomputable section
open scoped BigOperators Topology
open Filter
local instance : Finset.HasAntidiagonal Exponent :=
  Finset.HasAntidiagonal.antidiagonalOfLocallyFinite
lemma absolute_add {c d : Exponent → ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hc : AbsolutelyConvergentAt c R) (hd : AbsolutelyConvergentAt d R) :
    AbsolutelyConvergentAt (c + d) R := by
  refine Summable.of_nonneg_of_le (fun p => by positivity) (fun p => ?_) (hc.add hd)
  change ‖c p + d p‖ * R ^ (p.1 + p.2) ≤ _
  calc
    _ ≤ (‖c p‖ + ‖d p‖) * R ^ (p.1 + p.2) :=
      mul_le_mul_of_nonneg_right (norm_add_le _ _) (pow_nonneg hR _)
    _ = _ := by ring
lemma seriesEval_add {c d : Exponent → ℂ} {R : ℝ}
    (hc : AbsolutelyConvergentAt c R) (hd : AbsolutelyConvergentAt d R)
    {x z : ℂ} (hx : ‖x‖ ≤ R) (hz : ‖z‖ ≤ R) :
    seriesEval (c + d) x z = seriesEval c x z + seriesEval d x z := by
  simp only [seriesEval, Pi.add_apply, add_mul]
  exact (absolute_terms_summable hc hx hz).of_norm.tsum_add
    (absolute_terms_summable hd hx hz).of_norm
lemma eventually_polydisk {R : ℝ} (hR : 0 < R) :
    ∀ᶠ q : ℂ × ℂ in 𝓝 0, ‖q.1‖ < R ∧ ‖q.2‖ < R := by
  apply Metric.eventually_nhds_iff.mpr
  refine ⟨R, hR, fun q hq => ?_⟩
  simpa only [dist_zero_right, Prod.norm_def, max_lt_iff] using hq
lemma common_absolute_radius {c d : Exponent → ℂ}
    (hc : ConvergentSeries c) (hd : ConvergentSeries d) :
    ∃ R : ℝ, 0 < R ∧ AbsolutelyConvergentAt c R ∧ AbsolutelyConvergentAt d R := by
  obtain ⟨R, hR, hc⟩ := hc
  obtain ⟨S, hS, hd⟩ := hd
  refine ⟨min R S, lt_min hR hS, ?_, ?_⟩
  · exact absolute_mono hc (le_min hR.le hS.le) (min_le_left _ _)
  · exact absolute_mono hd (le_min hR.le hS.le) (min_le_right _ _)
lemma analyticCoefficients_add (f g : analyticFunctionAlgebra) :
    analyticCoefficients (f + g) = analyticCoefficients f + analyticCoefficients g := by
  obtain ⟨R, hR, hf, hg⟩ := common_absolute_radius
    (analyticCoefficients_spec f).1 (analyticCoefficients_spec g).1
  apply convergent_expansion_unique _ _ (analyticCoefficients_spec (f + g)).1
    ⟨R, hR, absolute_add hR.le hf hg⟩
  filter_upwards [(analyticCoefficients_spec (f + g)).2,
    (analyticCoefficients_spec f).2, (analyticCoefficients_spec g).2,
    eventually_polydisk hR] with q hfg hfe hge hq
  rw [← hfg, seriesEval_add hf hg hq.1.le hq.2.le]
  change f.val q + g.val q = _
  rw [hfe, hge]
lemma analyticCoefficients_mul (f g : analyticFunctionAlgebra) :
    analyticCoefficients (f * g) = coeffConvolution (analyticCoefficients f)
      (analyticCoefficients g) := by
  obtain ⟨R, hR, hf, hg⟩ := common_absolute_radius
    (analyticCoefficients_spec f).1 (analyticCoefficients_spec g).1
  apply convergent_expansion_unique _ _ (analyticCoefficients_spec (f * g)).1
    ⟨R, hR, absolute_convolution hR.le hf hg⟩
  filter_upwards [(analyticCoefficients_spec (f * g)).2,
    (analyticCoefficients_spec f).2, (analyticCoefficients_spec g).2,
    eventually_polydisk hR] with q hfg hfe hge hq
  rw [← hfg, seriesEval_convolution hf hg hq.1.le hq.2.le]
  change f.val q * g.val q = _
  rw [hfe, hge]
lemma analyticCoefficients_const (a : ℂ) :
    analyticCoefficients (algebraMap ℂ analyticFunctionAlgebra a) =
      fun e => if e = (0,0) then a else 0 := by
  let c : Exponent → ℂ := fun e => if e = (0,0) then a else 0
  have hc : ConvergentSeries c := by
    refine ⟨1, zero_lt_one, ?_⟩
    simp only [AbsolutelyConvergentAt, c, apply_ite, norm_zero, one_pow, mul_one]
    exact (hasSum_ite_eq (0,0) ‖a‖).summable
  have he (x z : ℂ) : seriesEval c x z = a := by
    simp [seriesEval, c, ite_mul]
  apply convergent_expansion_unique _ _ (analyticCoefficients_spec _).1 hc
  filter_upwards [(analyticCoefficients_spec (algebraMap ℂ analyticFunctionAlgebra a)).2]
    with q hq
  rw [← hq, he]
  rfl
def analyticCoefficientLinear : analyticFunctionAlgebra →ₗ[ℂ] (Exponent → ℂ) where
  toFun := analyticCoefficients
  map_add' := analyticCoefficients_add
  map_smul' a f := by
    have h := analyticCoefficients_mul (algebraMap ℂ analyticFunctionAlgebra a) f
    rw [Algebra.smul_def, h, analyticCoefficients_const]
    ext e
    simp only [coeffConvolution, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single (0,e)]
    · simp [show (0 : Exponent) = (0,0) from rfl]
    · intro ab hab hne
      have ha : ab.1 ≠ 0 := by
        intro hh
        have hx := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
        simp only [hh, zero_add] at hx
        exact hne (Prod.ext hh hx)
      have ha' : ab.1 ≠ (0,0) := ha
      simp [ha']
    · simp
end
end MaximalSeshadri.AnalyticCoordinates
namespace MaximalSeshadri.AnalyticCoordinates
noncomputable section
open scoped BigOperators Topology
open PowerSeries Filter
local instance : Finset.HasAntidiagonal Exponent :=
  Finset.HasAntidiagonal.antidiagonalOfLocallyFinite
abbrev BiSeries := PowerSeries (PowerSeries ℂ)
def biCoeff (f : BiSeries) (e : Exponent) : ℂ := coeff e.1 (coeff e.2 f)
def biSeries (c : Exponent → ℂ) : BiSeries :=
  PowerSeries.mk (fun b => PowerSeries.mk (fun a => c (a,b)))
@[simp] lemma biCoeff_biSeries (c : Exponent → ℂ) (e : Exponent) :
    biCoeff (biSeries c) e = c e := by simp [biCoeff, biSeries]
lemma biCoeff_injective : Function.Injective biCoeff := by
  intro f g h
  apply PowerSeries.ext
  intro b
  apply PowerSeries.ext
  intro a
  exact congrFun h (a,b)
lemma biCoeff_mul (f g : BiSeries) (e : Exponent) :
    biCoeff (f * g) e = coeffConvolution (biCoeff f) (biCoeff g) e := by
  classical
  simp only [biCoeff, coeff_mul, map_sum]
  rw [← Finset.sum_product _ _
    (fun ij : (ℕ × ℕ) × (ℕ × ℕ) =>
      (coeff ij.2.1 (coeff ij.1.1 f)) * (coeff ij.2.2 (coeff ij.1.2 g)))]
  apply Finset.sum_bij (fun ij _ => ((ij.2.1,ij.1.1),(ij.2.2,ij.1.2)))
  · intro ij hij
    rcases Finset.mem_product.mp hij with ⟨h₁,h₂⟩
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at h₁ h₂ ⊢
    exact Prod.ext h₂ h₁
  · intro i hi j hj he
    have h₁ := congrArg (fun p : Exponent × Exponent => (p.1.2,p.2.2)) he
    have h₂ := congrArg (fun p : Exponent × Exponent => (p.1.1,p.2.1)) he
    exact Prod.ext (by simpa using h₁) (by simpa using h₂)
  · intro p hp
    refine ⟨((p.1.2,p.2.2),(p.1.1,p.2.1)), ?_, rfl⟩
    rw [Finset.mem_product]
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp ⊢
    refine ⟨congrArg Prod.snd hp, ?_⟩
    rw [Finset.HasAntidiagonal.mem_antidiagonal]
    exact congrArg Prod.fst hp
  · intro ij hij
    rfl
def analyticFormal : analyticFunctionAlgebra →ₐ[ℂ] BiSeries where
  toFun f := biSeries (analyticCoefficients f)
  map_one' := by
    apply biCoeff_injective
    ext e
    have h := analyticCoefficients_const 1
    simp only [map_one] at h
    simp only [biCoeff_biSeries, h]
    rcases e with ⟨a,b⟩
    by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [biCoeff, ha, hb]
  map_mul' f g := by
    apply biCoeff_injective
    ext e
    simp only [biCoeff_biSeries, analyticCoefficients_mul, biCoeff_mul]
    congr 1 <;> ext a <;> exact biCoeff_biSeries _ _ |>.symm
  map_zero' := by
    apply biCoeff_injective
    ext e
    have h := analyticCoefficients_const 0
    simp only [map_zero, ite_self] at h
    simp [h, biCoeff, biSeries]
  map_add' f g := by
    apply biCoeff_injective
    ext e
    simp [analyticCoefficients_add, biCoeff, biSeries]
  commutes' a := by
    apply biCoeff_injective
    ext e
    simp only [biCoeff_biSeries, analyticCoefficients_const]
    rw [PowerSeries.algebraMap_apply, PowerSeries.algebraMap_apply]
    simp only [Algebra.algebraMap_self]
    rcases e with ⟨k,b⟩
    by_cases hk : k = 0 <;> by_cases hb : b = 0 <;> simp [biCoeff, coeff_C, hk, hb]
lemma analyticCoefficients_congr (f g : analyticFunctionAlgebra)
    (h : f.val =ᶠ[𝓝 0] g.val) : analyticCoefficients f = analyticCoefficients g := by
  apply convergent_expansion_unique _ _ (analyticCoefficients_spec f).1
    (analyticCoefficients_spec g).1
  exact (analyticCoefficients_spec f).2.symm.trans (h.trans (analyticCoefficients_spec g).2)
lemma analyticFormal_congr (f g : analyticFunctionAlgebra)
    (h : f.val =ᶠ[𝓝 0] g.val) : analyticFormal f = analyticFormal g := by
  exact congrArg biSeries (analyticCoefficients_congr f g h)
lemma analyticFormal_constantCoeff (f : analyticFunctionAlgebra) :
    constantCoeff (constantCoeff (analyticFormal f)) = f.val (0,0) := by
  have h := analyticCoefficients_eq_derivative f 0 0
  simpa [analyticFormal, biSeries, constantCoeff_mk, iteratedDeriv_zero] using h
lemma analyticCoefficients_monomial (f : analyticFunctionAlgebra) (e : Exponent) (c : ℂ)
    (heq : f.val =ᶠ[𝓝 0] (fun q => c * q.1 ^ e.1 * q.2 ^ e.2)) :
    analyticCoefficients f = fun p => if p = e then c else 0 := by
  let d : Exponent → ℂ := fun p => if p = e then c else 0
  have hd : ConvergentSeries d := by
    refine ⟨1, zero_lt_one, ?_⟩
    simp only [AbsolutelyConvergentAt, d, apply_ite, norm_zero, one_pow, mul_one]
    exact (hasSum_ite_eq e ‖c‖).summable
  have hde (x z : ℂ) : seriesEval d x z = c * x ^ e.1 * z ^ e.2 := by
    simp [seriesEval, d, ite_mul]
  apply convergent_expansion_unique _ _ (analyticCoefficients_spec f).1 hd
  filter_upwards [(analyticCoefficients_spec f).2, heq] with q hq hqq
  rw [← hq, hde, hqq]
end
end MaximalSeshadri.AnalyticCoordinates
namespace MaximalSeshadri.FormalCoordinates
noncomputable section
open PowerSeries
variable {F A B : Type*} [CommRing F] [CommRing A] [CommRing B]
  [Algebra F A] [Algebra F B]
def powerSeriesMapEquiv (e : A ≃ₐ[F] B) : PowerSeries A ≃ₐ[F] PowerSeries B :=
  AlgEquiv.ofAlgHom (PowerSeries.mapAlgHom e.toAlgHom)
    (PowerSeries.mapAlgHom e.symm.toAlgHom)
    (by ext f n; simp [PowerSeries.mapAlgHom_apply])
    (by ext f n; simp [PowerSeries.mapAlgHom_apply])
@[simp] lemma powerSeriesMapEquiv_coeff (e : A ≃ₐ[F] B) (f : PowerSeries A) (n : ℕ) :
    coeff n (powerSeriesMapEquiv e f) = e (coeff n f) := by
  change coeff n (PowerSeries.map e.toRingHom f) = _
  exact coeff_map ..
def binaryEquiv (F : Type*) [CommRing F] :
    MvPowerSeries (Fin 2) F ≃ₐ[F] PowerSeries (PowerSeries F) :=
  (MvPowerSeries.finSuccEquiv F 1).trans (powerSeriesMapEquiv
    ((MvPowerSeries.finSuccEquiv F 0).trans
      (powerSeriesMapEquiv (MvPowerSeries.isEmptyEquiv (Fin 0) F))))
lemma binaryEquiv_coeff (f : MvPowerSeries (Fin 2) F) (a b : ℕ) :
    coeff a (coeff b (binaryEquiv F f)) =
      MvPowerSeries.coeff (Finsupp.cons b (Finsupp.cons a 0)) f := by
  simp only [binaryEquiv, AlgEquiv.trans_apply, powerSeriesMapEquiv_coeff]
  change MvPowerSeries.coeff 0 (coeff a (MvPowerSeries.finSuccEquiv F 0
    (coeff b (MvPowerSeries.finSuccEquiv F 1 f)))) = _
  rw [MvPowerSeries.coeff_coeff_finSuccEquiv, MvPowerSeries.coeff_coeff_finSuccEquiv]
@[simp] lemma binaryEquiv_X_zero :
    binaryEquiv F (MvPowerSeries.X 0) = (PowerSeries.X : PowerSeries (PowerSeries F)) := by
  simp [binaryEquiv, powerSeriesMapEquiv, PowerSeries.mapAlgHom_apply]
@[simp] lemma binaryEquiv_X_one :
    binaryEquiv F (MvPowerSeries.X 1) = PowerSeries.C (PowerSeries.X : PowerSeries F) := by
  unfold binaryEquiv
  rw [AlgEquiv.trans_apply]
  have hx : MvPowerSeries.finSuccEquiv F 1 (MvPowerSeries.X 1) =
      PowerSeries.C (MvPowerSeries.X 0) :=
    MvPowerSeries.finSuccEquiv_X_succ (R := F) (0 : Fin 1)
  rw [hx]
  simp [powerSeriesMapEquiv, PowerSeries.mapAlgHom_apply]
lemma binaryEquiv_constantCoeff (f : MvPowerSeries (Fin 2) F) :
    constantCoeff (constantCoeff (binaryEquiv F f)) = MvPowerSeries.constantCoeff f := by
  have h := binaryEquiv_coeff f 0 0
  simpa using h
end
end MaximalSeshadri.FormalCoordinates
end
end
end
end
section -- MOD 124: OAI.AlgebraicGeometry.Seshadri.Jets.FormalEtale
section
noncomputable section
section
namespace MaximalSeshadri.AlgebraicJets
noncomputable section
variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
def quotientBaseMap (I : Ideal R) :
    R ⧸ I →ₐ[R] S ⧸ I.map (algebraMap R S) :=
  Ideal.quotientMapₐ _ (Algebra.ofId R S) Ideal.le_comap_map
@[simp] lemma quotientBaseMap_mk (I : Ideal R) (x : R) :
    quotientBaseMap (S := S) I (Ideal.Quotient.mk I x) =
      Ideal.Quotient.mk (I.map (algebraMap R S)) (algebraMap R S x) := rfl
lemma quotient_factor_pow_ker_nilpotent (I : Ideal R) (n : ℕ) (hn : 0 < n) :
    IsNilpotent (RingHom.ker
      (Ideal.Quotient.factorₐ R (Ideal.pow_le_self hn.ne') : R ⧸ I ^ n →ₐ[R] R ⧸ I)) := by
  refine ⟨n, ?_⟩
  change RingHom.ker (Ideal.Quotient.factor (Ideal.pow_le_self hn.ne')) ^ n = 0
  rw [Ideal.Quotient.factor_ker, ← Ideal.map_pow]
  exact Ideal.map_quotient_self _
theorem quotientBaseMap_pow_bijective [Algebra.FormallyEtale R S]
    (I : Ideal R) (hI : Function.Bijective (quotientBaseMap (S := S) I))
    (n : ℕ) : Function.Bijective (quotientBaseMap (S := S) (I ^ n)) := by
  classical
  by_cases hn : n = 0
  · subst n
    have hR : I ^ 0 = (⊤ : Ideal R) := by simp
    have hS : (I ^ 0).map (algebraMap R S) = (⊤ : Ideal S) := by
      rw [hR, Ideal.map_top]
    let : Subsingleton (R ⧸ I ^ 0) := Ideal.Quotient.subsingleton_iff.mpr hR
    let : Subsingleton (S ⧸ (I ^ 0).map (algebraMap R S)) :=
      Ideal.Quotient.subsingleton_iff.mpr hS
    exact ⟨Function.injective_of_subsingleton _, Function.surjective_to_subsingleton _⟩
  have hn : 0 < n := Nat.pos_of_ne_zero hn
  let J := I.map (algebraMap R S)
  let mapn := quotientBaseMap (S := S) (I ^ n)
  let e : (R ⧸ I) ≃ₐ[R] (S ⧸ J) := AlgEquiv.ofBijective (quotientBaseMap I) hI
  let qR : R ⧸ I ^ n →ₐ[R] R ⧸ I := Ideal.Quotient.factorₐ R (Ideal.pow_le_self hn.ne')
  let qS : S ⧸ (I ^ n).map (algebraMap R S) →ₐ[R] S ⧸ J :=
    Ideal.Quotient.factorₐ R (Ideal.map_mono (Ideal.pow_le_self hn.ne'))
  have hqR : Function.Surjective qR := by
    intro x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨Ideal.Quotient.mk (I ^ n) x, rfl⟩
  have hnR : IsNilpotent (RingHom.ker qR) := quotient_factor_pow_ker_nilpotent I n hn
  have hnS : IsNilpotent (RingHom.ker qS) := by
    refine ⟨n, ?_⟩
    change RingHom.ker (Ideal.Quotient.factor
      (Ideal.map_mono (f := algebraMap R S) (Ideal.pow_le_self (I := I) hn.ne'))) ^ n = 0
    rw [Ideal.Quotient.factor_ker, ← Ideal.map_pow]
    rw [← Ideal.map_pow]
    exact Ideal.map_quotient_self _
  let f : S →ₐ[R] R ⧸ I := e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ R J)
  let g : S →ₐ[R] R ⧸ I ^ n := Algebra.FormallySmooth.liftOfSurjective f qR hqR hnR
  have hg : qR.comp g = f := Algebra.FormallySmooth.comp_liftOfSurjective _ _ _ _
  have hker : (I ^ n).map (algebraMap R S) ≤ RingHom.ker g := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    change g (algebraMap R S x) = 0
    rw [g.commutes]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
  let inv : S ⧸ (I ^ n).map (algebraMap R S) →ₐ[R] R ⧸ I ^ n :=
    Ideal.Quotient.liftₐ _ g hker
  have hleft : inv.comp mapn = AlgHom.id R _ := by
    apply Ideal.Quotient.algHom_ext
    ext
  have hmod : qS.comp (mapn.comp g) = qS.comp (Ideal.Quotient.mkₐ R _) := by
    ext x
    have hx := AlgHom.congr_fun hg x
    apply e.symm.injective
    change e.symm (qS (mapn (g x))) = e.symm (Ideal.Quotient.mk J x)
    have hcompat (y : R ⧸ I ^ n) : e.symm (qS (mapn y)) = qR y := by
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
      change e.symm (e (Ideal.Quotient.mk I y)) = Ideal.Quotient.mk I y
      exact e.symm_apply_apply _
    rw [hcompat]
    exact hx
  have hright' : mapn.comp g = Ideal.Quotient.mkₐ R _ :=
    Algebra.FormallyUnramified.lift_unique' qS hnS _ _ hmod
  have hright : mapn.comp inv = AlgHom.id R _ := by
    apply Ideal.Quotient.algHom_ext
    exact hright'
  exact ⟨fun x y h => by
    change mapn x = mapn y at h
    calc
      x = inv (mapn x) := (AlgHom.congr_fun hleft x).symm
      _ = inv (mapn y) := congrArg inv h
      _ = y := AlgHom.congr_fun hleft y,
    fun y => ⟨inv y, AlgHom.congr_fun hright y⟩⟩
end
noncomputable section
open IsLocalRing
variable {F R S : Type*} [Field F] [CommRing R] [CommRing S]
  [Algebra F R] [Algebra F S] [Algebra R S] [IsScalarTower F R S]
  [IsLocalRing R] [IsLocalRing S] [IsLocalHom (algebraMap R S)]
lemma quotientBaseMap_maximal_bijective
    (hmax : (maximalIdeal R).map (algebraMap R S) = maximalIdeal S)
    (ρ : S →ₐ[F] F) :
    Function.Bijective (quotientBaseMap (S := S) (maximalIdeal R)) := by
  have hρ : Function.Surjective ρ := fun c => ⟨algebraMap F S c, by simp⟩
  have hker : RingHom.ker ρ = maximalIdeal S :=
    eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective ρ hρ)
  constructor
  · intro x y h
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    apply Ideal.Quotient.eq.mpr
    have hmem : algebraMap R S (x - y) ∈ maximalIdeal S := by
      rw [← hmax]
      have hh := Ideal.Quotient.eq.mp h
      change algebraMap R S x - algebraMap R S y ∈ _ at hh
      simpa only [map_sub] using hh
    have hc : x - y ∈ (maximalIdeal S).comap (algebraMap R S) := hmem
    rwa [maximalIdeal_comap] at hc
  · intro y
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨Ideal.Quotient.mk _ (algebraMap F R (ρ y)), ?_⟩
    apply Ideal.Quotient.eq.mpr
    rw [hmax, ← hker]
    change ρ (algebraMap R S (algebraMap F R (ρ y)) - y) = 0
    rw [← IsScalarTower.algebraMap_apply F R S]
    simp
theorem local_etale_jet_equiv [Algebra.EssFiniteType R S]
    [Algebra.FormallyEtale R S] (ρ : S →ₐ[F] F) (n : ℕ) :
    Nonempty ((R ⧸ (maximalIdeal R) ^ n) ≃ₐ[R]
      (S ⧸ (maximalIdeal S) ^ n)) := by
  have hmax : (maximalIdeal R).map (algebraMap R S) = maximalIdeal S :=
    Algebra.FormallyUnramified.map_maximalIdeal
  have hbij := quotientBaseMap_pow_bijective (maximalIdeal R)
    (quotientBaseMap_maximal_bijective hmax ρ) n
  have heq : ((maximalIdeal R) ^ n).map (algebraMap R S) = (maximalIdeal S) ^ n := by
    rw [Ideal.map_pow, hmax]
  exact ⟨(AlgEquiv.ofBijective _ hbij).trans (Ideal.quotientEquivAlgOfEq R heq)⟩
end
noncomputable section
open IsLocalRing
variable {F R S : Type*} [Field F] [CommRing R] [CommRing S]
  [Algebra F R] [Algebra F S] [Algebra R S] [IsScalarTower F R S]
instance rationalKer_isMaximal (ρ : S →ₐ[F] F) : (RingHom.ker ρ).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective ρ
    (fun c => ⟨algebraMap F S c, by simp⟩)
def rationalLocalMap (ρ : S →ₐ[F] F) :
    Localization.AtPrime (RingHom.ker ρ) →ₐ[F] F :=
  IsLocalization.liftAlgHom (f := ρ) fun u : (RingHom.ker ρ).primeCompl =>
    isUnit_iff_ne_zero.mpr (fun h => u.2 h)
theorem etale_rational_jet_equiv [Algebra.EssFiniteType R S]
    [Algebra.FormallyEtale R S] (ρ : S →ₐ[F] F) (n : ℕ) :
    Nonempty ((R ⧸ ((RingHom.ker ρ).under R) ^ n) ≃ₐ[F]
      (S ⧸ (RingHom.ker ρ) ^ n)) := by
  let q := RingHom.ker ρ
  let p := q.under R
  have hρ : Function.Surjective ρ := fun c => ⟨algebraMap F S c, by simp⟩
  let : q.IsMaximal := RingHom.ker_isMaximal_of_surjective ρ hρ
  have hp : p = RingHom.ker (ρ.comp (IsScalarTower.toAlgHom F R S)) := rfl
  let : p.IsMaximal := by
    rw [hp]
    exact RingHom.ker_isMaximal_of_surjective _
      (fun c => ⟨algebraMap F R c, by simp⟩)
  let Rp := Localization.AtPrime p
  let Sq := Localization.AtPrime q
  let : Algebra Rp Sq := Localization.AtPrime.algebraOfLiesOver p q
  let : Algebra.EssFiniteType Rp Sq := Algebra.EssFiniteType.of_comp R Rp Sq
  let : Algebra.FormallyEtale R Sq := Algebra.FormallyEtale.comp R S Sq
  let : Algebra.FormallyEtale Rp Sq := Algebra.FormallyEtale.of_restrictScalars (R := R)
  obtain ⟨e⟩ := local_etale_jet_equiv (R := Rp) (S := Sq) (rationalLocalMap ρ) n
  exact ⟨((IsLocalization.AtPrime.equivQuotMaximalIdealPow p Rp n).restrictScalars F).trans
    ((e.restrictScalars F).trans
      ((IsLocalization.AtPrime.equivQuotMaximalIdealPow q Sq n).restrictScalars F).symm)⟩
end
noncomputable section
open MvPolynomial
variable {σ F S : Type*} [Field F] [CommRing S] [Algebra F S]
def specializeTaylor (n : ℕ) (τ : S →ₐ[F] JetAlgebra σ S n) (ρ : S →ₐ[F] F) :
    S →ₐ[F] JetAlgebra σ F n :=
  (mapJetAlgebra ρ n).comp τ
lemma specializeTaylor_augment (n : ℕ) (hn : 0 < n)
    (τ : S →ₐ[F] JetAlgebra σ S n) (hτ : ∀ s, jetAugment n hn (τ s) = s)
    (ρ : S →ₐ[F] F) (s : S) :
    jetAugment n hn (specializeTaylor n τ ρ s) = ρ s := by
  rw [specializeTaylor, AlgHom.comp_apply, jetAugment_map, hτ]
lemma specializeTaylor_ker_le (n : ℕ) (hn : 0 < n)
    (τ : S →ₐ[F] JetAlgebra σ S n) (hτ : ∀ s, jetAugment n hn (τ s) = s)
    (ρ : S →ₐ[F] F) :
    (RingHom.ker ρ)^n ≤ RingHom.ker (specializeTaylor n τ ρ) := by
  rw [← Ideal.map_eq_bot_iff_le_ker, Ideal.map_pow]
  apply le_antisymm _ bot_le
  calc
    ((RingHom.ker ρ).map (specializeTaylor n τ ρ))^n ≤
        (RingHom.ker (jetAugment (σ := σ) (R := F) n hn))^n := by
      refine Ideal.pow_right_mono ?_ n
      rw [Ideal.map_le_iff_le_comap]
      intro s hs
      change jetAugment n hn (specializeTaylor n τ ρ s) = 0
      rw [specializeTaylor_augment n hn τ hτ]
      exact hs
    _ = ⊥ := jetAugment_ker_pow n hn
variable [Algebra (MvPolynomial σ F) S] [IsScalarTower F (MvPolynomial σ F) S]
lemma specializeTaylor_coordinate (n : ℕ) (τ : S →ₐ[F] JetAlgebra σ S n)
    (hcoord : ∀ i, τ (algebraMap (MvPolynomial σ F) S (X i)) =
      algebraMap S (JetAlgebra σ S n) (algebraMap (MvPolynomial σ F) S (X i)) +
        Ideal.Quotient.mk _ (X i)) (ρ : S →ₐ[F] F) :
    (specializeTaylor n τ ρ).comp (IsScalarTower.toAlgHom F (MvPolynomial σ F) S) =
      (Ideal.Quotient.mkₐ F _).comp (polynomialTranslate
        (fun i => ρ (algebraMap (MvPolynomial σ F) S (X i)))).toAlgHom := by
  ext i
  change mapJetAlgebra ρ n (τ (algebraMap (MvPolynomial σ F) S (X i))) = _
  rw [hcoord, map_add]
  change Ideal.Quotient.mk _ (MvPolynomial.map ρ.toRingHom
    (C (algebraMap (MvPolynomial σ F) S (X i)))) +
    Ideal.Quotient.mk _ (MvPolynomial.map ρ.toRingHom (X i)) = _
  simp [polynomialTranslate, add_comm]
lemma specializeTaylor_surjective (n : ℕ) (τ : S →ₐ[F] JetAlgebra σ S n)
    (hcoord : ∀ i, τ (algebraMap (MvPolynomial σ F) S (X i)) =
      algebraMap S (JetAlgebra σ S n) (algebraMap (MvPolynomial σ F) S (X i)) +
        Ideal.Quotient.mk _ (X i)) (ρ : S →ₐ[F] F) :
    Function.Surjective (specializeTaylor n τ ρ) := by
  have h := specializeTaylor_coordinate n τ hcoord ρ
  have hs : Function.Surjective ((specializeTaylor n τ ρ).comp
      (IsScalarTower.toAlgHom F (MvPolynomial σ F) S)) := by
    rw [h]
    exact Ideal.Quotient.mk_surjective.comp (polynomialTranslate _).surjective
  exact Function.Surjective.of_comp hs
theorem regularTaylor_detects_ideal_power [Finite σ] [Algebra.FormallyEtale (MvPolynomial σ F) S]
    [Algebra.EssFiniteType (MvPolynomial σ F) S]
    (n : ℕ) (hn : 0 < n) (τ : S →ₐ[F] JetAlgebra σ S n)
    (hτ : ∀ s, jetAugment n hn (τ s) = s)
    (hcoord : ∀ i, τ (algebraMap (MvPolynomial σ F) S (X i)) =
      algebraMap S (JetAlgebra σ S n) (algebraMap (MvPolynomial σ F) S (X i)) +
        Ideal.Quotient.mk _ (X i)) (ρ : S →ₐ[F] F) :
    RingHom.ker (specializeTaylor n τ ρ) = (RingHom.ker ρ)^n := by
  classical
  let I := (RingHom.ker ρ)^n
  let ψ : (S ⧸ I) →ₐ[F] JetAlgebra σ F n :=
    Ideal.Quotient.liftₐ I (specializeTaylor n τ ρ)
      (specializeTaylor_ker_le n hn τ hτ ρ)
  have hsurj : Function.Surjective ψ := by
    intro y
    obtain ⟨s, hs⟩ := specializeTaylor_surjective n τ hcoord ρ y
    exact ⟨Ideal.Quotient.mk I s, hs⟩
  let x : σ → F := fun i => ρ (algebraMap (MvPolynomial σ F) S (X i))
  have hres : (RingHom.ker ρ).under (MvPolynomial σ F) = RingHom.ker (eval x) := by
    have heq : ρ.toRingHom.comp (algebraMap (MvPolynomial σ F) S) = eval x := by
      apply ringHom_ext
      · intro c
        simp only [RingHom.comp_apply, eval_C]
        change ρ (algebraMap (MvPolynomial σ F) S (algebraMap F (MvPolynomial σ F) c)) = c
        rw [← IsScalarTower.algebraMap_apply F (MvPolynomial σ F) S]
        exact ρ.commutes c
      · intro i
        exact (eval_X (f := x) i).symm
    change RingHom.ker (ρ.toRingHom.comp (algebraMap (MvPolynomial σ F) S)) = _
    rw [heq]
  obtain ⟨e⟩ := etale_rational_jet_equiv (R := MvPolynomial σ F) ρ n
  let e' : (S ⧸ I) ≃ₗ[F] (JetIndex σ n → F) :=
    e.symm.toLinearEquiv.trans
      (((Ideal.quotientEquivAlgOfEq F (congrArg (fun J => J ^ n) hres)).toLinearEquiv).trans
        (polynomialJetEquivAt x n))
  let e'' : JetAlgebra σ F n ≃ₗ[F] (JetIndex σ n → F) := polynomialJetEquiv n
  let : FiniteDimensional F (JetIndex σ n → F) := Module.Finite.pi
  let : FiniteDimensional F (S ⧸ I) := Module.Finite.equiv e'.symm
  let : FiniteDimensional F (JetAlgebra σ F n) := Module.Finite.equiv e''.symm
  have hinj : Function.Injective ψ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (e'.finrank_eq.trans e''.finrank_eq.symm) (f := ψ.toLinearMap)).mpr hsurj
  apply le_antisymm _ (specializeTaylor_ker_le n hn τ hτ ρ)
  intro s hs
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply hinj
  change specializeTaylor n τ ρ s = ψ 0
  rw [map_zero]
  exact hs
end
noncomputable section
open MvPolynomial
variable {σ F S : Type*} [Finite σ] [Field F] [CommRing S] [Algebra F S]
def regularTaylorCoeffs (n : ℕ) (τ : S →ₐ[F] JetAlgebra σ S n) :
    S →ₗ[F] (JetIndex σ n → S) :=
  ((polynomialJetEquiv (σ := σ) (R := S) n).toLinearMap.restrictScalars F).comp τ.toLinearMap
lemma specializedTaylor_coeff (n : ℕ) (τ : S →ₐ[F] JetAlgebra σ S n)
    (ρ : S →ₐ[F] F) (s : S) (d : JetIndex σ n) :
    polynomialJetEquiv n (specializeTaylor n τ ρ s) d =
      ρ (regularTaylorCoeffs n τ s d) := by
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (τ s)
  change polynomialJetEquiv n (mapJetAlgebra ρ n (τ s)) d =
    ρ (polynomialJetEquiv n (τ s) d)
  rw [← hp, mapJetAlgebra_mk, polynomialJetEquiv_mk, polynomialJetEquiv_mk]
  exact coeff_map _ _ _
variable [Algebra (MvPolynomial σ F) S] [IsScalarTower F (MvPolynomial σ F) S]
theorem regularTaylor_vanishing_iff [Algebra.FormallyEtale (MvPolynomial σ F) S]
    [Algebra.EssFiniteType (MvPolynomial σ F) S]
    (n : ℕ) (hn : 0 < n) (τ : S →ₐ[F] JetAlgebra σ S n)
    (hτ : ∀ s, jetAugment n hn (τ s) = s)
    (hcoord : ∀ i, τ (algebraMap (MvPolynomial σ F) S (X i)) =
      algebraMap S (JetAlgebra σ S n) (algebraMap (MvPolynomial σ F) S (X i)) +
        Ideal.Quotient.mk _ (X i)) (ρ : S →ₐ[F] F) (s : S) :
    s ∈ (RingHom.ker ρ)^n ↔ ∀ d, ρ (regularTaylorCoeffs n τ s d) = 0 := by
  rw [← regularTaylor_detects_ideal_power n hn τ hτ hcoord ρ]
  change specializeTaylor n τ ρ s = 0 ↔ _
  rw [← (polynomialJetEquiv (σ := σ) (R := F) n).map_eq_zero_iff]
  rw [funext_iff]
  exact forall_congr' fun d => by rw [specializedTaylor_coeff]; rfl
end
noncomputable section
open MvPolynomial
variable {σ F S : Type*} [Finite σ] [Field F] [CommRing S] [Algebra F S]
  [Algebra (MvPolynomial σ F) S] [IsScalarTower F (MvPolynomial σ F) S]
  [Algebra.FormallyEtale (MvPolynomial σ F) S]
  [Algebra.EssFiniteType (MvPolynomial σ F) S]
theorem exists_regular_jet_coeffs (n : ℕ) (hn : 0 < n) :
    ∃ D : S →ₗ[F] (JetIndex σ n → S),
      ∀ (ρ : S →ₐ[F] F) s, s ∈ (RingHom.ker ρ)^n ↔ ∀ d, ρ (D s d) = 0 := by
  obtain ⟨τ, hτ, hcoord⟩ := exists_regular_taylor (σ := σ) (F := F) (S := S) n hn
  exact ⟨regularTaylorCoeffs n τ, regularTaylor_vanishing_iff n hn τ hτ hcoord⟩
end
end MaximalSeshadri.AlgebraicJets
end
end
end
end
section -- MOD 125: OAI.AlgebraicGeometry.Seshadri.Analytic.CoordinateJets
section
noncomputable section
section
namespace MaximalSeshadri.AnalyticCoordinates
noncomputable section
open scoped Topology
open Filter PowerSeries
open MaximalSeshadri.FormalCoordinates
def analyticFirst : analyticFunctionAlgebra := ⟨Prod.fst, analyticAt_fst⟩
def analyticSecond : analyticFunctionAlgebra := ⟨Prod.snd, analyticAt_snd⟩
lemma analyticFormal_first : analyticFormal analyticFirst = C (X : PowerSeries ℂ) := by
  have hc := analyticCoefficients_monomial analyticFirst (1,0) 1 (by
    apply Filter.Eventually.of_forall
    intro z
    simp [analyticFirst])
  apply biCoeff_injective
  ext e
  change biCoeff (biSeries (analyticCoefficients analyticFirst)) e = _
  rw [biCoeff_biSeries, hc]
  rcases e with ⟨a,b⟩
  by_cases hb : b = 0 <;> simp [biCoeff, coeff_C, coeff_X, hb, Prod.ext_iff]
lemma analyticFormal_second : analyticFormal analyticSecond = (X : BiSeries) := by
  have hc := analyticCoefficients_monomial analyticSecond (0,1) 1 (by
    apply Filter.Eventually.of_forall
    intro z
    simp [analyticSecond])
  apply biCoeff_injective
  ext e
  change biCoeff (biSeries (analyticCoefficients analyticSecond)) e = _
  rw [biCoeff_biSeries, hc]
  rcases e with ⟨a,b⟩
  by_cases hb : b = 1 <;> simp [biCoeff, coeff_X, hb, Prod.ext_iff]
variable {S : Type*} [CommRing S] [Algebra ℂ S]
def analyticPullback (q : (ℂ × ℂ) → (S →ₐ[ℂ] ℂ))
    (hq : ∀ s, AnalyticAt ℂ (fun z => q z s) 0) : S →ₐ[ℂ] analyticFunctionAlgebra where
  toFun s := ⟨fun z => q z s, hq s⟩
  map_one' := Subtype.ext (funext fun z => (q z).map_one)
  map_mul' s t := Subtype.ext (funext fun z => (q z).map_mul s t)
  map_zero' := Subtype.ext (funext fun z => (q z).map_zero)
  map_add' s t := Subtype.ext (funext fun z => (q z).map_add s t)
  commutes' c := Subtype.ext (funext fun z => (q z).commutes c)
def analyticTaylor (q : (ℂ × ℂ) → (S →ₐ[ℂ] ℂ))
    (hq : ∀ s, AnalyticAt ℂ (fun z => q z s) 0) :
    S →ₐ[ℂ] MvPowerSeries (Fin 2) ℂ :=
  (binaryEquiv ℂ).symm.toAlgHom.comp (analyticFormal.comp (analyticPullback q hq))
lemma analyticTaylor_constantCoeff (q : (ℂ × ℂ) → (S →ₐ[ℂ] ℂ))
    (hq : ∀ s, AnalyticAt ℂ (fun z => q z s) 0) (s : S) :
    MvPowerSeries.constantCoeff (analyticTaylor q hq s) = q 0 s := by
  rw [← binaryEquiv_constantCoeff]
  simp only [analyticTaylor, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    AlgEquiv.apply_symm_apply]
  exact analyticFormal_constantCoeff _
lemma analyticTaylor_affineFirst (q : (ℂ × ℂ) → (S →ₐ[ℂ] ℂ))
    (hq : ∀ s, AnalyticAt ℂ (fun z => q z s) 0) (s : S) (c : ℂ)
    (hs : ∀ᶠ z in 𝓝 0, q z s = c + z.1) :
    analyticTaylor q hq s = MvPowerSeries.C c + MvPowerSeries.X 1 := by
  apply (binaryEquiv ℂ).injective
  simp only [analyticTaylor, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    AlgEquiv.apply_symm_apply, map_add, binaryEquiv_X_one]
  have heq : analyticFormal (analyticPullback q hq s) =
      analyticFormal (algebraMap ℂ analyticFunctionAlgebra c + analyticFirst) :=
    analyticFormal_congr _ _ hs
  rw [heq, map_add, analyticFormal_first, AlgHom.commutes]
  congr 1
  exact ((binaryEquiv ℂ).commutes c).symm
lemma analyticTaylor_affineSecond (q : (ℂ × ℂ) → (S →ₐ[ℂ] ℂ))
    (hq : ∀ s, AnalyticAt ℂ (fun z => q z s) 0) (s : S) (c : ℂ)
    (hs : ∀ᶠ z in 𝓝 0, q z s = c + z.2) :
    analyticTaylor q hq s = MvPowerSeries.C c + MvPowerSeries.X 0 := by
  apply (binaryEquiv ℂ).injective
  simp only [analyticTaylor, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    AlgEquiv.apply_symm_apply, map_add, binaryEquiv_X_zero]
  have heq : analyticFormal (analyticPullback q hq s) =
      analyticFormal (algebraMap ℂ analyticFunctionAlgebra c + analyticSecond) :=
    analyticFormal_congr _ _ hs
  rw [heq, map_add, analyticFormal_second, AlgHom.commutes]
  congr 1
  exact ((binaryEquiv ℂ).commutes c).symm
end
end MaximalSeshadri.AnalyticCoordinates
namespace MaximalSeshadri.AlgebraicJets
noncomputable section
open MvPolynomial
variable {σ F S : Type*} [Finite σ] [Field F] [CommRing S] [Algebra F S]
  [Algebra (MvPolynomial σ F) S] [IsScalarTower F (MvPolynomial σ F) S]
omit [Finite σ] in
lemma jetChart_unique [Algebra.FormallyUnramified (MvPolynomial σ F) S]
    (n : ℕ) (hn : 0 < n)
    (τ₁ τ₂ : S →ₐ[F] JetAlgebra σ F n)
    (hc : τ₁.comp (IsScalarTower.toAlgHom F (MvPolynomial σ F) S) =
      τ₂.comp (IsScalarTower.toAlgHom F (MvPolynomial σ F) S))
    (haug : ∀ s, jetAugment n hn (τ₁ s) = jetAugment n hn (τ₂ s)) : τ₁ = τ₂ := by
  let β := τ₁.comp (IsScalarTower.toAlgHom F (MvPolynomial σ F) S)
  let : Algebra (MvPolynomial σ F) (JetAlgebra σ F n) := β.toRingHom.toAlgebra
  let f₁ : S →ₐ[MvPolynomial σ F] JetAlgebra σ F n :=
    { τ₁.toRingHom with commutes' := fun _ => rfl }
  let f₂ : S →ₐ[MvPolynomial σ F] JetAlgebra σ F n :=
    { τ₂.toRingHom with commutes' := fun p => (AlgHom.congr_fun hc p).symm }
  have heq := Algebra.FormallyUnramified.lift_unique_of_ringHom
    (R := MvPolynomial σ F) (jetAugment (σ := σ) (R := F) n hn).toRingHom
    (jetAugment_ker_nilpotent n hn) f₁ f₂ (RingHom.ext haug)
  apply AlgHom.ext
  intro s
  have hs : f₁ s = f₂ s := AlgHom.congr_fun heq s
  exact hs
def formalTrunc (n : ℕ) : MvPowerSeries σ F →ₐ[F] JetAlgebra σ F n :=
  (MvPowerSeries.truncTotalAlgHom σ F n).restrictScalars F
lemma formalTrunc_augment (n : ℕ) (hn : 0 < n) (f : MvPowerSeries σ F) :
    jetAugment n hn (formalTrunc n f) = MvPowerSeries.constantCoeff f := by
  change jetAugment n hn (Ideal.Quotient.mk _ (MvPowerSeries.truncTotal n f)) = _
  rw [jetAugment_mk, MvPowerSeries.constantCoeff_truncTotal_eq_ite, if_pos hn]
lemma formalTrunc_polynomial (n : ℕ) (p : MvPolynomial σ F) :
    formalTrunc n (p : MvPowerSeries σ F) = Ideal.Quotient.mk _ p :=
  (MvPowerSeries.truncTotalAlgHom σ F n).commutes p
variable [Algebra.FormallyEtale (MvPolynomial σ F) S]
  [Algebra.EssFiniteType (MvPolynomial σ F) S]
theorem formalTaylor_detects_ideal_power
    (ρ : S →ₐ[F] F) (τ : S →ₐ[F] MvPowerSeries σ F)
    (hconst : ∀ s, MvPowerSeries.constantCoeff (τ s) = ρ s)
    (hcoord : ∀ i, τ (algebraMap (MvPolynomial σ F) S (X i)) =
      MvPowerSeries.C (ρ (algebraMap (MvPolynomial σ F) S (X i))) + MvPowerSeries.X i)
    (n : ℕ) (hn : 0 < n) :
    RingHom.ker ((formalTrunc n).comp τ) = (RingHom.ker ρ)^n := by
  obtain ⟨g, hg, hgc⟩ := exists_regular_taylor (σ := σ) (F := F) (S := S) n hn
  have heq : (formalTrunc n).comp τ = specializeTaylor n g ρ := by
    apply jetChart_unique n hn
    · rw [specializeTaylor_coordinate n g hgc ρ]
      ext i
      change formalTrunc n (τ (algebraMap (MvPolynomial σ F) S (X i))) = _
      rw [hcoord]
      have hpoly := formalTrunc_polynomial n
        (C (ρ (algebraMap (MvPolynomial σ F) S (X i))) + X i)
      simpa [polynomialTranslate, add_comm] using hpoly
    · intro s
      rw [AlgHom.comp_apply, formalTrunc_augment n hn, hconst,
        specializeTaylor_augment n hn g hg]
  rw [heq]
  exact regularTaylor_detects_ideal_power n hn g hg hgc ρ
theorem formalTaylor_injective [IsNoetherianRing S] [IsDomain S]
    (ρ : S →ₐ[F] F) (τ : S →ₐ[F] MvPowerSeries σ F)
    (hconst : ∀ s, MvPowerSeries.constantCoeff (τ s) = ρ s)
    (hcoord : ∀ i, τ (algebraMap (MvPolynomial σ F) S (X i)) =
      MvPowerSeries.C (ρ (algebraMap (MvPolynomial σ F) S (X i))) + MvPowerSeries.X i) :
    Function.Injective τ := by
  apply (injective_iff_map_eq_zero τ).mpr
  intro s hs
  have hproper : RingHom.ker ρ ≠ ⊤ := RingHom.ker_ne_top _
  have hmem : s ∈ ⨅ n : ℕ, (RingHom.ker ρ)^n := by
    rw [Ideal.mem_iInf]
    intro n
    by_cases hn : n = 0
    · simp [hn]
    · rw [← formalTaylor_detects_ideal_power ρ τ hconst hcoord n (Nat.pos_of_ne_zero hn)]
      change formalTrunc n (τ s) = 0
      rw [hs, map_zero]
  have hsep : (⨅ n : ℕ, (RingHom.ker ρ)^n) = ⊥ :=
    Ideal.iInf_pow_eq_bot_of_isDomain (I := RingHom.ker ρ) hproper
  rw [hsep] at hmem
  exact hmem
end
end MaximalSeshadri.AlgebraicJets
namespace MaximalSeshadri.AnalyticCoordinates
noncomputable section
open scoped Topology
open MaximalSeshadri.AlgebraicJets
variable {S : Type*} [CommRing S] [Algebra ℂ S]
  [Algebra (MvPolynomial (Fin 2) ℂ) S] [IsScalarTower ℂ (MvPolynomial (Fin 2) ℂ) S]
  [Algebra.FormallyEtale (MvPolynomial (Fin 2) ℂ) S]
  [Algebra.EssFiniteType (MvPolynomial (Fin 2) ℂ) S]
omit [IsScalarTower ℂ (MvPolynomial (Fin 2) ℂ) S]
  [Algebra.FormallyEtale (MvPolynomial (Fin 2) ℂ) S]
  [Algebra.EssFiniteType (MvPolynomial (Fin 2) ℂ) S] in
lemma analyticTaylor_coordinates
    (q : (ℂ × ℂ) → (S →ₐ[ℂ] ℂ))
    (hq : ∀ s, AnalyticAt ℂ (fun z => q z s) 0)
    (hc : ∀ᶠ z in 𝓝 0, ∀ i : Fin 2,
      q z (algebraMap (MvPolynomial (Fin 2) ℂ) S (MvPolynomial.X i)) =
      q 0 (algebraMap (MvPolynomial (Fin 2) ℂ) S (MvPolynomial.X i)) +
        (if i = 0 then z.2 else z.1)) (i : Fin 2) :
    analyticTaylor q hq (algebraMap (MvPolynomial (Fin 2) ℂ) S (MvPolynomial.X i)) =
      MvPowerSeries.C (q 0 (algebraMap (MvPolynomial (Fin 2) ℂ) S (MvPolynomial.X i))) +
        MvPowerSeries.X i := by
  fin_cases i
  · apply analyticTaylor_affineSecond
    filter_upwards [hc] with z hz
    simpa using hz 0
  · apply analyticTaylor_affineFirst
    filter_upwards [hc] with z hz
    simpa using hz 1
theorem analyticTaylor_detects_ideal_power
    (q : (ℂ × ℂ) → (S →ₐ[ℂ] ℂ))
    (hq : ∀ s, AnalyticAt ℂ (fun z => q z s) 0)
    (hc : ∀ᶠ z in 𝓝 0, ∀ i : Fin 2,
      q z (algebraMap (MvPolynomial (Fin 2) ℂ) S (MvPolynomial.X i)) =
      q 0 (algebraMap (MvPolynomial (Fin 2) ℂ) S (MvPolynomial.X i)) +
        (if i = 0 then z.2 else z.1)) (n : ℕ) (hn : 0 < n) :
    RingHom.ker ((formalTrunc n).comp (analyticTaylor q hq)) = (RingHom.ker (q 0))^n :=
  formalTaylor_detects_ideal_power (q 0) (analyticTaylor q hq)
    (analyticTaylor_constantCoeff q hq) (analyticTaylor_coordinates q hq hc) n hn
theorem analyticTaylor_injective [IsNoetherianRing S] [IsDomain S]
    (q : (ℂ × ℂ) → (S →ₐ[ℂ] ℂ))
    (hq : ∀ s, AnalyticAt ℂ (fun z => q z s) 0)
    (hc : ∀ᶠ z in 𝓝 0, ∀ i : Fin 2,
      q z (algebraMap (MvPolynomial (Fin 2) ℂ) S (MvPolynomial.X i)) =
      q 0 (algebraMap (MvPolynomial (Fin 2) ℂ) S (MvPolynomial.X i)) +
        (if i = 0 then z.2 else z.1)) :
    Function.Injective (analyticTaylor q hq) :=
  formalTaylor_injective (q 0) (analyticTaylor q hq)
    (analyticTaylor_constantCoeff q hq) (analyticTaylor_coordinates q hq hc)
end
end MaximalSeshadri.AnalyticCoordinates
end
end
end
end
section -- MOD 186: OAI.AlgebraicGeometry.Seshadri.Analytic.PolynomialCharts
section
noncomputable section
section
namespace MaximalSeshadri.AlgebraicJets
noncomputable section
open MvPolynomial
open scoped BigOperators
variable {𝕜 ι E : Type*} [NontriviallyNormedField 𝕜] [Fintype ι]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
def polynomialDifferential (L : ι → E →L[𝕜] 𝕜) (p : MvPolynomial ι 𝕜) (x : E) :
    E →L[𝕜] 𝕜 := ∑ i, eval (fun i => L i x) (pderiv i p) • L i
lemma polynomialDifferential_C (L : ι → E →L[𝕜] 𝕜) (c : 𝕜) (x : E) :
    polynomialDifferential L (C c) x = 0 := by
  ext v
  simp [polynomialDifferential]
lemma polynomialDifferential_add (L : ι → E →L[𝕜] 𝕜) (p q : MvPolynomial ι 𝕜) (x : E) :
    polynomialDifferential L (p + q) x =
      polynomialDifferential L p x + polynomialDifferential L q x := by
  ext v
  simp [polynomialDifferential, add_mul, Finset.sum_add_distrib]
lemma polynomialDifferential_mul (L : ι → E →L[𝕜] 𝕜) (p q : MvPolynomial ι 𝕜) (x : E) :
    polynomialDifferential L (p * q) x =
      eval (fun i => L i x) p • polynomialDifferential L q x +
        eval (fun i => L i x) q • polynomialDifferential L p x := by
  ext v
  simp [polynomialDifferential, Derivation.leibniz, smul_eq_mul, add_mul, mul_assoc,
    Finset.sum_add_distrib, Finset.mul_sum]
lemma polynomialDifferential_X (L : ι → E →L[𝕜] 𝕜) (i : ι) (x : E) :
    polynomialDifferential L (X i) x = L i := by
  classical
  ext v
  simp [polynomialDifferential, pderiv_X, Pi.single_apply, apply_ite, ite_apply]
theorem hasFDerivAt_polynomialEval (L : ι → E →L[𝕜] 𝕜) (p : MvPolynomial ι 𝕜) (x : E) :
    HasFDerivAt (fun y => eval (fun i => L i y) p) (polynomialDifferential L p x) x := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa [polynomialDifferential_C] using hasFDerivAt_const (𝕜 := 𝕜) c x
  | add p q hp hq =>
      simpa [polynomialDifferential_add, Pi.add_def] using hp.add hq
  | mul_X p i hp =>
      simpa [polynomialDifferential_mul, polynomialDifferential_X, Pi.mul_def] using
        hp.mul ((L i).hasFDerivAt (x := x))
theorem analyticAt_polynomial_eval (p : MvPolynomial ι 𝕜) (x : ι → 𝕜) :
    AnalyticAt 𝕜 (fun y => eval y p) x := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa using analyticAt_const (𝕜 := 𝕜) (E := ι → 𝕜) (v := c) (x := x)
  | add p q hp hq => simpa [Pi.add_def] using hp.add hq
  | mul_X p i hp =>
      simpa [Pi.mul_def] using hp.mul ((ContinuousLinearMap.proj (R := 𝕜) i).analyticAt x)
end
end MaximalSeshadri.AlgebraicJets
namespace MaximalSeshadri.AlgebraicJets
noncomputable section
open scoped BigOperators Matrix
variable {F ι σ : Type*} [Field F] [Fintype ι] [Fintype σ] [DecidableEq ι] [DecidableEq σ]
def augmentedLinear (j : σ → ι) (J : Matrix σ ι F) :
    (ι → F) →ₗ[F] ((σ → F) × ({i : ι // i ∉ Set.range j} → F)) :=
  (Matrix.toLin' J).prod (LinearMap.pi fun i => LinearMap.proj i.val)
omit [Fintype σ] [DecidableEq σ] in
lemma augmentedLinear_apply (j : σ → ι) (J : Matrix σ ι F) (v : ι → F) :
    augmentedLinear j J v = (J.mulVec v, fun i => v i.val) := rfl
theorem augmentedLinear_bijective (j : σ → ι) (hj : Function.Injective j)
    (J : Matrix σ ι F) (hJ : IsUnit (J.submatrix id j).det) :
    Function.Bijective (augmentedLinear j J) := by
  classical
  have hinj : Function.Injective (augmentedLinear j J) := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro v hv
    have hfree (i : ι) (hi : i ∉ Set.range j) : v i = 0 := by
      exact congrFun (congrArg Prod.snd hv) ⟨i, hi⟩
    have hsel : (J.submatrix id j).mulVec (v ∘ j) = 0 := by
      ext i
      calc
        _ = (J.mulVec v) i := Fintype.sum_of_injective j hj
          (fun k => J i (j k) * v (j k)) (fun k => J i k * v k)
          (fun k hk => by rw [hfree k hk, mul_zero]) (fun _ => rfl)
        _ = 0 := congrFun (congrArg Prod.fst hv) i
    have hm : v ∘ j = 0 := by
      apply (Matrix.mulVec_injective_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det _).mpr hJ))
      simpa using hsel
    ext i
    by_cases hi : i ∈ Set.range j
    · obtain ⟨k, rfl⟩ := hi
      exact congrFun hm k
    · exact hfree i hi
  refine ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp hinj⟩
  rw [Module.finrank_pi, Module.finrank_prod, Module.finrank_pi, Module.finrank_pi]
  have hc := Fintype.card_congr (Equiv.ofInjective j hj)
  have hd := Fintype.card_congr (Equiv.Set.sumCompl (Set.range j))
  rw [Fintype.card_sum] at hd
  have he : Fintype.card {i : ι // i ∉ Set.range j} =
      Fintype.card ↥(Set.range j)ᶜ := Fintype.card_congr (Equiv.refl _)
  omega
variable {S : Type*} [CommRing S] [Algebra F S]
omit [Fintype ι] [DecidableEq ι] in
theorem submersive_jacobian_at_point
    (P : Algebra.SubmersivePresentation F S ι σ) (ρ : S →ₐ[F] F) :
    IsUnit (Matrix.det (Matrix.of fun i k : σ => MvPolynomial.eval (fun a => ρ (P.val a))
      (MvPolynomial.pderiv (P.map k) (P.relation i)))) := by
  classical
  have h := P.jacobian_isUnit.map ρ.toRingHom
  rw [P.jacobian_eq_jacobiMatrix_det] at h
  have he (f : MvPolynomial ι F) :
      ρ (MvPolynomial.aeval P.val f) =
        MvPolynomial.eval (fun a => ρ (P.val a)) f := by
    change (ρ.comp (MvPolynomial.aeval P.val)) f = _
    rw [MvPolynomial.comp_aeval]
    rfl
  rw [P.algebraMap_apply] at h
  change IsUnit (ρ (MvPolynomial.aeval P.val P.jacobiMatrix.det)) at h
  rw [he, RingHom.map_det] at h
  have heq : (MvPolynomial.eval (fun a => ρ (P.val a))).mapMatrix P.jacobiMatrix =
      (Matrix.of fun i k : σ => MvPolynomial.eval (fun a => ρ (P.val a))
        (MvPolynomial.pderiv (P.map k) (P.relation i)))ᵀ := by
    ext i k
    simp [Algebra.PreSubmersivePresentation.jacobiMatrix_apply, Matrix.transpose_apply]
  rw [heq, Matrix.det_transpose] at h
  exact h
end
end MaximalSeshadri.AlgebraicJets
namespace MaximalSeshadri.AlgebraicJets
noncomputable section
open scoped BigOperators Matrix ContDiff
open MvPolynomial
variable {F ι σ S : Type*} [RCLike F] [Fintype ι] [Fintype σ]
  [DecidableEq ι] [DecidableEq σ] [CommRing S] [Algebra F S]
def augmentedPolynomial (P : Algebra.SubmersivePresentation F S ι σ) (x : ι → F) :
    (σ → F) × ({i : ι // i ∉ Set.range P.map} → F) :=
  ((fun a => eval x (P.relation a)), fun i => x i.val)
def augmentedDerivative (P : Algebra.SubmersivePresentation F S ι σ) (x : ι → F) :
    (ι → F) →L[F] ((σ → F) × ({i : ι // i ∉ Set.range P.map} → F)) :=
  (augmentedLinear P.map (Matrix.of fun i a => eval x (pderiv a (P.relation i)))).toContinuousLinearMap
omit [DecidableEq σ] in
lemma augmentedPolynomial_hasFDerivAt (P : Algebra.SubmersivePresentation F S ι σ)
    (x : ι → F) : HasFDerivAt (augmentedPolynomial P) (augmentedDerivative P x) x := by
  have h₁ := (hasFDerivAt_pi.mpr fun i : σ =>
    hasFDerivAt_polynomialEval (fun a : ι => ContinuousLinearMap.proj (R := F) a)
      (P.relation i) x)
  have h₂ : HasFDerivAt (fun y : ι → F => fun i : {i : ι // i ∉ Set.range P.map} => y i.val)
      (ContinuousLinearMap.pi fun i : {i : ι // i ∉ Set.range P.map} =>
        ContinuousLinearMap.proj (R := F) i.val) x :=
    hasFDerivAt_pi.mpr fun i => (ContinuousLinearMap.proj (R := F) i.val).hasFDerivAt (x := x)
  apply (h₁.prodMk h₂).congr_fderiv
  ext v
  all_goals simp [augmentedDerivative, augmentedLinear, polynomialDifferential,
    Matrix.mulVec, dotProduct]
omit [DecidableEq σ] in
lemma augmentedPolynomial_analyticAt (P : Algebra.SubmersivePresentation F S ι σ)
    (x : ι → F) : AnalyticAt F (augmentedPolynomial P) x := by
  exact (AnalyticAt.pi fun i => analyticAt_polynomial_eval (P.relation i) x).prod
    (AnalyticAt.pi fun i => (ContinuousLinearMap.proj (R := F) i.val).analyticAt x)
def augmentedDerivativeEquiv (P : Algebra.SubmersivePresentation F S ι σ)
    (ρ : S →ₐ[F] F) :
    (ι → F) ≃L[F] ((σ → F) × ({i : ι // i ∉ Set.range P.map} → F)) :=
  LinearEquiv.toContinuousLinearEquiv (LinearEquiv.ofBijective
    (augmentedLinear P.map (Matrix.of fun i a => eval (fun a => ρ (P.val a))
      (pderiv a (P.relation i))))
    (augmentedLinear_bijective P.map P.map_inj _ (submersive_jacobian_at_point P ρ)))
theorem exists_analytic_augmented_inverse
    (P : Algebra.SubmersivePresentation F S ι σ) (ρ : S →ₐ[F] F) :
    ∃ ψ : ((σ → F) × ({i : ι // i ∉ Set.range P.map} → F)) → (ι → F),
      ψ (augmentedPolynomial P (fun a => ρ (P.val a))) = (fun a => ρ (P.val a)) ∧
      AnalyticAt F ψ (augmentedPolynomial P (fun a => ρ (P.val a))) ∧
      ∀ᶠ y in nhds (augmentedPolynomial P (fun a => ρ (P.val a))),
        augmentedPolynomial P (ψ y) = y := by
  let x : ι → F := fun a => ρ (P.val a)
  let f := augmentedPolynomial P
  let e' := augmentedDerivativeEquiv P ρ
  have hd : HasFDerivAt f (e' : (ι → F) →L[F] _) x := by
    convert! augmentedPolynomial_hasFDerivAt P x using 1
  have hc : ContDiffAt F ω f x := (augmentedPolynomial_analyticAt P x).contDiffAt
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  let e := hc.toOpenPartialHomeomorph f hd hn
  let ψ := hc.localInverse hd hn
  refine ⟨ψ, hc.localInverse_apply_image hd hn, (hc.to_localInverse hd hn).analyticAt, ?_⟩
  have hm : f x ∈ e.target := hc.image_mem_toOpenPartialHomeomorph_target hd hn
  filter_upwards [e.open_target.mem_nhds hm] with y hy
  exact e.right_inv hy
end
end MaximalSeshadri.AlgebraicJets
end
end
end
end
section -- MOD 187: OAI.AlgebraicGeometry.Seshadri.Analytic.PointCharts
section
noncomputable section
section
namespace MaximalSeshadri.AlgebraicJets
noncomputable section
open MvPolynomial
variable {F S ι σ : Type*} [CommRing F] [CommRing S] [Algebra F S]
def presentationPoint (P : Algebra.Presentation F S ι σ)
    (x : ι → F) (hx : ∀ i, eval x (P.relation i) = 0) : S →ₐ[F] F :=
  (Ideal.Quotient.liftₐ P.ker (aeval x) (by
    change P.ker ≤ RingHom.ker (aeval x).toRingHom
    rw [← P.span_range_relation_eq_ker]
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change aeval x (P.relation i) = 0
    simpa using hx i)).comp (P.quotientEquiv.restrictScalars F).symm.toAlgHom
lemma presentationPoint_apply (P : Algebra.Presentation F S ι σ)
    (x : ι → F) (hx : ∀ i, eval x (P.relation i) = 0) (s : S) :
    presentationPoint P x hx s = eval x (P.σ s) := by
  simp [presentationPoint]
lemma presentationPoint_aeval (P : Algebra.Presentation F S ι σ)
    (x : ι → F) (hx : ∀ i, eval x (P.relation i) = 0) (f : MvPolynomial ι F) :
    presentationPoint P x hx (aeval P.val f) = eval x f := by
  have he : (P.quotientEquiv.restrictScalars F).symm (aeval P.val f) =
      Ideal.Quotient.mk P.ker f := by
    apply (P.quotientEquiv.restrictScalars F).injective
    simp
  simp only [presentationPoint, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
  rw [he]
  simp
lemma presentationPoint_val (P : Algebra.Presentation F S ι σ)
    (x : ι → F) (hx : ∀ i, eval x (P.relation i) = 0) (i : ι) :
    presentationPoint P x hx (P.val i) = x i := by
  simpa using presentationPoint_aeval P x hx (X i)
lemma evaluation_relations (P : Algebra.Presentation F S ι σ) (ρ : S →ₐ[F] F) (i : σ) :
    eval (fun a => ρ (P.val a)) (P.relation i) = 0 := by
  have he : aeval (fun a => ρ (P.val a)) = ρ.comp (aeval P.val) := by
    apply MvPolynomial.algHom_ext
    intro a
    simp
  change aeval (fun a => ρ (P.val a)) (P.relation i) = 0
  rw [he]
  simp
lemma presentationPoint_at_point (P : Algebra.Presentation F S ι σ) (ρ : S →ₐ[F] F) :
    presentationPoint P (fun a => ρ (P.val a)) (evaluation_relations P ρ) = ρ := by
  ext s
  obtain ⟨f, rfl⟩ := P.aeval_val_surjective s
  rw [presentationPoint_aeval]
  change aeval (fun a => ρ (P.val a)) f = _
  rw [← MvPolynomial.comp_aeval]
  rfl
end
noncomputable section
open MvPolynomial
open scoped BigOperators Matrix ContDiff
variable {F ι σ S : Type*} [RCLike F] [Fintype ι] [Fintype σ]
  [DecidableEq ι] [DecidableEq σ] [CommRing S] [Algebra F S]
theorem exists_analytic_zero_chart
    (P : Algebra.SubmersivePresentation F S ι σ) (ρ : S →ₐ[F] F) :
    ∃ γ : ({i : ι // i ∉ Set.range P.map} → F) → (ι → F),
      γ (fun i => ρ (P.val i.val)) = (fun a => ρ (P.val a)) ∧
      AnalyticAt F γ (fun i => ρ (P.val i.val)) ∧
      ∀ᶠ z in nhds (fun i : {i : ι // i ∉ Set.range P.map} => ρ (P.val i.val)),
        (∀ i, eval (γ z) (P.relation i) = 0) ∧ (∀ i, γ z i.val = z i) := by
  obtain ⟨ψ, hbase, han, hinv⟩ := exists_analytic_augmented_inverse P ρ
  have he : augmentedPolynomial P (fun a => ρ (P.val a)) =
      (0, fun i : {i : ι // i ∉ Set.range P.map} => ρ (P.val i.val)) := by
    ext a
    · exact evaluation_relations P.toPresentation ρ a
    · rfl
  rw [he] at hbase han hinv
  let γ : ({i : ι // i ∉ Set.range P.map} → F) → (ι → F) := fun z => ψ (0, z)
  have hz : AnalyticAt F (fun z : ({i : ι // i ∉ Set.range P.map} → F) =>
      ((0 : σ → F), z)) (fun i => ρ (P.val i.val)) :=
    analyticAt_const.prod analyticAt_id
  refine ⟨γ, hbase, han.comp hz, ?_⟩
  filter_upwards [hz.continuousAt.eventually hinv] with z hz'
  constructor
  · intro i
    exact congrArg (fun y => y.1 i) hz'
  · intro i
    exact congrArg (fun y => y.2 i) hz'
theorem exists_analytic_point_chart
    (P : Algebra.SubmersivePresentation F S ι σ) (ρ : S →ₐ[F] F) :
    ∃ q : ({i : ι // i ∉ Set.range P.map} → F) → (S →ₐ[F] F),
      q (fun i => ρ (P.val i.val)) = ρ ∧
      (∀ s : S, AnalyticAt F (fun z => q z s) (fun i => ρ (P.val i.val))) ∧
      ∀ᶠ z in nhds (fun i : {i : ι // i ∉ Set.range P.map} => ρ (P.val i.val)),
        ∀ i, q z (P.val i.val) = z i := by
  classical
  obtain ⟨γ, hbase, han, hrel⟩ := exists_analytic_zero_chart P ρ
  let q : ({i : ι // i ∉ Set.range P.map} → F) → (S →ₐ[F] F) := fun z =>
    if h : ∀ i, eval (γ z) (P.relation i) = 0 then
      presentationPoint P.toPresentation (γ z) h else ρ
  have heq : ∀ᶠ z in nhds (fun i : {i : ι // i ∉ Set.range P.map} => ρ (P.val i.val)),
      ∀ s, q z s = eval (γ z) (P.σ s) := by
    filter_upwards [hrel] with z hz
    intro s
    simp only [q, dif_pos hz.1]
    exact presentationPoint_apply P.toPresentation (γ z) hz.1 s
  refine ⟨q, ?_, ?_, ?_⟩
  · have hzero : ∀ i, eval (γ (fun i => ρ (P.val i.val))) (P.relation i) = 0 := by
      rw [hbase]
      exact evaluation_relations P.toPresentation ρ
    simp only [q, dif_pos hzero]
    simpa only [hbase] using presentationPoint_at_point P.toPresentation ρ
  · intro s
    have h := (analyticAt_polynomial_eval (P.σ s) _).comp han
    apply h.congr
    filter_upwards [heq] with z hz
    exact (hz s).symm
  · filter_upwards [hrel] with z hz
    intro i
    simp only [q, dif_pos hz.1]
    rw [presentationPoint_val]
    exact hz.2 i
end
end MaximalSeshadri.AlgebraicJets
namespace MaximalSeshadri.AlgebraicJets
noncomputable section
open scoped Topology ContDiff
open MvPolynomial
variable {ι σ S : Type*} [Fintype ι] [Fintype σ]
  [DecidableEq ι] [DecidableEq σ] [CommRing S] [Algebra ℂ S]
theorem exists_binary_point_chart
    (P : Algebra.SubmersivePresentation ℂ S ι σ)
    (e : {i : ι // i ∉ Set.range P.map} ≃ Fin 2) (ρ : S →ₐ[ℂ] ℂ) :
    ∃ q : (ℂ × ℂ) → (S →ₐ[ℂ] ℂ), q 0 = ρ ∧
      (∀ s : S, AnalyticAt ℂ (fun z => q z s) 0) ∧
      ∀ᶠ z in 𝓝 0, ∀ i : Fin 2,
        q z (P.val (e.symm i)) = ρ (P.val (e.symm i)) +
          (if i = 0 then z.2 else z.1) := by
  obtain ⟨q₀, hbase, han, hc⟩ := exists_analytic_point_chart P ρ
  let α (z : ℂ × ℂ) (i : {i : ι // i ∉ Set.range P.map}) :=
    ρ (P.val i) + (if e i = 0 then z.2 else z.1)
  have hα : AnalyticAt ℂ α 0 := by
    apply AnalyticAt.pi
    intro i
    apply AnalyticAt.add analyticAt_const
    by_cases h : e i = 0
    · simpa only [if_pos h] using (analyticAt_snd (𝕜 := ℂ) (p := (0 : ℂ × ℂ)))
    · simpa only [if_neg h] using (analyticAt_fst (𝕜 := ℂ) (p := (0 : ℂ × ℂ)))
  have hα₀ : α 0 = (fun i : {i : ι // i ∉ Set.range P.map} => ρ (P.val i)) := by
    ext i
    simp [α]
  refine ⟨fun z => q₀ (α z), ?_, ?_, ?_⟩
  · change q₀ (α 0) = ρ
    rw [hα₀, hbase]
  · intro s
    have h : AnalyticAt ℂ (fun z => q₀ z s) (α 0) := by
      rw [hα₀]
      exact han s
    exact h.comp hα
  · have hcp : ∀ᶠ z in 𝓝 (α 0), ∀ i, q₀ z (P.val i.val) = z i := by
      rw [hα₀]
      exact hc
    have hpull := hα.continuousAt.eventually hcp
    filter_upwards [hpull] with z hz
    intro i
    simpa [α] using hz (e.symm i)
end
end MaximalSeshadri.AlgebraicJets
end
end
end
end
section -- MOD 188: OAI.AlgebraicGeometry.Seshadri.Geometry.LocalQuadratic
section
noncomputable section
section
namespace MaximalSeshadri.QuadraticJets
noncomputable section
open MvPolynomial IsLocalRing
local instance {R S : Type*} [CommRing R] [CommRing S] [IsDomain S] (f : R →+* S) : (RingHom.ker f).IsPrime := RingHom.ker_isPrime f
lemma pair_square_eq (A : Type*) [CommRing A] (x y : A) :
    (Ideal.span ({x,y} : Set A)) ^ 2 = Ideal.span ({x^2,x*y,y^2} : Set A) := by
  rw [pow_two, Ideal.span_pair_mul_span_pair]
  congr 1
  ext t
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, pow_two, mul_comm y x]
  tauto
lemma mem_pair_square {A : Type*} [CommRing A] (x y f : A)
    (hf : f ∈ (Ideal.span ({x,y} : Set A)) ^ 2) :
    ∃ a b c : A, f = a*x^2 + b*x*y + c*y^2 := by
  rw [pair_square_eq, Ideal.mem_span_insert] at hf
  obtain ⟨a, g, hg, hfg⟩ := hf
  obtain ⟨b,c,hg⟩ := Ideal.mem_span_pair.mp hg
  refine ⟨a,b,c,?_⟩
  rw [← hg] at hfg
  simpa only [mul_add, add_assoc, mul_assoc] using hfg
variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]
  [Algebra (MvPolynomial (Fin 2) K) A] [IsScalarTower K (MvPolynomial (Fin 2) K) A]
theorem etale_coordinates_generate_local [Algebra.Etale (MvPolynomial (Fin 2) K) A]
    (ρ : A →ₐ[K] K)
    (hρ : ∀ i : Fin 2, ρ (algebraMap (MvPolynomial (Fin 2) K) A (X i)) = 0) :
    maximalIdeal (Localization.AtPrime (RingHom.ker ρ)) = Ideal.span
      (Set.range fun i : Fin 2 => algebraMap A (Localization.AtPrime (RingHom.ker ρ))
        (algebraMap (MvPolynomial (Fin 2) K) A (X i))) := by
  let R := MvPolynomial (Fin 2) K
  let q := RingHom.ker ρ
  let p := q.under R
  have hp : p = idealOfVars (Fin 2) K := by
    rw [MaximalSeshadri.AlgebraicJets.idealOfVars_eq_ker_constantCoeff]
    change RingHom.ker (ρ.toRingHom.comp (algebraMap R A)) = _
    have heq : ρ.toRingHom.comp (algebraMap R A) = constantCoeff := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp only [RingHom.comp_apply, constantCoeff_C]
        change ρ (algebraMap R A (algebraMap K R c)) = c
        rw [← IsScalarTower.algebraMap_apply K R A]
        exact ρ.commutes c
      · intro i
        simp only [RingHom.comp_apply, constantCoeff_X]
        change ρ (algebraMap (MvPolynomial (Fin 2) K) A (X i)) = 0
        exact hρ i
    rw [heq]
  let Rp := Localization.AtPrime p
  let Aq := Localization.AtPrime q
  let : Algebra Rp Aq := Localization.AtPrime.algebraOfLiesOver p q
  let : Algebra.EssFiniteType Rp Aq := Algebra.EssFiniteType.of_comp R Rp Aq
  let : Algebra.FormallyEtale R Aq := Algebra.FormallyEtale.comp R A Aq
  let : Algebra.FormallyEtale Rp Aq := Algebra.FormallyEtale.of_restrictScalars (R := R)
  have hmax : (maximalIdeal Rp).map (algebraMap Rp Aq) = maximalIdeal Aq :=
    Algebra.FormallyUnramified.map_maximalIdeal
  rw [← hmax, ← IsLocalization.AtPrime.map_eq_maximalIdeal p Rp, Ideal.map_map,
    ← IsScalarTower.algebraMap_eq R Rp Aq, hp, idealOfVars, Ideal.map_span]
  congr 1
  rw [← Set.range_comp]
  congr 1
theorem etale_quadratic_local [Algebra.Etale (MvPolynomial (Fin 2) K) A]
    (ρ : A →ₐ[K] K)
    (hρ : ∀ i : Fin 2, ρ (algebraMap (MvPolynomial (Fin 2) K) A (X i)) = 0)
    (f : A) (hf : f ∈ (RingHom.ker ρ)^2) :
    let B := Localization.AtPrime (RingHom.ker ρ)
    let x := algebraMap A B (algebraMap (MvPolynomial (Fin 2) K) A (X 0))
    let y := algebraMap A B (algebraMap (MvPolynomial (Fin 2) K) A (X 1))
    ∃ a b c : B, algebraMap A B f = a*x^2 + b*x*y + c*y^2 := by
  dsimp only
  apply mem_pair_square
  have hm := etale_coordinates_generate_local ρ hρ
  have hr (g : Fin 2 → Localization.AtPrime (RingHom.ker ρ)) :
      Set.range g = {g 0,g 1} := by
    ext t
    simp only [Set.mem_range, Fin.exists_fin_two, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rw [hr] at hm
  rw [← hm, ← IsLocalization.AtPrime.map_eq_maximalIdeal (RingHom.ker ρ), ← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ hf
theorem etale_quadratic_neighborhood [Algebra.Etale (MvPolynomial (Fin 2) K) A]
    (ρ : A →ₐ[K] K)
    (hρ : ∀ i : Fin 2, ρ (algebraMap (MvPolynomial (Fin 2) K) A (X i)) = 0)
    (f : A) (hf : f ∈ (RingHom.ker ρ)^2) :
    let x := algebraMap (MvPolynomial (Fin 2) K) A (X 0)
    let y := algebraMap (MvPolynomial (Fin 2) K) A (X 1)
    ∃ d a b c : A, ρ d ≠ 0 ∧ d*f = a*x^2 + b*x*y + c*y^2 := by
  dsimp only
  let B := Localization.AtPrime (RingHom.ker ρ)
  let x := algebraMap (MvPolynomial (Fin 2) K) A (X 0)
  let y := algebraMap (MvPolynomial (Fin 2) K) A (X 1)
  have hmem : algebraMap A B f ∈
      ((Ideal.span ({x,y} : Set A))^2).map (algebraMap A B) := by
    rw [Ideal.map_pow, Ideal.map_span]
    simp only [Set.image_insert_eq, Set.image_singleton]
    rw [pair_square_eq, Ideal.mem_span_insert]
    obtain ⟨a,b,c,heq⟩ := etale_quadratic_local ρ hρ f hf
    refine ⟨a, b*(algebraMap A B x * algebraMap A B y) +
      c*(algebraMap A B y)^2, Ideal.mem_span_pair.mpr ⟨b,c,rfl⟩, ?_⟩
    simpa only [add_assoc, mul_assoc] using heq
  obtain ⟨d, hd, hdf⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff
    (RingHom.ker ρ).primeCompl B _ f).mp hmem
  obtain ⟨a,b,c,heq⟩ := mem_pair_square x y _ hdf
  exact ⟨d,a,b,c,hd,heq⟩
theorem etale_linear_neighborhood [Algebra.Etale (MvPolynomial (Fin 2) K) A]
    (ρ : A →ₐ[K] K)
    (hρ : ∀ i : Fin 2, ρ (algebraMap (MvPolynomial (Fin 2) K) A (X i)) = 0)
    (f : A) (hf : ρ f = 0) :
    let x := algebraMap (MvPolynomial (Fin 2) K) A (X 0)
    let y := algebraMap (MvPolynomial (Fin 2) K) A (X 1)
    ∃ d a b : A, ρ d ≠ 0 ∧ d*f = a*x + b*y := by
  let B := Localization.AtPrime (RingHom.ker ρ)
  let x := algebraMap (MvPolynomial (Fin 2) K) A (X 0)
  let y := algebraMap (MvPolynomial (Fin 2) K) A (X 1)
  have heq : (Ideal.span ({x,y} : Set A)).map (algebraMap A B) = maximalIdeal B := by
    rw [etale_coordinates_generate_local ρ hρ, Ideal.map_span]
    simp only [Set.image_insert_eq, Set.image_singleton]
    congr 1
    ext t
    simp only [Set.mem_range, Fin.exists_fin_two, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have hmem : algebraMap A B f ∈ (Ideal.span ({x,y} : Set A)).map (algebraMap A B) := by
    rw [heq, ← IsLocalization.AtPrime.map_eq_maximalIdeal (RingHom.ker ρ)]
    exact Ideal.mem_map_of_mem _ hf
  obtain ⟨d,hd,hdf⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff
    (RingHom.ker ρ).primeCompl B _ f).mp hmem
  obtain ⟨a,b,heq⟩ := Ideal.mem_span_pair.mp hdf
  exact ⟨d,a,b,hd,heq.symm⟩
end
end MaximalSeshadri.QuadraticJets
end
end
end
end
section -- MOD 189: OAI.AlgebraicGeometry.Seshadri.Jets.EtaleAnalytic
section
noncomputable section
section
namespace MaximalSeshadri.QuadraticJets
noncomputable section
open MvPolynomial
open scoped Topology ContDiff
variable {A : Type} [CommRing A] [Algebra ℂ A]
  [Algebra (MvPolynomial (Fin 2) ℂ) A] [IsScalarTower ℂ (MvPolynomial (Fin 2) ℂ) A]
  [Algebra.Etale (MvPolynomial (Fin 2) ℂ) A]
theorem etale_tangent_separates
    (ρ : A →ₐ[ℂ] ℂ)
    (hρ : ∀ i : Fin 2, ρ (algebraMap (MvPolynomial (Fin 2) ℂ) A (X i)) = 0)
    (q : (ℂ × ℂ) → (A →ₐ[ℂ] ℂ)) (hq₀ : q 0 = ρ)
    (hq : ∀ s : A, AnalyticAt ℂ (fun z => q z s) 0)
    (v : ℂ × ℂ)
    (hv : ∀ i : Fin 2, fderiv ℂ (fun z => q z (algebraMap (MvPolynomial (Fin 2) ℂ) A (X i))) 0 v = 0) :
    ∀ s : A, fderiv ℂ (fun z => q z s) 0 v = 0 := by
  intro s
  let x := algebraMap (MvPolynomial (Fin 2) ℂ) A (X 0)
  let y := algebraMap (MvPolynomial (Fin 2) ℂ) A (X 1)
  let f := s - algebraMap ℂ A (ρ s)
  have hf : ρ f = 0 := by simp [f]
  obtain ⟨d,a,b,hd,heq⟩ := etale_linear_neighborhood ρ hρ f hf
  have hfun : (fun z => q z d * (q z s - ρ s)) =
      (fun z => q z a * q z x + q z b * q z y) := by
    funext z
    have h := congrArg (q z) heq
    simpa [f, x, y] using h
  have hD := (hq d).differentiableAt.hasFDerivAt.mul
    ((hq s).differentiableAt.hasFDerivAt.sub_const (ρ s))
  change HasFDerivAt (fun z => q z d * (q z s - ρ s)) _ _ at hD
  rw [hfun] at hD
  have hE := ((hq a).differentiableAt.hasFDerivAt.mul
    (hq x).differentiableAt.hasFDerivAt).add
    ((hq b).differentiableAt.hasFDerivAt.mul (hq y).differentiableAt.hasFDerivAt)
  have hh := congrArg (fun L : (ℂ × ℂ) →L[ℂ] ℂ => L v) (hD.unique hE)
  simp only [hq₀, hρ 0, hρ 1, x, y, sub_self, add_zero,
    add_apply, smul_apply, smul_eq_mul,
    hv 0, hv 1, mul_zero, zero_mul] at hh
  exact (mul_eq_zero.mp hh).resolve_left hd
theorem etale_coordinates_analytic_inverse
    (ρ : A →ₐ[ℂ] ℂ)
    (hρ : ∀ i : Fin 2, ρ (algebraMap (MvPolynomial (Fin 2) ℂ) A (X i)) = 0)
    (q : (ℂ × ℂ) → (A →ₐ[ℂ] ℂ)) (hq₀ : q 0 = ρ)
    (hq : ∀ s : A, AnalyticAt ℂ (fun z => q z s) 0)
    (u w : A)
    (hu : ∀ᶠ z in 𝓝 0, q z u = ρ u + z.1)
    (hw : ∀ᶠ z in 𝓝 0, q z w = ρ w + z.2) :
    ∃ ψ : (ℂ × ℂ) → (ℂ × ℂ), ψ 0 = 0 ∧ AnalyticAt ℂ ψ 0 ∧
      (∀ᶠ z in 𝓝 0, ∀ i : Fin 2,
        q (ψ z) (algebraMap (MvPolynomial (Fin 2) ℂ) A (X i)) =
          if i = 0 then z.2 else z.1) ∧
      (∃ e : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ), HasFDerivAt ψ (e : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) 0) ∧
      ∃ V : Set (ℂ × ℂ), IsOpen V ∧ 0 ∈ V ∧ Set.InjOn ψ V := by
  let F : (ℂ × ℂ) → (ℂ × ℂ) := fun z =>
    (q z (algebraMap (MvPolynomial (Fin 2) ℂ) A (X 1)),
      q z (algebraMap (MvPolynomial (Fin 2) ℂ) A (X 0)))
  have hF₀ : F 0 = 0 := by simp [F, hq₀, hρ]
  have hF : AnalyticAt ℂ F 0 := (hq _).prod (hq _)
  have hinj : Function.Injective (fderiv ℂ F 0) := by
    change Function.Injective (fderiv ℂ F 0).toLinearMap
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have hder := ((hq (algebraMap (MvPolynomial (Fin 2) ℂ) A (X 1))).differentiableAt.hasFDerivAt).prodMk
      ((hq (algebraMap (MvPolynomial (Fin 2) ℂ) A (X 0))).differentiableAt.hasFDerivAt)
    have hder' := hder.fderiv
    change fderiv ℂ F 0 = _ at hder'
    rw [hder'] at hv
    have hc : ∀ i : Fin 2, fderiv ℂ (fun z => q z (algebraMap (MvPolynomial (Fin 2) ℂ) A (X i))) 0 v = 0 := by
      intro i
      fin_cases i
      · exact congrArg Prod.snd hv
      · exact congrArg Prod.fst hv
    have hs := etale_tangent_separates ρ hρ q hq₀ hq v hc
    have hdu : HasFDerivAt (fun z => q z u) (ContinuousLinearMap.fst ℂ ℂ ℂ) 0 := by
      exact ((ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.const_add (ρ u)).congr_of_eventuallyEq hu
    have hdw : HasFDerivAt (fun z => q z w) (ContinuousLinearMap.snd ℂ ℂ ℂ) 0 := by
      exact ((ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.const_add (ρ w)).congr_of_eventuallyEq hw
    apply Prod.ext
    · change (ContinuousLinearMap.fst ℂ ℂ ℂ) v = 0
      rw [← hdu.fderiv]
      exact hs u
    · change (ContinuousLinearMap.snd ℂ ℂ ℂ) v = 0
      rw [← hdw.fderiv]
      exact hs w
  have hbij : Function.Bijective (fderiv ℂ F 0) :=
    ⟨hinj, (LinearMap.injective_iff_surjective (f := (fderiv ℂ F 0).toLinearMap)).mp hinj⟩
  let e : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ) :=
    (LinearEquiv.ofBijective (fderiv ℂ F 0).toLinearMap hbij).toContinuousLinearEquiv
  have hder : HasFDerivAt F (e : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) 0 := hF.differentiableAt.hasFDerivAt
  have hcont : ContDiffAt ℂ ω F 0 := hF.contDiffAt
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  let T := hcont.toOpenPartialHomeomorph F hder hn
  let ψ := hcont.localInverse hder hn
  have hψ₀ : ψ 0 = 0 := by simpa only [hF₀] using hcont.localInverse_apply_image hder hn
  have hψ : AnalyticAt ℂ ψ 0 := by simpa only [hF₀] using (hcont.to_localInverse hder hn).analyticAt
  have ht : (0 : ℂ × ℂ) ∈ T.target := by
    simpa only [hF₀] using hcont.image_mem_toOpenPartialHomeomorph_target hder hn
  have hright : ∀ᶠ z in 𝓝 0, F (ψ z) = z := by
    filter_upwards [T.open_target.mem_nhds ht] with z hz
    exact T.right_inv hz
  refine ⟨ψ,hψ₀,hψ,?_,⟨e.symm, ?_⟩,T.target,T.open_target,ht,T.symm.injOn⟩
  swap
  · have hderψ : HasFDerivAt F (e : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) (ψ 0) := by
      simpa only [hψ₀] using hder
    have hc := hderψ.comp (0 : ℂ × ℂ) hψ.differentiableAt.hasFDerivAt
    have hi : HasFDerivAt (fun z => F (ψ z)) (ContinuousLinearMap.id ℂ (ℂ × ℂ)) 0 :=
      (hasFDerivAt_id (0 : ℂ × ℂ)).congr_of_eventuallyEq hright
    have heq := hc.unique hi
    apply hψ.differentiableAt.hasFDerivAt.congr_fderiv
    apply ContinuousLinearMap.ext
    intro v
    apply e.injective
    simpa using DFunLike.congr_fun heq v
  filter_upwards [T.open_target.mem_nhds ht] with z hz
  have heq := T.right_inv hz
  change F (ψ z) = z at heq
  intro i
  fin_cases i
  · simpa [F] using congrArg Prod.snd heq
  · simpa [F] using congrArg Prod.fst heq
end
end MaximalSeshadri.QuadraticJets
end
end
end
end
section -- MOD 296: OAI.AlgebraicGeometry.Seshadri.Analytic.EtaleJetCharts
section
noncomputable section
section
namespace MaximalSeshadri.AlgebraicJets
noncomputable section
open scoped Topology ContDiff
open MvPolynomial MaximalSeshadri.AnalyticCoordinates
variable {ι σ S : Type*} [Fintype ι] [Fintype σ]
  [DecidableEq ι] [DecidableEq σ] [CommRing S] [Algebra ℂ S]
omit [DecidableEq ι] [DecidableEq σ] in
lemma presentation_binary_formallyEtale
    (P : Algebra.SubmersivePresentation ℂ S ι σ)
    (e : ((Set.range P.map)ᶜ : Set ι) ≃ Fin 2) :
    (MvPolynomial.aeval (R := ℂ) (fun i : Fin 2 => P.val (e.symm i))).toRingHom.FormallyEtale := by
  let φ := MvPolynomial.aeval (R := ℂ) (fun i : Fin 2 => P.val (e.symm i))
  let : Algebra (MvPolynomial (Fin 2) ℂ) S := φ.toRingHom.toAlgebra
  let : IsScalarTower ℂ (MvPolynomial (Fin 2) ℂ) S :=
    IsScalarTower.of_algebraMap_eq' φ.comp_algebraMap.symm
  let := P.isStandardSmooth
  change Algebra.FormallyEtale (MvPolynomial (Fin 2) ℂ) S
  apply formallyEtale_polynomial_of_basis (P.basisKaehler.reindex e)
  intro i
  rw [Module.Basis.reindex_apply, P.basisKaehler_apply]
  change KaehlerDifferential.D ℂ S (P.val (e.symm i)) =
    KaehlerDifferential.D ℂ S (φ (MvPolynomial.X i))
  simp only [φ, MvPolynomial.aeval_X]
theorem presentation_analytic_realization [IsDomain S]
    (P : Algebra.SubmersivePresentation ℂ S ι σ)
    (e : ((Set.range P.map)ᶜ : Set ι) ≃ Fin 2) (ρ : S →ₐ[ℂ] ℂ) :
    ∃ (q : (ℂ × ℂ) → (S →ₐ[ℂ] ℂ))
      (hq : ∀ s, AnalyticAt ℂ (fun z => q z s) 0),
      q 0 = ρ ∧ Function.Injective (analyticTaylor q hq) ∧
      (∀ n : ℕ, 0 < n → RingHom.ker ((formalTrunc n).comp (analyticTaylor q hq)) =
        (RingHom.ker ρ)^n) ∧
      ∃ U : Set (ℂ × ℂ), IsOpen U ∧ 0 ∈ U ∧ Set.InjOn q U := by
  classical
  let φ := MvPolynomial.aeval (R := ℂ) (fun i : Fin 2 => P.val (e.symm i))
  let : Algebra (MvPolynomial (Fin 2) ℂ) S := φ.toRingHom.toAlgebra
  let : IsScalarTower ℂ (MvPolynomial (Fin 2) ℂ) S :=
    IsScalarTower.of_algebraMap_eq' φ.comp_algebraMap.symm
  let : Algebra.FormallyEtale (MvPolynomial (Fin 2) ℂ) S :=
    presentation_binary_formallyEtale P e
  let := P.isStandardSmooth
  let : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing ℂ S
  let : Algebra.FiniteType (MvPolynomial (Fin 2) ℂ) S :=
    Algebra.FiniteType.of_restrictScalars_finiteType ℂ _ _
  obtain ⟨q, hq₀, hq, hc⟩ := exists_binary_point_chart P e ρ
  have hcoords : ∀ᶠ z in 𝓝 0, ∀ i : Fin 2,
      q z (algebraMap (MvPolynomial (Fin 2) ℂ) S (MvPolynomial.X i)) =
      q 0 (algebraMap (MvPolynomial (Fin 2) ℂ) S (MvPolynomial.X i)) +
        (if i = 0 then z.2 else z.1) := by
    filter_upwards [hc] with z hz
    intro i
    change q z (φ (X i)) = q 0 (φ (X i)) + _
    simpa only [φ, MvPolynomial.aeval_X, hq₀] using hz i
  refine ⟨q, hq, hq₀, analyticTaylor_injective q hq hcoords, ?_, ?_⟩
  · intro n hn
    simpa only [hq₀] using analyticTaylor_detects_ideal_power q hq hcoords n hn
  · obtain ⟨U, hU, hopen, hzero⟩ := eventually_nhds_iff.mp hc
    refine ⟨U, hopen, hzero, ?_⟩
    intro z hz w hw heq
    have hx := congrArg (fun f : S →ₐ[ℂ] ℂ => f (P.val (e.symm 1))) heq
    have hy := congrArg (fun f : S →ₐ[ℂ] ℂ => f (P.val (e.symm 0))) heq
    rw [hU z hz 1, hU w hw 1] at hx
    rw [hU z hz 0, hU w hw 0] at hy
    apply Prod.ext
    · simpa using hx
    · simpa using hy
end
end MaximalSeshadri.AlgebraicJets
namespace MaximalSeshadri.AlgebraicJets
noncomputable section
open MvPolynomial
open scoped Topology
variable {F ι σ S : Type*} [RCLike F] [Fintype ι] [Fintype σ]
  [DecidableEq ι] [DecidableEq σ] [CommRing S] [Algebra F S]
theorem exists_uniform_analytic_point_chart
    (P : Algebra.SubmersivePresentation F S ι σ) (ρ : S →ₐ[F] F) :
    ∃ (q : ({i : ι // i ∉ Set.range P.map} → F) → (S →ₐ[F] F))
      (U : Set ({i : ι // i ∉ Set.range P.map} → F)),
      IsOpen U ∧ (fun i => ρ (P.val i.val)) ∈ U ∧
      q (fun i => ρ (P.val i.val)) = ρ ∧
      (∀ z ∈ U, ∀ s : S, AnalyticAt F (fun w => q w s) z) ∧
      (∀ z ∈ U, ∀ i, q z (P.val i.val) = z i) := by
  classical
  obtain ⟨γ, hbase, han, hrel⟩ := exists_analytic_zero_chart P ρ
  obtain ⟨U, hU, hopen, hbaseU⟩ := eventually_nhds_iff.mp
    (hrel.and han.eventually_analyticAt)
  let q : ({i : ι // i ∉ Set.range P.map} → F) → (S →ₐ[F] F) := fun z =>
    if h : ∀ i, eval (γ z) (P.relation i) = 0 then
      presentationPoint P.toPresentation (γ z) h else ρ
  have heq (z) (hz : z ∈ U) (s : S) : q z s = eval (γ z) (P.σ s) := by
    simp only [q, dif_pos (hU z hz).1.1]
    exact presentationPoint_apply P.toPresentation (γ z) (hU z hz).1.1 s
  refine ⟨q, U, hopen, hbaseU, ?_, ?_, ?_⟩
  · have hzero : ∀ i, eval (γ (fun i => ρ (P.val i.val))) (P.relation i) = 0 := by
      rw [hbase]
      exact evaluation_relations P.toPresentation ρ
    simp only [q, dif_pos hzero]
    simpa only [hbase] using presentationPoint_at_point P.toPresentation ρ
  · intro z hz s
    have h := (analyticAt_polynomial_eval (P.σ s) _).comp (hU z hz).2
    apply h.congr
    filter_upwards [hopen.mem_nhds hz] with w hw
    exact (heq w hw s).symm
  · intro z hz i
    simp only [q, dif_pos (hU z hz).1.1]
    rw [presentationPoint_val]
    exact (hU z hz).1.2 i
end
end MaximalSeshadri.AlgebraicJets
namespace MaximalSeshadri.AlgebraicJets
noncomputable section
open scoped Topology
open MvPolynomial MaximalSeshadri.AnalyticCoordinates
variable {ι σ S : Type*} [Fintype ι] [Fintype σ]
  [DecidableEq ι] [DecidableEq σ] [CommRing S] [Algebra ℂ S]
theorem exists_uniform_binary_point_chart
    (P : Algebra.SubmersivePresentation ℂ S ι σ)
    (e : {i : ι // i ∉ Set.range P.map} ≃ Fin 2) (ρ : S →ₐ[ℂ] ℂ) :
    ∃ (q : (ℂ × ℂ) → (S →ₐ[ℂ] ℂ)) (U : Set (ℂ × ℂ)),
      IsOpen U ∧ 0 ∈ U ∧ q 0 = ρ ∧
      (∀ z ∈ U, ∀ s : S, AnalyticAt ℂ (fun w => q w s) z) ∧
      (∀ z ∈ U, ∀ i : Fin 2,
        q z (P.val (e.symm i)) = ρ (P.val (e.symm i)) +
          (if i = 0 then z.2 else z.1)) ∧ Set.InjOn q U := by
  obtain ⟨q₀, V, hV, hbaseV, hbase, han, hc⟩ := exists_uniform_analytic_point_chart P ρ
  let α (z : ℂ × ℂ) (i : {i : ι // i ∉ Set.range P.map}) :=
    ρ (P.val i) + (if e i = 0 then z.2 else z.1)
  have hα (z : ℂ × ℂ) : AnalyticAt ℂ α z := by
    apply AnalyticAt.pi
    intro i
    apply AnalyticAt.add analyticAt_const
    by_cases h : e i = 0
    · simpa only [if_pos h] using (analyticAt_snd (𝕜 := ℂ) (p := z))
    · simpa only [if_neg h] using (analyticAt_fst (𝕜 := ℂ) (p := z))
  have hα₀ : α 0 = (fun i : {i : ι // i ∉ Set.range P.map} => ρ (P.val i)) := by
    ext i
    simp [α]
  let U := α ⁻¹' V
  let q : (ℂ × ℂ) → (S →ₐ[ℂ] ℂ) := fun z => q₀ (α z)
  have hcoord (z) (hz : z ∈ U) (i : Fin 2) :
      q z (P.val (e.symm i)) = ρ (P.val (e.symm i)) +
        (if i = 0 then z.2 else z.1) := by
    simpa [α, q] using hc (α z) hz (e.symm i)
  refine ⟨q, U, hV.preimage (continuous_iff_continuousAt.mpr
    (fun z => (hα z).continuousAt)), ?_, ?_, ?_, hcoord, ?_⟩
  · change α 0 ∈ V
    simpa only [hα₀] using hbaseV
  · change q₀ (α 0) = ρ
    rw [hα₀, hbase]
  · intro z hz s
    exact (han (α z) hz s).comp (hα z)
  · intro z hz w hw heq
    have hx := congrArg (fun f : S →ₐ[ℂ] ℂ => f (P.val (e.symm 1))) heq
    have hy := congrArg (fun f : S →ₐ[ℂ] ℂ => f (P.val (e.symm 0))) heq
    rw [hcoord z hz 1, hcoord w hw 1] at hx
    rw [hcoord z hz 0, hcoord w hw 0] at hy
    exact Prod.ext (by simpa using hx) (by simpa using hy)
end
end MaximalSeshadri.AlgebraicJets
namespace MaximalSeshadri.AlgebraicJets
noncomputable section
open scoped Topology
open MvPolynomial MaximalSeshadri.AnalyticCoordinates
variable {ι σ S : Type*} [Fintype ι] [Fintype σ]
  [DecidableEq ι] [DecidableEq σ] [CommRing S] [Algebra ℂ S]
theorem presentation_uniform_analytic_jets [IsDomain S]
    (P : Algebra.SubmersivePresentation ℂ S ι σ)
    (e : {i : ι // i ∉ Set.range P.map} ≃ Fin 2) (ρ : S →ₐ[ℂ] ℂ) :
    ∃ (q : (ℂ × ℂ) → (S →ₐ[ℂ] ℂ)) (U : Set (ℂ × ℂ)),
      IsOpen U ∧ 0 ∈ U ∧ q 0 = ρ ∧ Set.InjOn q U ∧
      ∀ z ∈ U, ∃ hq : ∀ s, AnalyticAt ℂ (fun w => q (z + w) s) 0,
        Function.Injective (analyticTaylor (fun w => q (z + w)) hq) ∧
        ∀ n : ℕ, 0 < n → RingHom.ker
          ((formalTrunc n).comp (analyticTaylor (fun w => q (z + w)) hq)) =
          (RingHom.ker (q z))^n := by
  classical
  let φ := MvPolynomial.aeval (R := ℂ) (fun i : Fin 2 => P.val (e.symm i))
  let : Algebra (MvPolynomial (Fin 2) ℂ) S := φ.toRingHom.toAlgebra
  let : IsScalarTower ℂ (MvPolynomial (Fin 2) ℂ) S :=
    IsScalarTower.of_algebraMap_eq' φ.comp_algebraMap.symm
  let : Algebra.FormallyEtale (MvPolynomial (Fin 2) ℂ) S :=
    presentation_binary_formallyEtale P e
  let := P.isStandardSmooth
  let : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing ℂ S
  let : Algebra.FiniteType (MvPolynomial (Fin 2) ℂ) S :=
    Algebra.FiniteType.of_restrictScalars_finiteType ℂ _ _
  obtain ⟨q, U, hU, hzero, hbase, han, hc, hinj⟩ :=
    exists_uniform_binary_point_chart P e ρ
  refine ⟨q, U, hU, hzero, hbase, hinj, ?_⟩
  intro z hz
  have hq : ∀ s, AnalyticAt ℂ (fun w => q (z + w) s) 0 := by
    intro s
    have hz' : AnalyticAt ℂ (fun w => q w s) (z + 0) := by
      simpa only [add_zero] using han z hz s
    exact hz'.comp (show AnalyticAt ℂ (fun w : ℂ × ℂ => z + w) 0 from
      analyticAt_const.add analyticAt_id)
  have hmem : ∀ᶠ w in 𝓝 (0 : ℂ × ℂ), z + w ∈ U :=
    (hU.preimage (continuous_const.add continuous_id)).mem_nhds (by simpa using hz)
  have hcoords : ∀ᶠ w in 𝓝 (0 : ℂ × ℂ), ∀ i : Fin 2,
      q (z + w) (algebraMap (MvPolynomial (Fin 2) ℂ) S (X i)) =
      q (z + 0) (algebraMap (MvPolynomial (Fin 2) ℂ) S (X i)) +
        (if i = 0 then w.2 else w.1) := by
    filter_upwards [hmem] with w hw
    intro i
    change q (z + w) (φ (X i)) = q (z + 0) (φ (X i)) + _
    simp only [φ, MvPolynomial.aeval_X, add_zero]
    rw [hc (z + w) hw i, hc z hz i]
    split_ifs <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring
  refine ⟨hq, analyticTaylor_injective _ hq hcoords, ?_⟩
  intro n hn
  simpa only [add_zero] using
    analyticTaylor_detects_ideal_power (fun w => q (z + w)) hq hcoords n hn
end
end MaximalSeshadri.AlgebraicJets
end
end
end
end
end OAI_H

open scoped Classical in
theorem OMA.solution : OMA.R_wp_nagata_biran_conjecture_R2.H2 := by
  refine ⟨?_, ?_, ?_⟩
  · intro n K S _ _ _ _ ρ
    exact OAI_H.MaximalSeshadri.AlgebraicJets.exists_centered_etale_coordinates n ρ
  · intro R S _ _ _ _ _ q _
    exact OAI_H.MaximalSeshadri.AlgebraicJets.unramified_map_under_local q
  · intro A' _ _ _ _ _ ρ'
    obtain ⟨ι, σ, hσ, hι, P, hP⟩ :=
      Algebra.IsStandardSmoothOfRelativeDimension.out (n := 2) (R := ℂ) (S := A')
    letI := hσ; letI := hι
    letI : Fintype σ := Fintype.ofFinite σ
    letI : Fintype ι := Fintype.ofFinite ι
    let eCoord : ((Set.range P.map)ᶜ : Set ι) ≃ Fin 2 := Fintype.equivFinOfCardEq (by
      rw [← hP]
      simp only [Algebra.Presentation.dimension, Nat.card_eq_fintype_card,
        Fintype.card_compl_set, Set.card_range_of_injective P.map_inj])
    let φ : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] A' :=
      MvPolynomial.aeval (fun i : Fin 2 => P.val (eCoord.symm i))
    letI : Algebra (MvPolynomial (Fin 2) ℂ) A' := φ.toRingHom.toAlgebra
    letI : IsScalarTower ℂ (MvPolynomial (Fin 2) ℂ) A' :=
      IsScalarTower.of_algebraMap_eq' φ.comp_algebraMap.symm
    letI : Algebra.FormallyEtale (MvPolynomial (Fin 2) ℂ) A' :=
      OAI_H.MaximalSeshadri.AlgebraicJets.presentation_binary_formallyEtale P eCoord
    letI : Algebra.IsStandardSmooth ℂ A' :=
      Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth 2 (R := ℂ) (S := A')
    letI : Algebra.FiniteType (MvPolynomial (Fin 2) ℂ) A' :=
      Algebra.FiniteType.of_restrictScalars_finiteType ℂ _ _
    obtain ⟨q_an, hq0, hq_an, hc_an⟩ :=
      OAI_H.MaximalSeshadri.AlgebraicJets.exists_binary_point_chart P eCoord ρ'
    have hcoords : ∀ᶠ z in nhds 0, ∀ i : Fin 2,
        q_an z (algebraMap (MvPolynomial (Fin 2) ℂ) A' (MvPolynomial.X i)) =
          q_an 0 (algebraMap (MvPolynomial (Fin 2) ℂ) A' (MvPolynomial.X i)) +
            (if i = 0 then z.2 else z.1) := by
      filter_upwards [hc_an] with z hz i
      change q_an z (φ (MvPolynomial.X i)) = q_an 0 (φ (MvPolynomial.X i)) + _
      rw [hq0]; simpa [φ] using hz i
    let τ : A' →ₐ[ℂ] MvPowerSeries (Fin 2) ℂ :=
      OAI_H.MaximalSeshadri.AnalyticCoordinates.analyticTaylor q_an hq_an
    refine ⟨τ,
      OAI_H.MaximalSeshadri.AnalyticCoordinates.analyticTaylor_injective q_an hq_an hcoords,
      fun a => by
        rw [← hq0]
        exact OAI_H.MaximalSeshadri.AnalyticCoordinates.analyticTaylor_constantCoeff q_an hq_an a,
      ?_, ?_⟩
    · intro n hn a
      have hdet := OAI_H.MaximalSeshadri.AnalyticCoordinates.analyticTaylor_detects_ideal_power
        q_an hq_an hcoords n hn
      rw [hq0] at hdet
      rw [← hdet, RingHom.mem_ker]
      change (∀ d : Fin 2 →₀ ℕ, d.degree < n → MvPowerSeries.coeff d (τ a) = 0) ↔
        OAI_H.MaximalSeshadri.AlgebraicJets.formalTrunc n (τ a) = 0
      constructor
      · intro hz
        change Ideal.Quotient.mk (Colength2D.Vars2 ^ n) (MvPowerSeries.truncTotal n (τ a)) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem, Colength2D.mem_vars2_pow_iff]
        intro d hd
        have hd' : d.degree < n := by rwa [← Colength2D.deg2] at hd
        rw [MvPowerSeries.coeff_truncTotal _ hd']
        exact hz d hd'
      · intro h0
        change Ideal.Quotient.mk (Colength2D.Vars2 ^ n) (MvPowerSeries.truncTotal n (τ a)) = 0 at h0
        rw [Ideal.Quotient.eq_zero_iff_mem, Colength2D.mem_vars2_pow_iff] at h0
        intro d hd
        have := h0 d (by rwa [← Colength2D.deg2])
        rwa [MvPowerSeries.coeff_truncTotal _ hd] at this
    · intro n p
      refine ⟨MvPolynomial.aeval (fun i : Fin 2 =>
        P.val (eCoord.symm i) - algebraMap ℂ A' (ρ' (P.val (eCoord.symm i)))) p, ?_⟩
      have hcomp_eq : ((OAI_H.MaximalSeshadri.AlgebraicJets.formalTrunc n).comp τ).comp
          (MvPolynomial.aeval (fun i : Fin 2 =>
            P.val (eCoord.symm i) - algebraMap ℂ A' (ρ' (P.val (eCoord.symm i))))) =
          Ideal.Quotient.mkₐ ℂ (Colength2D.Vars2 ^ n) := by
        apply MvPolynomial.algHom_ext; intro i
        rw [AlgHom.comp_apply, AlgHom.comp_apply, MvPolynomial.aeval_X]
        change OAI_H.MaximalSeshadri.AlgebraicJets.formalTrunc n
          (τ (P.val (eCoord.symm i) - algebraMap ℂ A' (ρ' (P.val (eCoord.symm i))))) =
          Ideal.Quotient.mk (Colength2D.Vars2 ^ n) (MvPolynomial.X i)
        have hτ_coord := OAI_H.MaximalSeshadri.AnalyticCoordinates.analyticTaylor_coordinates q_an hq_an hcoords i
        rw [hq0] at hτ_coord
        have hX : algebraMap (MvPolynomial (Fin 2) ℂ) A' (MvPolynomial.X i) = P.val (eCoord.symm i) :=
          MvPolynomial.aeval_X _ i
        rw [hX] at hτ_coord
        rw [map_sub, AlgHom.commutes, hτ_coord]
        have hsub : MvPowerSeries.C (ρ' (P.val (eCoord.symm i))) + MvPowerSeries.X i -
            algebraMap ℂ (MvPowerSeries (Fin 2) ℂ) (ρ' (P.val (eCoord.symm i))) =
            ((MvPolynomial.X i : MvPolynomial (Fin 2) ℂ) : MvPowerSeries (Fin 2) ℂ) := by
          have hc : algebraMap ℂ (MvPowerSeries (Fin 2) ℂ) (ρ' (P.val (eCoord.symm i))) =
              MvPowerSeries.C (ρ' (P.val (eCoord.symm i))) := rfl
          rw [hc, add_sub_cancel_left]; exact (MvPolynomial.coe_X i).symm
        rw [hsub]
        exact OAI_H.MaximalSeshadri.AlgebraicJets.formalTrunc_polynomial n (MvPolynomial.X i)
      have heq := AlgHom.congr_fun hcomp_eq p
      change Ideal.Quotient.mk (Colength2D.Vars2 ^ n) (MvPowerSeries.truncTotal n (τ _)) =
        Ideal.Quotient.mk (Colength2D.Vars2 ^ n) p at heq
      rw [Ideal.Quotient.eq, Colength2D.mem_vars2_pow_iff] at heq
      intro d hd
      have h0 := heq d (by rwa [← Colength2D.deg2])
      rw [MvPolynomial.coeff_sub, MvPowerSeries.coeff_truncTotal _ hd] at h0
      exact sub_eq_zero.mp h0
