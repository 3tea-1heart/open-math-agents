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
section -- MOD 195: OAI.AlgebraicGeometry.Seshadri.LocalAlgebra.LocalCurvePrincipal
section
namespace MaximalSeshadri.LocalCurve
noncomputable section
open IsLocalRing
theorem principal_of_principal_maximal {R : Type*} [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R]
    (hm : (maximalIdeal R).IsPrincipal) : IsPrincipalIdealRing R := by
  classical
  obtain ⟨t,ht⟩ := hm
  constructor
  intro I
  by_cases hI : I = ⊥
  · rw [hI]
    infer_instance
  have hex : ∃ n : ℕ, ¬ I ≤ maximalIdeal R ^ (n+1) := by
    by_contra! H
    apply hI
    apply le_antisymm
    · rw [← Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal R) (maximalIdeal.isMaximal R).ne_top]
      apply le_iInf
      rintro (_ | n)
      · simp
      · exact H n
    · exact bot_le
  let n := Nat.find hex
  have hle : I ≤ maximalIdeal R ^ n := by
    cases hn : n with
    | zero => simp
    | succ j =>
      have hj : j < Nat.find hex := by change j < n; omega
      exact not_not.mp (Nat.find_min hex hj)
  obtain ⟨a,ha,han⟩ := SetLike.not_le_iff_exists.mp (Nat.find_spec hex)
  have hat : t^n ∣ a := by
    have H := hle ha
    rw [ht,Ideal.span_singleton_pow,Ideal.mem_span_singleton] at H
    exact H
  obtain ⟨b,hb⟩ := hat
  have hbu : IsUnit b := by
    by_contra h
    have hbmem : b ∈ maximalIdeal R := h
    apply han
    change a ∉ maximalIdeal R ^ (n+1) at han
    have htn : t^n ∈ maximalIdeal R^n := by
      exact Ideal.pow_mem_pow (by rw [ht]; exact Ideal.subset_span (by simp)) n
    rw [hb]
    exact Ideal.mul_mem_mul htn hbmem
  have he : I = maximalIdeal R^n := by
    apply le_antisymm hle
    rw [ht,Ideal.span_singleton_pow,Ideal.span_le,Set.singleton_subset_iff]
    obtain ⟨u,hu⟩ := hbu
    have H := I.mul_mem_left (↑(u⁻¹) : R) ha
    rw [hb,← hu] at H
    simpa [mul_left_comm,mul_comm,mul_assoc] using H
  rw [he,ht,Ideal.span_singleton_pow]
  infer_instance
end
end MaximalSeshadri.LocalCurve
end
end
section -- MOD 196: OAI.AlgebraicGeometry.Seshadri.LocalAlgebra.LocalBinaryPrime
section
namespace MaximalSeshadri.LocalCurve
noncomputable section
open IsLocalRing
theorem prime_principal_of_binary_maximal_of_not_mem {R : Type*} [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R]
    (a b : R) (hm : maximalIdeal R = Ideal.span {a,b})
    (p : Ideal R) [hp : p.IsPrime] (ha : a ∉ p) : p.IsPrincipal := by
  classical
  let J : Ideal R := Ideal.span {a}
  have hJm : J ≤ maximalIdeal R := by
    rw [hm]
    exact Ideal.span_mono (by simp)
  have hJ : J ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top hJm
  let : Nontrivial (R ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr hJ
  let q := Ideal.Quotient.mk J
  let : IsLocalRing (R ⧸ J) := IsLocalRing.of_surjective' q Ideal.Quotient.mk_surjective
  have hmQ : maximalIdeal (R ⧸ J) = Ideal.span {q b} := by
    rw [← map_maximalIdeal_of_surjective q Ideal.Quotient.mk_surjective,hm,Ideal.map_span]
    have hqa : q a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
    simp only [Set.image_insert_eq,Set.image_singleton,hqa,Ideal.span_insert_zero]
  let : IsPrincipalIdealRing (R ⧸ J) := principal_of_principal_maximal ⟨q b,hmQ⟩
  obtain ⟨c₀,hc₀⟩ := (inferInstance : (p.map q).IsPrincipal)
  change p.map q = Ideal.span {c₀} at hc₀
  have hc₀mem : c₀ ∈ p.map q := by rw [hc₀]; exact Ideal.subset_span (by simp)
  obtain ⟨c,hcp,hc⟩ := (Ideal.mem_map_iff_of_surjective q Ideal.Quotient.mk_surjective).mp hc₀mem
  have hp_le : p ≤ Ideal.span {c} ⊔ J • p := by
    intro z hz
    have hzq : q z ∈ Ideal.span {c₀} := by
      rw [← hc₀]
      exact Ideal.mem_map_of_mem q hz
    obtain ⟨w₀,hw₀⟩ := Ideal.mem_span_singleton.mp hzq
    obtain ⟨w,hw⟩ := Ideal.Quotient.mk_surjective w₀
    have hdiff : z-c*w ∈ J := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change q (z-c*w) = 0
      rw [map_sub,map_mul,hc,hw,hw₀,sub_self]
    obtain ⟨t,ht⟩ := Ideal.mem_span_singleton.mp hdiff
    have hat : a*t ∈ p := ht ▸ p.sub_mem hz (p.mul_mem_right w hcp)
    have htp : t ∈ p := (hp.mem_or_mem hat).resolve_left ha
    have hleft : c*w ∈ Ideal.span {c} := Ideal.mem_span_singleton.mpr ⟨w,rfl⟩
    have hright : a*t ∈ J • p := by
      exact Submodule.smul_mem_smul (Ideal.subset_span (by simp)) htp
    have H := Submodule.add_mem_sup hleft hright
    have he : c*w+a*t = z := by linear_combination -ht
    exact he ▸ H
  have hple : p ≤ Ideal.span {c} :=
    Submodule.le_of_le_smul_of_le_jacobson_bot
      (IsNoetherian.noetherian p) (by rw [jacobson_eq_maximalIdeal _ bot_ne_top]; exact hJm) hp_le
  exact ⟨c,le_antisymm hple (Ideal.span_le.mpr (by simpa using hcp))⟩
theorem prime_principal_of_binary_maximal {R : Type*} [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R]
    (a b : R) (hm : maximalIdeal R = Ideal.span {a,b})
    (p : Ideal R) [hp : p.IsPrime] (hne : p ≠ maximalIdeal R) : p.IsPrincipal := by
  by_cases ha : a ∈ p
  · have hb : b ∉ p := by
      intro hb
      apply hne
      apply le_antisymm (le_maximalIdeal hp.ne_top)
      rw [hm,Ideal.span_le,Set.insert_subset_iff,Set.singleton_subset_iff]
      exact ⟨ha,hb⟩
    exact prime_principal_of_binary_maximal_of_not_mem b a
      (hm.trans Ideal.span_pair_comm) p hb
  · exact prime_principal_of_binary_maximal_of_not_mem a b hm p ha
end
end MaximalSeshadri.LocalCurve
end
end
section -- MOD 197: OAI.AlgebraicGeometry.Seshadri.LocalAlgebra.SmoothCurvePrincipal
section
namespace MaximalSeshadri.LocalCurve
noncomputable section
open IsLocalRing MvPolynomial
open MaximalSeshadri.AlgebraicJets
local instance residueKernelIsPrime {Scalar CoordinateRing : Type}
    [Field Scalar] [CommRing CoordinateRing] [Algebra Scalar CoordinateRing]
    (residue : CoordinateRing →ₐ[Scalar] Scalar) : (RingHom.ker residue).IsPrime :=
  RingHom.ker_isPrime residue
theorem standard_smooth_binary_maximal {K S : Type} [Field K] [CommRing S] [Algebra K S]
    [Algebra.IsStandardSmoothOfRelativeDimension 2 K S] (ρ : S →ₐ[K] K) :
    ∃ a b : Localization.AtPrime (RingHom.ker ρ),
      maximalIdeal (Localization.AtPrime (RingHom.ker ρ)) = Ideal.span {a,b} := by
  obtain ⟨x,hx,he⟩ := exists_centered_etale_coordinates 2 ρ
  let φ := aeval (R := K) x
  let : Algebra (MvPolynomial (Fin 2) K) S := φ.toRingHom.toAlgebra
  let : IsScalarTower K (MvPolynomial (Fin 2) K) S :=
    IsScalarTower.of_algebraMap_eq' φ.comp_algebraMap.symm
  let : Algebra.Etale (MvPolynomial (Fin 2) K) S := he
  let : Algebra.IsStandardSmooth K S :=
    Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth 2 (R := K) (S := S)
  let q := RingHom.ker ρ
  have hp : q.under (MvPolynomial (Fin 2) K) = idealOfVars (Fin 2) K := by
    rw [idealOfVars_eq_ker_constantCoeff]
    have hc : ρ.toRingHom.comp φ.toRingHom = constantCoeff := by
      apply ringHom_ext
      · intro c; simp [φ]
      · intro i; simpa [φ] using hx i
    change RingHom.ker (ρ.toRingHom.comp φ.toRingHom) = _
    rw [hc]
  have H := unramified_map_under_local (R := MvPolynomial (Fin 2) K) q
  rw [hp,IsLocalization.AtPrime.map_eq_maximalIdeal q (Localization.AtPrime q),
    Ideal.map_span,← Set.range_comp] at H
  have hr : Set.range ((algebraMap (MvPolynomial (Fin 2) K) (Localization.AtPrime q)) ∘ X) =
      {algebraMap (MvPolynomial (Fin 2) K) (Localization.AtPrime q) (X 0),
       algebraMap (MvPolynomial (Fin 2) K) (Localization.AtPrime q) (X 1)} := by
    ext z
    constructor
    · rintro ⟨i,rfl⟩
      fin_cases i <;> simp
    · intro hz
      rcases hz with h | h
      · exact ⟨0,h.symm⟩
      · exact ⟨1,(Set.mem_singleton_iff.mp h).symm⟩
  rw [hr] at H
  exact ⟨_,_,H.symm⟩
theorem spread_principal_prime {S : Type*} [CommRing S] [IsNoetherianRing S]
    (I q : Ideal S) [I.IsPrime] [q.IsPrime]
    (hI : (I.map (algebraMap S (Localization.AtPrime q))).IsPrincipal) :
    ∃ c : S, c ∈ I ∧ ∃ s : S, s ∉ q ∧
      I.map (algebraMap S (Localization.Away s)) =
      Ideal.span {algebraMap S (Localization.Away s) c} := by
  obtain ⟨u,hu⟩ := hI
  have hum : u ∈ I.map (algebraMap S (Localization.AtPrime q)) := by
    rw [hu]; exact Ideal.subset_span (by simp)
  obtain ⟨⟨c,d⟩,hcd⟩ := (IsLocalization.mem_map_algebraMap_iff q.primeCompl
    (Localization.AtPrime q)).mp hum
  have he : I.map (algebraMap S (Localization.AtPrime q)) =
      (Ideal.span {c.val}).map (algebraMap S (Localization.AtPrime q)) := by
    rw [hu,Ideal.map_span,Set.image_singleton,← hcd,
      Ideal.span_singleton_mul_right_unit (IsLocalization.map_units (Localization.AtPrime q) d)]
  obtain ⟨s,hs,hseq⟩ := exists_away_map_eq_of_le I (Ideal.span {c.val}) q
    (Ideal.fg_of_isNoetherianRing I) (Ideal.span_le.mpr (by simp)) he
  exact ⟨c.val,c.property,s,hs,by simpa only [Ideal.map_span,Set.image_singleton] using hseq⟩
theorem standard_smooth_prime_principal_neighborhood {K S : Type} [Field K] [CommRing S]
    [Algebra K S] [Algebra.IsStandardSmoothOfRelativeDimension 2 K S]
    (ρ : S →ₐ[K] K) (I : Ideal S) [hI : I.IsPrime]
    (hle : I ≤ RingHom.ker ρ) (hne : I ≠ RingHom.ker ρ) :
    ∃ c : S, c ∈ I ∧ ∃ s : S, ρ s ≠ 0 ∧
      I.map (algebraMap S (Localization.Away s)) =
      Ideal.span {algebraMap S (Localization.Away s) c} := by
  let : Algebra.IsStandardSmooth K S :=
    Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth 2 (R := K) (S := S)
  let : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing K S
  let q := RingHom.ker ρ
  have hdis : Disjoint (q.primeCompl : Set S) I :=
    Set.disjoint_left.mpr (fun _ hq hi => hq (hle hi))
  let : (I.map (algebraMap S (Localization.AtPrime q))).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint q.primeCompl (Localization.AtPrime q) I hI hdis
  obtain ⟨a,b,hm⟩ := standard_smooth_binary_maximal ρ
  have hneq : I.map (algebraMap S (Localization.AtPrime q)) ≠ maximalIdeal (Localization.AtPrime q) := by
    intro H
    apply hne
    have HH := congrArg (Ideal.comap (algebraMap S (Localization.AtPrime q))) H
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal q (Localization.AtPrime q)] at HH
    change (I.map _).under S = (q.map _).under S at HH
    rw [IsLocalization.under_map_of_isPrime_disjoint q.primeCompl (Localization.AtPrime q) hI hdis,
      IsLocalization.under_map_of_isPrime_disjoint q.primeCompl (Localization.AtPrime q)
        (inferInstance : q.IsPrime) (Set.disjoint_left.mpr (fun _ hx hy => hx hy))] at HH
    exact HH
  have hp := prime_principal_of_binary_maximal a b hm
    (I.map (algebraMap S (Localization.AtPrime q))) hneq
  obtain ⟨c,hc,s,hs,he⟩ := spread_principal_prime I q hp
  exact ⟨c,hc,s,hs,he⟩
end
end MaximalSeshadri.LocalCurve
end
end
end OAI_H

theorem OMA.solution : OMA.R_wp_nagata_biran_conjecture_R2.H3 := by
  intro K S _ _ _ _ ρ I _ hle hne
  exact OAI_H.MaximalSeshadri.LocalCurve.standard_smooth_prime_principal_neighborhood ρ I hle hne
