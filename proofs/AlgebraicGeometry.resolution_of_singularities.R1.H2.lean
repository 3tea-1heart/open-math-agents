import OMAReductions.R_AlgebraicGeometry_resolution_of_singularities_R1
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.Smooth.Basic
/-! Apache-2.0; adapted from OpenAI openai/math (commit 0364b3e0); see AlgebraicGeometry.resolution_of_singularities.R1.
-- Credit: @laurilehtinen
-/



-- === MODULE OAI.RingTheory.CommonField.RationalExtension ===
section

section

noncomputable section

universe u

namespace OAI.RingTheory.CommonField

structure RationalExtension
    (k K J Ω : Type u) [Field k] [Field K] [Algebra k K] [Field Ω] [Algebra k Ω]
    [Fintype J] where
  
  ι : K →ₐ[k] Ω
  
  t : J → Ω
  eval_injective : Function.Injective (MvPolynomial.aevalTower ι t)
  eval_fraction (x : Ω) : ∃ p q, x = MvPolynomial.aevalTower ι t p / MvPolynomial.aevalTower ι t q

namespace RationalExtension

variable {k K J Ω : Type u} [Field k] [Field K] [Algebra k K] [Field Ω] [Algebra k Ω]
  [Fintype J] (β : RationalExtension k K J Ω)

open MvPolynomial

def term (d : J → ℕ) (c : K) : Ω := β.ι c * ∏ j, β.t j ^ d j

theorem exists_extension (k K J : Type u) [Field k] [Field K] [Algebra k K] [Fintype J] :
    ∃ (Ω : Type u) (_ : Field Ω) (_ : Algebra k Ω), Nonempty (RationalExtension k K J Ω) := by
  refine ⟨FractionRing (MvPolynomial J K), inferInstance, inferInstance, ?_⟩
  let f := IsScalarTower.toAlgHom k (MvPolynomial J K) (FractionRing (MvPolynomial J K))
  let ι := f.comp (IsScalarTower.toAlgHom k K (MvPolynomial J K))
  let t (j : J) := f (X j)
  have h : aevalTower ι t = f := by
    apply AlgHom.ext
    intro p
    induction p using MvPolynomial.induction_on with
    | C => rw [aevalTower_C]; rfl
    | add _ _ hx hy => rw [map_add, map_add, hx, hy]
    | mul_X _ _ hx => rw [map_mul, map_mul, hx, aevalTower_X]
  refine ⟨ι, t, ?_, ?_⟩
  · rw [h]
    exact IsFractionRing.injective _ _
  · intro x
    rw [h]
    obtain ⟨p, q, -, hx⟩ := IsFractionRing.div_surjective (MvPolynomial J K) x
    exact ⟨p, q, hx.symm⟩

theorem isFractionRing (B : Subalgebra k Ω)
    (hB : ∀ L : IntermediateField k Ω, B ≤ L.toSubalgebra →
      (∀ x, β.ι x ∈ L) ∧ (∀ j, β.t j ∈ L)) :
    IsFractionRing B Ω := by
  apply IsFractionRing.of_field
  intro x
  have hx : x ∈ IntermediateField.adjoin k (B : Set Ω) := by
    obtain ⟨hK, ht⟩ := hB _ (IntermediateField.subset_adjoin k (B : Set Ω))
    have hev (p) : aevalTower β.ι β.t p ∈ IntermediateField.adjoin k (B : Set Ω) :=
      eval₂_mem (f := β.ι.toRingHom) (fun _ _ ↦ hK _) ht
    obtain ⟨p, q, rfl⟩ := β.eval_fraction x
    exact div_mem (hev p) (hev q)
  rw [IntermediateField.mem_adjoin_iff_div, Algebra.adjoin_eq] at hx
  obtain ⟨a, ha, b, hb, h⟩ := hx
  exact ⟨⟨a, ha⟩, ⟨b, hb⟩, h⟩

section Monomials

theorem t_ne_zero (j : J) : β.t j ≠ 0 := by
  rw [← aevalTower_X β.ι β.t j]
  exact (map_ne_zero_iff _ β.eval_injective).mpr (X_ne_zero j)

theorem term_zero_degree (c : K) : β.term 0 c = β.ι c := by
  simp [term]

theorem term_zero (d : J → ℕ) : β.term d 0 = 0 := by
  simp [term]

theorem term_single [DecidableEq J] (j : J) (n : ℕ) (c : K) :
    β.term (Pi.single j n) c = β.ι c * β.t j ^ n := by
  unfold term
  rw [Finset.prod_eq_single j]
  · rw [Pi.single_eq_same]
  · intro i _ h; rw [Pi.single_eq_of_ne h, pow_zero]
  · exact fun h ↦ (h (Finset.mem_univ _)).elim

theorem term_mul_term (d e : J → ℕ) (c c' : K) :
    β.term d c * β.term e c' = β.term (d + e) (c * c') := by
  unfold term
  rw [mul_mul_mul_comm, map_mul, ← Finset.prod_mul_distrib]
  simp_rw [Pi.add_apply, pow_add]

def termLinear (d : J → ℕ) : K →ₗ[k] Ω where
  toFun := β.term d
  map_add' _ _ := by rw [term, term, term, map_add, add_mul]
  map_smul' _ _ := by rw [term, term, map_smul, smul_mul_assoc]; rfl

def coeff (d : J → ℕ) : Ω →ₗ[k] K :=
  ((lcoeff K (Finsupp.equivFunOnFinite.symm d)).restrictScalars k).comp
    (aevalTower β.ι β.t).toLinearMap.leftInverse

theorem coeff_eval (d : J → ℕ) (p : MvPolynomial J K) :
    β.coeff d (aevalTower β.ι β.t p) =
      p.coeff (Finsupp.equivFunOnFinite.symm d) := by
  change ((aevalTower β.ι β.t).toLinearMap.leftInverse
    ((aevalTower β.ι β.t).toLinearMap p)).coeff _ = _
  rw [LinearMap.leftInverse_apply_of_inj]
  exact LinearMap.ker_eq_bot.mpr β.eval_injective

theorem coeff_term (d e : J → ℕ) [Decidable (d = e)] (c : K) :
    β.coeff d (β.term e c) = if d = e then c else 0 := by
  classical
  have h : aevalTower β.ι β.t (monomial (Finsupp.equivFunOnFinite.symm e) c) = β.term e c := by
    change eval₂ _ _ _ = _
    rw [eval₂_monomial, Finsupp.prod_pow]
    rfl
  rw [← h, coeff_eval, coeff_monomial]
  exact if_congr ((Equiv.apply_eq_iff_eq _).trans eq_comm) rfl rfl

theorem coeff_term_self (d : J → ℕ) (c : K) : β.coeff d (β.term d c) = c := by
  classical
  rw [coeff_term, if_pos rfl]

theorem term_eq_zero (d : J → ℕ) (c : K) : β.term d c = 0 ↔ c = 0 :=
  ⟨fun h ↦ by rw [← β.coeff_term_self d c, h, map_zero], by rintro rfl; exact β.term_zero d⟩

end Monomials

section Grading

def homogeneousPart (B : Subalgebra k Ω) (d : J → ℕ) : Submodule k Ω :=
  B.toSubmodule ⊓ (β.termLinear d).range

theorem mem_homogeneousPart {B : Subalgebra k Ω} {d : J → ℕ} {x : Ω} :
    x ∈ β.homogeneousPart B d ↔ x ∈ B ∧ ∃ c, β.term d c = x := Iff.rfl

theorem one_mem_homogeneousPart (B : Subalgebra k Ω) : (1 : Ω) ∈ β.homogeneousPart B 0 :=
  β.mem_homogeneousPart.mpr ⟨B.one_mem, 1, by rw [term_zero_degree, map_one]⟩

theorem homogeneousPart_mul_le (B : Subalgebra k Ω) (d e : J → ℕ) :
    β.homogeneousPart B d * β.homogeneousPart B e ≤ β.homogeneousPart B (d + e) := by
  rw [Submodule.mul_le]
  simp only [mem_homogeneousPart]
  rintro _ ⟨hx, c, rfl⟩ _ ⟨hy, c', rfl⟩
  exact ⟨B.mul_mem hx hy, _, (β.term_mul_term d e c c').symm⟩

theorem iSupIndep_homogeneousPart (B : Subalgebra k Ω) : iSupIndep (β.homogeneousPart B) := by
  classical
  intro d
  have h : (⨆ e, ⨆ (_ : e ≠ d), β.homogeneousPart B e) ≤ LinearMap.ker (β.coeff d) := by
    refine iSup_le fun e ↦ iSup_le fun h x hx ↦ ?_
    obtain ⟨-, c, rfl⟩ := β.mem_homogeneousPart.mp hx
    rw [LinearMap.mem_ker, coeff_term, if_neg (Ne.symm h)]
  rw [Submodule.disjoint_def]
  intro x hx hx'
  obtain ⟨-, c, rfl⟩ := β.mem_homogeneousPart.mp hx
  have hc := h hx'
  rw [LinearMap.mem_ker, coeff_term_self] at hc
  rw [hc, term_zero]

omit [Fintype J] in
private theorem adjoin_le_sum {s : Set Ω} (P : (J → ℕ) → Submodule k Ω) (h1 : 1 ∈ P 0)
    (hm : ∀ d e, P d * P e ≤ P (d + e)) (hs : ∀ x ∈ s, ∃ d, x ∈ P d) :
    (Algebra.adjoin k s).toSubmodule ≤ ⨆ d, P d := by
  let M := ⨆ d, P d
  have hone : (1 : Ω) ∈ M := le_iSup P 0 h1
  have hmul : M * M ≤ M := by
    rw [show M = ⨆ d, P d from rfl, Submodule.iSup_mul]
    refine iSup_le fun d ↦ ?_
    rw [Submodule.mul_iSup]
    exact iSup_le fun e ↦ (hm d e).trans (le_iSup P _)
  change Algebra.adjoin k s ≤ M.toSubalgebra hone (fun x y hx hy ↦
    Submodule.mul_le.mp hmul x hx y hy)
  apply Algebra.adjoin_le
  intro x hx
  obtain ⟨d, hd⟩ := hs x hx
  exact le_iSup P d hd

theorem iSup_homogeneousPart_adjoin {s : Set Ω} (hs : ∀ x ∈ s, ∃ d c, β.term d c = x) :
    (⨆ d, β.homogeneousPart (Algebra.adjoin k s) d) = (Algebra.adjoin k s).toSubmodule := by
  apply le_antisymm (iSup_le fun _ ↦ inf_le_left)
  apply adjoin_le_sum _ (β.one_mem_homogeneousPart _) (β.homogeneousPart_mul_le _)
  intro x hx
  obtain ⟨d, hd⟩ := hs x hx
  exact ⟨d, β.mem_homogeneousPart.mpr ⟨Algebra.subset_adjoin hx, hd⟩⟩

theorem coeff_mem_adjoin {s : Set Ω} (M : (J → ℕ) → Submodule k K) (h1 : 1 ∈ M 0)
    (hm : ∀ d e, M d * M e ≤ M (d + e))
    (hs : ∀ x ∈ s, ∃ d c, c ∈ M d ∧ β.term d c = x)
    {d : J → ℕ} {c : K} (hx : β.term d c ∈ Algebra.adjoin k s) : c ∈ M d := by
  let P e := (M e).map (β.termLinear e)
  have mem (e) (x) : x ∈ P e ↔ ∃ c ∈ M e, β.term e c = x := Iff.rfl
  have hsum : (Algebra.adjoin k s).toSubmodule ≤ ⨆ e, P e := by
    apply adjoin_le_sum
    · exact (mem ..).mpr ⟨1, h1, by rw [term_zero_degree, map_one]⟩
    · intro e f
      rw [Submodule.mul_le]
      simp only [mem]
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      exact ⟨a * b, Submodule.mul_le.mp (hm e f) a ha b hb, (β.term_mul_term e f a b).symm⟩
    · simpa only [mem] using hs
  have hcoeff : (⨆ e, P e) ≤ (M d).comap (β.coeff d) := by
    refine iSup_le fun e y hy ↦ ?_
    obtain ⟨b, hb, rfl⟩ := (mem ..).mp hy
    classical
    rw [Submodule.mem_comap, coeff_term]
    split
    · subst e; exact hb
    · exact Submodule.zero_mem _
  rw [← β.coeff_term_self d c]
  exact hcoeff (hsum hx)

end Grading

section PolynomialRing

variable (R : Subalgebra k K) (g : J → K)

def scaledEval : MvPolynomial J R →ₐ[k] Ω :=
  aevalTower (β.ι.comp R.val) (fun j ↦ β.ι (g j) * β.t j)

theorem scaledEval_C (x : R) : β.scaledEval R g (C x) = β.ι x := aevalTower_C ..

theorem scaledEval_X (j : J) :
    β.scaledEval R g (X j) = β.ι (g j) * β.t j := aevalTower_X ..

theorem scaledEval_monomial (d : J →₀ ℕ) (a : R) :
    β.scaledEval R g (monomial d a) = β.term d (a * ∏ j, g j ^ d j) := by
  change eval₂ _ _ _ = _
  rw [eval₂_monomial, Finsupp.prod_pow, term, map_mul, map_prod, mul_assoc (β.ι _),
    ← Finset.prod_mul_distrib]
  simp_rw [map_pow, mul_pow]
  rfl

theorem coeff_scaledEval (d : J →₀ ℕ) (p : MvPolynomial J R) :
    β.coeff d (β.scaledEval R g p) = p.coeff d * (∏ j, g j ^ d j : K) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial e a =>
    rw [scaledEval_monomial, coeff_term, coeff_monomial]
    by_cases h : e = d
    · subst e; rw [if_pos rfl, if_pos rfl]
    · rw [if_neg (fun h' ↦ h (DFunLike.coe_injective h'.symm)), if_neg h]
      exact (zero_mul _).symm
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, ← add_mul, MvPolynomial.coeff_add, Subalgebra.coe_add]

theorem scaledEval_injective (hg : ∀ j, g j ≠ 0) : Function.Injective (β.scaledEval R g) := by
  intro p q h
  apply MvPolynomial.ext
  intro d
  have hd := congrArg (β.coeff d) h
  rw [coeff_scaledEval, coeff_scaledEval] at hd
  exact Subtype.ext (mul_right_cancel₀
    (Finset.prod_ne_zero_iff.mpr (fun j _ ↦ pow_ne_zero _ (hg j))) hd)

def scaledPolynomialRing : Subalgebra k Ω := (β.scaledEval R g).range

theorem map_le_scaledPolynomialRing : R.map β.ι ≤ β.scaledPolynomialRing R g := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨_, β.scaledEval_C R g ⟨x, hx⟩⟩

theorem var_mem_scaledPolynomialRing (j : J) : β.ι (g j) * β.t j ∈ β.scaledPolynomialRing R g :=
  ⟨_, β.scaledEval_X R g j⟩

variable {R g}

theorem scaledPolynomialRing_le {S : Subalgebra k Ω} (h : R.map β.ι ≤ S)
    (ht : ∀ j, β.ι (g j) * β.t j ∈ S) : β.scaledPolynomialRing R g ≤ S := by
  rintro _ ⟨p, rfl⟩
  exact eval₂_mem (f := (β.ι.comp R.val).toRingHom) (p := p)
    (fun _ _ ↦ h ⟨_, (p.coeff _).property, rfl⟩) ht

variable (R)

def scaledPolynomialRingEquiv (hg : ∀ j, g j ≠ 0) : MvPolynomial J R ≃ₐ[k] β.scaledPolynomialRing R g :=
  AlgEquiv.ofInjective _ (β.scaledEval_injective R g hg)

theorem coe_scaledPolynomialRingEquiv_apply (hg : ∀ j, g j ≠ 0) (p : MvPolynomial J R) :
    (β.scaledPolynomialRingEquiv R hg p : Ω) = β.scaledEval R g p := rfl

theorem formallySmooth_scaledPolynomialRing [Algebra.FormallySmooth k R] (hg : ∀ j, g j ≠ 0) :
    Algebra.FormallySmooth k (β.scaledPolynomialRing R g) := by
  have : Algebra.FormallySmooth k (MvPolynomial J R) := .comp k R _
  exact .of_equiv (β.scaledPolynomialRingEquiv R hg)

theorem exists_retract_scaledPolynomialRing (hg : ∀ j, g j ≠ 0) :
    ∃ φ : β.scaledPolynomialRing R g →ₐ[k] R,
      (∀ (x : R) (hx : β.ι x ∈ β.scaledPolynomialRing R g), φ ⟨_, hx⟩ = x) ∧
      ∀ j, φ ⟨_, β.var_mem_scaledPolynomialRing R g j⟩ = 1 := by
  let e := β.scaledPolynomialRingEquiv R hg
  let v := aevalTower (AlgHom.id k R) (fun _ : J ↦ 1)
  refine ⟨v.comp e.symm.toAlgHom, ?_, ?_⟩
  · intro x hx
    have h : e (C x) = ⟨_, hx⟩ := Subtype.ext (β.scaledEval_C R g x)
    rw [← h]
    change v (e.symm _) = _
    rw [e.symm_apply_apply]
    exact aevalTower_C ..
  · intro j
    have h : e (X j) = ⟨_, β.var_mem_scaledPolynomialRing R g j⟩ := Subtype.ext (β.scaledEval_X R g j)
    rw [← h]
    change v (e.symm _) = _
    rw [e.symm_apply_apply]
    exact aevalTower_X ..

end PolynomialRing

end RationalExtension

section VariableMultiple

variable {k K J Ω : Type u} [Field k] [Field K] [Algebra k K] [Field Ω] [Algebra k Ω]
  [Fintype J]

def variableMultiple (β : RationalExtension k K J Ω) (U : Submodule k K) (j : J) : Submodule k Ω :=
  U.map β.ι.toLinearMap * (k ∙ β.t j)

variable {β : RationalExtension k K J Ω} {U : Submodule k K} {j : J}

theorem mem_variableMultiple {x : Ω} :
    x ∈ variableMultiple β U j ↔ ∃ c ∈ U, β.ι c * β.t j = x := by
  rw [variableMultiple, Submodule.mem_mul_span_singleton]
  constructor
  · rintro ⟨_, ⟨c, hc, rfl⟩, hx⟩
    exact ⟨c, hc, hx⟩
  · rintro ⟨c, hc, hx⟩
    exact ⟨_, ⟨c, hc, rfl⟩, hx⟩

theorem mul_mem_variableMultiple {c : K} (h : c ∈ U) : β.ι c * β.t j ∈ variableMultiple β U j :=
  mem_variableMultiple.mpr ⟨c, h, rfl⟩

theorem variableMultiple_le {V : Submodule k Ω} :
    variableMultiple β U j ≤ V ↔ ∀ c ∈ U, β.ι c * β.t j ∈ V := by
  constructor
  · exact fun h _ hc ↦ h (mul_mem_variableMultiple hc)
  · intro h x hx
    obtain ⟨_, hc, rfl⟩ := mem_variableMultiple.mp hx
    exact h _ hc

end VariableMultiple

variable {k K J Ω : Type u} [Field k] [Field K] [Algebra k K] [Field Ω] [Algebra k Ω]

private theorem contraction {R : Subalgebra k K} [IsFractionRing R K]
    (ι : K →ₐ[k] Ω) {S : Subalgebra k Ω}
    (f : R →ₐ[k] S) (hf : ∀ x, (f x : Ω) = ι x)
    (φ : S →ₐ[k] R) (hφ : Function.LeftInverse φ f) :
    S.comap ι = R := by
  apply le_antisymm
  · intro x hx
    let y : S := ⟨ι x, hx⟩
    obtain ⟨⟨a, b⟩, he⟩ := IsLocalization.surj (nonZeroDivisors R) x
    change x * (b.val : K) = a at he
    have hb : (b.val : K) ≠ 0 := fun h ↦
      (mem_nonZeroDivisors_iff_ne_zero.mp b.property) (Subtype.ext h)
    have hy : y * f b.val = f a := by
      apply Subtype.ext
      change ι x * (f b.val : Ω) = _
      rw [hf, hf, ← map_mul, he]
    have h := congrArg φ hy
    rw [map_mul, hφ, hφ] at h
    have eq : (φ y : K) = x :=
      mul_right_cancel₀ hb ((congrArg (fun z : R ↦ (z : K)) h).trans he.symm)
    exact eq ▸ (φ y).property
  · intro x hx
    change ι (⟨x, hx⟩ : R) ∈ S
    exact hf ⟨x, hx⟩ ▸ (f ⟨x, hx⟩).property

theorem RationalExtension.exists_localizationOf_scaledPolynomialRing [Fintype J]
    (β : RationalExtension k K J Ω) (R : Subalgebra k K) [IsLocalRing R] [IsFractionRing R K]
    {g : J → K} (hg : ∀ j, g j ≠ 0) :
    ∃ (S : Subalgebra k Ω) (_ : IsLocalRing S),
      LocalizationOf (β.scaledPolynomialRing R g) S ∧ S.comap β.ι = R ∧
        (∀ j, UnitIn S (β.ι (g j) * β.t j)) ∧
        ∃ (f : R →ₐ[k] S) (φ : S →ₐ[k] R),
          (∀ x, (f x : Ω) = β.ι x) ∧ IsLocalHom φ ∧ Function.LeftInverse φ f := by
  obtain ⟨v, hv, ht⟩ := β.exists_retract_scaledPolynomialRing R hg
  obtain ⟨S, hS, hl, φ, hφ, he⟩ := exists_localizationOf_extension v
  let f₀ : R →ₐ[k] β.scaledPolynomialRing R g :=
    (β.ι.comp R.val).codRestrict _ (fun x ↦ β.map_le_scaledPolynomialRing R g ⟨_, x.property, rfl⟩)
  let f := (Subalgebra.inclusion hl.le).comp f₀
  have hf : Function.LeftInverse φ f := fun x ↦ (he (f₀ x)).trans (hv x (f₀ x).property)
  refine ⟨S, hS, hl, contraction β.ι f (fun _ ↦ rfl) φ hf, ?_, f, φ, fun _ ↦ rfl, hφ, hf⟩
  intro j
  have hu : IsUnit (Subalgebra.inclusion hl.le ⟨_, β.var_mem_scaledPolynomialRing R g j⟩) := by
    rw [← isUnit_map_iff φ, he, ht]
    exact isUnit_one
  exact UnitIn.coe_iff.mpr hu

end OAI.RingTheory.CommonField
end


-- === MODULE OAI.AlgebraicGeometry.Resolution.Atlas.CoxSystem ===
section

open OAI.RingTheory.CommonField

section

universe u

namespace OAI.AlgebraicGeometry.Resolution.Atlas

open Graded

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {ι J : Type u} [Fintype J]

structure CoxSystem (A : ι → Subalgebra k K) (a : ι → Submodule k K)
    (M : ι → J → Submodule k K) (δ : ι → J) : Prop where
  ne_zero (i j) : M i j ≠ 0
  stable (i j) : Stable (A i) (M i j)
  finitelyGenerated (i j) : FinitelyGenerated (A i) (M i j)
  compatible (j) : Compatible A (fun i ↦ M i j)
  prod_le (i) : (∏ j, M i j) ≤ a i
  prod_unit (i) (R : Subalgebra k K) [IsLocalRing R] :
    A i ≤ R → UnitSpan R (a i) → UnitSpan R (∏ j, M i j)
  diagonal (i) : M i (δ i) = (A i).toSubmodule
  one_mem (i l) : 1 ∈ M l (δ i)
  generates_chart (i) : A i ≤ Algebra.adjoin k {x | ∀ l, x ∈ M l (δ i)}

variable {L : Type u} [Field L] [Algebra k L]

structure CoxEnvelope (A : ι → Subalgebra k K) (a : ι → Submodule k K)
    (M : ι → J → Submodule k K) (δ : ι → J)
    (β : RationalExtension k K J L) (B : Subalgebra k L) (b : Submodule k L) : Prop where
  le_of_contains_chart (i) (S : Subalgebra k L) :
    (A i).map β.ι ≤ S → (∀ j, variableMultiple β (M i j) j ≤ S.toSubmodule) → B ≤ S
  var_mem (i) : β.t (δ i) ∈ B
  restrict_chart (i) (S : Subalgebra k L) : B ≤ S → (β.t (δ i))⁻¹ ∈ S →
    (A i).map β.ι ≤ S ∧ (∀ j, variableMultiple β (M i j) j ≤ S.toSubmodule) ∧
    extendSpan S b = extendSpan S ((a i).map β.ι.toLinearMap)
  coeff_mem (i d c) : β.term d c ∈ B → c ∈ extendSpan (A i) (∏ j, M i j ^ (d j))
  finiteType : Algebra.FiniteType k B
  fractionRing : IsFractionRing B L
  grading : IsGrading B (β.homogeneousPart B)
  isHomogeneous : FiniteHomogeneousSpan B (β.homogeneousPart B) b
  ne_zero : b ≠ 0
  smooth : SmoothOff B b

structure CoxCenter (A : ι → Subalgebra k K) (a : ι → Submodule k K)
    (M : ι → J → Submodule k K)
    (β : RationalExtension k K J L) (B : Subalgebra k L) (H : Submodule k L)
    (I : ι → Submodule k K) : Prop where
  mark : IsMarking A I
  le_marking (i) : I i ≤ a i
  prod_dvd (i) : (∏ j, M i j) ∣ I i
  extension_eq (i) (S : Subalgebra k L) :
    (A i).map β.ι ≤ S → B ≤ S → (∀ j, UnitSpan S (variableMultiple β (M i j) j)) →
      ∃ n : ℕ, extendSpan S ((I i).map β.ι.toLinearMap) =
        extendSpan S (((∏ j, M i j).map β.ι.toLinearMap) ^ n * H)

end OAI.AlgebraicGeometry.Resolution.Atlas
end


-- === MODULE OAI.RingTheory.CommonField.Map ===
section

section

namespace OAI.RingTheory.CommonField

variable {k K L : Type*} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]
  {A : Subalgebra k K} {B : Subalgebra k L} {M N : Submodule k K} {f : K →ₐ[k] L} {x y : K}

lemma mem_imageSubmodule (f : K →ₐ[k] L) (hx : x ∈ M) : f x ∈ M.map f.toLinearMap :=
  Submodule.mem_map.mpr ⟨x, hx, rfl⟩

lemma map_prodSubmodule {ι : Type*} (f : K →ₐ[k] L) (u : Finset ι) (F : ι → Submodule k K) :
    (∏ i ∈ u, F i).map f.toLinearMap = ∏ i ∈ u, (F i).map f.toLinearMap :=
  map_prod (Submodule.mapHom f) F u

lemma map_extendSpan (f : K →ₐ[k] L) (A : Subalgebra k K) (M : Submodule k K) :
    (extendSpan A M).map f.toLinearMap = extendSpan (A.map f) (M.map f.toLinearMap) := by
  rw [extendSpan, extendSpan, Subalgebra.map_toSubmodule, Submodule.map_mul]

lemma map_ringSpan (f : K →ₐ[k] L) (A : Subalgebra k K) (s : Set K) :
    (ringSpan A s).map f.toLinearMap = ringSpan (A.map f) (f '' s) := by
  rw [ringSpan, ringSpan, map_extendSpan, Submodule.map_span, AlgHom.coe_toLinearMap]

lemma map_principalSpan (f : K →ₐ[k] L) (A : Subalgebra k K) (x : K) :
    (principalSpan A x).map f.toLinearMap = principalSpan (A.map f) (f x) := by
  rw [principalSpan, principalSpan, map_ringSpan, Set.image_singleton]

lemma Stable.map (h : Stable A M) (f : K →ₐ[k] L) :
    Stable (A.map f) (M.map f.toLinearMap) := by
  rw [Stable, ← map_extendSpan, h.eq]

lemma UnitSpan.map (h : UnitSpan A M) (f : K →ₐ[k] L) :
    UnitSpan (A.map f) (M.map f.toLinearMap) := by
  rw [UnitSpan, ← map_extendSpan, h.eq, Subalgebra.map_toSubmodule]

lemma Principal.map (h : Principal A M) (f : K →ₐ[k] L) :
    Principal (A.map f) (M.map f.toLinearMap) := by
  obtain ⟨x, hx⟩ := h
  exact ⟨f x, by rw [← map_extendSpan, hx, map_principalSpan]⟩

lemma FinitelyGenerated.map (h : FinitelyGenerated A M) (f : K →ₐ[k] L) :
    FinitelyGenerated (A.map f) (M.map f.toLinearMap) := by
  obtain ⟨s, hs, hs'⟩ := h
  exact ⟨f '' s, hs.image _, by rw [← map_extendSpan, hs', map_ringSpan]⟩

lemma map_ne_zeroSubmodule : M.map f.toLinearMap ≠ 0 ↔ M ≠ 0 := by
  rw [Ne, Ne, show (0 : Submodule k L) = Submodule.map f.toLinearMap 0
      from (Submodule.map_bot _).symm,
    (Submodule.map_injective_of_injective (f := f.toLinearMap) f.injective).eq_iff]

lemma extendSpan_map_extendSpan (h : A.map f ≤ B) (M : Submodule k K) :
    extendSpan B ((extendSpan A M).map f.toLinearMap) = extendSpan B (M.map f.toLinearMap) := by
  rw [map_extendSpan, extendSpan_trans h]

lemma map_mem_extendSpan (h : A.map f ≤ B) (hx : x ∈ extendSpan A M) :
    f x ∈ extendSpan B (M.map f.toLinearMap) := by
  rw [← extendSpan_map_extendSpan h]
  exact mem_extendSpan _ (mem_imageSubmodule f hx)

lemma extendSpan_map_le (h : A.map f ≤ B) (h' : extendSpan A M ≤ extendSpan A N) :
    extendSpan B (M.map f.toLinearMap) ≤ extendSpan B (N.map f.toLinearMap) := by
  rw [← extendSpan_map_extendSpan h M, ← extendSpan_map_extendSpan h N]
  exact extendSpan_mono B (Submodule.map_mono h')

lemma extendSpan_map_eq (h : A.map f ≤ B) (h' : extendSpan A M = extendSpan A N) :
    extendSpan B (M.map f.toLinearMap) = extendSpan B (N.map f.toLinearMap) := by
  rw [← extendSpan_map_extendSpan h, h', extendSpan_map_extendSpan h]

lemma extendSpan_map_eq_principalSpan (h : A.map f ≤ B) (h' : extendSpan A M = principalSpan A x) :
    extendSpan B (M.map f.toLinearMap) = principalSpan B (f x) := by
  rw [← extendSpan_map_extendSpan h, h', map_principalSpan, extendSpan_principalSpan h]

lemma extendSpan_map_eq_ringSpan {s : Set K} (h : A.map f ≤ B)
    (h' : extendSpan A M = ringSpan A s) :
    extendSpan B (M.map f.toLinearMap) = ringSpan B (f '' s) := by
  rw [← extendSpan_map_extendSpan h, h', map_ringSpan, extendSpan_ringSpan h]

lemma map_le_preimageSubmodule :
    M.map f.toLinearMap ≤ B.toSubmodule ↔ M ≤ (B.comap f).toSubmodule :=
  Submodule.map_le_iff_le_comap

lemma map_le_toSubmodule (h : A.map f ≤ B) (h' : M ≤ A.toSubmodule) :
    M.map f.toLinearMap ≤ B.toSubmodule :=
  map_le_preimageSubmodule.mpr fun _ hx => (Subalgebra.map_le.mp h) (h' hx)

lemma map_mem_principalSpan_iff :
    f x ∈ principalSpan B (f y) ↔ x ∈ principalSpan (B.comap f) y := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp [principalSpan_zero]
  · rw [mem_principalSpan_iff_div_mem ((map_ne_zero f).mpr hy), mem_principalSpan_iff_div_mem hy,
      Subalgebra.mem_comap, map_div₀]

lemma Principal.map_mem_extendSpan_iff (h : Principal (B.comap f) M) :
    f x ∈ extendSpan B (M.map f.toLinearMap) ↔ x ∈ extendSpan (B.comap f) M := by
  obtain ⟨y, hy⟩ := h
  rw [hy, extendSpan_map_eq_principalSpan (Subalgebra.map_le.mpr le_rfl) hy, map_mem_principalSpan_iff]

lemma Principal.extendSpan_map_le_iff (h : Principal (B.comap f) M) :
    extendSpan B (N.map f.toLinearMap) ≤ extendSpan B (M.map f.toLinearMap) ↔
      extendSpan (B.comap f) N ≤ extendSpan (B.comap f) M := by
  constructor
  · intro hle x hx
    exact h.map_mem_extendSpan_iff.mp (hle (map_mem_extendSpan (Subalgebra.map_le.mpr le_rfl) hx))
  · exact extendSpan_map_le (Subalgebra.map_le.mpr le_rfl)

lemma extendSpan_comap_eq_principalSpan_of_mem (hx : x ∈ M) :
    extendSpan (B.comap f) M = principalSpan (B.comap f) x ↔
      extendSpan B (M.map f.toLinearMap) = principalSpan B (f x) := by
  constructor
  · exact extendSpan_map_eq_principalSpan (Subalgebra.map_le.mpr le_rfl)
  · intro h
    refine extendSpan_eq_principalSpan.mpr ⟨mem_extendSpan _ hx, ?_⟩
    intro y hy
    rw [← map_mem_principalSpan_iff, ← h]
    exact mem_extendSpan _ (mem_imageSubmodule f hy)

lemma principal_comap_iff (f : K →ₐ[k] L) (B : Subalgebra k L) [IsLocalRing B]
    (M : Submodule k K) :
    Principal (B.comap f) M ↔ Principal B (M.map f.toLinearMap) := by
  constructor
  · intro h
    exact (h.map f).extend (Subalgebra.map_le.mpr le_rfl)
  · intro h
    obtain ⟨y, hy, hy'⟩ := h.exists_mem
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
    exact ⟨x, (extendSpan_comap_eq_principalSpan_of_mem hx).mpr hy'⟩

lemma extendSpan_comap_eq_principalSpan_iff [IsLocalRing B] :
    extendSpan (B.comap f) M = principalSpan (B.comap f) x ↔
      extendSpan B (M.map f.toLinearMap) = principalSpan B (f x) := by
  constructor
  · exact extendSpan_map_eq_principalSpan (Subalgebra.map_le.mpr le_rfl)
  · intro h
    have hp := (principal_comap_iff f B M).mpr ⟨_, h⟩
    ext y
    rw [← hp.map_mem_extendSpan_iff, h, map_mem_principalSpan_iff]

lemma unitSpan_comap_iff (f : K →ₐ[k] L) (B : Subalgebra k L) [IsLocalRing B]
    (M : Submodule k K) :
    UnitSpan (B.comap f) M ↔ UnitSpan B (M.map f.toLinearMap) := by
  rw [UnitSpan, UnitSpan, ← principalSpan_one, extendSpan_comap_eq_principalSpan_iff,
    map_one, principalSpan_one]

section

variable {F : Type*} [FunLike F A B] [RingHomClass F A B]
  (g : F) (f : K →ₐ[k] L) (hg : ∀ x : A, (g x : L) = f x)
include hg

lemma ofIdeal_map_of_embedding (I : Ideal A) :
    ofIdeal (I.map g) = extendSpan B ((ofIdeal I).map f.toLinearMap) := by
  rw [ofIdeal_map_eq, ← ringSpan_coe, Submodule.map_coe, AlgHom.coe_toLinearMap, coe_ofIdeal,
    Set.image_image, funext hg]

lemma map_ideal_of_embedding (h : M ≤ A.toSubmodule) :
    (ideal A M).map g = ideal B (M.map f.toLinearMap) := by
  have hle : A.map f ≤ B := Subalgebra.map_le.mpr fun x hx => by
    simpa only [Subalgebra.mem_comap, ← hg ⟨x, hx⟩] using (g ⟨x, hx⟩).prop
  rw [← ofIdeal_inj, ofIdeal_map_of_embedding g f hg, ofIdeal_ideal h,
    extendSpan_map_extendSpan hle, ofIdeal_ideal (map_le_toSubmodule hle h)]

end

end OAI.RingTheory.CommonField
end


-- === MODULE OAI.AlgebraicGeometry.Resolution.Atlas.CenterDescent ===
section

open OAI.RingTheory.CommonField OAI.AlgebraicGeometry.Blowup

open OAI.RingTheory.LocalAlgebra

universe u

namespace OAI.AlgebraicGeometry.Resolution.Atlas

open Graded

variable {k K L ι J : Type u} [Field k] [Field K] [Algebra k K]
  [Field L] [Algebra k L] [Fintype J]

structure CenterComparison (A : ι → Subalgebra k K) (M : ι → J → Submodule k K)
    (δ : ι → J) (β : RationalExtension k K J L) (i : ι) (S : Subalgebra k L) : Prop where
  contains_chart : (A i).map β.ι ≤ S
  variableMultiple_unit (j) : UnitSpan S (variableMultiple β (M i j) j)
  diagonal_unit : UnitIn S (β.t (δ i))

variable {A : ι → Subalgebra k K} {a I : ι → Submodule k K} {M : ι → J → Submodule k K}
  {δ : ι → J} {β : RationalExtension k K J L} {B : Subalgebra k L} {b H : Submodule k L}
  {i : ι} {S T : Subalgebra k L}

namespace CenterComparison

lemma prod_ne (hM : CoxSystem A a M δ) (i : ι) : (∏ j, M i j) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun j _ ↦ hM.ne_zero i j

section
variable (patch : CenterComparison A M δ β i S) (hB : CoxEnvelope A a M δ β B b)
include patch hB

lemma contains_envelope : B ≤ S :=
  hB.le_of_contains_chart i S patch.contains_chart fun j ↦ (patch.variableMultiple_unit j).le

lemma marking : extendSpan S b = extendSpan S ((a i).map β.ι.toLinearMap) :=
  (hB.restrict_chart i S (patch.contains_envelope hB) patch.diagonal_unit.inv_mem).2.2

variable [IsLocalRing S]

lemma of_dom (h : DominatedBy T S) (hle : B ≤ T) : CenterComparison A M δ β i T := by
  have hu := h.reflects_units _ (hle (hB.var_mem i)) patch.diagonal_unit
  obtain ⟨h₁, h₂, -⟩ := hB.restrict_chart i T hle hu.inv_mem
  exact ⟨h₁, fun j ↦ h.of_unitSpan (h₂ j) (patch.variableMultiple_unit j), hu⟩

lemma principal_iff (hM : CoxSystem A a M δ) (hI : CoxCenter A a M β B H I) :
    Principal (S.comap β.ι) (I i) ↔ Principal S H := by
  have hp : Principal S ((∏ j, M i j).map β.ι.toLinearMap) := by
    rw [map_prodSubmodule]
    apply Principal.prod
    intro j _
    have hj := patch.variableMultiple_unit j
    exact hj.principal.of_dvd (dvd_mul_right _ _) hj.ne_zero
  obtain ⟨n, hn⟩ := hI.extension_eq i S patch.contains_chart (patch.contains_envelope hB) patch.variableMultiple_unit
  rw [principal_comap_iff, principal_congr hn]
  exact (hp.pow n).mul_iff (pow_ne_zero n (map_ne_zeroSubmodule.mpr (prod_ne hM i)))

lemma unitSpan_center (hM : CoxSystem A a M δ) (hres : Resolves B b H)
    (hI : CoxCenter A a M β B H I) (ha : UnitSpan (S.comap β.ι) (a i)) :
    UnitSpan (S.comap β.ι) (I i) := by
  have := isLocalRing_comap β.ι S
  have hp := hM.prod_unit i _ (Subalgebra.map_le.mp patch.contains_chart) ha
  obtain ⟨n, hn⟩ := hI.extension_eq i S patch.contains_chart (patch.contains_envelope hB) patch.variableMultiple_unit
  rw [unitSpan_comap_iff] at hp ha ⊢
  rw [UnitSpan, hn, (hp.pow n).extendSpan_mul_cancel_left]
  exact (hres.support S (patch.contains_envelope hB)).mp ((patch.marking hB).trans ha.eq)

end

lemma exists_patch (hA : IsBirational A) (hM : CoxSystem A a M δ) (β : RationalExtension k K J L)
    {R : Subalgebra k K} [IsLocalRing R] (hle : A i ≤ R) (hp : Principal R (∏ j, M i j)) :
    ∃ (S : Subalgebra k L) (_ : IsLocalRing S),
      CenterComparison A M δ β i S ∧ S.comap β.ι = R ∧
      (∀ T, DominatedBy T S → CenterComparison A M δ β i T → R ≤ T.comap β.ι → S ≤ T) ∧
      ∃ (f : R →ₐ[k] S) (φ : S →ₐ[k] R),
        (∀ x, (f x : L) = β.ι x) ∧ IsLocalHom φ ∧ Function.LeftInverse φ f := by
  have hgen (j) : ∃ g ∈ M i j, extendSpan R (M i j) = principalSpan R g ∧ (j = δ i → g = 1) := by
    by_cases h : j = δ i
    · subst j
      rw [hM.diagonal, extendSpan_toSubmodule hle]
      exact ⟨1, (A i).one_mem, (principalSpan_one R).symm, fun _ ↦ rfl⟩
    · have hj := hp.of_dvd (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) (prod_ne hM i)
      obtain ⟨g, hg, hgen⟩ := hj.exists_mem
      exact ⟨g, hg, hgen, fun e ↦ (h e).elim⟩
  choose g hg hgen hdiag using hgen
  have hg0 (j) : g j ≠ 0 := generator_ne_zero (hgen j) (hM.ne_zero i j)
  have : IsFractionRing R K := by
    have := hA.fractionRing i
    refine IsFractionRing.of_field _ _ fun x ↦ ?_
    obtain ⟨a, b, -, he⟩ := IsFractionRing.div_surjective (A i) x
    exact ⟨Subalgebra.inclusion hle a, Subalgebra.inclusion hle b, he.symm⟩
  obtain ⟨S, _, hloc, he, hz, hret⟩ := β.exists_localizationOf_scaledPolynomialRing R hg0
  refine ⟨S, inferInstance, ⟨?_, ?_, ?_⟩, he, ?_, hret⟩
  · rwa [Subalgebra.map_le, he]
  · intro j
    refine unitSpan_of_mem_unitIn (variableMultiple_le.mpr ?_) (mul_mem_variableMultiple (hg j)) (hz j)
    intro c hc
    obtain ⟨r, hr, rfl⟩ := mem_principalSpan.mp ((extendSpan_eq_principalSpan.mp (hgen j)).2 hc)
    rw [map_mul, mul_assoc]
    exact S.mul_mem (he.ge hr) (hz j).mem
  · simpa only [hdiag _ rfl, map_one, one_mul] using hz (δ i)
  · intro T hTS patch hRT
    have hpoly := β.scaledPolynomialRing_le (Subalgebra.map_le.mpr hRT)
      (fun j ↦ (patch.variableMultiple_unit j).le (mul_mem_variableMultiple (hg j)))
    exact hloc.minimal hpoly hTS

end CenterComparison

open CenterComparison

theorem CoxCenter.resolves [PerfectField k] (hA : IsBirational A) (ha : IsMarking A a)
    (hM : CoxSystem A a M δ) (hB : CoxEnvelope A a M δ β B b)
    (hHh : FiniteHomogeneousSpan B (β.homogeneousPart B) H) (hH0 : H ≠ 0) (hres : Resolves B b H)
    (hI : CoxCenter A a M β B H I) (i : ι) :
    Resolves (A i) (a i) (I i) := by
  constructor
  · intro R _ hle
    constructor
    · intro hu
      obtain ⟨S, _, patch, he, -⟩ := exists_patch hA hM β hle (hM.prod_unit i R hle hu).principal
      rw [← he] at hu ⊢
      exact patch.unitSpan_center hB hM hres hI hu
    · exact fun hu ↦ hu.mono (hI.le_marking i) (fun _ hx ↦ hle (ha.le i hx))
  · intro R _ pt
    obtain ⟨S, _, patch, he, hmin, f, φ, hf, _, hinv⟩ :=
      exists_patch hA hM β pt.le (pt.principal.of_dvd (hI.prod_dvd i) pt.ne_zero)
    
    have pt' : IsPoint B H S := by
      refine ⟨patch.contains_envelope hB, hH0, (patch.principal_iff hB hM hI).mp ?_, ?_⟩
      · rw [he]
        exact pt.principal
      · intro T _ hBT hTH hTS
        have patchT := patch.of_dom hB hTS hBT
        have := isLocalRing_comap β.ι T
        exact hmin T hTS patchT
          (pt.minimal _ (Subalgebra.map_le.mp patchT.contains_chart)
            ((patchT.principal_iff hB hM hI).mpr hTH)
            (he ▸ hTS.comap β.ι))
    obtain ⟨hs, hm⟩ := hres.smooth_monomial S pt'
    constructor
    · exact Algebra.FormallySmooth.of_split φ ((Ideal.Quotient.mkₐ _ _).comp f) (AlgHom.ext hinv)
    · have := hB.finiteType
      have hfin : FinitelyGenerated B H := by
        obtain ⟨s, -, he⟩ := hHh
        exact ⟨s, s.finite_toSet, by rw [he]; exact stable_ringSpan _ _⟩
      have := pt'.essFiniteType hfin
      have := (regular_iff_formallySmooth k S).mpr hs
      have hle : a i ≤ R.toSubmodule := fun _ hx ↦ pt.le (ha.le i hx)
      have hmap : (ideal R (a i)).map f = ideal S b :=
        (map_ideal_of_embedding f β.ι hf hle).trans (ideal_congr (patch.marking hB).symm)
      exact IsMonomial.of_retract f.toRingHom φ.toRingHom hinv (hmap.symm ▸ hm)

end OAI.AlgebraicGeometry.Resolution.Atlas
end


-- === MODULE OAI.AlgebraicGeometry.Resolution.Atlas.CoxEnvelope ===
section

open OAI.RingTheory.CommonField

universe u

namespace OAI.AlgebraicGeometry.Resolution.Atlas

open Graded

open Filter

section Gluing

variable {k L : Type*} [Field k] [Field L] [Algebra k L]

private structure HomogeneouslyGenerated (H : Submonoid L) (B : Subalgebra k L)
    (b : Submodule k L) : Prop where
  algebra : ∃ s : Set L, s.Finite ∧ s ⊆ H ∧ Algebra.adjoin k s = B
  mark : ∃ s : Set L, s.Finite ∧ s ⊆ H ∧ ringSpan B s = b
  le : b ≤ B.toSubmodule

private theorem HomogeneouslyGenerated.stable {H : Submonoid L} {B : Subalgebra k L} {b : Submodule k L}
    (h : HomogeneouslyGenerated H B b) : Stable B b := by
  obtain ⟨s, -, -, rfl⟩ := h.mark
  exact stable_ringSpan B s

private theorem eventually_clear {B : Subalgebra k L} {b : Submodule k L} (hb : Stable B b)
    {d x : L} (hd : d ∈ B)
    (hx : ∀ S : Subalgebra k L, B ≤ S → UnitIn S d → x ∈ extendSpan S b) :
    ∀ᶠ n : ℕ in atTop, d ^ n * x ∈ b := by
  
  have hr : (⟨d, hd⟩ : B) ∈ (denominatorIdeal B b x).radical := by
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    rintro p ⟨hle, hp⟩
    by_contra h
    exact (mem_extendSpan_primeLocalization p).mp
      (hx _ (le_primeLocalization p) ((unitIn_primeLocalization p _).mpr h)) hle
  obtain ⟨m, hm⟩ := Ideal.mem_radical_iff.mp hr
  rw [mem_denominatorIdeal, Subalgebra.coe_pow, hb.eq] at hm
  refine eventually_atTop.mpr ⟨m, fun n hn ↦ ?_⟩
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [pow_add, mul_assoc]
  exact hb.mul_mem (B.pow_mem hd _) hm

variable {ι : Type*} [Finite ι] {H : Submonoid L} {R : ι → Subalgebra k L}
  {r : ι → Submodule k L} {d : ι → L}

private theorem globalize (hr : ∀ i, Stable (R i) (r i))
    (hd : ∀ i j, d i ∈ R j) (hH : ∀ i, d i ∈ H)
    {s : ι → Set L} (hs : ∀ i, (s i).Finite) (hsH : ∀ i, s i ⊆ H)
    (hloc : ∀ i j (S : Subalgebra k L), R j ≤ S → UnitIn S (d i) → s i ⊆ extendSpan S (r j)) :
    ∃ t : Set L, t.Finite ∧ t ⊆ H ∧ (∀ j, t ⊆ r j) ∧
      ∀ i (S : Subalgebra k L), UnitIn S (d i) → s i ⊆ ringSpan S t := by
  have he : ∀ᶠ n : ℕ in atTop, ∀ i j, ∀ x ∈ s i, d i ^ n * x ∈ r j :=
    eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦
      (eventually_all_finite (hs i)).mpr fun _ hx ↦
        eventually_clear (hr j) (hd i j) (fun S hS hu ↦ hloc i j S hS hu hx)
  obtain ⟨n, hn⟩ := he.exists
  refine ⟨⋃ i, (d i ^ n * ·) '' s i, Set.finite_iUnion (fun i ↦ (hs i).image _), ?_, ?_, ?_⟩
  · exact Set.iUnion_subset fun i ↦ Set.image_subset_iff.mpr fun _ hx ↦
      H.mul_mem (H.pow_mem (hH i) _) (hsH i hx)
  · exact fun j ↦ Set.iUnion_subset fun i ↦ Set.image_subset_iff.mpr fun x hx ↦ hn i j x hx
  · intro i S hu x hx
    exact ((stable_ringSpan S _).unit_mul_mem_iff (hu.pow n)).mp
      (mem_ringSpan S (Set.mem_iUnion.mpr ⟨i, x, hx, rfl⟩))

open scoped Pointwise in

private theorem glue (h : ∀ i, HomogeneouslyGenerated H (R i) (r i))
    (hd : ∀ i j, d i ∈ R j) (hH : ∀ i, d i ∈ H)
    (hloc : ∀ i j (S : Subalgebra k L), R j ≤ S → UnitIn S (d i) →
      R i ≤ S ∧ r i ≤ extendSpan S (r j)) :
    ∃ (B : Subalgebra k L) (b : Submodule k L), HomogeneouslyGenerated H B b ∧
      (∀ i, d i ∈ B) ∧ b ≤ ringSpan B (Set.range d) ∧ (∀ i, B ≤ R i) ∧ (∀ i, b ≤ r i) ∧
      ∀ i (S : Subalgebra k L), B ≤ S → UnitIn S (d i) →
        R i ≤ S ∧ extendSpan S b = extendSpan S (r i) := by
  choose p hp hpH hpgen using fun i ↦ (h i).algebra
  choose q hq hqH hqgen using fun i ↦ (h i).mark
  
  obtain ⟨s, hs, hsH, hsR, hsgen⟩ := globalize (fun i ↦ stable_self (R i)) hd hH hp hpH
    (fun i j S hS hu ↦ by
      rw [extendSpan_toSubmodule hS]
      exact Algebra.adjoin_le_iff.mp ((hpgen i).le.trans (hloc i j S hS hu).1))
  obtain ⟨t, ht, htH, htr, htgen⟩ := globalize (fun i ↦ (h i).stable) hd hH hq hqH
    (fun i j S hS hu x hx ↦
      (hloc i j S hS hu).2 ((hqgen i).le (mem_ringSpan _ hx)))
  
  let D := Set.range d
  let B := Algebra.adjoin k (D ∪ (s ∪ t))
  have hdB : D ⊆ B := fun _ hx ↦ Algebra.subset_adjoin (.inl hx)
  have hsB : s ⊆ B := fun _ hx ↦ Algebra.subset_adjoin (.inr (.inl hx))
  have htB : t ⊆ B := fun _ hx ↦ Algebra.subset_adjoin (.inr (.inr hx))
  have hdH : D ⊆ H := Set.range_subset_iff.mpr hH
  have hBR (i) : B ≤ R i := Algebra.adjoin_le <|
    Set.union_subset (Set.range_subset_iff.mpr (fun j ↦ hd j i))
      (Set.union_subset (hsR i) (fun _ hx ↦ (h i).le (htr i hx)))
  
  
  let b := ringSpan B (D * t)
  have hbD : b ≤ ringSpan B D := by
    refine (stable_ringSpan B D).ringSpan_le.mpr ?_
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact (stable_ringSpan _ _).mul_mem_right (mem_ringSpan _ hx) (htB hy)
  have hbr (i) : b ≤ r i := by
    refine ((h i).stable.of_le (hBR i)).ringSpan_le.mpr ?_
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact (h i).stable.mul_mem (hBR i (hdB hx)) (htr i hy)
  refine ⟨B, b, ⟨?_, ?_, hbD.trans ((stable_self B).ringSpan_le.mpr hdB)⟩,
    (Set.range_subset_iff.mp hdB), hbD, hBR, hbr, ?_⟩
  · exact ⟨_, (Set.finite_range d).union (hs.union ht),
      Set.union_subset hdH (Set.union_subset hsH htH), rfl⟩
  · refine ⟨_, (Set.finite_range d).mul ht, ?_, rfl⟩
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact H.mul_mem (hdH hx) (htH hy)
  · intro i S hS hu
    have hRi : R i ≤ S := by
      have hle : ringSpan S s ≤ S.toSubmodule :=
        (stable_self S).ringSpan_le.mpr (fun _ hx ↦ hS (hsB hx))
      rw [← hpgen i]
      exact Algebra.adjoin_le (fun _ hx ↦ hle (hsgen i S hu hx))
    refine ⟨hRi, le_antisymm (extendSpan_mono S (hbr i)) ?_⟩
    have hle : ringSpan S t ≤ extendSpan S b := (stable_extendSpan S b).ringSpan_le.mpr fun x hx ↦
      ((stable_extendSpan S b).unit_mul_mem_iff hu).mp
        (mem_extendSpan _ (mem_ringSpan B ⟨d i, ⟨i, rfl⟩, x, hx, rfl⟩))
    rw [← hqgen i, extendSpan_ringSpan hRi]
    exact (stable_extendSpan S b).ringSpan_le.mpr fun _ hx ↦ hle (htgen i S hu hx)

end Gluing

variable {k K ι J L : Type u} [Field k] [Field K] [Algebra k K] [Fintype J]
  [Field L] [Algebra k L]

namespace CoxEnvelope

noncomputable section

variable (β : RationalExtension k K J L)

private def homogeneous : Submonoid L where
  carrier := {x | ∃ d c, β.term d c = x}
  one_mem' := ⟨0, 1, by rw [β.term_zero_degree, map_one]⟩
  mul_mem' := by
    rintro _ _ ⟨d, c, rfl⟩ ⟨e, c', rfl⟩
    exact ⟨_, _, (β.term_mul_term d e c c').symm⟩

private theorem homogeneous_map (x : K) : β.ι x ∈ homogeneous β :=
  ⟨0, x, β.term_zero_degree _⟩

private theorem homogeneous_t (j : J) : β.t j ∈ homogeneous β := by
  classical
  exact ⟨Pi.single j 1, 1, by rw [β.term_single, map_one, one_mul, pow_one]⟩

private theorem grading_of_gen {B : Subalgebra k L} {b : Submodule k L}
    (h : HomogeneouslyGenerated (homogeneous β) B b) :
    Algebra.FiniteType k B ∧ IsGrading B (β.homogeneousPart B) ∧ FiniteHomogeneousSpan B (β.homogeneousPart B) b := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨_, hs, -, he⟩ := h.algebra
    exact B.fg_iff_finiteType.mp (Subalgebra.fg_def.mpr ⟨_, hs, he⟩)
  · refine ⟨β.one_mem_homogeneousPart _, β.homogeneousPart_mul_le _, ?_, β.iSupIndep_homogeneousPart _⟩
    obtain ⟨_, -, hs, rfl⟩ := h.algebra
    exact β.iSup_homogeneousPart_adjoin fun _ hx ↦ hs hx
  · obtain ⟨_, hs, hsH, rfl⟩ := h.mark
    refine ⟨hs.toFinset, ?_, by rw [hs.coe_toFinset]⟩
    intro x hx
    rw [hs.mem_toFinset] at hx
    obtain ⟨d, c, he⟩ := hsH hx
    exact ⟨d, β.mem_homogeneousPart.mpr ⟨h.le (mem_ringSpan B hx), c, he⟩⟩

section Rees

variable (A : Subalgebra k K) (M : J → Submodule k K)

private def chart : Subalgebra k L :=
  Algebra.adjoin k ((A.map β.ι : Set L) ∪ ⋃ j, (variableMultiple β (M j) j : Set L))

variable {β A M}

private theorem chart_le {S : Subalgebra k L} :
    chart β A M ≤ S ↔ A.map β.ι ≤ S ∧ ∀ j, variableMultiple β (M j) j ≤ S.toSubmodule := by
  rw [chart, Algebra.adjoin_le_iff, Set.union_subset_iff, Set.iUnion_subset_iff]
  rfl

variable (β)

private theorem chart_hom (hA : Algebra.FiniteType k A) (hM : ∀ j, FinitelyGenerated A (M j))
    {a : Submodule k K} (ha : a ≤ A.toSubmodule) :
    HomogeneouslyGenerated (homogeneous β) (chart β A M)
      (extendSpan (chart β A M) (a.map β.ι.toLinearMap)) := by
  obtain ⟨hbase, htags⟩ := chart_le.mp (le_refl (chart β A M))
  refine ⟨?_, ?_, extendSpan_le_self.mpr (map_le_toSubmodule hbase ha)⟩
  · obtain ⟨s, hs, hsgen⟩ :=
      Subalgebra.fg_def.mp ((A.fg_iff_finiteType.mpr hA).map β.ι)
    have hssub := Algebra.adjoin_le_iff.mp hsgen.le
    have hfin (j) : FinitelyGenerated (A.map β.ι) (variableMultiple β (M j) j) :=
      ((hM j).map _).mul (principal_span_singleton _ _).finitelyGenerated
    choose p hp hpfin hpgen using fun j ↦ (hfin j).exists_generators
    let t := s ∪ ⋃ j, p j
    refine ⟨t, hs.union (Set.finite_iUnion hpfin), Set.union_subset ?_ (Set.iUnion_subset ?_),
      le_antisymm ?_ ?_⟩
    · intro x hx
      obtain ⟨y, -, rfl⟩ := hssub hx
      exact homogeneous_map β y
    · intro j x hx
      obtain ⟨y, -, rfl⟩ := mem_variableMultiple.mp (hp j hx)
      exact (homogeneous β).mul_mem (homogeneous_map β y) (homogeneous_t β j)
    · exact Algebra.adjoin_le (Set.union_subset (fun _ hx ↦ hbase (hssub hx))
        (Set.iUnion_subset fun j _ hx ↦ htags j (hp j hx)))
    · have ht : A.map β.ι ≤ Algebra.adjoin k t :=
        hsgen.ge.trans (Algebra.adjoin_mono Set.subset_union_left)
      refine chart_le.mpr ⟨ht, fun j ↦ (le_extendSpan (A.map β.ι) _).trans ?_⟩
      rw [hpgen]
      exact ((stable_self _).of_le ht).ringSpan_le.mpr fun _ hx ↦
        Algebra.subset_adjoin (.inr (Set.mem_iUnion.mpr ⟨j, hx⟩))
  · have := Algebra.FiniteType.isNoetherianRing k A
    obtain ⟨s, hs, he⟩ := finitelyGenerated_of_le ha
    exact ⟨_, hs.image β.ι, Set.image_subset_iff.mpr (fun _ _ ↦ homogeneous_map β _),
      (extendSpan_map_eq_ringSpan hbase he).symm⟩

private theorem chart_coeff {d c} (hx : β.term d c ∈ chart β A M) :
    c ∈ extendSpan A (∏ j, M j ^ (d j)) := by
  classical
  refine β.coeff_mem_adjoin (fun e ↦ extendSpan A (∏ j, M j ^ (e j))) ?_ ?_ ?_ hx
  · simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, extendSpan_one]
    exact A.one_mem
  · intro e f
    simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib, ← extendSpan_mul, le_refl]
  · rintro x (⟨y, hy, rfl⟩ | hx')
    · refine ⟨0, y, ?_, β.term_zero_degree _⟩
      simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, extendSpan_one]
      exact hy
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx'
      obtain ⟨y, hy, rfl⟩ := mem_variableMultiple.mp hj
      refine ⟨Pi.single j 1, y, ?_, by rw [β.term_single, pow_one]⟩
      rw [Finset.prod_eq_single j]
      · rw [Pi.single_eq_same, pow_one]
        exact mem_extendSpan A hy
      · intro l _ hl
        rw [Pi.single_eq_of_ne hl, pow_zero]
      · exact fun h ↦ (h (Finset.mem_univ _)).elim

private theorem chart_smooth {a : Submodule k K} (ha : a ≤ A.toSubmodule)
    (hs : SmoothOff A a)
    (hu : ∀ (R : Subalgebra k K) [IsLocalRing R], A ≤ R → UnitSpan R a → UnitSpan R (∏ j, M j)) :
    SmoothOff (chart β A M) (a.map β.ι.toLinearMap) := by
  intro S _ hloc hmark
  obtain ⟨hb, ht⟩ := chart_le.mp hloc.le
  
  have := isLocalRing_comap β.ι S
  obtain ⟨R, hlocal, hR, hdom⟩ := exists_localizationOf_dominatedBy (Subalgebra.map_le.mp hb)
  have haR := hdom.of_unitSpan (fun _ hx ↦ hR.le (ha hx)) ((unitSpan_comap_iff _ _ _).mpr hmark)
  have := hs R hR haR
  
  have hprod := hu R hR.le haR
  have hgen (j) : ∃ x ∈ M j, x ≠ 0 ∧ extendSpan R (M j) = principalSpan R x := by
    have hd := Finset.dvd_prod_of_mem M (Finset.mem_univ j)
    exact (hprod.principal.of_dvd hd hprod.ne_zero).exists_mem_ne_zero
      (ne_zero_of_dvd_ne_zero hprod.ne_zero hd)
  choose g hg hg0 he using hgen
  
  have hpoly : LocalizationOf (β.scaledPolynomialRing R g) S := by
    apply hloc.mono_left
    · have hbase := Subalgebra.map_le.mp (β.map_le_scaledPolynomialRing R g)
      refine chart_le.mpr ⟨Subalgebra.map_le.mpr (hR.le.trans hbase), fun j ↦ ?_⟩
      refine variableMultiple_le.mpr fun x hx ↦ ?_
      obtain ⟨y, hy, rfl⟩ := mem_principalSpan.mp ((he j).le (mem_extendSpan R hx))
      rw [map_mul, mul_assoc]
      exact (β.scaledPolynomialRing R g).mul_mem (hbase hy) (β.var_mem_scaledPolynomialRing R g j)
    · exact β.scaledPolynomialRing_le (Subalgebra.map_le.mpr hdom.le)
        (fun j ↦ ht j (mul_mem_variableMultiple (hg j)))
  have := β.formallySmooth_scaledPolynomialRing R hg0
  let := inclusionAlgebra hpoly.le
  have := inclusionAlgebra_tower hpoly.le
  have := hpoly.isLocalization
  have : Algebra.FormallySmooth (β.scaledPolynomialRing R g) S := .of_isLocalization (localizationUnits hpoly.le)
  exact .comp k (β.scaledPolynomialRing R g) S

end Rees

private theorem fraction_of_chart {A : Subalgebra k K} [IsFractionRing A K]
    {M : J → Submodule k K} (hM : ∀ j, M j ≠ 0) {B : Subalgebra k L}
    (h : ∀ S : IntermediateField k L, B ≤ S.toSubalgebra → chart β A M ≤ S.toSubalgebra) :
    IsFractionRing B L := by
  refine β.isFractionRing B fun S hS ↦ ?_
  obtain ⟨hb, ht⟩ := chart_le.mp (h S hS)
  have ha := Subalgebra.map_le.mp hb
  have hK (x : K) : β.ι x ∈ S := by
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective A x
    rw [map_div₀]
    exact S.div_mem (ha a.prop) (ha b.prop)
  refine ⟨hK, fun j ↦ ?_⟩
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).mp (hM j)
  rw [← inv_mul_cancel_left₀ ((map_ne_zero β.ι).mpr hx0) (β.t j)]
  exact S.mul_mem (S.inv_mem (hK x)) (ht j (mul_mem_variableMultiple hx))

variable {A : ι → Subalgebra k K} {a : ι → Submodule k K}
  {M : ι → J → Submodule k K} {δ : ι → J}

private theorem compatible_chart (ha : IsMarking A a) (hc : CoxSystem A a M δ)
    (i l : ι) (S : Subalgebra k L) (hS : chart β (A l) (M l) ≤ S)
    (hu : UnitIn S (β.t (δ i))) :
    chart β (A i) (M i) ≤ S ∧
      extendSpan (chart β (A i) (M i)) ((a i).map β.ι.toLinearMap) ≤
        extendSpan S (extendSpan (chart β (A l) (M l)) ((a l).map β.ι.toLinearMap)) := by
  obtain ⟨hb, ht⟩ := chart_le.mp hS
  
  have hAi : (A i).map β.ι ≤ S := by
    refine Subalgebra.map_le.mpr <| (hc.generates_chart i).trans (Algebra.adjoin_le ?_)
    intro x hx
    change β.ι x ∈ S
    rw [← hu.mul_mem_iff, mul_comm]
    exact ht (δ i) (mul_mem_variableMultiple (hx l))
  
  have hol : (A i ⊔ A l).map β.ι ≤ S :=
    Subalgebra.map_le.mpr (sup_le (Subalgebra.map_le.mp hAi) (Subalgebra.map_le.mp hb))
  have hi : chart β (A i) (M i) ≤ S := by
    refine chart_le.mpr ⟨hAi, fun j ↦ ?_⟩
    have he : extendSpan S (variableMultiple β (M i j) j) = extendSpan S (variableMultiple β (M l j) j) := by
      rw [variableMultiple, variableMultiple, extendSpan_mul_left, extendSpan_mul_left]
      rw [extendSpan_map_eq hol ((hc.compatible j).agree i l)]
    rw [← extendSpan_le_self, he, extendSpan_le_self]
    exact ht _
  refine ⟨hi, ?_⟩
  rw [extendSpan_trans hS, ← extendSpan_map_eq hol (ha.agree i l)]
  exact extendSpan_mono₂ hi le_rfl

private theorem exists_unit {S B : Subalgebra k L} [IsLocalRing S]
    (hS : B ≤ S) {d : ι → L} (hd : ∀ i, d i ∈ B) {b : Submodule k L}
    (hle : b ≤ ringSpan B (Set.range d)) (hu : UnitSpan S b) :
    ∃ i, UnitIn S (d i) := by
  by_contra hn
  have h : extendSpan S b ≤ ofIdeal (IsLocalRing.maximalIdeal S) := by
    rw [(stable_ofIdeal _).extendSpan_le]
    refine hle.trans <| ((stable_ofIdeal _).of_le hS).ringSpan_le.mpr (Set.range_subset_iff.mpr ?_)
    intro i
    exact mem_ofIdeal.mpr
      ⟨⟨_, hS (hd i)⟩, fun h ↦ hn ⟨i, UnitIn.coe_iff.mpr h⟩, rfl⟩
  have hone : (1 : S) ∈ IsLocalRing.maximalIdeal S :=
    coe_mem_ofIdeal.mp (h hu.one_mem)
  exact hone isUnit_one

end

end CoxEnvelope

open CoxEnvelope

theorem exists_coxEnvelope [Finite ι] [Nonempty ι]
    {A : ι → Subalgebra k K} {a : ι → Submodule k K}
    {M : ι → J → Submodule k K} {δ : ι → J}
    (hA : IsBirational A) (ha : IsMarking A a) (hs : ∀ i, SmoothOff (A i) (a i))
    (hc : CoxSystem A a M δ) (β : RationalExtension k K J L) :
    ∃ B b, CoxEnvelope A a M δ β B b := by
  
  have hd (i l) : β.t (δ i) ∈ chart β (A l) (M l) := by
    have h := (chart_le.mp (le_refl (chart β (A l) (M l)))).2 (δ i)
      (mul_mem_variableMultiple (hc.one_mem i l))
    rwa [map_one, one_mul] at h
  obtain ⟨B, b, hgen, hdB, hle, hupper, -, hlow⟩ :=
    glue (fun i ↦ chart_hom β (hA.finiteType i) (hc.finitelyGenerated i) (ha.le i)) hd
      (fun i ↦ homogeneous_t β (δ i)) (compatible_chart β ha hc)
  have lower (i) (S) (hS : B ≤ S) (hu : (β.t (δ i))⁻¹ ∈ S) :
      chart β (A i) (M i) ≤ S ∧ extendSpan S b = extendSpan S ((a i).map β.ι.toLinearMap) := by
    obtain ⟨h, he⟩ := hlow i S hS ⟨hS (hdB i), hu, β.t_ne_zero _⟩
    exact ⟨h, he.trans (extendSpan_trans h _)⟩
  obtain ⟨hft, hg, hb⟩ := grading_of_gen β hgen
  refine ⟨B, b, {
    le_of_contains_chart := fun i _ h1 h2 ↦ (hupper i).trans (chart_le.mpr ⟨h1, h2⟩)
    var_mem := hdB
    restrict_chart := ?_
    coeff_mem := fun i _ _ hx ↦ chart_coeff β (hupper i hx)
    finiteType := hft
    fractionRing := ?_
    grading := hg
    isHomogeneous := hb
    ne_zero := ?_
    smooth := ?_
  }⟩
  · intro i S hS hu
    obtain ⟨h, he⟩ := lower i S hS hu
    obtain ⟨hAi, ht⟩ := chart_le.mp h
    exact ⟨hAi, ht, he⟩
  · obtain ⟨i⟩ := ‹Nonempty ι›
    have := hA.fractionRing i
    exact fraction_of_chart β (hc.ne_zero i)
      (fun S hS ↦ (lower i _ hS (S.inv_mem (hS (hdB i)))).1)
  · obtain ⟨i⟩ := ‹Nonempty ι›
    rw [← extendSpan_ne_zero (A := ⊤), (lower i ⊤ le_top trivial).2, extendSpan_ne_zero, map_ne_zeroSubmodule]
    exact ha.ne_zero i
  · intro S _ hloc hmark
    obtain ⟨i, hu⟩ := exists_unit hloc.le hdB hle hmark
    obtain ⟨h, he⟩ := lower i S hloc.le hu.inv_mem
    exact chart_smooth β (ha.le i) (hs i) (hc.prod_unit i)
      S (hloc.mono_left (hupper i) h) (he.symm.trans hmark.eq)

end OAI.AlgebraicGeometry.Resolution.Atlas
end


-- === MODULE OAI.AlgebraicGeometry.Resolution.Atlas.HomogeneousCenter ===
section

open OAI.RingTheory.CommonField

noncomputable section

universe u
namespace OAI.AlgebraicGeometry.Resolution.Atlas

open Graded

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {ι J : Type u} [Fintype J]
  {L : Type u} [Field L] [Algebra k L]
  {β : RationalExtension k K J L}

namespace Padding

private def pad (M : J → Submodule k K) (n : ℕ) (d : J → ℕ) (c : K) : Submodule k K :=
  (k ∙ c) * ∏ j, (M j) ^ (n - d j)

variable {M : J → Submodule k K} {n : ℕ} {d : J → ℕ} {c : K}

private lemma prod_pow_mul (hd : ∀ j, d j ≤ n) :
    (∏ j, (M j) ^ d j) * (∏ j, (M j) ^ (n - d j)) = (∏ j, M j) ^ n := by
  rw [← Finset.prod_mul_distrib, ← Finset.prod_pow]
  exact Finset.prod_congr rfl fun j _ ↦ by rw [← pow_add, Nat.add_sub_of_le (hd j)]

private lemma pad_le {A : Subalgebra k K} (hM : (∏ j, M j) ≤ A.toSubmodule)
    (hd : ∀ j, d j ≤ n) (hc : c ∈ extendSpan A (∏ j, (M j) ^ d j)) :
    pad M n d c ≤ A.toSubmodule := by
  rw [pad]
  refine (mul_le_mul' ((Submodule.span_singleton_le_iff_mem _ _).mpr hc) le_rfl).trans ?_
  rw [← extendSpan_mul_left, prod_pow_mul hd, extendSpan_le_self]
  exact pow_le_toSubmodule hM n

private lemma pad_ne (hM : ∀ j, M j ≠ 0) (hc : c ≠ 0) : pad M n d c ≠ 0 :=
  mul_ne_zero (Submodule.span_singleton_eq_bot.not.mpr hc)
    (Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero _ (hM j))

private lemma pad_mul (hd : ∀ j, d j ≤ n) :
    (pad M n d c).map β.ι.toLinearMap * (∏ j, (variableMultiple β (M j) j) ^ d j) =
      ((∏ j, M j).map β.ι.toLinearMap) ^ n * (k ∙ β.term d c) := by
  let f := Submodule.mapHom β.ι
  let l := Submodule.spanSingleton k (A := L)
  have h : f (k ∙ c) = l (β.ι c) := by
    change Submodule.map _ _ = _
    rw [Submodule.map_span, Set.image_singleton]
    rfl
  change f (pad ..) * (∏ j, (f (M j) * l (β.t j)) ^ d j) =
    f (∏ j, M j) ^ n * l (β.term d c)
  rw [← map_pow f _ n, ← prod_pow_mul hd, RationalExtension.term, pad]
  simp only [map_mul, map_prod, map_pow, mul_pow, Finset.prod_mul_distrib, h]
  ac_rfl

private lemma pad_compare (hd : ∀ j, d j ≤ n) {S : Subalgebra k L}
    (hu : ∀ j, UnitSpan S (variableMultiple β (M j) j)) :
    extendSpan S ((pad M n d c).map β.ι.toLinearMap) =
      extendSpan S (((∏ j, M j).map β.ι.toLinearMap) ^ n * (k ∙ β.term d c)) := by
  rw [← pad_mul hd]
  exact (UnitSpan.extendSpan_mul_cancel_right (.prod fun j _ ↦ (hu j).pow _) _).symm

end Padding

open Padding

theorem exists_coxCenter {A : ι → Subalgebra k K} {a : ι → Submodule k K}
    {M : ι → J → Submodule k K} {δ : ι → J}
    {B : Subalgebra k L} {b H : Submodule k L}
    (ha : IsMarking A a) (hM : CoxSystem A a M δ) (hB : CoxEnvelope A a M δ β B b)
    (hH : FiniteHomogeneousSpan B (β.homogeneousPart B) H) (hH0 : H ≠ 0) :
    ∃ I, CoxCenter A a M β B H I := by
  
  obtain ⟨s, hs, hspan⟩ := hH
  have hgen (x : s) : ∃ d c, β.term d c ∈ B ∧ β.term d c = x := by
    obtain ⟨d, hd⟩ := hs _ x.2
    obtain ⟨hx, c, hc⟩ := β.mem_homogeneousPart.mp hd
    exact ⟨d, c, hc.symm ▸ hx, hc⟩
  choose d c hmem heq using hgen
  obtain ⟨n, hn⟩ := (Set.finite_range (Function.uncurry d)).bddAbove
  have hd (x j) : d x j ≤ n := hn ⟨(x, j), rfl⟩
  
  let D i := ∏ j, M i j
  let I i := D i * ⨆ x, pad (M i) n (d x) (c x)
  have dvd (i) : D i ∣ I i := dvd_mul_right _ _
  have st (i) : Stable (A i) (D i) :=
    .prod ⟨δ i, Finset.mem_univ _⟩ fun _ _ ↦ hM.stable _ _
  have le (i) : I i ≤ a i := by
    refine ((st i).mul_le ?_).trans (hM.prod_le i)
    exact iSup_le fun x ↦ pad_le ((hM.prod_le i).trans (ha.le i)) (hd x)
      (hB.coeff_mem i _ _ (hmem x))
  refine ⟨I, ?_, le, dvd, ?_⟩
  · refine ⟨?_, ?_, fun i ↦ (st i).of_factor (dvd i), fun i ↦ (le i).trans (ha.le i)⟩
    · unfold I D pad
      exact Compatible.mul (.prod fun _ _ ↦ hM.compatible _)
        (.iSup fun _ ↦ .mul (.const ..) (.prod fun _ _ ↦ (hM.compatible _).pow _))
    · intro i
      refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hM.ne_zero _ _) ?_
      rw [hspan, ringSpan, extendSpan_ne_zero] at hH0
      have := Submodule.span_eq_bot.not.mp hH0
      push Not at this
      obtain ⟨x, hx, hne⟩ := this
      let y : s := ⟨x, hx⟩
      have hc : c y ≠ 0 := by rwa [Ne, ← β.term_eq_zero (d y), heq]
      exact iSup_eq_bot.not.mpr fun he ↦ pad_ne (hM.ne_zero i) hc (he y)
  · intro i S _ hS hu
    
    refine ⟨n + 1, ?_⟩
    unfold I
    rw [pow_succ', mul_assoc, Submodule.map_mul, extendSpan_mul_right, extendSpan_mul_right S _ (_ * H)]
    congr 1
    rw [hspan, ringSpan, ← Subtype.range_val (s := (s : Set L)), Submodule.span_range_eq_iSup,
      ← extendSpan_mul_right, extendSpan_trans hS, Submodule.map_iSup, Submodule.mul_iSup,
      extendSpan_iSup, extendSpan_iSup]
    exact iSup_congr fun x ↦ by rw [pad_compare (hd x) hu, heq]

end OAI.AlgebraicGeometry.Resolution.Atlas
end


-- === MODULE OAI.RingTheory.LocalAlgebra.Factorial ===
section

section

open IsLocalRing

namespace OAI.RingTheory.LocalAlgebra

private lemma flat_relation {R S ι : Type*} [CommRing R] [CommRing S] [Fintype ι]
    {f : R →+* S} (hf : f.Flat)
    (a : ι → R) (b : ι → S) (h : ∑ i, f (a i) * b i = 0) :
    ∃ (n : ℕ) (c : ι → Fin n → R) (d : Fin n → S),
      (∀ i, b i = ∑ j, f (c i j) * d j) ∧ ∀ j, ∑ i, c i j * a i = 0 := by
  letI : Algebra R S := f.toAlgebra
  haveI : Module.Flat R S := hf
  obtain ⟨n, c, d, he, hz⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero (R := R) (M := S) h
  refine ⟨n, c, d, he, fun j => ?_⟩
  simp_rw [show ∀ i, c i j * a i = a i * c i j from fun i => mul_comm _ _]
  exact hz j

namespace FlatLift

open TensorProduct

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

private noncomputable def multiplyTensor (I : Ideal R) : S ⊗[R] I →ₗ[S] S :=
  (AlgebraTensorModule.rid R S S).toLinearMap ∘ₗ I.subtype.baseChange S

private lemma multiplyTensor_tmul (I : Ideal R) (s : S) (a : I) :
    multiplyTensor I (s ⊗ₜ[R] a) = algebraMap R S a * s := by
  rw [multiplyTensor, LinearMap.comp_apply, LinearMap.baseChange_tmul, LinearEquiv.coe_coe,
    AlgebraTensorModule.rid_tmul, Algebra.smul_def]
  rfl

section

variable {x : R} {y : S} {I J : Ideal R}
variable (u : J →ₗ[R] I)

private lemma multiplyTensor_baseChange (hu : ∀ a : J, (u a : R) = x * a)
    (w : S ⊗[R] J) :
    multiplyTensor I (u.baseChange S w) = algebraMap R S x * multiplyTensor J w := by
  induction w with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, mul_add]
  | tmul a b =>
    rw [LinearMap.baseChange_tmul, multiplyTensor_tmul, multiplyTensor_tmul, hu, map_mul, mul_assoc]

variable (g : R ⧸ Ideal.span {x} →+* S ⧸ Ideal.span {y})
variable (hg : ∀ a : R,
  g (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (algebraMap R S a))
variable (hflat : g.Flat)
include hg hflat

private lemma lift_relation {ι : Type*} [Fintype ι] (a : ι → R) (b : ι → S)
    (h : y ∣ ∑ i, algebraMap R S (a i) * b i) :
    ∃ (n : ℕ) (c : ι → Fin n → R) (d : Fin n → S) (e : ι → S),
      (∀ i, b i = (∑ j, c i j • d j) + y • e i) ∧ ∀ j, x ∣ ∑ i, c i j * a i := by
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sum] at h
  simp_rw [map_mul, ← hg] at h
  obtain ⟨n, c', d', he, hz⟩ := flat_relation hflat _ _ h
  choose c hc using fun i j => Ideal.Quotient.mk_surjective (c' i j)
  choose d hd using fun j => Ideal.Quotient.mk_surjective (d' j)
  simp_rw [← hc, ← hd, hg, ← map_mul, ← map_sum,
    Ideal.Quotient.mk_eq_mk_iff_sub_mem, Ideal.mem_span_singleton] at he
  choose e he using he
  refine ⟨n, c, d, e, ?_, ?_⟩
  · simp_rw [smul_eq_mul, Algebra.smul_def]
    exact fun i => sub_eq_iff_eq_add'.mp (he i)
  · simp_rw [← hc, ← map_mul, ← map_sum, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_span_singleton] at hz
    exact hz

variable (hsurj : ∀ a : I, x ∣ (a : R) → ∃ b : J, u b = a)
include hsurj

private lemma lift_sum_mod {ι : Type*} [Fintype ι] (a : ι → I) (b : ι → S)
    (h : y ∣ multiplyTensor I (∑ i, b i ⊗ₜ[R] a i)) :
    ∃ v w, (∑ i, b i ⊗ₜ[R] a i) = u.baseChange S v + y • w := by
  simp_rw [map_sum, multiplyTensor_tmul] at h
  obtain ⟨n, c, d, e, he, hz⟩ := lift_relation g hg hflat _ _ h
  choose z hz using fun j => hsurj (∑ i, c i j • a i) (by rw [Submodule.coe_sum]; exact hz j)
  refine ⟨∑ j, d j ⊗ₜ[R] z j, ∑ i, e i ⊗ₜ[R] a i, ?_⟩
  simp_rw [he, add_tmul, Finset.sum_add_distrib, map_sum, sum_tmul,
    LinearMap.baseChange_tmul, hz, tmul_sum, ← smul_tmul, Finset.smul_sum, smul_tmul']
  rw [Finset.sum_comm]

private lemma lift_mod (w₀ : S ⊗[R] I) (h : y ∣ multiplyTensor I w₀) :
    ∃ v w, w₀ = u.baseChange S v + y • w := by
  obtain ⟨t, e⟩ := TensorProduct.exists_finset w₀
  rw [← Finset.sum_attach] at e
  subst w₀
  exact lift_sum_mod u g hg hflat hsurj (fun i : ↥t => i.1.2) (fun i => i.1.1) h

variable (hu : ∀ a : J, (u a : R) = x * a) (hy : IsRegular y)
include hu hy

private lemma lift_mod_pow (n : ℕ) (hx : y ^ n ∣ algebraMap R S x)
    (w₀ : S ⊗[R] I) (h : y ^ n ∣ multiplyTensor I w₀) :
    ∃ v w, w₀ = u.baseChange S v + y ^ n • w := by
  induction n generalizing w₀ with
  | zero => exact ⟨0, w₀, by simp⟩
  | succ n ih =>
    rw [pow_succ'] at hx h ⊢
    obtain ⟨v, w, rfl⟩ := lift_mod u g hg hflat hsurj w₀ (dvd_of_mul_right_dvd h)
    rw [map_add, multiplyTensor_baseChange u hu, map_smul, smul_eq_mul,
      dvd_add_right (dvd_mul_of_dvd_left hx _)] at h
    obtain ⟨a, ha⟩ := h
    rw [mul_assoc] at ha
    obtain ⟨v', w', rfl⟩ := ih (dvd_of_mul_left_dvd hx) w ⟨a, hy.left ha⟩
    exact ⟨v + y • v', w', by rw [smul_add, map_add, map_smul, mul_smul, add_assoc]⟩

variable (hij : I ≤ J)

omit hg hflat hsurj hy in
private lemma scalar_map (w : S ⊗[R] I) :
    algebraMap R S x • w = u.baseChange S ((Submodule.inclusion hij).baseChange S w) := by
  induction w with
  | zero => simp
  | add a b ha hb => rw [smul_add, map_add, map_add, ha, hb]
  | tmul a b =>
    have h : u (Submodule.inclusion hij b) = x • b := Subtype.ext (hu _)
    rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, h, tmul_smul,
      IsScalarTower.algebraMap_smul]

variable {q : ℕ} (hx : algebraMap R S x = y ^ q)
include hij hx

private lemma kernel_lift (w₀ : S ⊗[R] I) (h : multiplyTensor I w₀ = 0) :
    ∃ v, multiplyTensor J v = 0 ∧ w₀ = u.baseChange S v := by
  obtain ⟨v, w, e⟩ := lift_mod_pow u g hg hflat hsurj hu hy q (dvd_of_eq hx.symm) w₀
    (h.symm ▸ dvd_zero _)
  rw [← hx, scalar_map u hu hij, ← map_add] at e
  refine ⟨_, ?_, e⟩
  rw [e, multiplyTensor_baseChange u hu, hx] at h
  exact (hy.pow q).left (h.trans (mul_zero _).symm)

private lemma kernel_zero_step [IsNoetherianRing R] [IsNoetherianRing S]
    (hm : algebraMap R S x ∈ (⊥ : Ideal S).jacobson)
    (ih : I < J → (multiplyTensor (S := S) J).ker = ⊥) :
    (multiplyTensor (S := S) I).ker = ⊥ := by
  rcases hij.lt_or_eq with h | h
  · rw [eq_bot_iff]
    intro w hw
    obtain ⟨v, hv, rfl⟩ := kernel_lift u g hg hflat hsurj hu hy hij hx w hw
    rw [← LinearMap.mem_ker, ih h, Submodule.mem_bot] at hv
    rw [hv, map_zero]
    exact zero_mem _
  · subst J
    refine Submodule.eq_bot_of_le_smul_of_le_jacobson_bot _ _
      (IsNoetherian.noetherian _) ?_ le_rfl
    intro w hw
    obtain ⟨v, hv, rfl⟩ := kernel_lift u g hg hflat hsurj hu hy hij hx w hw
    have e := scalar_map u hu hij v
    rw [show Submodule.inclusion hij = LinearMap.id from rfl,
      LinearMap.baseChange_id, LinearMap.id_apply] at e
    rw [← e]
    exact Submodule.smul_mem_smul hm hv

end

end FlatLift

open FlatLift TensorProduct in

lemma flat_of_flat_quotient {R S : Type*} [CommRing R] [CommRing S] [IsNoetherianRing R] [IsNoetherianRing S]
    (f : R →+* S) {x : R} {y : S} {q : ℕ} (hx : f x = y ^ q)
    (hm : f x ∈ (⊥ : Ideal S).jacobson) (hy : IsRegular y)
    (g : R ⧸ Ideal.span {x} →+* S ⧸ Ideal.span {y})
    (hg : ∀ a, g (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (f a))
    (hflat : g.Flat) : f.Flat := by
  let := f.toAlgebra
  change Module.Flat R S
  rw [Module.Flat.iff_lTensor_injective']
  intro I
  suffices h : (multiplyTensor (S := S) I).ker = ⊥ by
    intro a b hab
    apply LinearMap.ker_eq_bot.mp h
    exact congrArg (AlgebraTensorModule.rid R S S) hab
  
  have wf : WellFounded ((· > ·) : Ideal R → Ideal R → Prop) :=
    IsNoetherian.wf inferInstance
  induction I using wf.induction with
  | h I ih =>
    let J := Submodule.comap (LinearMap.mulLeft R x) I
    let u : J →ₗ[R] I := (LinearMap.mulLeft R x).restrict (fun _ h => h)
    have hij : I ≤ J := fun _ h => I.mul_mem_left x h
    refine kernel_zero_step u g hg hflat ?_ (fun _ => rfl) hy hij hx hm (ih J)
    rintro ⟨a, ha⟩ ha'
    change x ∣ a at ha'
    obtain ⟨b, rfl⟩ := ha'
    exact ⟨⟨b, ha⟩, rfl⟩

lemma flat_of_pow {R : Type*} [CommRing R] [IsRegularLocalRing R]
    (f : R →+* R) {q : ℕ} (hq : 0 < q) (hf : ∀ a, f a = a ^ q) : f.Flat := by
  induction he : embeddingDim R using Nat.strong_induction_on generalizing R with
  | h n ih =>
    rcases Nat.eq_zero_or_pos (embeddingDim R) with h | h
    · exact RingHom.Flat.of_isField (finrank_cotangentSpace_eq_zero_iff.mp h) f
    obtain ⟨z, hz, -⟩ := exists_partialParameters_span_maximalIdeal R
    let i : Fin (embeddingDim R) := ⟨0, h⟩
    let x := z i
    obtain ⟨_, he'⟩ := regular_quotient_singleton (hz.mem i) (hz.notMem_sq i)
    have := regular_isDomain R
    have hstable (I : Ideal R) : I ≤ I.comap f := by
      intro a ha
      rw [Ideal.mem_comap, hf]
      exact I.pow_mem_of_mem ha q hq
    let I := Ideal.span {x}
    let g := Ideal.quotientMap I f (hstable I)
    refine flat_of_flat_quotient f (hf x) ?_ (IsRegular.of_ne_zero (hz.ne_zero i)) g (fun _ => rfl) ?_
    · rw [jacobson_eq_maximalIdeal _ bot_ne_top]
      exact hstable _ (hz.mem i)
    · refine ih _ ?_ g ?_ rfl
      · dsimp only [I, x]
        omega
      · intro a
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
        change Ideal.Quotient.mk _ (f a) = _
        rw [hf, map_pow]

lemma mem_map_colon_of_flat {R S : Type*} [CommRing R] [CommRing S]
    {f : R →+* S} (hf : f.Flat) {I : Ideal R} {x : R} {y : S}
    (h : f x * y ∈ I.map f) :
    y ∈ (I.colon {x}).map f := by
  change f x * y ∈ Submodule.span S (f '' I) at h
  obtain ⟨t, ht, b, hb⟩ := (Submodule.mem_span_image_iff_exists_fun _).mp h
  have hsum : ∑ i : t, f (i : R) * (-b i) = -(f x * y) := by
    rw [← hb, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_neg, smul_eq_mul, mul_comm (b i)]
  obtain ⟨n, c, d, he, hz⟩ := flat_relation hf
    (fun i : Option t => i.elim x (↑·)) (fun i => i.elim y (fun j => -b j))
    (by rw [Fintype.sum_option]; exact add_eq_zero_iff_neg_eq.mpr hsum.symm)
  rw [show y = _ from he none]
  refine sum_mem fun j _ => Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem f ?_)
  specialize hz j
  simp only [Fintype.sum_option, Option.elim] at hz
  rw [Submodule.mem_colon_singleton, smul_eq_mul,
    add_eq_zero_iff_eq_neg.mp hz]
  exact neg_mem (sum_mem fun i _ => I.mul_mem_left _ (ht i.2))

lemma mem_of_mem_maximalIdeal_pow_sup {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {I : Ideal R} {y : R} (h : ∀ n : ℕ, y ∈ maximalIdeal R ^ n ⊔ I) : y ∈ I := by
  by_cases hi : I = ⊤
  · simp [hi]
  have := Ideal.Quotient.nontrivial_iff.mpr hi
  have hs := Ideal.Quotient.mk_surjective (I := I)
  have := of_surjective' _ hs
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.mem_bot,
    ← Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal (R ⧸ I)).ne_top,
    Ideal.mem_iInf]
  intro n
  rw [← map_maximalIdeal_of_surjective _ hs, ← Ideal.map_pow, ← Ideal.mem_comap,
    Ideal.comap_map_of_surjective' _ hs, Ideal.mk_ker]
  exact h n

section

variable {R : Type*} [CommRing R] [IsRegularLocalRing R]

private lemma mem_pow_sup_span_of_mem_colon {f : R →+* R} {q : ℕ} (hq : 0 < q) (hf : ∀ a, f a = a ^ q)
    {a b x y : R} {J : Ideal R}
    (hi : (Ideal.span {a}).colon {b} = J ⊔ Ideal.span {x}) (hx : x ∉ J)
    (hy : y ∈ (Ideal.span {a}).colon {b}) :
    y ∈ maximalIdeal R ^ q ⊔ Ideal.span {x} := by
  have hflat := flat_of_pow f hq hf
  have hx' : x ∈ (Ideal.span {a}).colon {b} :=
    hi.symm ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self x)
  rw [Submodule.mem_colon_singleton, smul_eq_mul, Ideal.mem_span_singleton] at hx' hy
  have ht : x ^ (q - 1) * y ∈ ((Ideal.span {a}).colon {b}).map f := by
    apply mem_map_colon_of_flat hflat
    rw [Ideal.map_span, Set.image_singleton, hf, hf, Ideal.mem_span_singleton]
    have hd := mul_dvd_mul (pow_dvd_pow_of_dvd hx' (q - 1)) hy
    rw [← pow_succ, Nat.sub_add_cancel hq, mul_pow] at hd
    convert hd using 1
    rw [← pow_sub_mul_pow b (show 1 ≤ q by omega), pow_one]
    ac_rfl
  rw [hi, Ideal.map_sup, Ideal.map_span, Set.image_singleton] at ht
  obtain ⟨s, hs, t, ht, e⟩ := Submodule.mem_sup.mp ht
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp ht
  have hmem : f x * (y - x * c) ∈ J.map f := by
    have he : f x * y = x * (s + f x * c) := by
      rw [e, ← mul_assoc x, ← pow_succ', Nat.sub_add_cancel hq, hf]
    rw [mul_sub, he, mul_add, mul_left_comm x (f x), add_sub_cancel_right]
    exact Ideal.mul_mem_left _ _ hs
  have hj : J.colon {x} ≤ maximalIdeal R := by
    apply le_maximalIdeal
    intro h
    have : (1 : R) ∈ J.colon {x} := h.symm ▸ Submodule.mem_top
    rw [Submodule.mem_colon_singleton, one_smul] at this
    exact hx this
  have hmap : (J.colon {x}).map f ≤ maximalIdeal R ^ q := by
    rw [Ideal.map_le_iff_le_comap]
    intro z hz
    rw [Ideal.mem_comap, hf]
    exact Ideal.pow_mem_pow (hj hz) _
  exact Submodule.mem_sup.mpr ⟨_, hmap (mem_map_colon_of_flat hflat hmem), _,
    Ideal.mem_span_singleton.mpr (dvd_mul_right x c), sub_add_cancel y (x * c)⟩

private lemma exists_span_colon (p : ℕ) [Fact p.Prime] [CharP R p] (a b : R) :
    ∃ x : R, (Ideal.span {a}).colon {b} = Ideal.span {x} := by
  let I := (Ideal.span {a}).colon {b}
  change ∃ _, I = _
  rcases (bot_le (a := I)).eq_or_lt with h | h
  · exact ⟨0, by simp [← h]⟩
  have wf : WellFounded ((· > ·) : Ideal R → Ideal R → Prop) :=
    IsNoetherian.wf inferInstance
  obtain ⟨J, hj, hmax⟩ := wf.has_min {J | J < I} ⟨_, h⟩
  obtain ⟨hle, x, hx, hx'⟩ := SetLike.lt_iff_le_and_exists.mp (show J < I from hj)
  have hxi := I.span_singleton_le_iff_mem.mpr hx
  have hi : J ⊔ Ideal.span {x} = I := by
    refine (sup_le hle hxi).eq_or_lt.resolve_right fun ht => hmax _ ht ?_
    exact SetLike.lt_iff_le_and_exists.mpr
      ⟨le_sup_left, x, Ideal.mem_sup_right (Ideal.mem_span_singleton_self x), hx'⟩
  refine ⟨x, le_antisymm ?_ hxi⟩
  intro y hy
  refine mem_of_mem_maximalIdeal_pow_sup fun n => ?_
  have hn : n < p ^ n := Nat.lt_pow_self (Fact.out (p := p.Prime)).one_lt
  have hle' : maximalIdeal R ^ (p ^ n) ⊔ Ideal.span {x} ≤ maximalIdeal R ^ n ⊔ Ideal.span {x} :=
    sup_le_sup (Ideal.pow_le_pow_right hn.le) le_rfl
  exact hle' (mem_pow_sup_span_of_mem_colon (lt_of_le_of_lt (Nat.zero_le _) hn) (iterateFrobenius_def p n)
    hi.symm hx' hy)

end

theorem uniqueFactorizationMonoid_of_regular (R : Type*) [CommRing R] [IsRegularLocalRing R]
    (p : ℕ) [Fact p.Prime] [CharP R p] : UniqueFactorizationMonoid R := by
  have := regular_isDomain R
  constructor
  intro a
  refine ⟨fun ha => ⟨ha.ne_zero, ha.not_isUnit, ?_⟩, Prime.irreducible⟩
  intro c b h
  obtain ⟨x, e⟩ := exists_span_colon p a b
  have dvd (z : R) : x ∣ z ↔ a ∣ z * b := by
    rw [← Ideal.mem_span_singleton, ← e, Submodule.mem_colon_singleton, smul_eq_mul,
      Ideal.mem_span_singleton]
  obtain ⟨y, hy⟩ := (dvd a).mpr (dvd_mul_right a b)
  rcases ha.isUnit_or_isUnit hy with h' | h'
  · right
    simpa using (dvd 1).mp h'.dvd
  · left
    have : a ∣ x := by
      rw [hy]
      simpa using mul_dvd_mul (dvd_refl x) (h'.dvd (a := 1))
    exact this.trans ((dvd c).mpr h)

theorem factorial_of_formallySmooth (k R : Type*) [Field k] [PerfectField k]
    [Fact (ringChar k).Prime] [CommRing R] [Algebra k R] [IsLocalRing R]
    [Algebra.EssFiniteType k R] (h : Algebra.FormallySmooth k R) :
    UniqueFactorizationMonoid R := by
  have := charP_of_injective_algebraMap (algebraMap k R).injective (ringChar k)
  have := (regular_iff_formallySmooth k R).mpr h
  exact uniqueFactorizationMonoid_of_regular R (ringChar k)

end OAI.RingTheory.LocalAlgebra
end


-- === MODULE OAI.AlgebraicGeometry.Resolution.Atlas.PolarIdeals ===
section

open OAI.RingTheory.CommonField OAI.RingTheory.LocalAlgebra

universe u

namespace OAI.AlgebraicGeometry.Resolution.Atlas

open Graded
namespace PolarIdeal

section Polar

variable {k K : Type*} [Field k] [Field K] [Algebra k K]
  {A B : Subalgebra k K} {M : Submodule k K}

def polar (A : Subalgebra k K) (M : Submodule k K) : Submodule k K :=
  A.toSubmodule / M

theorem mem_polar {x : K} : x ∈ polar A M ↔ ∀ y ∈ M, x * y ∈ A :=
  Submodule.mem_div_iff_forall_mul_mem

theorem mul_polar_le : M * polar A M ≤ A.toSubmodule := by
  rw [mul_comm]
  exact Submodule.le_div_iff_mul_le.mp le_rfl

theorem le_polar_polar : M ≤ polar A (polar A M) :=
  Submodule.le_div_iff_mul_le.mpr mul_polar_le

theorem one_mem_polar : 1 ∈ polar A M ↔ M ≤ A.toSubmodule :=
  Submodule.one_mem_div

theorem polar_le (h : 1 ∈ M) : polar A M ≤ A.toSubmodule := by
  intro x hx
  change x ∈ A
  simpa only [mul_one] using mem_polar.mp hx 1 h

theorem mem_of_relPrime [UniqueFactorizationMonoid A]
    {r s : A} (hrs : IsRelPrime r s) (hr : r ≠ 0)
    {x : K} (hrx : (r : K) * x ∈ A) (hsx : (s : K) * x ∈ A) :
    x ∈ A := by
  have hrsx : (⟨_, hrx⟩ : A) * s = r * ⟨_, hsx⟩ := by
    apply Subtype.ext
    change (r : K) * x * s = r * ((s : K) * x)
    ac_rfl
  obtain ⟨y, hy⟩ := hrs.dvd_of_dvd_mul_right ⟨_, hrsx⟩
  have : x = (y : K) := mul_left_cancel₀ (mt A.coe_eq_zero.mp hr) (congrArg Subtype.val hy)
  rw [this]
  exact y.property

theorem denominator_dvd [UniqueFactorizationMonoid A]
    (hm : 1 ∈ M) (h : polar A M ≠ 0) :
    ∃ d : A, (d : K) ∈ polar A M ∧ d ≠ 0 ∧
      ∀ y : A, (y : K) ∈ polar A M → d ∣ y := by
  obtain ⟨x, hx, h0⟩ := Submodule.ne_bot_iff _ |>.mp h
  obtain ⟨d, ⟨hd, hd0⟩, min⟩ := wellFounded_dvdNotUnit.has_min
    {d : A | (d : K) ∈ polar A M ∧ d ≠ 0}
    ⟨⟨x, polar_le hm hx⟩, hx, mt A.coe_eq_zero.mpr h0⟩
  refine ⟨d, hd, hd0, ?_⟩
  intro y hy
  obtain ⟨r, s, g, hrs, rfl, rfl⟩ :=
    UniqueFactorizationMonoid.exists_reduced_factors d hd0 y
  have hg0 : g ≠ 0 := left_ne_zero_of_mul hd0
  have hg : (g : K) ∈ polar A M := by
    rw [mem_polar]
    intro z hz
    apply mem_of_relPrime hrs (right_ne_zero_of_mul hd0)
    · rw [← mul_assoc, mul_comm (r : K)]
      exact mem_polar.mp hd z hz
    · rw [← mul_assoc, mul_comm (s : K)]
      exact mem_polar.mp hy z hz
  have hu : IsUnit r := by
    by_contra hnu
    exact min g ⟨hg, hg0⟩ ⟨hg0, r, hnu, rfl⟩
  exact mul_dvd_mul_left g hu.dvd

theorem one_mem_product [UniqueFactorizationMonoid A]
    (hm : 1 ∈ M) (h : polar A M ≠ 0) :
    1 ∈ polar A M * polar A (polar A M) := by
  obtain ⟨d, hd, hd0, dvd⟩ := denominator_dvd hm h
  have hd0' : (d : K) ≠ 0 := mt A.coe_eq_zero.mp hd0
  rw [← mul_inv_cancel₀ hd0']
  refine Submodule.mul_mem_mul hd (mem_polar.mpr ?_)
  intro y hy
  obtain ⟨z, hz⟩ := dvd ⟨y, polar_le hm hy⟩ hy
  rw [show y = (d : K) * z from congrArg Subtype.val hz, inv_mul_cancel_left₀ hd0']
  exact z.property

theorem stable_polar : Stable A (polar A M) :=
  (stable_self A).div M

theorem polar_extendSpan : polar A (extendSpan A M) = polar A M :=
  (stable_self A).div_extendSpan M

theorem finite_polar [IsNoetherianRing A] (h : M ≠ 0) :
    FinitelyGenerated A (polar A M) :=
  (finitelyGenerated_self A).div h

theorem extendSpan_polar (h : LocalizationOf A B) (hm : FinitelyGenerated A M) :
    extendSpan B (polar A M) = polar B M := by
  apply le_antisymm
  · apply stable_polar.extendSpan_le.mpr
    intro x hx
    exact mem_polar.mpr fun y hy ↦ h.le (mem_polar.mp hx y hy)
  · intro x hx
    obtain ⟨s, hs, hf, hs'⟩ := hm.exists_generators
    have hsub : (x * ·) '' s ⊆ B :=
      Set.image_subset_iff.mpr fun y hy ↦ mem_polar.mp hx _ (hs hy)
    obtain ⟨d, -, hu, hdr⟩ := h.exists_common_denominator (hf.image _) hsub
    apply ((stable_extendSpan ..).unit_mul_mem_iff hu).mp
    apply mem_extendSpan
    rw [← polar_extendSpan, hs', mem_polar]
    intro y hy
    induction hy using ringSpan_induction with
    | mem y hy =>
        rw [mul_assoc]
        exact hdr _ (Set.mem_image_of_mem _ hy)
    | zero => rw [mul_zero]; exact zero_mem _
    | add _ _ _ _ ih ih' => rw [mul_add]; exact add_mem ih ih'
    | mul _ hr _ _ ih => rw [mul_left_comm]; exact mul_mem hr ih

theorem ne_zero_mem_one (h : 1 ∈ M) : M ≠ 0 :=
  (Submodule.ne_bot_iff _).mpr ⟨_, h, one_ne_zero⟩

theorem polar_ne [IsFractionRing A K] (hm : FinitelyGenerated A M) :
    polar A M ≠ 0 := by
  have h : LocalizationOf A ⊤ := by
    refine ⟨le_top, fun x _ ↦ ?_⟩
    obtain ⟨⟨a, d⟩, hd⟩ := IsLocalization.surj (nonZeroDivisors A) x
    refine ⟨(d.val : K), d.val.prop, ⟨trivial, trivial, (IsLocalization.map_units K d).ne_zero⟩, ?_⟩
    rw [mul_comm, show x * (d.val : K) = a from hd]
    exact a.prop
  rw [← extendSpan_ne_zero (A := ⊤), extendSpan_polar h hm]
  exact ne_zero_mem_one (one_mem_polar.mpr (fun _ _ ↦ trivial))

theorem polar_polar_eq (h : 1 ∈ M) (hle : M ≤ A.toSubmodule) :
    polar A (polar A M) = A.toSubmodule := by
  apply le_antisymm (polar_le <| one_mem_polar.mpr hle)
  rw [← extendSpan_one]
  exact stable_polar.extendSpan_le.mpr <| Submodule.one_le.mpr <| le_polar_polar h

theorem unitSpan_pair [IsNoetherianRing A] [IsFractionRing A K]
    [UniqueFactorizationMonoid B] (h : LocalizationOf A B)
    (hm : FinitelyGenerated A M) (h1 : 1 ∈ M) :
    UnitSpan B (polar A M * polar A (polar A M)) := by
  refine unitSpan_iff.mpr ⟨?_, fun _ hx ↦ h.le (mul_polar_le hx)⟩
  rw [extendSpan_mul, extendSpan_polar h hm, extendSpan_polar h (finite_polar (ne_zero_mem_one h1))]
  rw [← polar_extendSpan (M := polar A M), extendSpan_polar h hm]
  apply one_mem_product h1
  rw [← extendSpan_polar h hm, extendSpan_ne_zero]
  exact polar_ne hm

end Polar

variable {k K ι : Type u} [Field k] [Field K] [Algebra k K]
  {A : ι → Subalgebra k K} {a : ι → Submodule k K}

theorem polar_compatible (hA : IsBirational A)
    (ha : Compatible A a) (haf : ∀ i, FinitelyGenerated (A i) (a i)) :
    Compatible A (fun i ↦ polar (A i) (a i)) := by
  refine ⟨fun i j ↦ extendSpan_eq_of_localizationOf fun R _ h ↦ ?_⟩
  have hi := (hA.overlap i j).localization R h
  have hj := (hA.overlap j i).localization R (by rw [sup_comm]; exact h)
  have eq : extendSpan R (a i) = extendSpan R (a j) := by
    rw [← extendSpan_trans h.le, ha.agree i j, extendSpan_trans h.le]
  rw [extendSpan_polar hi (haf i), extendSpan_polar hj (haf j), ← polar_extendSpan, eq, polar_extendSpan]

theorem exists_generators (hA : IsBirational A) (j : ι) :
    ∃ V : Submodule k K, 1 ∈ V ∧ V ≤ (A j).toSubmodule ∧
      A j ≤ Algebra.adjoin k (V : Set K) ∧ ∀ i, FinitelyGenerated (A i) V := by
  obtain ⟨s, hs, he⟩ := Subalgebra.fg_def.mp ((A j).fg_iff_finiteType.mpr (hA.finiteType j))
  refine ⟨Submodule.span k (insert 1 s), Submodule.subset_span (Set.mem_insert ..),
    ?_, ?_, fun _ ↦ finitelyGenerated_span _ (hs.insert _)⟩
  · rw [Submodule.span_le, Set.insert_subset_iff, ← he]
    exact ⟨one_mem (Algebra.adjoin k s), Algebra.subset_adjoin⟩
  · exact he.ge.trans (Algebra.adjoin_mono
      (fun _ hx ↦ Submodule.subset_span (Set.mem_insert_of_mem 1 hx)))

end PolarIdeal
open PolarIdeal

theorem exists_coxSystem
    {k K ι : Type u} [Field k] [Field K] [Algebra k K] [Fintype ι]
    {A : ι → Subalgebra k K} {a : ι → Submodule k K}
    [PerfectField k] [Fact (ringChar k).Prime] (hA : IsBirational A) (ha : IsMarking A a)
    (hs : ∀ i, SmoothOff (A i) (a i)) :
    ∃ (J : Type u) (_ : Fintype J) (M : ι → J → Submodule k K) (δ : ι → J),
      CoxSystem A a M δ := by
  choose V hv1 hv hvgen hvf using exists_generators hA
  have finiteType := hA.finiteType
  have fractionRing := hA.fractionRing
  have noeth (i) : IsNoetherianRing (A i) := Algebra.FiniteType.isNoetherianRing k _
  let D i j := polar (A i) (V j)
  let F i j := polar (A i) (D i j)
  let M (i : ι) : Option (ι ⊕ ι) → Submodule k K := fun q ↦ q.elim (a i) (Sum.elim (D i) (F i))
  have prod (i) : (∏ q, M i q) = a i * ∏ j, (D i j * F i j) := by
    rw [Fintype.prod_option, Fintype.prod_sum_type, Finset.prod_mul_distrib]
    rfl
  have fd (j i) : FinitelyGenerated (A i) (D i j) := finite_polar (ne_zero_mem_one (hv1 j))
  have nd (i j) : D i j ≠ 0 := polar_ne (hvf j i)
  have cd (j) : Compatible A (fun i ↦ D i j) :=
    polar_compatible hA (Compatible.const ..) (hvf j)
  refine ⟨_, inferInstance, M, fun i ↦ some (.inr i), {
    ne_zero := ?_
    stable := ?_
    finitelyGenerated := ?_
    compatible := ?_
    prod_le := ?_
    prod_unit := ?_
    diagonal := fun i ↦ polar_polar_eq (hv1 i) (hv i)
    one_mem := fun i _ ↦ le_polar_polar (hv1 i)
    generates_chart := fun i ↦ (hvgen i).trans (Algebra.adjoin_mono fun _ hx _ ↦ le_polar_polar hx)
  }⟩
  · rintro i (_ | j | j)
    · exact ha.ne_zero i
    · exact nd i j
    · exact polar_ne (fd j i)
  · rintro i (_ | j | j)
    · exact ha.stable i
    · exact stable_polar
    · exact stable_polar
  · rintro i (_ | j | j)
    · exact finitelyGenerated_of_le (ha.le i)
    · exact fd j i
    · exact finite_polar (nd i j)
  · rintro (_ | j | j)
    · exact ha.toCompatible
    · exact cd j
    · exact polar_compatible hA (cd j) (fd j)
  · intro i
    rw [prod]
    exact (ha.stable i).mul_le (prod_le_toSubmodule fun _ _ ↦ mul_polar_le)
  · intro i R _ hle hu
    obtain ⟨S, _, h, hd⟩ := exists_localizationOf_dominatedBy hle
    have hus : UnitSpan S (a i) := hd.of_unitSpan (fun _ hx ↦ h.le (ha.le i hx)) hu
    have := h.essFiniteType
    have := factorial_of_formallySmooth k S (hs i S h hus)
    rw [prod]
    exact hu.mul (UnitSpan.prod fun j _ ↦ (unitSpan_pair h (hvf j i) (hv1 j)).extend hd.le)

end OAI.AlgebraicGeometry.Resolution.Atlas
end


namespace OAI.AlgebraicGeometry.Resolution.Atlas
open OAI.RingTheory.CommonField Graded

theorem exists_resolving_center_of_affine
    (hAff : ∀ {k K J : Type} [Field k] [PerfectField k] [Fact (ringChar k).Prime] [Field K] [Algebra k K] [Fintype J] (A : Subalgebra k K) [Algebra.FiniteType k A] [IsFractionRing A K] (P : (J → ℕ) → Submodule k K) (a : Submodule k K), OAI.AlgebraicGeometry.Resolution.Graded.IsGrading A P → OAI.AlgebraicGeometry.Resolution.Graded.FiniteHomogeneousSpan A P a → a ≠ 0 → OAI.AlgebraicGeometry.Resolution.Graded.SmoothOff A a → ∃ I : Submodule k K, OAI.AlgebraicGeometry.Resolution.Graded.FiniteHomogeneousSpan A P I ∧ I ≠ 0 ∧ OAI.AlgebraicGeometry.Resolution.Graded.Resolves A a I)
    {k K ι : Type} [Field k] [PerfectField k] [Fact (ringChar k).Prime]
    [Field K] [Algebra k K] [Finite ι] [Nonempty ι]
    (A : ι → Subalgebra k K) (a : ι → Submodule k K)
    (hA : IsBirational A) (ha : IsMarking A a) (hs : ∀ i, SmoothOff (A i) (a i)) :
    ∃ I, IsMarking A I ∧ ∀ i, Resolves (A i) (a i) (I i) := by
  let := Fintype.ofFinite ι
  obtain ⟨J, _, M, δ, hM⟩ := exists_coxSystem hA ha hs
  obtain ⟨L, _, _, ⟨β⟩⟩ := RationalExtension.exists_extension k K J
  obtain ⟨B, b, hB⟩ := exists_coxEnvelope hA ha hs hM β
  have := hB.finiteType
  have := hB.fractionRing
  obtain ⟨H, hH, hH0, hres⟩ :=
    hAff B (β.homogeneousPart B) b hB.grading hB.isHomogeneous hB.ne_zero hB.smooth
  obtain ⟨I, hI⟩ := exists_coxCenter ha hM hB hH hH0
  exact ⟨I, hI.mark, hI.resolves hA ha hM hB hH hH0 hres⟩

end OAI.AlgebraicGeometry.Resolution.Atlas


theorem OMA.solution : OMA.R_AlgebraicGeometry_resolution_of_singularities_R1.H2 :=
  fun hAff => @OAI.AlgebraicGeometry.Resolution.Atlas.exists_resolving_center_of_affine hAff
