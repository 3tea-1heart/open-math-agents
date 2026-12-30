import OMAReductions.R_Green17_green_17_parts_ii_R3_H3_R1
import Mathlib
-- Adapted from Asad Shahab, Apache-2.0, https://github.com/Asad-Shahab/math-results/tree/6c50b9b112f7836a7ce1d2883a181dec80e10609
open OMA.R_Green17_green_17_parts_ii_R3_H3_R1
noncomputable section
section
namespace Green17
abbrev Sym3 := Fin 3
def ternaryAtomSupport (x y z : Sym3) : Prop :=
  (y = x ∧ z = x) ∨ (y = x+1 ∧ z = x+2)
instance (x y z : Sym3) : Decidable (ternaryAtomSupport x y z) :=
  inferInstanceAs (Decidable ((y = x ∧ z = x) ∨ (y = x+1 ∧ z = x+2)))
end Green17
end
section
open scoped BigOperators NNReal
open MeasureTheory ProbabilityTheory
namespace Green17
noncomputable def smoothPhase (t θ : ℝ) : ℂ :=
  Complex.exp ((t : ℂ) * (θ : ℂ) * Complex.I)
theorem smoothPhase_norm (t θ : ℝ) : ‖smoothPhase t θ‖ = 1 := by
  unfold smoothPhase
  rw [← Complex.ofReal_mul]
  exact Complex.norm_exp_ofReal_mul_I _
end Green17
end
section
open scoped BigOperators
namespace Green17
noncomputable def ternaryNoiseWeight (_ : Fin 3) : ℝ := 1/3
noncomputable def ternaryScaleA : ℝ := √((3:ℝ)/2)
noncomputable def ternaryScaleB : ℝ := √((1:ℝ)/2)
noncomputable def ternaryNoiseScore (k x : Fin 3) : ℝ :=
  if k = 0 then 1 else if k = 1 then
    (if x = 0 then ternaryScaleA else if x = 1 then -ternaryScaleA else 0)
  else (if x = 2 then -2*ternaryScaleB else ternaryScaleB)
theorem ternaryNoiseScore_orthogonal (k l : Fin 3) :
    (∑ x, ternaryNoiseWeight x * (ternaryNoiseScore k x * ternaryNoiseScore l x)) =
      if k=l then 1 else 0 := by
  have ha : ternaryScaleA^2 = 3/2 := Real.sq_sqrt (by norm_num)
  have hb : ternaryScaleB^2 = 1/2 := Real.sq_sqrt (by norm_num)
  fin_cases k <;> fin_cases l <;>
    norm_num +decide [Fin.sum_univ_three,ternaryNoiseWeight,ternaryNoiseScore] <;> nlinarith
end Green17
end
section
open scoped BigOperators ENNReal Topology
namespace Green17.CharacteristicRefinement
open Filter Set MeasureTheory 
open Classical
noncomputable def empiricalProbability {X Z : Type} [Fintype X] [MeasurableSpace Z]
    (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (h1 : ∑ x, w x = 1) (F : X → Z) :
    ProbabilityMeasure Z :=
  ⟨∑ x, ENNReal.ofReal (w x) • Measure.dirac (F x), by
    constructor
    rw [Measure.finsetSum_apply]
    simp only [Measure.smul_apply,Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply,smul_eq_mul,mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => hw x), h1, ENNReal.ofReal_one]⟩
theorem empiricalProbability_apply {X Z : Type} [Fintype X] [MeasurableSpace Z]
    (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (h1 : ∑ x, w x = 1) (F : X → Z)
    {s : Set Z} (hs : MeasurableSet s) :
    (empiricalProbability w hw h1 F : Measure Z) s =
      ENNReal.ofReal (∑ x, if F x ∈ s then w x else 0) := by
  change (∑ x, ENNReal.ofReal (w x) • Measure.dirac (F x)) s = _
  rw [Measure.finsetSum_apply, ENNReal.ofReal_sum_of_nonneg]
  · apply Finset.sum_congr rfl
    intro x _
    by_cases h : F x ∈ s <;>
      simp [Measure.smul_apply,Measure.dirac_apply',hs,Set.indicator,h]
  · intro x _
    split <;> simp [hw]
theorem empiricalProbability_toReal {X Z : Type} [Fintype X] [MeasurableSpace Z]
    (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (h1 : ∑ x, w x = 1) (F : X → Z)
    {s : Set Z} (hs : MeasurableSet s) :
    ((empiricalProbability w hw h1 F : Measure Z) s).toReal =
      ∑ x, if F x ∈ s then w x else 0 := by
  rw [empiricalProbability_apply _ _ _ _ hs, ENNReal.toReal_ofReal]
  exact Finset.sum_nonneg fun x _ => by split <;> simp [hw]
end Green17.CharacteristicRefinement
end
section
namespace Green17.PhaseHaar
theorem exists_character_ne_zero {A : Type} [AddCommGroup A] (x : A) (hx : x ≠ 0) :
    ∃ f : A →+ UnitAddCircle, f x ≠ 0 := by
  let m := addOrderOf x
  let t : ℝ := if m = 0 then 1/2 else 1/(m : ℝ)
  have ht : t ∈ Set.Ico (0 : ℝ) 1 := by
    by_cases hm : m = 0
    · norm_num [t,hm]
    · have hm1 : m ≠ 1 := fun he => hx (by have h := addOrderOf_nsmul_eq_zero x; rw [show addOrderOf x = 1 from he, one_nsmul] at h; exact h)
      have hgt : 1 < m := by omega
      have hreal : (1 : ℝ) < m := by exact_mod_cast hgt
      simp only [t,if_neg hm,Set.mem_Ico]
      exact ⟨by positivity,(div_lt_one (by linarith)).mpr hreal⟩
  have ht0 : t ≠ 0 := by
    unfold t
    split <;> positivity
  have htz : (t : UnitAddCircle) ≠ 0 := fun h =>
    ht0 ((AddCircle.coe_eq_zero_iff_of_mem_Ico ht).mp h)
  have hmt : (m : ℤ) • (t : UnitAddCircle) = 0 := by
    by_cases hm : m = 0
    · simp [hm]
    · have hz : (m : ℝ) ≠ 0 := by exact_mod_cast hm
      rw [← AddCircle.coe_zsmul, AddCircle.coe_eq_zero_iff]
      refine ⟨1,?_⟩
      simp [t,hm,zsmul_eq_mul,hz]
  let H := AddSubgroup.zmultiples x
  let e : ℤ →+ H := (zmultiplesHom A x).codRestrict H (fun n => ⟨n,rfl⟩)
  have he : Function.Surjective e := by
    rintro ⟨y,n,rfl⟩
    exact ⟨n,rfl⟩
  let g : ℤ →+ UnitAddCircle := zmultiplesHom UnitAddCircle (t : UnitAddCircle)
  have hk : e.ker ≤ g.ker := by
    intro n hn
    have hnx : n • x = 0 := congrArg Subtype.val hn
    obtain ⟨j,hj⟩ := addOrderOf_dvd_iff_zsmul_eq_zero.mpr hnx
    change n • (t : UnitAddCircle) = 0
    rw [show n = (m : ℤ) * j from hj, mul_comm, mul_smul, hmt, smul_zero]
  let h := e.liftOfSurjective he ⟨g,hk⟩
  obtain ⟨f,hf⟩ := (Module.Baer.of_divisible UnitAddCircle).extension_property_addMonoidHom
    H.subtype Subtype.val_injective h
  refine ⟨f,?_⟩
  have hf1 := DFunLike.congr_fun hf (e 1)
  have hl : h (e 1) = g 1 := by simp [h]
  have h1 : ((e 1 : H) : A) = x := one_zsmul _
  change f ((e 1 : H) : A) = h (e 1) at hf1
  rw [h1,hl] at hf1
  exact hf1.trans_ne (by simpa [g] using htz)
theorem exists_quotient_character_separating {A : Type} [AddCommGroup A]
    (R : AddSubgroup A) {x : A} (hx : x ∉ R) :
    ∃ f : A →+ UnitAddCircle, (∀ r ∈ R, f r = 0) ∧ f x ≠ 0 := by
  have hx' : (x : A ⧸ R) ≠ 0 := fun h => hx ((QuotientAddGroup.eq_zero_iff x).mp h)
  obtain ⟨f,hf⟩ := exists_character_ne_zero (x : A ⧸ R) hx'
  refine ⟨f.comp (QuotientAddGroup.mk' R), ?_, hf⟩
  intro r hr
  change f (r : A ⧸ R) = 0
  rw [(QuotientAddGroup.eq_zero_iff r).mpr hr,map_zero]
end Green17.PhaseHaar
end
section
open MeasureTheory BoundedContinuousFunction
open scoped Topology
namespace Green17.PhaseHaar
section
variable {X A : Type} [TopologicalSpace X] [Group A]
variable (φ : A →* (X → Circle)) (hφ : ∀ a, Continuous (φ a))
noncomputable def circleCoordinate (a : A) : X →ᵇ ℂ where
  toFun x := φ a x
  continuous_toFun := continuous_subtype_val.comp (hφ a)
  map_bounded' := ⟨2, fun x y => (dist_le_norm_add_norm _ _).trans (by simpa only [Circle.norm_coe] using (show (1:ℝ)+1 ≤ 2 from le_of_eq (by ring)))⟩
@[simp] theorem circleCoordinate_apply (a : A) (x : X) :
    circleCoordinate φ hφ a x = (φ a x : ℂ) := rfl
private noncomputable def circleCoordinates : A →* (X →ᵇ ℂ) where
  toFun := circleCoordinate φ hφ
  map_one' := by ext x; simp
  map_mul' a b := by ext x; simp
private noncomputable def circleAlgebra : MonoidAlgebra ℂ A →ₐ[ℂ] (X →ᵇ ℂ) :=
  MonoidAlgebra.lift ℂ (X →ᵇ ℂ) A (circleCoordinates φ hφ)
private theorem circleAlgebra_apply (w : MonoidAlgebra ℂ A) (x : X) :
    circleAlgebra φ hφ w x = w.coeff.sum (fun a z => z * (φ a x : ℂ)) := by
  simp [circleAlgebra, circleCoordinates, MonoidAlgebra.lift_apply, Finsupp.sum, smul_eq_mul]
private theorem star_mem_circleAlgebra_range {f : X →ᵇ ℂ}
    (hf : f ∈ (circleAlgebra φ hφ).range) : star f ∈ (circleAlgebra φ hφ).range := by
  obtain ⟨w,rfl⟩ := hf
  let z := w.map (starRingEnd ℂ).toAddMonoidHom
  let e : A ↪ A := ⟨Inv.inv, inv_injective⟩
  refine ⟨.ofCoeff <| z.coeff.embDomain e,?_⟩
  ext x
  simp [circleAlgebra_apply,Finsupp.sum_embDomain,z,Finsupp.sum_mapRange_index,e,
    -Circle.coe_inv, Circle.coe_inv_eq_conj]
private noncomputable def circlePolynomials : StarSubalgebra ℂ (X →ᵇ ℂ) where
  toSubalgebra := (circleAlgebra φ hφ).range
  star_mem' := star_mem_circleAlgebra_range φ hφ
private theorem circleCoordinate_mem (a : A) :
    circleCoordinate φ hφ a ∈ circlePolynomials φ hφ := by
  refine ⟨.single a 1,?_⟩
  ext x
  simp [circleAlgebra_apply]
include hφ in
theorem measure_ext_of_circle_moments [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    (hsep : ∀ x y : X, x ≠ y → ∃ a, φ a x ≠ φ a y)
    {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ a, (∫ x, (φ a x : ℂ) ∂μ) = ∫ x, (φ a x : ℂ) ∂ν) : μ = ν := by
  apply ext_of_forall_mem_subalgebra_integral_eq_of_polish
    (A := circlePolynomials φ hφ)
  · intro x y hne
    obtain ⟨a, ha⟩ := hsep x y hne
    use circleCoordinate φ hφ a
    simp only [StarSubalgebra.coe_toSubalgebra, StarSubalgebra.coe_map, Set.mem_image,
      SetLike.mem_coe, exists_exists_and_eq_and, ne_eq]
    exact ⟨⟨circleCoordinate φ hφ a,circleCoordinate_mem φ hφ a,rfl⟩,
      fun he => ha (Circle.coe_injective he)⟩
  · intro g hg
    change g ∈ (circleAlgebra φ hφ).range at hg
    obtain ⟨w,hw⟩ := hg
    rw [← hw]
    change (∫ x, circleAlgebra φ hφ w x ∂μ) = ∫ x, circleAlgebra φ hφ w x ∂ν
    simp only [circleAlgebra_apply]
    have hs (ρ : Measure X) [IsFiniteMeasure ρ] :
        (∫ x, w.coeff.sum (fun a z => z * (φ a x : ℂ)) ∂ρ) =
          w.coeff.sum (fun a z => ∫ x, z * (φ a x : ℂ) ∂ρ) :=
      integral_finsetSum _ (fun a _ => ((circleCoordinate φ hφ a).integrable ρ).const_mul _)
    rw [hs μ,hs ν]
    exact Finset.sum_congr rfl (fun a _ => by simp [integral_const_mul,h])
end
end Green17.PhaseHaar
end
section
open MeasureTheory Set
namespace Green17.PhaseHaar
variable {A : Type} [AddCommGroup A]
def phaseDual (R : AddSubgroup A) : AddSubgroup (A → UnitAddCircle) where
  carrier := {p | (∀ a b, p (a+b) = p a + p b) ∧ (∀ r ∈ R, p r = 0)}
  zero_mem' := by simp
  add_mem' := by
    rintro p q ⟨hp,hpR⟩ ⟨hq,hqR⟩
    exact ⟨fun a b => by simp [Pi.add_apply,hp,hq,add_add_add_comm],
      fun r hr => by simp [Pi.add_apply,hpR r hr,hqR r hr]⟩
  neg_mem' := by
    rintro p ⟨hp,hpR⟩
    exact ⟨fun a b => by simp [Pi.neg_apply,hp,add_comm], fun r hr => by simp [Pi.neg_apply,hpR r hr]⟩
theorem phaseDual_isClosed (R : AddSubgroup A) : IsClosed (phaseDual R : Set (A → UnitAddCircle)) := by
  change IsClosed {p : A → UnitAddCircle | (∀ a b, p (a+b) = p a + p b) ∧ (∀ r ∈ R, p r = 0)}
  have h : {p : A → UnitAddCircle | (∀ a b, p (a+b) = p a + p b) ∧ (∀ r ∈ R, p r = 0)} =
      (⋂ a : A, ⋂ b : A, {p | p (a+b) = p a + p b}) ∩
        (⋂ r : R, {p | p r = 0}) := by
    ext p
    simp
  rw [h]
  apply IsClosed.inter
  · exact isClosed_iInter fun a => isClosed_iInter fun b =>
      isClosed_eq (continuous_apply (a+b)) ((continuous_apply a).add (continuous_apply b))
  · exact isClosed_iInter fun r => isClosed_eq (continuous_apply (r : A)) continuous_const
noncomputable instance phaseDual_compact (R : AddSubgroup A) : CompactSpace (phaseDual R) := by
  let : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  exact isCompact_iff_compactSpace.mp (phaseDual_isClosed R).isCompact
noncomputable instance phaseDual_polish [Countable A] (R : AddSubgroup A) :
    PolishSpace (phaseDual R) := by
  let : PolishSpace UnitAddCircle :=
    (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).isClosedEmbedding.polishSpace
  exact (phaseDual_isClosed R).polishSpace
theorem continuous_evalPhase (R : AddSubgroup A) (a : A) :
    Continuous (fun p : phaseDual R => AddCircle.toCircle (p.val a)) :=
  AddCircle.continuous_toCircle.comp ((continuous_apply a).comp continuous_subtype_val)
theorem phaseDual_separates (R : AddSubgroup A) :
    ∀ p q : phaseDual R, p ≠ q →
      ∃ a, AddCircle.toCircle (p.val a) ≠ AddCircle.toCircle (q.val a) := by
  intro p q hpq
  by_contra! h
  apply hpq
  exact Subtype.ext (funext fun a => AddCircle.injective_toCircle one_ne_zero (h a))
def pullbackPhase {B : Type} [AddCommGroup B]
    (R : AddSubgroup A) (S : AddSubgroup B) (f : A →+ B)
    (hf : ∀ r ∈ R, f r ∈ S) : phaseDual S →+ phaseDual R where
  toFun p := ⟨fun a => p.val (f a), ⟨fun a b => by
      change p.val (f (a+b)) = p.val (f a) + p.val (f b)
      rw [map_add,p.property.1],
      fun r hr => p.property.2 _ (hf r hr)⟩⟩
  map_zero' := rfl
  map_add' _ _ := rfl
theorem continuous_pullbackPhase {B : Type} [AddCommGroup B]
    (R : AddSubgroup A) (S : AddSubgroup B) (f : A →+ B)
    (hf : ∀ r ∈ R, f r ∈ S) : Continuous (pullbackPhase R S f hf) := by
  apply Continuous.subtype_mk
  change Continuous (fun p : phaseDual S => fun a : A => p.val (f a))
  exact continuous_pi (fun a => (continuous_apply (f a)).comp continuous_subtype_val)
theorem phaseDual_haar_moment (R : AddSubgroup A)
    [MeasurableSpace (phaseDual R)] [BorelSpace (phaseDual R)]
    [MeasurableAdd₂ (phaseDual R)]
    (μ : Measure (phaseDual R)) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]
    (a : A) :
    (∫ p, (AddCircle.toCircle (p.val a) : ℂ) ∂μ) =
       @ite ℂ (a ∈ R) (Classical.propDecidable _) 1 0 := by
  classical
  by_cases ha : a ∈ R
  · simp only [if_pos ha]
    have he : (fun p : phaseDual R => (AddCircle.toCircle (p.val a) : ℂ)) =
        fun _ => 1 := by funext p; simp [p.property.2 a ha]
    simp [he]
  · simp only [if_neg ha]
    obtain ⟨f,hf,hne⟩ := exists_quotient_character_separating R ha
    let z : phaseDual R := ⟨f,⟨f.map_add,hf⟩⟩
    have hz : (AddCircle.toCircle (z.val a) : ℂ) ≠ 1 := by
      intro hz'
      apply hne
      exact AddCircle.injective_toCircle one_ne_zero
        ((Circle.coe_eq_one.mp hz').trans AddCircle.toCircle_zero.symm)
    let g (p : phaseDual R) : ℂ := AddCircle.toCircle (p.val a)
    change (∫ p, g p ∂μ) = 0
    have hmul : (fun p => g (z+p)) = fun p => g z * g p := by
      funext p
      exact congrArg (fun t : Circle => (t : ℂ)) (AddCircle.toCircle_add (z.val a) (p.val a))
    have hh := MeasureTheory.integral_add_left_eq_self (μ := μ) g z
    rw [hmul,integral_const_mul] at hh
    apply (mul_eq_zero.mp _).resolve_left (sub_ne_zero.mpr hz)
    rw [sub_mul,one_mul,hh,sub_self]
theorem phaseDual_measure_ext [Countable A] (R : AddSubgroup A)
    [MeasurableSpace (phaseDual R)] [BorelSpace (phaseDual R)]
    {μ ν : Measure (phaseDual R)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ a : A, (∫ p, (AddCircle.toCircle (p.val a) : ℂ) ∂μ) =
      ∫ p, (AddCircle.toCircle (p.val a) : ℂ) ∂ν) : μ = ν := by
  let φ : Multiplicative A →* (phaseDual R → Circle) := {
    toFun := fun a p => AddCircle.toCircle (p.val a.toAdd)
    map_one' := by
      funext p
      exact congrArg _ (p.property.2 0 R.zero_mem) |>.trans AddCircle.toCircle_zero
    map_mul' := by
      intro a b
      funext p
      change AddCircle.toCircle (p.val (a.toAdd+b.toAdd)) = _
      rw [p.property.1, AddCircle.toCircle_add]
      rfl }
  exact measure_ext_of_circle_moments φ (fun a => continuous_evalPhase R a.toAdd)
    (phaseDual_separates R) h
end Green17.PhaseHaar
end
section
open MeasureTheory Set
open scoped ENNReal
namespace Green17
namespace PrefixHitting
theorem map_add_prod_leftInvariant {A G : Type} [MeasurableSpace A]
    [AddGroup G] [MeasurableSpace G] [MeasurableAdd₂ G]
    (μ : Measure A) [IsProbabilityMeasure μ] (ν : Measure G) [SFinite ν] [ν.IsAddLeftInvariant]
    (T : A → G) (hT : Measurable T) :
    (μ.prod ν).map (fun z : A × G => T z.1 + z.2) = ν := by
  ext s hs
  have hmap : Measurable (fun z : A × G => T z.1 + z.2) :=
    (hT.comp measurable_fst).add measurable_snd
  rw [Measure.map_apply hmap hs, Measure.prod_apply (hs.preimage hmap)]
  have h (x : A) : ν ((fun y : G => (x,y)) ⁻¹' ((fun z : A × G => T z.1 + z.2) ⁻¹' s)) = ν s :=
    measure_preimage_add ν (T x) s
  simp [h]
end PrefixHitting
end Green17
end
section
open MeasureTheory Set
open scoped ENNReal Topology
namespace Green17
namespace PrefixHitting
def chargesNeighborhoods {A : Type} [TopologicalSpace A] [MeasurableSpace A]
    (μ : Measure A) (a : A) : Prop :=
  ∀ U : Set A, IsOpen U → a ∈ U → 0 < μ U
theorem chargesNeighborhoods_of_openPos {A : Type} [TopologicalSpace A] [MeasurableSpace A]
    (μ : Measure A) [μ.IsOpenPosMeasure] (a : A) : chargesNeighborhoods μ a :=
  fun U hU ha => hU.measure_pos μ ⟨a,ha⟩
theorem chargesNeighborhoods_map {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    [MeasurableSpace A] [MeasurableSpace B] [BorelSpace B]
    (μ : Measure A) (f : A → B) (hm : Measurable f) (hf : Continuous f)
    (a : A) (ha : chargesNeighborhoods μ a) :
    chargesNeighborhoods (μ.map f) (f a) := by
  intro V hV hv
  rw [Measure.map_apply hm hV.measurableSet]
  exact ha _ (hV.preimage hf) hv
theorem chargesNeighborhoods_prod {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    [MeasurableSpace A] [MeasurableSpace B] [BorelSpace A] [BorelSpace B]
    (μ : Measure A) (ν : Measure B) [SFinite ν] (a : A) (b : B)
    (ha : chargesNeighborhoods μ a) (hb : chargesNeighborhoods ν b) :
    chargesNeighborhoods (μ.prod ν) (a,b) := by
  intro U hU hmem
  have hU' : U ∈ 𝓝 (a,b) := hU.mem_nhds hmem
  rw [nhds_prod_eq] at hU'
  obtain ⟨s,hs,t,ht,hst⟩ := Filter.mem_prod_iff.mp hU'
  obtain ⟨s',hs's,hs'o,hs'a⟩ := mem_nhds_iff.mp hs
  obtain ⟨t',ht't,ht'o,ht'b⟩ := mem_nhds_iff.mp ht
  have hsub : s' ×ˢ t' ⊆ U := (Set.prod_mono hs's ht't).trans hst
  apply lt_of_lt_of_le _ (measure_mono hsub)
  rw [Measure.prod_prod]
  exact ENNReal.mul_pos (ha s' hs'o hs'a).ne' (hb t' ht'o ht'b).ne'
theorem triple_zero_neighborhood {G : Type} [Zero G] [TopologicalSpace G] [MeasurableSpace G]
    (ν : Measure (G × G × G)) (hν : chargesNeighborhoods ν (0,0,0)) :
    ∀ V : Set G, IsOpen V → 0 ∈ V → 0 < ν (V ×ˢ (V ×ˢ V)) :=
  fun _ hV hv => hν _ (hV.prod (hV.prod hV)) ⟨hv,hv,hv⟩
end PrefixHitting
end Green17
end
section
open MeasureTheory Set TopologicalSpace
namespace Green17.PhaseHaar
variable {A : Type} [AddCommGroup A] [Countable A]
instance phaseDual_measurable (R : AddSubgroup A) : MeasurableSpace (phaseDual R) :=
  borel (phaseDual R)
instance phaseDual_borel (R : AddSubgroup A) : BorelSpace (phaseDual R) := ⟨rfl⟩
variable (R : AddSubgroup A)
def dualFullCompact : PositiveCompacts (phaseDual R) :=
  ⟨⟨univ,isCompact_univ⟩,by simp⟩
noncomputable def phaseHaar : Measure (phaseDual R) :=
  Measure.addHaarMeasure (dualFullCompact R)
instance phaseHaar_prob : IsProbabilityMeasure (phaseHaar R) := by
  refine ⟨?_⟩
  exact Measure.addHaarMeasure_self (K₀ := dualFullCompact R)
instance phaseHaar_invariant : (phaseHaar R).IsAddLeftInvariant := by
  unfold phaseHaar
  infer_instance
instance phaseHaar_isHaar : (phaseHaar R).IsAddHaarMeasure := by
  unfold phaseHaar
  infer_instance
omit [Countable A] in
theorem phaseHaar_charges_zero : PrefixHitting.chargesNeighborhoods (phaseHaar R) 0 :=
  PrefixHitting.chargesNeighborhoods_of_openPos _ _
theorem phaseHaar_moment (a : A) :
    (∫ p, (AddCircle.toCircle (p.val a) : ℂ) ∂(phaseHaar R)) =
      @ite ℂ (a ∈ R) (Classical.propDecidable _) 1 0 :=
  phaseDual_haar_moment R _ a
theorem eq_phaseHaar_of_moments (μ : Measure (phaseDual R)) [IsFiniteMeasure μ]
    (h : ∀ a : A, (∫ p, (AddCircle.toCircle (p.val a) : ℂ) ∂μ) =
      @ite ℂ (a ∈ R) (Classical.propDecidable _) 1 0) : μ = phaseHaar R :=
  phaseDual_measure_ext R (fun a => (h a).trans (phaseHaar_moment R a).symm)
theorem map_pullbackPhase_haar {B : Type} [AddCommGroup B] [Countable B]
    (S : AddSubgroup B) (f : A →+ B) (hf : ∀ r ∈ R, f r ∈ S)
    (hpre : ∀ a, f a ∈ S ↔ a ∈ R) :
    (phaseHaar S).map (pullbackPhase R S f hf) = phaseHaar R := by
  have hm := (continuous_pullbackPhase R S f hf).measurable
  have : IsProbabilityMeasure ((phaseHaar S).map (pullbackPhase R S f hf)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  apply eq_phaseHaar_of_moments
  intro a
  have hg : Measurable (fun p : phaseDual R => (AddCircle.toCircle (p.val a) : ℂ)) :=
    (continuous_subtype_val.comp (continuous_evalPhase R a)).measurable
  rw [integral_map hm.aemeasurable hg.aestronglyMeasurable]
  change (∫ p, (AddCircle.toCircle (p.val (f a)) : ℂ) ∂(phaseHaar S)) = _
  rw [phaseHaar_moment]
  by_cases ha : a ∈ R
  · simp only [if_pos ha,if_pos ((hpre a).mpr ha)]
  · simp only [if_neg ha,if_neg ((hpre a).not.mpr ha)]
end Green17.PhaseHaar
end
section
open MeasureTheory
open scoped BigOperators
namespace Green17.PhaseHaar
variable {G S B : Type} [AddCommGroup G] [AddCommGroup B]
def phaseResonance (F : G →+ (S → B)) (D : Set (Fin 3 → S)) :
    AddSubgroup (Fin 3 → G) :=
  (show (Fin 3 → G) →+ (D → B) from
    { toFun := fun a d => ∑ j, F (a j) (d.val j)
      map_zero' := by ext d; simp
      map_add' := by intro a b; ext d; simp [Finset.sum_add_distrib] }).ker
def roleEmbed (j : Fin 3) : G →+ (Fin 3 → G) where
  toFun g k := if j = k then g else 0
  map_zero' := by funext k; simp
  map_add' g h := by funext k; by_cases h : j = k <;> simp [h]
def phaseSum : (Fin 3 → G) →+ G where
  toFun a := ∑ j, a j
  map_zero' := by simp
  map_add' := by intro a b; simp [Finset.sum_add_distrib]
@[simp] theorem phaseSum_roleEmbed (j : Fin 3) (g : G) :
    phaseSum (roleEmbed j g) = g := by
  change (∑ k : Fin 3, if j = k then g else 0) = g
  simp
theorem resonance_sum_zero (F : G →+ (S → B)) (hF : Function.Injective F)
    (D : Set (Fin 3 → S)) (hD : ∀ s, (fun _ => s) ∈ D)
    (a : Fin 3 → G) (ha : a ∈ phaseResonance F D) : phaseSum a = 0 := by
  apply hF
  funext x
  have hz : (fun d : D => ∑ j, F (a j) (d.val j)) = 0 := ha
  have hx := congrFun hz ⟨fun _ => x,hD x⟩
  change (∑ j, F (a j) x) = 0 at hx
  change F (∑ j, a j) x = F 0 x
  rw [map_sum,map_zero]
  exact hx
theorem roleEmbed_mem_resonance_iff (F : G →+ (S → B)) (hF : Function.Injective F)
    (D : Set (Fin 3 → S)) (hD : ∀ s, (fun _ => s) ∈ D)
    (j : Fin 3) (g : G) : roleEmbed j g ∈ phaseResonance F D ↔ g = 0 := by
  constructor
  · intro h
    simpa using resonance_sum_zero F hF D hD _ h
  · rintro rfl
    rw [map_zero]
    exact (phaseResonance F D).zero_mem
variable [Countable G]
noncomputable def phaseRole (F : G →+ (S → B)) (D : Set (Fin 3 → S)) (j : Fin 3) :
    phaseDual (phaseResonance F D) →+ phaseDual (⊥ : AddSubgroup G) :=
  pullbackPhase (⊥ : AddSubgroup G) (phaseResonance F D) (roleEmbed j) <| by
    intro r hr
    have : r = 0 := hr
    rw [this,map_zero]
    exact (phaseResonance F D).zero_mem
theorem map_phaseRole_haar (F : G →+ (S → B)) (hF : Function.Injective F)
    (D : Set (Fin 3 → S)) (hD : ∀ s, (fun _ => s) ∈ D) (j : Fin 3) :
    (phaseHaar (phaseResonance F D)).map (phaseRole F D j) = phaseHaar (⊥ : AddSubgroup G) := by
  apply map_pullbackPhase_haar
  exact roleEmbed_mem_resonance_iff F hF D hD j
noncomputable def phaseDiagonal (F : G →+ (S → B)) (hF : Function.Injective F)
    (D : Set (Fin 3 → S)) (hD : ∀ s, (fun _ => s) ∈ D) :
    phaseDual (⊥ : AddSubgroup G) →+ phaseDual (phaseResonance F D) :=
  pullbackPhase (phaseResonance F D) ⊥ phaseSum fun r hr => resonance_sum_zero F hF D hD r hr
omit [Countable G] in
theorem phaseRole_diagonal (F : G →+ (S → B)) (hF : Function.Injective F)
    (D : Set (Fin 3 → S)) (hD : ∀ s, (fun _ => s) ∈ D) (j : Fin 3)
    (p : phaseDual (⊥ : AddSubgroup G)) :
    phaseRole F D j (phaseDiagonal F hF D hD p) = p := by
  apply Subtype.ext
  funext g
  change p.val (phaseSum (roleEmbed j g)) = p.val g
  rw [phaseSum_roleEmbed]
theorem map_phase_common_add (F : G →+ (S → B)) (hF : Function.Injective F)
    (D : Set (Fin 3 → S)) (hD : ∀ s, (fun _ => s) ∈ D) :
    ((phaseHaar (⊥ : AddSubgroup G)).prod (phaseHaar (phaseResonance F D))).map
      (fun q => phaseDiagonal F hF D hD q.1 + q.2) = phaseHaar (phaseResonance F D) := by
  apply PrefixHitting.map_add_prod_leftInvariant
  apply Continuous.measurable
  exact continuous_pullbackPhase _ _ _ _
end Green17.PhaseHaar
end
section
open MeasureTheory Filter BoundedContinuousFunction
open scoped Topology
namespace Green17.PhaseHaar
variable {A : Type} [AddCommGroup A] [Countable A]
noncomputable def phaseTest (R : AddSubgroup A) (a : A) :
    phaseDual R →ᵇ ℂ :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun p => AddCircle.toCircle (p.val a),
      continuous_subtype_val.comp (continuous_evalPhase R a)⟩
omit [Countable A] in
@[simp] theorem phaseTest_apply (R : AddSubgroup A) (a : A) (p : phaseDual R) :
    phaseTest R a p = (AddCircle.toCircle (p.val a) : ℂ) := rfl
end Green17.PhaseHaar
end
section
open Filter
open scoped BigOperators Topology
namespace Green17
abbrev TernaryAtom := Fin 3 × Bool
def ternaryRole (j : Fin 3) (a : TernaryAtom) : Fin 3 :=
  a.1 + if a.2 then j else 0
noncomputable def ternaryWeight (_ : TernaryAtom) : ℝ := 1 / 6
theorem ternaryWeight_nonneg (a : TernaryAtom) : 0 ≤ ternaryWeight a := by
  norm_num [ternaryWeight]
theorem sum_ternaryWeight : ∑ a : TernaryAtom, ternaryWeight a = 1 := by
  rw [Fintype.sum_prod_type]
  norm_num [ternaryWeight, Fin.sum_univ_three, Fintype.sum_bool]
end Green17
end
section
open scoped BigOperators
namespace Green17.PhaseHaar
open Green17 MeasureTheory CharacteristicRefinement
def ternaryPhaseSupport : Set (Fin 3 → Fin 3) :=
  {x | ternaryAtomSupport (x 0) (x 1) (x 2)}
instance : DecidablePred (· ∈ ternaryPhaseSupport) :=
  fun x => inferInstanceAs (Decidable (ternaryAtomSupport (x 0) (x 1) (x 2)))
def ternaryPhaseSupportEquiv : TernaryAtom ≃ ternaryPhaseSupport where
  toFun t := ⟨fun j => ternaryRole j t, by
    rcases t with ⟨x,b⟩
    cases b <;> simp [ternaryPhaseSupport,ternaryAtomSupport,ternaryRole]⟩
  invFun x := (x.val 0,decide (x.val 1 ≠ x.val 0))
  left_inv t := by
    rcases t with ⟨x,b⟩
    cases b <;> fin_cases x <;> decide
  right_inv x := by
    apply Subtype.ext
    funext j
    have h : ternaryAtomSupport (x.val 0) (x.val 1) (x.val 2) := x.property
    rcases h with ⟨hy,hz⟩ | ⟨hy,hz⟩
    · fin_cases j <;> simp [ternaryRole,hy,hz]
    · fin_cases j <;> simp [ternaryRole,hy,hz]
noncomputable def ternaryPhaseProbability : ProbabilityMeasure ternaryPhaseSupport :=
  empiricalProbability ternaryWeight ternaryWeight_nonneg sum_ternaryWeight ternaryPhaseSupportEquiv
theorem ternaryPhaseProbability_atom (t : ternaryPhaseSupport) :
    (ternaryPhaseProbability : Measure ternaryPhaseSupport).real {t} = 1/6 := by
  rcases ternaryPhaseSupportEquiv.surjective t with ⟨a,rfl⟩
  unfold ternaryPhaseProbability Measure.real
  rw [empiricalProbability_toReal _ _ _ _ (measurableSet_singleton _)]
  simp only [Set.mem_singleton_iff,ternaryPhaseSupportEquiv.injective.eq_iff,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true,ternaryWeight]
theorem ternaryPhaseProbability_uniform_role (j a : Fin 3) :
    (∑ t : ternaryPhaseSupport, if t.val j = a then
      (ternaryPhaseProbability : Measure ternaryPhaseSupport).real {t} else 0) =
      ternaryNoiseWeight a := by
  simp only [ternaryPhaseProbability_atom]
  have H : (∑ t : ternaryPhaseSupport, if t.val j = a then (1/6 : ℝ) else 0) =
      ∑ u : TernaryAtom, if ternaryRole j u = a then (1/6 : ℝ) else 0 := by
    apply Fintype.sum_equiv ternaryPhaseSupportEquiv.symm
    intro x
    have h : ternaryRole j (ternaryPhaseSupportEquiv.symm x) = x.val j :=
      congrArg (fun t : ternaryPhaseSupport => t.val j) (ternaryPhaseSupportEquiv.apply_symm_apply x)
    rw [h]
  rw [H,Fintype.sum_prod_type]
  fin_cases j <;> fin_cases a <;> norm_num +decide [Fin.sum_univ_three, Fintype.sum_bool,
    ternaryRole,ternaryNoiseWeight]
end Green17.PhaseHaar
end
section
open MeasureTheory Set
open scoped ENNReal
namespace Green17.PrefixHitting
theorem sameSetHit_prod_discreteDiagonal
    {A B Ω Ξ : Type} [MeasurableSpace A] [MeasurableSpace B]
    [Countable B] [MeasurableSingletonClass B] [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (μ : Measure A) (β : Measure B) [SFinite β] (ν : Measure Ω) (ξ : Measure Ξ) [SFinite ξ]
    (X : Fin 3 → Ω → A) (Y : Fin 3 → Ξ → B)
    (hX : ∀ W : Set A, MeasurableSet W → 0 < μ W →
      0 < ν {x | ∀ j, X j x ∈ W})
    (hY : ∀ b, 0 < ξ {y | ∀ j, Y j y = b})
    (D : Set (A × B)) (hD : MeasurableSet D) (hp : 0 < (μ.prod β) D) :
    0 < (ν.prod ξ) {q | ∀ j, (X j q.1,Y j q.2) ∈ D} := by
  classical
  let W (b : B) := {a | (a,b) ∈ D}
  have hW (b) : MeasurableSet (W b) :=
    hD.preimage (measurable_id.prodMk measurable_const)
  have hUnion : (⋃ b, W b ×ˢ ({b} : Set B)) = D := by
    ext p
    simp only [mem_iUnion,mem_prod,mem_singleton_iff,W,mem_setOf_eq]
    exact ⟨by rintro ⟨b,h,hb⟩; simpa only [← hb] using h, fun h => ⟨p.2,h,rfl⟩⟩
  have hpos := exists_measure_pos_of_not_measure_iUnion_null (μ := μ.prod β)
    (show (μ.prod β) (⋃ b, W b ×ˢ ({b} : Set B)) ≠ 0 by rw [hUnion]; exact hp.ne')
  obtain ⟨b,hb⟩ := hpos
  rw [Measure.prod_prod] at hb
  have hb' : 0 < μ (W b) := by
    by_contra! h
    rw [nonpos_iff_eq_zero.mp h, zero_mul] at hb
    exact (lt_irrefl _ hb)
  let H := {x | ∀ j, X j x ∈ W b}
  let E := {y | ∀ j, Y j y = b}
  have he : 0 < (ν.prod ξ) (H ×ˢ E) := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_pos (hX _ (hW b) hb').ne' (hY b).ne'
  apply he.trans_le (measure_mono ?_)
  intro q hq j
  have heq := hq.2 j
  have hmem := hq.1 j
  change (X j q.1,b) ∈ D at hmem
  simpa only [heq] using hmem
open PhaseHaar
theorem ternaryRawPrefix_diagonal_mass (n : ℕ) (w : Fin n → Fin 3) :
    (Measure.pi (fun _ : Fin n => (ternaryPhaseProbability : Measure ternaryPhaseSupport)))
      {x | ∀ j : Fin 3, (fun i => (x i).val j) = w} = (1/6 : ℝ≥0∞)^n := by
  let z (i : Fin n) : ternaryPhaseSupport :=
    ⟨fun _ => w i, Or.inl ⟨rfl,rfl⟩⟩
  have he : {x : Fin n → ternaryPhaseSupport | ∀ j : Fin 3, (fun i => (x i).val j) = w} = {z} := by
    ext x
    constructor
    · intro hx
      apply mem_singleton_iff.mpr
      funext i
      apply Subtype.ext
      funext j
      exact congrFun (hx j) i
    · intro hx
      rcases mem_singleton_iff.mp hx with rfl
      intro j
      rfl
  rw [he,Measure.pi_singleton]
  have ha (i : Fin n) : (ternaryPhaseProbability : Measure ternaryPhaseSupport) {z i} = (1/6 : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← Measure.real, ternaryPhaseProbability_atom]
    norm_num [ENNReal.ofReal_div_of_pos]
  simp only [ha,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
end Green17.PrefixHitting
end
section
open MeasureTheory ProbabilityTheory Set
namespace Green17.PrefixHitting
variable {B : Type} [MeasurableSpace B] (μ : Measure B) [IsProbabilityMeasure μ]
def rawPrefix (n : ℕ) (x : ℕ → B) : Fin n → B := fun i => x i.val
def rawTail (n : ℕ) (x : ℕ → B) : {i : ℕ // n ≤ i} → B := fun i => x i.val
theorem measurable_rawPrefix (n : ℕ) : Measurable (rawPrefix (B := B) n) :=
  measurable_pi_iff.mpr fun _ => measurable_pi_apply _
theorem measurable_rawTail (n : ℕ) : Measurable (rawTail (B := B) n) :=
  measurable_pi_iff.mpr fun _ => measurable_pi_apply _
theorem infiniteRawPrefix_map (n : ℕ) :
    (Measure.infinitePi (fun _ : ℕ => μ)).map (rawPrefix n) = Measure.pi (fun _ : Fin n => μ) := by
  have h := iIndepFun_infinitePi (P := fun _ : ℕ => μ) (X := fun _ b => b) (fun _ => measurable_id)
  have hi := iIndepFun.precomp (g := (Fin.val : Fin n → ℕ)) Fin.val_injective h
  have he := hi.map_fun_eq_pi_map (fun i => (measurable_pi_apply i.val).aemeasurable)
  change (Measure.infinitePi (fun _ : ℕ => μ)).map (fun (x : ℕ → B) (i : Fin n) => x i.val) = _
  simpa only [Measure.infinitePi_map_eval] using he
theorem infiniteRawPrefix_independent (n : ℕ) :
    IndepFun (rawPrefix n) (rawTail n) (Measure.infinitePi fun _ : ℕ => μ) := by
  let o := (inferInstance : MeasurableSpace (ℕ → B))
  let E (i : ℕ) := MeasurableSpace.comap (fun x : ℕ → B => x i) inferInstance
  have hE : ∀ i, E i ≤ o := fun i => (measurable_pi_apply i).comap_le
  have hind : iIndep E (Measure.infinitePi fun _ : ℕ => μ) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => μ) (X := fun _ b => b) (fun _ => measurable_id)
  have hd : Disjoint {i : ℕ | i < n} {i : ℕ | n ≤ i} := by
    rw [Set.disjoint_left]
    exact fun _ h₁ h₂ => (Nat.not_lt_of_le h₂) h₁
  have hin := indep_iSup_of_disjoint hE hind hd
  change Indep (MeasurableSpace.comap (rawPrefix (B := B) n) inferInstance)
    (MeasurableSpace.comap (rawTail (B := B) n) inferInstance) _
  rw [show MeasurableSpace.comap (rawPrefix (B := B) n) inferInstance = ⨆ i : Fin n, E i.val
      from MeasurableSpace.comap_process_pi _,
      show MeasurableSpace.comap (rawTail (B := B) n) inferInstance = ⨆ i : {i : ℕ // n ≤ i}, E i.val
      from MeasurableSpace.comap_process_pi _]
  apply indep_of_indep_of_le hin
  · exact iSup_le fun i => le_iSup_of_le i.val (le_iSup_of_le i.isLt le_rfl)
  · exact iSup_le fun i => le_iSup_of_le i.val (le_iSup_of_le i.property le_rfl)
def rawJoin (n : ℕ) (z : (Fin n → B) × ({i : ℕ // n ≤ i} → B)) (i : ℕ) : B :=
  if h : i < n then z.1 ⟨i,h⟩ else z.2 ⟨i, Nat.le_of_not_gt h⟩
theorem measurable_rawJoin (n : ℕ) : Measurable (rawJoin (B := B) n) := by
  apply measurable_pi_iff.mpr
  intro i
  by_cases h : i < n
  · simpa only [rawJoin,dif_pos h,Function.comp_def] using
      (measurable_pi_apply (⟨i,h⟩ : Fin n)).comp measurable_fst
  · simpa only [rawJoin,dif_neg h,Function.comp_def] using
      (measurable_pi_apply (⟨i,Nat.le_of_not_gt h⟩ : {i : ℕ // n ≤ i})).comp measurable_snd
theorem rawJoin_recovers (n : ℕ) (x : ℕ → B) :
    rawJoin n (rawPrefix n x,rawTail n x) = x := by
  funext i
  unfold rawJoin
  split <;> rfl
end Green17.PrefixHitting
end
section
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators
namespace Green17.PhaseHaar
open Green17.PrefixHitting
def rawRole (j : Fin 3) (x : ternaryPhaseSupport) : Fin 3 := x.val j
theorem measurable_rawRole (j : Fin 3) : Measurable (rawRole j) := measurable_of_finite _
theorem rawRole_atomMass (j a : Fin 3) :
    ((ternaryPhaseProbability : Measure ternaryPhaseSupport).map (rawRole j)).real {a} =
      ternaryNoiseWeight a := by
  rw [map_measureReal_apply (measurable_rawRole j) (measurableSet_singleton _)]
  classical
  let s := Finset.univ.filter (fun x : ternaryPhaseSupport => rawRole j x = a)
  have he : (s : Set ternaryPhaseSupport) = rawRole j ⁻¹' {a} := by
    ext x
    simp [s]
  rw [← he, ← sum_measureReal_singleton]
  unfold s
  rw [Finset.sum_filter]
  exact ternaryPhaseProbability_uniform_role j a
noncomputable def rawSingleMarginal :=
  (ternaryPhaseProbability : Measure ternaryPhaseSupport).map (rawRole 0)
instance : IsProbabilityMeasure rawSingleMarginal :=
  (Measure.isProbabilityMeasure_map_iff (measurable_rawRole 0).aemeasurable).mpr inferInstance
theorem rawRole_sameMarginal (j : Fin 3) :
    (ternaryPhaseProbability : Measure ternaryPhaseSupport).map (rawRole j) = rawSingleMarginal := by
  apply MeasureTheory.ext_iff_measureReal_singleton.mpr
  intro a
  simp only [rawSingleMarginal,rawRole_atomMass]
def rawWordRole (j : Fin 3) (x : ℕ → ternaryPhaseSupport) (i : ℕ) : Fin 3 := rawRole j (x i)
theorem measurable_rawWordRole (j : Fin 3) : Measurable (rawWordRole j) :=
  measurable_pi_iff.mpr fun i => (measurable_rawRole j).comp (measurable_pi_apply i)
noncomputable def rawJointWordLaw : Measure (ℕ → ternaryPhaseSupport) :=
  Measure.infinitePi (fun _ : ℕ => (ternaryPhaseProbability : Measure ternaryPhaseSupport))
noncomputable def rawMarginalWordLaw : Measure (ℕ → Fin 3) :=
  Measure.infinitePi (fun _ : ℕ => rawSingleMarginal)
instance : IsProbabilityMeasure rawJointWordLaw := inferInstanceAs
  (IsProbabilityMeasure (Measure.infinitePi fun _ : ℕ => (ternaryPhaseProbability : Measure ternaryPhaseSupport)))
instance : IsProbabilityMeasure rawMarginalWordLaw := inferInstanceAs
  (IsProbabilityMeasure (Measure.infinitePi fun _ : ℕ => rawSingleMarginal))
theorem measurePreserving_rawWordRole (j : Fin 3) :
    MeasurePreserving (rawWordRole j) rawJointWordLaw rawMarginalWordLaw := by
  refine ⟨measurable_rawWordRole j,?_⟩
  unfold rawWordRole rawJointWordLaw rawMarginalWordLaw
  rw [Measure.infinitePi_map_pi _ (fun _ => measurable_rawRole j)]
  simp_rw [rawRole_sameMarginal]
end Green17.PhaseHaar
end
section
open Finset
open scoped BigOperators
namespace Green17
namespace HermiteWick
open Polynomial
noncomputable def raise : Polynomial ℤ →ₗ[ℤ] Polynomial ℤ where
  toFun p := X*p - derivative p
  map_add' p q := by simp only [mul_add,map_add]; ring
  map_smul' c p := by
    simp only [map_smul, smul_sub, mul_smul_comm, RingHom.id_apply]
@[simp] theorem raise_apply (p : Polynomial ℤ) : raise p = X*p - derivative p := rfl
theorem derivative_raise (p : Polynomial ℤ) :
    derivative (raise p) = raise (derivative p) + p := by
  simp only [raise_apply,map_sub,derivative_mul,derivative_X,one_mul]
  ring
theorem raise_hermite (n : ℕ) : raise (hermite n) = hermite (n+1) := by
  rw [raise_apply,hermite_succ]
theorem derivative_hermite_succ (n : ℕ) :
    derivative (hermite (n+1)) = (n+1) • hermite n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← raise_hermite, derivative_raise, ih, map_nsmul, raise_hermite]
    simp only [add_nsmul,one_nsmul]
theorem derivative_hermite (n : ℕ) :
    derivative (hermite n) = n • hermite (n-1) := by
  cases n with
  | zero => simp
  | succ n => exact derivative_hermite_succ n
theorem raise_iterate_nsmul (d c : ℕ) (p : Polynomial ℤ) :
    (raise : Polynomial ℤ → Polynomial ℤ)^[d] (c • p) =
      c • (raise : Polynomial ℤ → Polynomial ℤ)^[d] p := by
  induction d with
  | zero => rfl
  | succ d ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,map_nsmul]
theorem raise_iterate_hermite (d n : ℕ) :
    (raise : Polynomial ℤ → Polynomial ℤ)^[d] (hermite n) = hermite (n+d) := by
  induction d with
  | zero => rfl
  | succ d ih => rw [Function.iterate_succ_apply',ih,raise_hermite]; rfl
theorem derivative_iterate_hermite (n k : ℕ) :
    (derivative : Polynomial ℤ → Polynomial ℤ)^[k] (hermite n) =
      n.descFactorial k • hermite (n-k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih,map_nsmul,derivative_hermite,smul_smul,Nat.descFactorial_succ]
    rw [Nat.mul_comm (n.descFactorial k)]
    congr 2
theorem hermite_mul_succ_rule (n : ℕ) (p : Polynomial ℤ) :
    hermite (n+1) * p = raise (hermite n * p) + hermite n * derivative p := by
  rw [hermite_succ,raise_apply,derivative_mul]
  ring
theorem hermite_mul_normal_order (m : ℕ) (p : Polynomial ℤ) :
    hermite m * p =
      ∑ k ∈ range (m+1), m.choose k •
        (raise : Polynomial ℤ → Polynomial ℤ)^[m-k]
          ((derivative : Polynomial ℤ → Polynomial ℤ)^[k] p) := by
  induction m generalizing p with
  | zero => simp
  | succ m ih =>
    rw [hermite_mul_succ_rule,ih p,ih (derivative p),map_sum]
    simp_rw [map_nsmul]
    let F (k : ℕ) := (raise : Polynomial ℤ → Polynomial ℤ)^[m+1-k]
      ((derivative : Polynomial ℤ → Polynomial ℤ)^[k] p)
    have hr :
        (∑ k ∈ range (m+1), m.choose k •
          raise ((raise : Polynomial ℤ → Polynomial ℤ)^[m-k]
            ((derivative : Polynomial ℤ → Polynomial ℤ)^[k] p))) =
        ∑ k ∈ range (m+2), m.choose k • F k := by
      rw [sum_range_succ (fun k => m.choose k • F k) (m+1)]
      have hz : m.choose (m+1) = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_succ_self m)
      rw [hz,zero_nsmul,add_zero]
      apply sum_congr rfl
      intro k hk
      have hh : m+1-k = m-k+1 := by have := mem_range.mp hk; omega
      simp only [F,hh,Function.iterate_succ_apply']
    have hd :
        (∑ k ∈ range (m+1), m.choose k •
          (raise : Polynomial ℤ → Polynomial ℤ)^[m-k]
            ((derivative : Polynomial ℤ → Polynomial ℤ)^[k] (derivative p))) =
        ∑ k ∈ range (m+2), (if k = 0 then 0 else m.choose (k-1)) • F k := by
      rw [sum_range_succ' (fun k => (if k = 0 then 0 else m.choose (k-1)) • F k) (m+1)]
      simp only [ite_true,zero_nsmul,add_zero]
      apply sum_congr rfl
      intro k hk
      simp only [Nat.add_one_ne_zero,ite_false,Nat.add_sub_cancel,F,Nat.add_sub_add_right]
      rw [Function.iterate_succ_apply]
    rw [hr,hd,←sum_add_distrib]
    apply sum_congr rfl
    intro k _
    change m.choose k • F k + (if k = 0 then 0 else m.choose (k-1)) • F k =
      (m+1).choose k • F k
    rw [←add_nsmul]
    congr 1
    cases k with
    | zero => simp
    | succ k => simp only [Nat.succ_ne_zero,ite_false,Nat.succ_sub_one,Nat.choose_succ_succ]; ac_rfl
theorem hermite_mul_linearization (m n : ℕ) :
    hermite m * hermite n =
      ∑ k ∈ range (min m n+1),
        (k.factorial * m.choose k * n.choose k) • hermite (m+n-2*k) := by
  rw [hermite_mul_normal_order]
  calc
    _ = ∑ k ∈ range (m+1),
        (k.factorial * m.choose k * n.choose k) • hermite ((n-k)+(m-k)) := by
      apply sum_congr rfl
      intro k _
      rw [derivative_iterate_hermite,raise_iterate_nsmul,raise_iterate_hermite,
        smul_smul,Nat.descFactorial_eq_factorial_mul_choose]
      congr 1
      ac_rfl
    _ = ∑ k ∈ range (min m n+1),
        (k.factorial * m.choose k * n.choose k) • hermite ((n-k)+(m-k)) := by
      symm
      apply sum_subset (range_mono (by omega : min m n+1 ≤ m+1))
      intro k hk hnot
      have hm : k < m+1 := mem_range.mp hk
      have hn : n < k := by
        have h : ¬ k < min m n+1 := fun h => hnot (mem_range.mpr h)
        omega
      rw [Nat.choose_eq_zero_of_lt hn,mul_zero,zero_nsmul]
    _ = _ := by
      apply sum_congr rfl
      intro k hk
      congr 2
      have hh := mem_range.mp hk
      omega
theorem eval₂_hermite_mul_linearization {R : Type} [CommRing R] (x : R) (m n : ℕ) :
    (hermite m).eval₂ (Int.castRingHom R) x * (hermite n).eval₂ (Int.castRingHom R) x =
      ∑ k ∈ range (min m n+1), (k.factorial * m.choose k * n.choose k : ℕ) •
        (hermite (m+n-2*k)).eval₂ (Int.castRingHom R) x := by
  let e := eval₂RingHom (Int.castRingHom R) x
  change e (hermite m) * e (hermite n) = _
  rw [← map_mul,hermite_mul_linearization,map_sum]
  simp only [map_nsmul]
  rfl
end HermiteWick
end Green17
end
section
open Polynomial MeasureTheory ProbabilityTheory Filter Real
open scoped Topology BigOperators
namespace Green17.HermiteGaussian
noncomputable def w (x : ℝ) := Real.exp (-(1/2:ℝ) * x^2)
noncomputable def H (n : ℕ) (x : ℝ) : ℝ := aeval x (hermite n)
theorem integrable_poly_weight (p : ℝ[X]) : Integrable fun x => p.eval x * w x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have he : (fun x => (p+q).eval x * w x) =
        (fun x => p.eval x * w x) + (fun x => q.eval x * w x) := by
      funext x
      change (p+q).eval x * w x = p.eval x * w x + q.eval x * w x
      rw [eval_add, add_mul]
    rw [he]
    exact hp.add hq
  | monomial n c =>
    have h : Integrable fun x : ℝ => x^n * w x := by
      simpa only [w, Real.rpow_natCast] using
        (integrable_rpow_mul_exp_neg_mul_sq (b := 1/2) (s := n) (by norm_num) (lt_of_lt_of_le (by norm_num : (-1:ℝ) < 0) (Nat.cast_nonneg n)))
    simpa only [eval_monomial,mul_assoc] using h.const_mul c
theorem tendsto_poly_weight (p : ℝ[X]) :
    Tendsto (fun x => p.eval x * w x) (cocompact ℝ) (𝓝 0) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa only [eval_add, add_mul, zero_add] using hp.add hq
  | monomial n c =>
    have h : Tendsto (fun x : ℝ => x^n * w x) (cocompact ℝ) (𝓝 0) := by
      apply squeeze_zero_norm (a := fun x : ℝ => |x|^n * w x)
      · intro x
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (show 0 ≤ w x from (Real.exp_pos _).le)]
      · simpa only [w,Real.rpow_natCast] using
          (tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact (a := 1/2) (by norm_num) n)
    simpa only [eval_monomial,mul_assoc,mul_zero] using (tendsto_const_nhds (x := c)).mul h
theorem H_eval_map (n : ℕ) (x : ℝ) :
    H n x = ((hermite n).map (Int.castRingHom ℝ)).eval x := by
  rw [H,aeval_def, eval₂_eq_eval_map]
  rfl
theorem integrable_H_weight (n : ℕ) : Integrable fun x => H n x * w x := by
  simp_rw [H_eval_map]
  exact integrable_poly_weight _
theorem hasDerivAt_H_weight (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y => H n y * w y) (-(H (n+1) x * w x)) x := by
  have hw : HasDerivAt w (-x * w x) x := by
    have hi := (hasDerivAt_id x).pow 2 |>.const_mul (-(1/2:ℝ))
    convert hi.exp using 1
    · rfl
    · simp [w]; ring
  have h := ((hermite n).hasDerivAt_aeval x).mul hw
  convert h using 1 <;> try rfl
  change -(aeval x (hermite (n+1)) * w x) = _
  rw [← HermiteWick.raise_hermite, HermiteWick.raise_apply]
  simp only [map_sub,map_mul,aeval_X]
  change -((x * aeval x (hermite n) - aeval x (derivative (hermite n))) * w x) = _
  change _ = aeval x (derivative (hermite n)) * w x + aeval x (hermite n) * (-x * w x)
  ring
theorem integral_H_succ_weight (n : ℕ) : (∫ x, H (n+1) x * w x) = 0 := by
  have hlim : Tendsto (fun x => H n x * w x) (cocompact ℝ) (𝓝 0) := by
    simp_rw [H_eval_map]
    exact tendsto_poly_weight _
  rw [cocompact_eq_atBot_atTop] at hlim
  have h := integral_of_hasDerivAt_of_tendsto (hasDerivAt_H_weight n)
    (integrable_H_weight (n+1)).neg (hlim.mono_left le_sup_left) (hlim.mono_left le_sup_right)
  rw [integral_neg,sub_self,neg_eq_zero] at h
  exact h
theorem standardPDF (x : ℝ) : gaussianPDFReal 0 1 x = (√(2*π))⁻¹ * w x := by
  unfold gaussianPDFReal w
  simp only [NNReal.coe_one, mul_one, sub_zero]
  congr 1
  congr 1
  ring
theorem integrable_poly_standard (p : ℝ[X]) :
    Integrable (fun x => p.eval x) (gaussianReal 0 1) := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)]
  simpa only [toReal_gaussianPDF, standardPDF, smul_eq_mul, mul_assoc, mul_left_comm (w _) _ _,
    mul_comm (w _) _] using (integrable_poly_weight p).const_mul ((√(2*π))⁻¹)
theorem integrable_H_standard (n : ℕ) :
    Integrable (H n) (gaussianReal 0 1) := by
  change Integrable (fun x => H n x) (gaussianReal 0 1)
  simp_rw [H_eval_map]
  exact integrable_poly_standard _
theorem integrable_H_mul_standard (m n : ℕ) :
    Integrable (fun x => H m x * H n x) (gaussianReal 0 1) := by
  simp_rw [H_eval_map, ← eval_mul]
  exact integrable_poly_standard _
theorem integral_H_standard (n : ℕ) :
    (∫ x, H n x ∂gaussianReal 0 1) = if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp [H]
  | succ n =>
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    simp_rw [standardPDF, smul_eq_mul, mul_assoc, mul_comm (w _) (H _ _)]
    rw [integral_const_mul, integral_H_succ_weight, mul_zero, if_neg (Nat.succ_ne_zero n)]
theorem integral_H_mul_standard (m n : ℕ) :
    (∫ x, H m x * H n x ∂gaussianReal 0 1) = if m = n then (m.factorial : ℝ) else 0 := by
  classical
  change (∫ x, (hermite m).eval₂ (Int.castRingHom ℝ) x *
    (hermite n).eval₂ (Int.castRingHom ℝ) x ∂gaussianReal 0 1) = _
  simp_rw [HermiteWick.eval₂_hermite_mul_linearization]
  change (∫ x, ∑ k ∈ Finset.range (min m n+1), (k.factorial * m.choose k * n.choose k : ℕ) •
    H (m+n-2*k) x ∂gaussianReal 0 1) = _
  rw [integral_finsetSum]
  · simp_rw [nsmul_eq_mul, integral_const_mul, integral_H_standard]
    by_cases h : m = n
    · subst n
      rw [if_pos rfl, Finset.sum_eq_single m]
      · simp [show m + m - 2 * m = 0 by omega]
      · intro k hk hkm
        have hk' := Finset.mem_range.mp hk
        simp [show m + m - 2 * k ≠ 0 by omega]
      · simp
    · rw [if_neg h, Finset.sum_eq_zero]
      intro k hk
      have hk' := Finset.mem_range.mp hk
      simp [show m+n-2*k ≠ 0 by omega]
  · intro k hk
    simp only [nsmul_eq_mul]
    exact (integrable_H_standard _).const_mul _
end Green17.HermiteGaussian
end
section
open MeasureTheory ProbabilityTheory
open scoped BigOperators RealInnerProductSpace
namespace Green17.HermiteProduct
open HermiteGaussian
variable {ι : Type} [Fintype ι]
noncomputable def std (ι : Type) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi (fun _ : ι => gaussianReal 0 1)
noncomputable def raw (a : ι → ℕ) (x : ι → ℝ) : ℝ := ∏ i, H (a i) (x i)
noncomputable def factorialWeight (a : ι → ℕ) : ℝ :=
  ∏ i, ((a i).factorial : ℝ)
theorem factorialWeight_pos (a : ι → ℕ) : 0 < factorialWeight a :=
  Finset.prod_pos fun i _ => by exact_mod_cast Nat.factorial_pos (a i)
theorem integrable_raw_mul (a b : ι → ℕ) :
    Integrable (fun x => raw a x * raw b x) (std ι) := by
  simpa only [raw, std, Finset.prod_mul_distrib] using
    (Integrable.fintype_prod (fun i : ι => integrable_H_mul_standard (a i) (b i)))
theorem integral_raw_mul [DecidableEq (ι → ℕ)] (a b : ι → ℕ) :
    (∫ x, raw a x * raw b x ∂std ι) = if a = b then factorialWeight a else 0 := by
  unfold raw std
  simp_rw [← Finset.prod_mul_distrib]
  rw [integral_fintype_prod_eq_prod (fun i x => H (a i) x * H (b i) x)]
  simp_rw [integral_H_mul_standard]
  by_cases h : a = b
  · subst b
    simp [factorialWeight]
  · have he : ∃ i : ι, a i ≠ b i := by
      by_contra! nh
      exact h (funext nh)
    obtain ⟨i, hi⟩ := he
    rw [if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
noncomputable def ψ (a : ι → ℕ) (x : ι → ℝ) : ℝ :=
  (Real.sqrt (factorialWeight a))⁻¹ * raw a x
theorem continuous_raw (a : ι → ℕ) : Continuous (raw a) := by
  unfold raw
  apply continuous_finsetProd
  intro i _
  simp only [H_eval_map]
  exact (Polynomial.continuous _).comp (continuous_apply i)
theorem integrable_ψ_mul (a b : ι → ℕ) :
    Integrable (fun x => ψ a x * ψ b x) (std ι) := by
  convert (integrable_raw_mul a b).const_mul
    ((Real.sqrt (factorialWeight a))⁻¹ * (Real.sqrt (factorialWeight b))⁻¹) using 1
  funext x
  simp only [ψ]
  ring
theorem integral_ψ_mul [DecidableEq (ι → ℕ)] (a b : ι → ℕ) :
    (∫ x, ψ a x * ψ b x ∂std ι) = if a = b then 1 else 0 := by
  have he : ∀ x, ψ a x * ψ b x =
      ((Real.sqrt (factorialWeight a))⁻¹ * (Real.sqrt (factorialWeight b))⁻¹) *
        (raw a x * raw b x) := by intro x; simp only [ψ]; ring
  simp_rw [he, integral_const_mul, integral_raw_mul]
  split_ifs with h
  · subst b
    have hp := factorialWeight_pos a
    rw [← mul_inv, ← pow_two, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']
  · simp
end Green17.HermiteProduct
end
section
open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace Green17.SymmetricChaos
open HermiteProduct
variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
def multiplicity (u : Fin d → ι) (i : ι) : ℕ := Fintype.card {s // u s = i}
abbrev Multi (ι : Type) [Fintype ι] [DecidableEq ι] (d : ℕ) :=
  ↥(Finset.univ.image (multiplicity (ι := ι) (d := d)))
def profile (u : Fin d → ι) : Multi ι d :=
  ⟨multiplicity u, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
def copies (α : Multi ι d) : ℕ := Fintype.card {u // profile u = α}
theorem copies_pos (α : Multi ι d) : 0 < copies α := by
  obtain ⟨u, _, hu⟩ := Finset.mem_image.mp α.property
  exact Fintype.card_pos_iff.mpr ⟨⟨u, Subtype.ext hu⟩⟩
noncomputable def representative (α : Multi ι d) : {u // profile u = α} :=
  Classical.choice (Fintype.card_pos_iff.mp (copies_pos α))
def Symmetric (A : (Fin d → ι) → ℝ) : Prop :=
  ∀ (u : Fin d → ι) (σ : Equiv.Perm (Fin d)), A (u ∘ σ) = A u
omit [Fintype ι] in
theorem multiplicity_comp (u : Fin d → ι) (σ : Equiv.Perm (Fin d)) :
    multiplicity (u ∘ σ) = multiplicity u := by
  funext i
  exact Fintype.card_congr (σ.subtypeEquiv (fun _ => Iff.rfl))
omit [Fintype ι] in
theorem exists_perm_of_multiplicity {u v : Fin d → ι} (h : multiplicity u = multiplicity v) :
    ∃ σ : Equiv.Perm (Fin d), u ∘ σ = v := by
  classical
  let e (i : ι) : {s // v s = i} ≃ {s // u s = i} :=
    Fintype.equivOfCardEq (congrFun h.symm i)
  let σ : Equiv.Perm (Fin d) :=
    (Equiv.sigmaFiberEquiv v).symm.trans ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv u))
  refine ⟨σ, ?_⟩
  funext s
  exact (e (v s) ⟨s, rfl⟩).property
theorem symmetric_eq_of_profile_eq {A : (Fin d → ι) → ℝ} (hA : Symmetric A)
    {u v : Fin d → ι} (h : profile u = profile v) : A u = A v := by
  have he : multiplicity u = multiplicity v := congrArg Subtype.val h
  obtain ⟨σ, hσ⟩ := exists_perm_of_multiplicity he
  rw [← hσ]
  exact (hA u σ).symm
noncomputable def chaos (A : (Fin d → ι) → ℝ) (x : ι → ℝ) : ℝ :=
  ∑ u, A u * raw (multiplicity u) x
noncomputable def amplitude (A : (Fin d → ι) → ℝ) (α : Multi ι d) : ℝ :=
  ∑ u : {u // profile u = α}, A u.val
theorem sum_profile {M : Type} [AddCommMonoid M] (f : (Fin d → ι) → M) :
    (∑ u, f u) = ∑ α : Multi ι d, ∑ u : {u // profile u = α}, f u.val := by
  let e := Equiv.sigmaFiberEquiv (profile (ι := ι) (d := d))
  trans ∑ z : Σ α : Multi ι d, {u // profile u = α}, f z.2.val
  · exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
  · exact Fintype.sum_sigma _
theorem chaos_grouped (A : (Fin d → ι) → ℝ) (x : ι → ℝ) :
    chaos A x = ∑ α : Multi ι d, amplitude A α * raw α.val x := by
  unfold chaos amplitude
  rw [sum_profile]
  apply Finset.sum_congr rfl
  intro α _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro u _
  have hu : multiplicity u.val = α.val := congrArg Subtype.val u.property
  rw [hu]
theorem amplitude_eq_copies_mul {A : (Fin d → ι) → ℝ} (hA : Symmetric A)
    (α : Multi ι d) : amplitude A α = (copies α : ℝ) * A (representative α).val := by
  unfold amplitude
  calc
    _ = ∑ _ : {u // profile u = α}, A (representative α).val := by
      apply Finset.sum_congr rfl
      intro u _
      exact symmetric_eq_of_profile_eq hA (u.property.trans (representative α).property.symm)
    _ = _ := by simp [copies,nsmul_eq_mul]
theorem orbit_iff_profile (u v : Fin d → ι) :
    v ∈ MulAction.orbit (Equiv.Perm (Fin d))ᵈᵐᵃ u ↔ profile v = profile u := by
  change (∃ g : (Equiv.Perm (Fin d))ᵈᵐᵃ, g • u = v) ↔ _
  constructor
  · rintro ⟨g, rfl⟩
    apply Subtype.ext
    exact multiplicity_comp u (DomMulAct.mk.symm g)
  · intro h
    have he : multiplicity u = multiplicity v := congrArg Subtype.val h.symm
    obtain ⟨g, hg⟩ := exists_perm_of_multiplicity he
    exact ⟨DomMulAct.mk g, hg⟩
theorem copies_factorial_nat (α : Multi ι d) :
    copies α * (∏ i, (α.val i).factorial) = d.factorial := by
  classical
  let u := (representative α).val
  have hu : profile u = α := (representative α).property
  have hm : multiplicity u = α.val := congrArg Subtype.val hu
  let G := (Equiv.Perm (Fin d))ᵈᵐᵃ
  let eG : G ≃ Equiv.Perm (Fin d) := DomMulAct.mk.symm
  let : Fintype G := Fintype.ofEquiv _ eG.symm
  let eO : MulAction.orbit G u ≃ {v // profile v = α} :=
    Equiv.subtypeEquiv (Equiv.refl _) (fun v => by simpa only [Equiv.refl_apply, hu] using orbit_iff_profile u v)
  let eS : MulAction.stabilizer G u ≃ {g : Equiv.Perm (Fin d) // u ∘ g = u} :=
    Equiv.subtypeEquiv DomMulAct.mk.symm (fun _ => DomMulAct.mem_stabilizer_iff)
  let : Fintype (MulAction.stabilizer G u) := Fintype.ofEquiv _ eS.symm
  have h := MulAction.card_orbit_mul_card_stabilizer_eq_card_group (G := G) u
  rw [Fintype.card_congr eO, Fintype.card_congr eS, DomMulAct.stabilizer_card,
    Fintype.card_congr eG, Fintype.card_perm,
    Fintype.card_fin] at h
  change copies α * (∏ i, (multiplicity u i).factorial) = d.factorial at h
  rwa [hm] at h
theorem copies_factorial (α : Multi ι d) :
    (copies α : ℝ) * factorialWeight α.val = (d.factorial : ℝ) := by
  unfold factorialWeight
  rw [← Nat.cast_prod, ← Nat.cast_mul, copies_factorial_nat]
noncomputable def coefficient (A : (Fin d → ι) → ℝ) (α : Multi ι d) : ℝ :=
  amplitude A α * Real.sqrt (factorialWeight α.val)
theorem chaos_normalized (A : (Fin d → ι) → ℝ) (x : ι → ℝ) :
    chaos A x = ∑ α : Multi ι d, coefficient A α * ψ α.val x := by
  rw [chaos_grouped]
  apply Finset.sum_congr rfl
  intro α _
  have h := Real.sqrt_ne_zero'.mpr (factorialWeight_pos α.val)
  simp only [coefficient, ψ, mul_assoc]
  rw [mul_inv_cancel_left₀ h]
theorem integrable_chaos_mul (A B : (Fin d → ι) → ℝ) :
    Integrable (fun x => chaos A x * chaos B x) (std ι) := by
  simp_rw [chaos_normalized, Finset.sum_mul, Finset.mul_sum]
  refine integrable_finsetSum _ fun α _ => integrable_finsetSum _ fun β _ => ?_
  have h := (integrable_ψ_mul α.val β.val).const_mul (coefficient A α * coefficient B β)
  convert h using 1 <;> try rfl
  funext x
  ring
theorem integral_chaos_mul_coefficients (A B : (Fin d → ι) → ℝ) :
    (∫ x, chaos A x * chaos B x ∂std ι) =
      ∑ α : Multi ι d, coefficient A α * coefficient B α := by
  classical
  have hp (α β : Multi ι d) :
    Integrable (fun x => coefficient A α * ψ α.val x * (coefficient B β * ψ β.val x))
      (std ι) := by
    have h := (integrable_ψ_mul α.val β.val).const_mul (coefficient A α * coefficient B β)
    convert h using 1 <;> try rfl
    funext x
    ring
  simp_rw [chaos_normalized, Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum _ (fun α _ => integrable_finsetSum _ fun β _ => hp α β)]
  refine Finset.sum_congr rfl (fun α _ => ?_)
  rw [integral_finsetSum _ (fun β _ => hp α β), Finset.sum_eq_single α]
  · have he : ∀ x, coefficient A α * ψ α.val x * (coefficient B α * ψ α.val x) =
        (coefficient A α * coefficient B α) * (ψ α.val x * ψ α.val x) := by intro x; ring
    simp_rw [he, integral_const_mul, integral_ψ_mul]
    simp
  · intro β _ hne
    have hne' : α.val ≠ β.val := fun h => hne (Subtype.ext h.symm)
    have he : ∀ x, coefficient A α * ψ α.val x * (coefficient B β * ψ β.val x) =
        (coefficient A α * coefficient B β) * (ψ α.val x * ψ β.val x) := by intro x; ring
    simp_rw [he, integral_const_mul, integral_ψ_mul]
    simp [hne']
  · simp
theorem integral_chaos_mul_symmetric {A B : (Fin d → ι) → ℝ}
    (hA : Symmetric A) (hB : Symmetric B) :
    (∫ x, chaos A x * chaos B x ∂std ι) = (d.factorial : ℝ) * ∑ u, A u * B u := by
  rw [integral_chaos_mul_coefficients, sum_profile (fun u => A u * B u), Finset.mul_sum]
  refine Finset.sum_congr rfl (fun α _ => ?_)
  simp only [coefficient, amplitude_eq_copies_mul hA, amplitude_eq_copies_mul hB]
  have hw := factorialWeight_pos α.val
  have he : (∑ u : {u // profile u = α}, A u.val * B u.val) =
      (copies α : ℝ) * (A (representative α).val * B (representative α).val) := by
    calc
      _ = ∑ _ : {u // profile u = α}, A (representative α).val * B (representative α).val := by
        refine Finset.sum_congr rfl (fun u _ => ?_)
        have h := u.property.trans (representative α).property.symm
        rw [symmetric_eq_of_profile_eq hA h, symmetric_eq_of_profile_eq hB h]
      _ = _ := by simp [copies,nsmul_eq_mul]
  rw [he, ← copies_factorial α]
  calc
    _ = (copies α : ℝ)^2 * (Real.sqrt (factorialWeight α.val))^2 *
        (A (representative α).val * B (representative α).val) := by ring
    _ = _ := by rw [Real.sq_sqrt hw.le]; ring
theorem multiplicity_total (u : Fin d → ι) : ∑ i, multiplicity u i = d := by
  have h := Fintype.card_congr (Equiv.sigmaFiberEquiv u)
  simpa only [Fintype.card_sigma, Fintype.card_fin, multiplicity] using h
theorem profile_total (α : Multi ι d) : ∑ i, α.val i = d := by
  have h : multiplicity (representative α).val = α.val :=
    congrArg Subtype.val (representative α).property
  rw [← h, multiplicity_total]
theorem integral_chaos_mul_different_degrees {e : ℕ} (hne : d ≠ e)
    (A : (Fin d → ι) → ℝ) (B : (Fin e → ι) → ℝ) :
    (∫ x, chaos A x * chaos B x ∂std ι) = 0 := by
  classical
  have hp (α : Multi ι d) (β : Multi ι e) :
    Integrable (fun x => coefficient A α * ψ α.val x * (coefficient B β * ψ β.val x))
      (std ι) := by
    have h := (integrable_ψ_mul α.val β.val).const_mul (coefficient A α * coefficient B β)
    convert h using 1 <;> try rfl
    funext x
    ring
  simp_rw [chaos_normalized, Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum _ (fun α _ => integrable_finsetSum _ fun β _ => hp α β)]
  refine Finset.sum_eq_zero (fun α _ => ?_)
  rw [integral_finsetSum _ (fun β _ => hp α β)]
  refine Finset.sum_eq_zero (fun β _ => ?_)
  have hne' : α.val ≠ β.val := by
    intro h
    apply hne
    rw [← profile_total α, ← profile_total β, h]
  have he : ∀ x, coefficient A α * ψ α.val x * (coefficient B β * ψ β.val x) =
      (coefficient A α * coefficient B β) * (ψ α.val x * ψ β.val x) := by intro x; ring
  simp_rw [he, integral_const_mul, integral_ψ_mul]
  simp [hne']
end Green17.SymmetricChaos
end
section
open scoped BigOperators
namespace Green17.SymmetricChaos
variable {ι : Type} [Fintype ι] [DecidableEq ι] {d e : ℕ}
def appendWord (u : Fin d → ι) (v : Fin e → ι) : Fin (d+e) → ι :=
  Sum.elim u v ∘ finSumFinEquiv.symm
def appendWordEquiv :
    (Fin d → ι) × (Fin e → ι) ≃ (Fin (d+e) → ι) where
  toFun uv := appendWord uv.1 uv.2
  invFun w :=
    (fun i => w (finSumFinEquiv (Sum.inl i)), fun j => w (finSumFinEquiv (Sum.inr j)))
  left_inv uv := by ext i <;> simp [appendWord]
  right_inv w := by
    funext i
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective i
    cases j <;> simp [appendWord]
end Green17.SymmetricChaos
end
section
open scoped BigOperators
namespace Green17.WickContraction
open HermiteProduct HermiteGaussian
variable {ι : Type} [Fintype ι]
theorem raw_zero (x : ι → ℝ) : raw (0 : ι → ℕ) x = 1 := by
  simp [raw,H]
end Green17.WickContraction
end
section
open scoped BigOperators
namespace Green17.SymmetricChaos
open HermiteProduct
variable {ι : Type} [Fintype ι] [DecidableEq ι]
def transportArray {d p : ℕ} (h : d = p) (A : (Fin d → ι) → ℝ) :
    (Fin p → ι) → ℝ := h ▸ A
end Green17.SymmetricChaos
end
section
open MeasureTheory Filter WithLp Matrix
open scoped BigOperators RealInnerProductSpace Matrix.Norms.L2Operator Topology
namespace Green17.SymmetricChaos
open HermiteProduct
variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
noncomputable def wordNorm (T : (Fin d → ι) → ℝ) : ℝ :=
  Real.sqrt (∑ u, T u ^ 2)
omit [DecidableEq ι] in
theorem wordNorm_sq (T : (Fin d → ι) → ℝ) : wordNorm T ^ 2 = ∑ u, T u ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
theorem integral_chaos_sq_le (T : (Fin d → ι) → ℝ) :
    (∫ x, chaos T x * chaos T x ∂std ι) ≤ (d.factorial : ℝ) * wordNorm T ^ 2 := by
  rw [integral_chaos_mul_coefficients, wordNorm_sq, sum_profile, Finset.mul_sum]
  refine Finset.sum_le_sum (fun a _ => ?_)
  have ha : amplitude T a ^ 2 ≤ (copies a : ℝ) *
      ∑ u : {u // profile u = a}, T u.val ^ 2 := by
    have hh := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
      (Finset.univ : Finset {u // profile u = a})
      (r := fun u => T u.val) (f := fun _ => (1:ℝ)) (g := fun u => T u.val ^ 2)
      (fun _ _ => zero_le_one) (fun _ _ => sq_nonneg _) (fun _ _ => by simp)
    simpa [amplitude,copies] using hh
  have hw := factorialWeight_pos a.val
  calc
    coefficient T a * coefficient T a
      = amplitude T a ^ 2 * factorialWeight a.val := by
        have h := Real.sq_sqrt hw.le
        calc
          _ = amplitude T a ^ 2 * (Real.sqrt (factorialWeight a.val))^2 := by
            simp only [coefficient]; ring
          _ = _ := by rw [h]
    _ ≤ ((copies a : ℝ) * ∑ u : {u // profile u = a}, T u.val ^ 2) *
        factorialWeight a.val := mul_le_mul_of_nonneg_right ha hw.le
    _ = _ := by rw [← copies_factorial a]; ring
theorem continuous_chaos (T : (Fin d → ι) → ℝ) : Continuous (chaos T) := by
  have h : Continuous (fun x => ∑ a : Multi ι d, amplitude T a * raw a.val x) :=
    continuous_finsetSum _ (fun a _ => continuous_const.mul (continuous_raw a.val))
  convert h using 1
  exact funext (chaos_grouped T)
theorem memLp_chaos (T : (Fin d → ι) → ℝ) : MemLp (chaos T) 2 (std ι) := by
  rw [memLp_two_iff_integrable_sq (continuous_chaos T).aestronglyMeasurable]
  simpa only [pow_two] using integrable_chaos_mul T T
noncomputable def chaosL2 (T : (Fin d → ι) → ℝ) : (ι → ℝ) →₂[std ι] ℝ :=
  (memLp_chaos T).toLp (chaos T)
theorem norm_chaosL2_sq (T : (Fin d → ι) → ℝ) :
    ‖chaosL2 T‖ ^ 2 = ∫ x, chaos T x * chaos T x ∂std ι := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_chaos T).coeFn_toLp] with x hx
  rw [chaosL2, hx]
  rfl
theorem norm_chaosL2_le (T : (Fin d → ι) → ℝ) :
    ‖chaosL2 T‖ ≤ Real.sqrt (d.factorial : ℝ) * wordNorm T := by
  have hd : 0 ≤ (d.factorial : ℝ) := by positivity
  have h₁ : 0 ≤ Real.sqrt (d.factorial : ℝ) * wordNorm T :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have h₂ : ‖chaosL2 T‖ ^ 2 ≤ (Real.sqrt (d.factorial : ℝ) * wordNorm T)^2 := by
    rw [norm_chaosL2_sq, mul_pow, Real.sq_sqrt hd]
    exact integral_chaos_sq_le T
  nlinarith [norm_nonneg (chaosL2 T)]
end Green17.SymmetricChaos
end
section
open MeasureTheory Filter Matrix
open scoped BigOperators Matrix.Norms.L2Operator Topology
namespace Green17.SymmetricChaos
open HermiteProduct
variable {ι : Type} [Fintype ι] [DecidableEq ι]
def appendTensor {p q : ℕ} (A : (Fin p → ι) → ℝ) (B : (Fin q → ι) → ℝ)
    (z : Fin (p+q) → ι) : ℝ :=
  A (appendWordEquiv.symm z).1 * B (appendWordEquiv.symm z).2
theorem chaos_zero_const (c : ℝ) (x : ι → ℝ) :
    chaos (d := 0) (fun _ : Fin 0 → ι => c) x = c := by
  have h (u : Fin 0 → ι) : multiplicity u = 0 := by
    funext i
    unfold multiplicity
    simp
  unfold chaos
  simp only [h, WickContraction.raw_zero, mul_one]
  simp
theorem chaosL2_zero_const (c : ℝ) :
    (chaosL2 (d := 0) (fun _ : Fin 0 → ι => c) : (ι → ℝ) → ℝ)
      =ᵐ[std ι] fun _ => c := by
  unfold chaosL2
  exact (memLp_chaos _).coeFn_toLp.trans (Filter.Eventually.of_forall (chaos_zero_const c))
noncomputable def constChaosL2 (c : ℝ) : (ι → ℝ) →₂[std ι] ℝ :=
  chaosL2 (d := 0) (fun _ : Fin 0 → ι => c)
end Green17.SymmetricChaos
end
section
open scoped BigOperators
namespace Green17.SymmetricChaos
open HermiteProduct
variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
noncomputable def symmetrize (A : (Fin d → ι) → ℝ) (u : Fin d → ι) : ℝ :=
  (d.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin d), A (u ∘ σ)
omit [Fintype ι] [DecidableEq ι] in
theorem symmetric_symmetrize (A : (Fin d → ι) → ℝ) : Symmetric (symmetrize A) := by
  intro u τ
  unfold symmetrize
  congr 1
  apply Fintype.sum_equiv (Equiv.mulLeft τ)
  intro σ
  rfl
def wordPerm (σ : Equiv.Perm (Fin d)) : (Fin d → ι) ≃ (Fin d → ι) where
  toFun u := u ∘ σ
  invFun u := u ∘ σ.symm
  left_inv u := by funext i; simp
  right_inv u := by funext i; simp
omit [DecidableEq ι] in
theorem sum_wordPerm {M : Type} [AddCommMonoid M]
    (f : (Fin d → ι) → M) (σ : Equiv.Perm (Fin d)) :
    (∑ u, f (u ∘ σ)) = ∑ u, f u :=
  Fintype.sum_equiv (wordPerm σ) _ _ (fun _ => rfl)
omit [DecidableEq ι] in
theorem wordNorm_symmetrize_le (A : (Fin d → ι) → ℝ) :
    wordNorm (symmetrize A) ≤ wordNorm A := by
  have hn : 0 < (d.factorial : ℝ) := by positivity
  have hp₁ (u : Fin d → ι) : symmetrize A u ^ 2 ≤
      (d.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin d), A (u ∘ σ) ^ 2 := by
    have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
      (Finset.univ : Finset (Equiv.Perm (Fin d)))
      (r := fun σ => A (u ∘ σ)) (f := fun _ => (1:ℝ)) (g := fun σ => A (u ∘ σ)^2)
      (fun _ _ => zero_le_one) (fun _ _ => sq_nonneg _) (fun _ _ => by simp)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at h
    rw [symmetrize,mul_pow]
    refine (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans ?_
    have he : ((d.factorial : ℝ)⁻¹)^2 * (d.factorial : ℝ) = (d.factorial : ℝ)⁻¹ := by
      field_simp
    rw [← mul_assoc,he]
  have hp : wordNorm (symmetrize A) ^ 2 ≤ wordNorm A ^ 2 := by
    rw [wordNorm_sq, wordNorm_sq]
    calc
      _ ≤ ∑ u : Fin d → ι, (d.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin d), A (u ∘ σ) ^ 2 :=
        Finset.sum_le_sum (fun u _ => hp₁ u)
      _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        have h (σ : Equiv.Perm (Fin d)) :
            (∑ u : Fin d → ι, A (u ∘ σ)^2) = ∑ u : Fin d → ι, A u^2 :=
          sum_wordPerm (fun u => A u^2) σ
        simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
          Fintype.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ hn.ne']
  exact le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (Real.sqrt_nonneg _) hp
end Green17.SymmetricChaos
end
section
open scoped BigOperators
namespace Green17.SymmetricChaos
variable {X : Type} {P Q : X → Prop} [DecidablePred P] [DecidablePred Q]
section Whole
open HermiteProduct
variable {ι : Type} [Fintype ι] [DecidableEq ι]
omit [Fintype ι] [DecidableEq ι] in
theorem appendTensor_appendWord {q r : ℕ}
    (B : (Fin q → ι) → ℝ) (C : (Fin r → ι) → ℝ) (v : Fin q → ι) (w : Fin r → ι) :
    appendTensor B C (appendWord v w) = B v * C w := by
  unfold appendTensor
  have h : appendWordEquiv (v,w) = appendWord v w := rfl
  rw [← h, Equiv.symm_apply_apply]
end Whole
end Green17.SymmetricChaos
end
section
open Matrix WithLp
open scoped BigOperators Matrix.Norms.L2Operator
namespace Green17.Flattening
variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
def kroneckerReal (A : Matrix I J ℝ) (B : Matrix K L ℝ) :
    Matrix (I × K) (J × L) ℝ := fun i j => A i.1 j.1 * B i.2 j.2
theorem sum_mulVec_sq_le [DecidableEq J] (A : Matrix I J ℝ) (x : J → ℝ) :
    (∑ i, (A *ᵥ x) i ^ 2) ≤ ‖A‖^2 * ∑ j, x j ^ 2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (A.l2_opNorm_mulVec (toLp 2 x)) 2
  change ‖toLp 2 (A *ᵥ x)‖ ^ 2 ≤ (‖A‖ * ‖toLp 2 x‖)^2 at h
  rw [mul_pow] at h
  simpa only [PiLp.norm_sq_eq_of_L2, PiLp.toLp_apply, Real.norm_eq_abs, sq_abs] using h
omit [Fintype I] [Fintype K] in
theorem kroneckerReal_mulVec_components (A : Matrix I J ℝ) (B : Matrix K L ℝ)
    (x : J × L → ℝ) (i : I) (k : K) :
    ((kroneckerReal A B) *ᵥ x) (i,k) =
      (A *ᵥ fun j => (B *ᵥ fun l => x (j,l)) k) i := by
  unfold Matrix.mulVec dotProduct
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun l _ => by simp only [kroneckerReal]; ring)
theorem sum_kronecker_mulVec_sq_le [DecidableEq J] [DecidableEq L] (A : Matrix I J ℝ) (B : Matrix K L ℝ) (x : J × L → ℝ) :
    (∑ i, ((kroneckerReal A B) *ᵥ x) i ^ 2) ≤ (‖A‖ * ‖B‖)^2 * ∑ j, x j ^ 2 := by
  let z (j : J) (k : K) := (B *ᵥ fun l => x (j,l)) k
  calc
    _ = ∑ k : K, ∑ i : I, (A *ᵥ fun j => z j k) i ^ 2 := by
      rw [Fintype.sum_prod_type_right]
      exact Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl
        (fun i _ => congrArg (· ^ 2) (kroneckerReal_mulVec_components A B x i k)))
    _ ≤ ∑ k : K, ‖A‖^2 * ∑ j : J, z j k ^ 2 :=
      Finset.sum_le_sum (fun k _ => sum_mulVec_sq_le A (fun j => z j k))
    _ = ‖A‖^2 * ∑ j : J, ∑ k : K, z j k ^ 2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ ‖A‖^2 * ∑ j : J, ‖B‖ ^ 2 * ∑ l : L, x (j,l) ^ 2 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _ => sum_mulVec_sq_le B (fun l => x (j,l))))
        (sq_nonneg _)
    _ = _ := by rw [← Finset.mul_sum, ← mul_assoc, ← mul_pow, Fintype.sum_prod_type]
theorem opNorm_kroneckerReal_le [DecidableEq J] [DecidableEq L] (A : Matrix I J ℝ) (B : Matrix K L ℝ) :
    ‖kroneckerReal A B‖ ≤ ‖A‖ * ‖B‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (fun x => ?_)
  obtain ⟨u,rfl⟩ := (WithLp.equiv 2 (J × L → ℝ)).symm.surjective x
  have h := sum_kronecker_mulVec_sq_le A B u
  have h' : ‖(Matrix.toEuclideanLin (𝕜 := ℝ) (m := I × K) (n := J × L)).trans
      LinearMap.toContinuousLinearMap (kroneckerReal A B) (toLp 2 u)‖ ^ 2 ≤
      (‖A‖ * ‖B‖ * ‖toLp 2 u‖)^2 := by
    change ‖toLp 2 ((kroneckerReal A B) *ᵥ u)‖^2 ≤ (‖A‖ * ‖B‖ * ‖toLp 2 u‖)^2
    rw [mul_pow]
    simpa only [PiLp.norm_sq_eq_of_L2, PiLp.toLp_apply, Real.norm_eq_abs, sq_abs] using h
  exact le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0)
    (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)) h'
end Green17.Flattening
end
section
open MeasureTheory Matrix WithLp
open scoped BigOperators Matrix.Norms.L2Operator RealInnerProductSpace
namespace Green17.SymmetricChaos
open HermiteProduct Green17.Flattening
variable {ι : Type} [Fintype ι] [DecidableEq ι]
noncomputable def gradedChaos {D : ℕ} (A : (i : Fin D) → (Fin i.val → ι) → ℝ) :
    (ι → ℝ) →₂[std ι] ℝ := ∑ i, chaosL2 (A i)
end Green17.SymmetricChaos
end
section
open MeasureTheory Filter Matrix WithLp
open scoped BigOperators Matrix.Norms.L2Operator Topology
namespace Green17.Flattening
theorem opNorm_le_of_sq_bound {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    (A : Matrix I J ℝ) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ x : J → ℝ, (∑ i, (A *ᵥ x) i ^ 2) ≤ C^2 * ∑ j, x j ^ 2) :
    ‖A‖ ≤ C := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hc (fun x => ?_)
  obtain ⟨u,rfl⟩ := (WithLp.equiv 2 (J → ℝ)).symm.surjective x
  change ‖toLp 2 (A *ᵥ u)‖ ≤ C * ‖toLp 2 u‖
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (mul_nonneg hc (norm_nonneg _))
  rw [mul_pow]
  simpa only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs] using h u
def reindexMatrix {I J K L : Type} (a : I ≃ K) (b : J ≃ L) (M : Matrix K L ℝ) :
    Matrix I J ℝ := fun i j => M (a i) (b j)
theorem opNorm_reindex_le {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    [DecidableEq J] [DecidableEq L] (a : I ≃ K) (b : J ≃ L) (M : Matrix K L ℝ) :
    ‖reindexMatrix a b M‖ ≤ ‖M‖ := by
  apply opNorm_le_of_sq_bound _ (norm_nonneg _)
  intro x
  let y : L → ℝ := fun l => x (b.symm l)
  have hy (j : J) : y (b j) = x j := by simp [y]
  have hx (i : I) : (reindexMatrix a b M *ᵥ x) i =
      (M *ᵥ y) (a i) := by
    unfold Matrix.mulVec dotProduct reindexMatrix
    exact Fintype.sum_equiv b _ _ (fun j => by rw [hy])
  simp_rw [hx]
  have h := sum_mulVec_sq_le M y
  have h₁ : (∑ i, (M *ᵥ y) (a i) ^ 2) = ∑ k, (M *ᵥ y) k ^ 2 :=
    Fintype.sum_equiv a _ _ (fun _ => rfl)
  have h₂ : (∑ j, x j ^ 2) = ∑ l, y l ^ 2 :=
    Fintype.sum_equiv b _ _ (fun _ => by rw [hy])
  rwa [h₁,h₂]
theorem opNorm_reindex {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    [DecidableEq J] [DecidableEq L] (a : I ≃ K) (b : J ≃ L) (M : Matrix K L ℝ) :
    ‖reindexMatrix a b M‖ = ‖M‖ := by
  apply le_antisymm (opNorm_reindex_le a b M)
  have h : reindexMatrix a.symm b.symm (reindexMatrix a b M) = M := by
    ext i j
    simp only [reindexMatrix, Equiv.apply_symm_apply]
  simpa only [h] using (opNorm_reindex_le a.symm b.symm (reindexMatrix a b M))
end Green17.Flattening
end
section
open scoped BigOperators Matrix.Norms.L2Operator RealInnerProductSpace
namespace Green17.SymmetricChaos
open HermiteProduct Matrix WithLp
variable {ι : Type} [Fintype ι] [DecidableEq ι]
omit [DecidableEq ι] in
theorem wordNorm_eq_toLp_norm {d : ℕ} (A : (Fin d → ι) → ℝ) :
    wordNorm A = ‖toLp 2 A‖ := by
  have hs : (wordNorm A)^2 = ‖toLp 2 A‖^2 := by
    rw [wordNorm_sq]
    simp [PiLp.norm_sq_eq_of_L2,Real.norm_eq_abs]
  nlinarith [show 0 ≤ wordNorm A from Real.sqrt_nonneg _,norm_nonneg (toLp 2 A)]
end Green17.SymmetricChaos
end
section
open Filter Set
open scoped Topology InnerProductSpace
namespace Green17.HilbertUltra
variable {I : Type} (E : I → Type)
variable [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
def boundedFamilies : Submodule ℝ ((i : I) → E i) where
  carrier := {x | ∃ R : ℝ, ∀ i, ‖x i‖ ≤ R}
  zero_mem' := ⟨0,by simp⟩
  add_mem' := by
    rintro x y ⟨r,hr⟩ ⟨s,hs⟩
    exact ⟨r+s,fun i => (norm_add_le _ _).trans (add_le_add (hr i) (hs i))⟩
  smul_mem' := by
    rintro c x ⟨r,hr⟩
    refine ⟨‖c‖*r,fun i => ?_⟩
    change ‖c • x i‖ ≤ _
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hr i) (norm_nonneg _)
theorem exists_bounded_real_ultralimit (U : Ultrafilter I) (f : I → ℝ)
    (h : ∃ R : ℝ, ∀ᶠ i in (U : Filter I), ‖f i‖ ≤ R) :
    ∃ x, Tendsto f (U : Filter I) (𝓝 x) := by
  obtain ⟨R,hR⟩ := h
  have hm : ∀ᶠ i in (U : Filter I), f i ∈ Icc (-R) R :=
    hR.mono (fun i hi => abs_le.mp (by simpa [Real.norm_eq_abs] using hi))
  obtain ⟨x,_,hx⟩ := (isCompact_Icc : IsCompact (Icc (-R) R)).ultrafilter_le_nhds'
    (U.map f) (Ultrafilter.mem_map.mpr hm)
  exact ⟨x,hx⟩
theorem inner_family_bounded (x y : boundedFamilies E) :
    ∃ R : ℝ, ∀ i, ‖(inner ℝ (x.val i) (y.val i))‖ ≤ R := by
  obtain ⟨r,hr⟩ := x.property
  obtain ⟨s,hs⟩ := y.property
  refine ⟨max r 0 * max s 0,fun i => (norm_inner_le_norm _ _).trans ?_⟩
  exact mul_le_mul (le_max_of_le_left (hr i)) (le_max_of_le_left (hs i))
    (norm_nonneg _) (le_max_right _ _)
noncomputable def ultraInner (U : Ultrafilter I) (x y : boundedFamilies E) : ℝ :=
  Classical.choose (exists_bounded_real_ultralimit U (fun i => (inner ℝ (x.val i) (y.val i)))
    (let ⟨R,hR⟩ := inner_family_bounded E x y; ⟨R,Eventually.of_forall hR⟩))
theorem tendsto_ultraInner (U : Ultrafilter I) (x y : boundedFamilies E) :
    Tendsto (fun i => (inner ℝ (x.val i) (y.val i))) (U : Filter I) (𝓝 (ultraInner E U x y)) := by
  unfold ultraInner
  exact (exists_bounded_real_ultralimit U (fun i => inner ℝ (x.val i) (y.val i))
    (let ⟨R,hR⟩ := inner_family_bounded E x y; ⟨R,Eventually.of_forall hR⟩)).choose_spec
theorem ultraInner_comm (U : Ultrafilter I) (x y : boundedFamilies E) :
    ultraInner E U x y = ultraInner E U y x := by
  apply tendsto_nhds_unique (tendsto_ultraInner E U x y)
  simpa only [real_inner_comm] using tendsto_ultraInner E U y x
theorem ultraInner_self_nonneg (U : Ultrafilter I) (x : boundedFamilies E) :
    0 ≤ ultraInner E U x x :=
  ge_of_tendsto' (tendsto_ultraInner E U x x) (fun _ => real_inner_self_nonneg)
theorem ultraInner_add_left (U : Ultrafilter I) (x y z : boundedFamilies E) :
    ultraInner E U (x+y) z = ultraInner E U x z + ultraInner E U y z := by
  apply tendsto_nhds_unique (tendsto_ultraInner E U (x+y) z)
  have h := (tendsto_ultraInner E U x z).add (tendsto_ultraInner E U y z)
  convert h using 1
  funext i
  change inner ℝ (x.val i + y.val i) (z.val i) = _
  exact inner_add_left _ _ _
theorem ultraInner_smul_left (U : Ultrafilter I) (c : ℝ) (x y : boundedFamilies E) :
    ultraInner E U (c • x) y = c * ultraInner E U x y := by
  apply tendsto_nhds_unique (tendsto_ultraInner E U (c • x) y)
  have h := (tendsto_const_nhds (x := c)).mul (tendsto_ultraInner E U x y)
  convert h using 1
  funext i
  change inner ℝ (c • x.val i) (y.val i) = _
  exact real_inner_smul_left _ _ _
noncomputable abbrev innerCore (U : Ultrafilter I) :
    PreInnerProductSpace.Core ℝ (boundedFamilies E) where
  inner := ultraInner E U
  conj_inner_symm x y := ultraInner_comm E U y x
  re_inner_nonneg x := ultraInner_self_nonneg E U x
  add_left := ultraInner_add_left E U
  smul_left x y c := ultraInner_smul_left E U c x y
end Green17.HilbertUltra
end
section
open Filter Set
open scoped Topology InnerProductSpace
namespace Green17.HilbertUltra
variable {I : Type} (E : I → Type)
variable [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
def PreUltra (_U : Ultrafilter I) : Type _ := ↥(boundedFamilies E)
instance (U : Ultrafilter I) : AddCommGroup (PreUltra E U) :=
  inferInstanceAs (AddCommGroup (boundedFamilies E))
instance (U : Ultrafilter I) : Module ℝ (PreUltra E U) :=
  inferInstanceAs (Module ℝ (boundedFamilies E))
noncomputable abbrev preCore (U : Ultrafilter I) :
    PreInnerProductSpace.Core ℝ (PreUltra E U) :=
  innerCore E U
noncomputable instance (U : Ultrafilter I) : SeminormedAddCommGroup (PreUltra E U) :=
  letI : PreInnerProductSpace.Core ℝ (PreUltra E U) := preCore E U
  InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℝ)
noncomputable instance (U : Ultrafilter I) : InnerProductSpace ℝ (PreUltra E U) :=
  InnerProductSpace.ofCore (preCore E U)
noncomputable def fromFamily (U : Ultrafilter I) : boundedFamilies E →ₗ[ℝ] PreUltra E U :=
  LinearMap.id
@[simp] theorem inner_fromFamily (U : Ultrafilter I) (x y : boundedFamilies E) :
    ⟪fromFamily E U x,fromFamily E U y⟫_ℝ = ultraInner E U x y := rfl
abbrev HilbertLimit (U : Ultrafilter I) :=
  UniformSpace.Completion (SeparationQuotient (PreUltra E U))
noncomputable def familyClass (U : Ultrafilter I) (x : boundedFamilies E) :
    HilbertLimit E U :=
  let z : SeparationQuotient (PreUltra E U) := SeparationQuotient.mk (fromFamily E U x)
  z
theorem inner_familyClass (U : Ultrafilter I) (x y : boundedFamilies E) :
    ⟪familyClass E U x,familyClass E U y⟫_ℝ = ultraInner E U x y := by
  rw [familyClass,familyClass,UniformSpace.Completion.inner_coe,
    SeparationQuotient.inner_mk_mk,inner_fromFamily]
theorem tendsto_inner_familyClass (U : Ultrafilter I) (x y : boundedFamilies E) :
    Tendsto (fun i => ⟪x.val i,y.val i⟫_ℝ) (U : Filter I)
      (𝓝 ⟪familyClass E U x,familyClass E U y⟫_ℝ) := by
  rw [inner_familyClass]
  exact tendsto_ultraInner E U x y
theorem tendsto_norm_familyClass (U : Ultrafilter I) (x : boundedFamilies E) :
    Tendsto (fun i => ‖x.val i‖) (U : Filter I) (𝓝 ‖familyClass E U x‖) := by
  have h := (Real.continuous_sqrt.continuousAt.tendsto.comp (tendsto_inner_familyClass E U x x))
  have he : Real.sqrt (inner ℝ (familyClass E U x) (familyClass E U x)) =
      ‖familyClass E U x‖ := (norm_eq_sqrt_real_inner (familyClass E U x)).symm
  simpa only [Function.comp_def,he,real_inner_self_eq_norm_sq,Real.sqrt_sq_eq_abs,abs_norm] using h
end Green17.HilbertUltra
end
section
open Filter
open scoped Topology InnerProductSpace
namespace Green17.HilbertUltra
variable {I : Type} (E F : I → Type)
variable [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
variable [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
variable (U : Ultrafilter I) (T : ∀ i, E i →L[ℝ] F i) (C : ℝ) (hC : ∀ i, ‖T i‖ ≤ C)
noncomputable def mapFamily : boundedFamilies E →ₗ[ℝ] boundedFamilies F where
  toFun x := ⟨fun i => T i (x.val i),by
    obtain ⟨R,hR⟩ := x.property
    refine ⟨C * max R 0,fun i => ?_⟩
    apply ((T i).le_opNorm _).trans
    exact mul_le_mul (hC i) ((hR i).trans (le_max_left _ _)) (norm_nonneg _)
      ((norm_nonneg _).trans (hC i))⟩
  map_add' x y := by ext i; exact map_add (T i) _ _
  map_smul' c x := by ext i; exact map_smul (T i) _ _
theorem norm_familyClass_map_le (x : boundedFamilies E) :
    ‖familyClass F U (mapFamily E F T C hC x)‖ ≤ C * ‖familyClass E U x‖ := by
  apply le_of_tendsto_of_tendsto (tendsto_norm_familyClass F U _)
    ((tendsto_const_nhds (x := C)).mul (tendsto_norm_familyClass E U x))
  refine Eventually.of_forall fun i => ?_
  change ‖T i (x.val i)‖ ≤ C * ‖x.val i‖
  exact ((T i).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hC i) (norm_nonneg _))
@[simp] theorem norm_familyClass_eq_pre (x : boundedFamilies E) :
    ‖familyClass E U x‖ = ‖fromFamily E U x‖ := by
  change ‖((SeparationQuotient.mk (fromFamily E U x) :
      SeparationQuotient (PreUltra E U)) : HilbertLimit E U)‖ = _
  simp
noncomputable def preOperator : PreUltra E U →L[ℝ] PreUltra F U :=
  ((fromFamily F U).comp ((mapFamily E F T C hC).comp
    (show PreUltra E U →ₗ[ℝ] boundedFamilies E from LinearMap.id))).mkContinuous C <|
    fun x => by
      let y : boundedFamilies E := x
      change ‖fromFamily F U (mapFamily E F T C hC y)‖ ≤ C * ‖fromFamily E U y‖
      rw [← norm_familyClass_eq_pre F U,← norm_familyClass_eq_pre E U]
      exact norm_familyClass_map_le E F U T C hC y
noncomputable def separatedOperator :
    SeparationQuotient (PreUltra E U) →L[ℝ] SeparationQuotient (PreUltra F U) :=
  SeparationQuotient.liftCLM
    ((SeparationQuotient.mkCLM ℝ (PreUltra F U)).comp (preOperator E F U T C hC))
    (fun _ _ h => (h.map (by fun_prop)).eq)
noncomputable def limitOperator : HilbertLimit E U →L[ℝ] HilbertLimit F U :=
  (separatedOperator E F U T C hC).completion
theorem limitOperator_familyClass (x : boundedFamilies E) :
    limitOperator E F U T C hC (familyClass E U x) =
      familyClass F U (mapFamily E F T C hC x) := by
  unfold limitOperator familyClass
  rw [ContinuousLinearMap.completion_apply_coe]
  rfl
theorem tendsto_inner_limitOperator (x : boundedFamilies E) (y : boundedFamilies F) :
    Tendsto (fun i => ⟪T i (x.val i), y.val i⟫_ℝ) (U : Filter I)
      (𝓝 ⟪limitOperator E F U T C hC (familyClass E U x), familyClass F U y⟫_ℝ) := by
  rw [limitOperator_familyClass]
  exact tendsto_inner_familyClass F U _ y
end Green17.HilbertUltra
end
section
open Set Filter
open scoped InnerProductSpace Topology
namespace Green17.HilbertUltra
variable {I : Type} (E F : I → Type)
variable [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
variable [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
theorem denseRange_familyClass (U : Ultrafilter I) : DenseRange (familyClass E U) := by
  apply Dense.mono _ UniformSpace.Completion.denseRange_coe
  rintro _ ⟨q,rfl⟩
  obtain ⟨x,rfl⟩ := SeparationQuotient.surjective_mk q
  refine ⟨(show boundedFamilies E from x),?_⟩
  rfl
theorem limitOperator_adjoint_pair (U : Ultrafilter I)
    (T : ∀ i, E i →L[ℝ] F i) (S : ∀ i, F i →L[ℝ] E i)
    (C C' : ℝ) (hC : ∀ i, ‖T i‖ ≤ C) (hC' : ∀ i, ‖S i‖ ≤ C')
    (h : ∀ i x y, ⟪T i x,y⟫_ℝ = ⟪x,S i y⟫_ℝ)
    (x : HilbertLimit E U) (y : HilbertLimit F U) :
    ⟪limitOperator E F U T C hC x,y⟫_ℝ =
      ⟪x,limitOperator F E U S C' hC' y⟫_ℝ := by
  let A := limitOperator E F U T C hC
  let B := limitOperator F E U S C' hC'
  change ⟪A x,y⟫_ℝ = ⟪x,B y⟫_ℝ
  refine isClosed_property (e := Prod.map (familyClass E U) (familyClass F U))
    ((denseRange_familyClass E U).prodMap (denseRange_familyClass F U))
    (p := fun q => ⟪A q.1,q.2⟫_ℝ = ⟪q.1,B q.2⟫_ℝ)
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_ (x,y)
  rintro ⟨a,b⟩
  change ⟪A (familyClass E U a),familyClass F U b⟫_ℝ =
    ⟪familyClass E U a,B (familyClass F U b)⟫_ℝ
  have h₁ := tendsto_inner_limitOperator E F U T C hC a b
  have h₂ := tendsto_inner_limitOperator F E U S C' hC' b a
  have hseq : (fun i => ⟪T i (a.val i),b.val i⟫_ℝ) =
      (fun i => ⟪S i (b.val i),a.val i⟫_ℝ) := by
    funext i
    rw [h,real_inner_comm]
  rw [hseq] at h₁
  exact (tendsto_nhds_unique h₁ h₂).trans ((real_inner_comm (familyClass E U a) (B (familyClass F U b))))
end Green17.HilbertUltra
end
section
open Filter
open scoped Topology
namespace Green17.HilbertUltra
variable {I : Type} (E : I → Type)
variable [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
noncomputable def familyClassLinear (U : Ultrafilter I) :
    boundedFamilies E →ₗ[ℝ] HilbertLimit E U :=
  UniformSpace.Completion.toComplL.toLinearMap.comp
    ((SeparationQuotient.mkCLM ℝ (PreUltra E U)).toLinearMap.comp (fromFamily E U))
@[simp] theorem familyClassLinear_apply (U : Ultrafilter I) (x : boundedFamilies E) :
    familyClassLinear E U x = familyClass E U x := rfl
theorem tendsto_dist_familyClass (U : Ultrafilter I) (x y : boundedFamilies E) :
    Tendsto (fun i => dist (x.val i) (y.val i)) (U : Filter I)
      (𝓝 (dist (familyClass E U x) (familyClass E U y))) := by
  have h := tendsto_norm_familyClass E U (x-y)
  change Tendsto (fun i => ‖x.val i - y.val i‖) (U : Filter I)
    (𝓝 ‖familyClass E U (x-y)‖) at h
  rw [show familyClass E U (x-y) = familyClass E U x - familyClass E U y from
    (map_sub (familyClassLinear E U) x y)] at h
  simpa only [dist_eq_norm] using h
end Green17.HilbertUltra
end
section
open Filter Set
open scoped Topology
namespace Green17.HilbertUltra
variable (E : ℕ → Type)
variable [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
theorem familyClass_surjective (U : Ultrafilter ℕ) (hfree : (U : Filter ℕ) ≤ atTop) :
    Function.Surjective (familyClass E U) := by
  classical
  intro v
  let r (k : ℕ) : ℝ := 1/(k+1)
  have hr (k : ℕ) : 0 < r k := by dsimp [r]; positivity
  have hrmono {j k : ℕ} (h : j ≤ k) : r k ≤ r j := by
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast Nat.succ_le_succ h
  obtain ⟨b,hb⟩ := Classical.axiomOfChoice (fun k : ℕ =>
      Metric.mem_closure_iff.mp (denseRange_familyClass E U v) (r k) (hr k))
  obtain ⟨x,hx⟩ := Classical.axiomOfChoice (fun k => (hb k).1)
  have hnear (k : ℕ) : dist (familyClass E U (x k)) v < r k := by
    rw [hx]
    rw [dist_comm (b k) v]
    exact (hb k).2
  obtain ⟨R0,hR0⟩ := (x 0).property
  let R := max R0 (‖v‖+2)
  let good (i k : ℕ) : Prop := k = 0 ∨
    (‖(x k).val i‖ ≤ R ∧ ∀ j < k, dist ((x k).val i) ((x j).val i) ≤ 3 * r j)
  let cand (i : ℕ) := (Finset.range (i+1)).filter (good i)
  have hnon (i : ℕ) : (cand i).Nonempty := ⟨0,by simp [cand,good]⟩
  let K (i : ℕ) := (cand i).max' (hnon i)
  have hKg (i : ℕ) : good i (K i) :=
    (Finset.mem_filter.mp (Finset.max'_mem (cand i) (hnon i))).2
  have hgood (k : ℕ) : ∀ᶠ i in (U : Filter ℕ), good i k := by
    have hnormlim : ‖familyClass E U (x k)‖ < R := by
      have h1 := norm_le_norm_sub_add (familyClass E U (x k)) v
      rw [← dist_eq_norm] at h1
      have hk := (hnear k).trans_le (hrmono (Nat.zero_le k))
      have hr0 : r 0 = 1 := by simp [r]
      rw [hr0] at hk
      exact (show ‖familyClass E U (x k)‖ < ‖v‖+2 by linarith).trans_le (le_max_right _ _)
    have hdistlim (j : ℕ) (hjk : j < k) :
        dist (familyClass E U (x k)) (familyClass E U (x j)) < 3*r j := by
      have h1 := dist_triangle_right (familyClass E U (x k)) (familyClass E U (x j)) v
      have hj := hnear j
      have hk := (hnear k).trans_le (hrmono hjk.le)
      linarith [hr j]
    have hd : ∀ᶠ i in (U : Filter ℕ), ∀ j ∈ Finset.range k,
        dist ((x k).val i) ((x j).val i) < 3*r j :=
      (eventually_all_finset _).mpr fun j hj =>
        (tendsto_dist_familyClass E U (x k) (x j)).eventually_lt_const
          (hdistlim j (Finset.mem_range.mp hj))
    filter_upwards [(tendsto_norm_familyClass E U (x k)).eventually_lt_const hnormlim,hd] with i hn hd
    exact Or.inr ⟨hn.le,fun j hj => (hd j (Finset.mem_range.mpr hj)).le⟩
  have hK (k : ℕ) : ∀ᶠ i in (U : Filter ℕ), k ≤ K i := by
    filter_upwards [hgood k,hfree (eventually_ge_atTop k)] with i hi hk
    apply (cand i).le_max'
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hk),hi⟩
  let y : boundedFamilies E := ⟨fun i => (x (K i)).val i,⟨R,fun i => by
    change ‖(x (K i)).val i‖ ≤ R
    rcases hKg i with h0|h1
    · rw [h0]
      exact (hR0 i).trans (le_max_left _ _)
    · exact h1.1⟩⟩
  refine ⟨y,?_⟩
  have hd (j : ℕ) : dist (familyClass E U y) (familyClass E U (x j)) ≤ 3*r j := by
    apply le_of_tendsto (tendsto_dist_familyClass E U y (x j))
    filter_upwards [hK (j+1)] with i hi
    rcases hKg i with h0|h1
    · omega
    · exact h1.2 j (by omega)
  have ht (j : ℕ) : dist (familyClass E U y) v ≤ 4*r j := by
    calc
      _ ≤ dist (familyClass E U y) (familyClass E U (x j)) +
          dist (familyClass E U (x j)) v := dist_triangle _ _ _
      _ ≤ 4*r j := by linarith [hd j,(hnear j).le]
  have hr0 : Tendsto (fun j => 4 * r j) atTop (𝓝 (0:ℝ)) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := (4:ℝ))).mul
      tendsto_one_div_add_atTop_nhds_zero_nat
  exact dist_eq_zero.mp (le_antisymm (ge_of_tendsto' hr0 ht) dist_nonneg)
end Green17.HilbertUltra
end
section
open Set
open scoped InnerProductSpace
namespace Green17.HilbertUltra
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
def decomposables (S : Set H) : Submodule ℝ H :=
  (Submodule.span ℝ S).topologicalClosure
omit [CompleteSpace H] in
theorem primitive_inner_generator_zero (S : Set H) {x p : H}
    (hp : p ∈ (decomposables S)ᗮ) (hx : x ∈ S) : ⟪x,p⟫_ℝ = 0 := by
  exact ((decomposables S).mem_orthogonal p).mp hp x
    (Submodule.le_topologicalClosure _ (Submodule.subset_span hx))
end Green17.HilbertUltra
end
section
open WithLp Filter
open scoped BigOperators Topology InnerProductSpace
namespace Green17.SymmetricChaos
variable {ι : Type} [Fintype ι] {p q : ℕ}
def symmetricGrade (d : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin d → ι)) where
  carrier := {a | Symmetric a.ofLp}
  zero_mem' := by intro _ _; rfl
  add_mem' := by
    intro a b ha hb u σ
    change a.ofLp (u ∘ σ) + b.ofLp (u ∘ σ) = a.ofLp u + b.ofLp u
    rw [ha u σ,hb u σ]
  smul_mem' := by
    intro c a ha u σ
    change c * a.ofLp (u ∘ σ) = c * a.ofLp u
    rw [ha u σ]
noncomputable def concatGrade [DecidableEq ι]
    (a : symmetricGrade (ι := ι) p) (b : symmetricGrade (ι := ι) q) :
    symmetricGrade (ι := ι) (p+q) :=
  ⟨toLp 2 (symmetrize (appendTensor a.val.ofLp b.val.ofLp)),symmetric_symmetrize _⟩
theorem wordNorm_appendTensor (a : (Fin p → ι) → ℝ) (b : (Fin q → ι) → ℝ) :
    wordNorm (appendTensor a b) = wordNorm a * wordNorm b := by
  unfold wordNorm
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _),Finset.sum_mul_sum]
  congr 1
  calc
    _ = ∑ uv : (Fin p → ι) × (Fin q → ι), (a uv.1)^2 * (b uv.2)^2 := by
      let e := appendWordEquiv (ι := ι) (d := p) (e := q)
      symm
      apply Fintype.sum_equiv e
      intro u
      simp [appendTensor,e,mul_pow]
    _ = _ := Fintype.sum_prod_type _
theorem norm_concatGrade_le [DecidableEq ι] (a : symmetricGrade (ι := ι) p)
    (b : symmetricGrade (ι := ι) q) :
    ‖concatGrade a b‖ ≤ ‖a‖*‖b‖ := by
  change ‖toLp 2 (symmetrize (appendTensor a.val.ofLp b.val.ofLp))‖ ≤ ‖a.val‖*‖b.val‖
  rw [← wordNorm_eq_toLp_norm]
  refine (wordNorm_symmetrize_le _).trans ?_
  rw [wordNorm_appendTensor,wordNorm_eq_toLp_norm,wordNorm_eq_toLp_norm]
section Varying
variable {I : Type} (ιs : I → Type) [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]
abbrev GradeLimit (U : Ultrafilter I) (d : ℕ) :=
  HilbertUltra.HilbertLimit (fun i => symmetricGrade (ι := ιs i) d) U
noncomputable def concatFamilies
    (a : HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) p))
    (b : HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) q)) :
    HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (p+q)) :=
  ⟨fun i => concatGrade (a.val i) (b.val i),by
    obtain ⟨M,hM⟩ := a.property
    obtain ⟨N,hN⟩ := b.property
    refine ⟨max M 0*max N 0,fun i => (norm_concatGrade_le _ _).trans ?_⟩
    exact mul_le_mul ((hM i).trans (le_max_left _ _)) ((hN i).trans (le_max_left _ _))
      (norm_nonneg _) (le_max_right _ _)⟩
def lowerGradeGenerators (U : Ultrafilter I) (d : ℕ) : Set (GradeLimit ιs U d) :=
  {v | ∃ (p q : ℕ) (hd : p+q = d), 0 < p ∧ 0 < q ∧
    ∃ (a : HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) p))
      (b : HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) q)),
      v = hd ▸ HilbertUltra.familyClass _ U (concatFamilies ιs a b)}
end Varying
end Green17.SymmetricChaos
end
section
open Matrix WithLp
open scoped BigOperators Matrix.Norms.L2Operator
namespace Green17.SymmetricChaos
open Green17.Flattening
variable {A B : Type}
def wordTensor (M : Matrix B A ℝ) (d : ℕ) :
    Matrix (Fin d → B) (Fin d → A) ℝ :=
  fun u v => ∏ j, M (u j) (v j)
@[simp] theorem wordTensor_transpose (M : Matrix B A ℝ) (d : ℕ) :
    (wordTensor M d).transpose = wordTensor M.transpose d := rfl
theorem wordTensor_perm (M : Matrix B A ℝ) {d : ℕ}
    (u : Fin d → B) (v : Fin d → A) (τ : Equiv.Perm (Fin d)) :
    wordTensor M d (u ∘ τ) (v ∘ τ) = wordTensor M d u v := by
  unfold wordTensor
  exact Fintype.prod_equiv τ (fun j => M ((u ∘ τ) j) ((v ∘ τ) j))
    (fun j => M (u j) (v j)) (fun _ => rfl)
theorem wordTensor_append (M : Matrix B A ℝ) (p q : ℕ)
    (u : (Fin p → B) × (Fin q → B)) (v : (Fin p → A) × (Fin q → A)) :
    wordTensor M (p+q) (appendWordEquiv u) (appendWordEquiv v) =
      wordTensor M p u.1 v.1 * wordTensor M q u.2 v.2 := by
  unfold wordTensor
  rw [Fin.prod_univ_add]
  simp [appendWordEquiv,appendWord,← finSumFinEquiv_apply_left,← finSumFinEquiv_apply_right]
theorem wordTensor_block (M : Matrix B A ℝ) (p q : ℕ) :
    wordTensor M (p+q) =
      reindexMatrix appendWordEquiv.symm appendWordEquiv.symm
        (kroneckerReal (wordTensor M p) (wordTensor M q)) := by
  ext u v
  obtain ⟨u,rfl⟩ := appendWordEquiv.surjective u
  obtain ⟨v,rfl⟩ := appendWordEquiv.surjective v
  simpa [reindexMatrix,kroneckerReal] using wordTensor_append M p q u v
variable [Fintype A] [Fintype B] [DecidableEq A]
theorem wordTensor_symmetry (M : Matrix B A ℝ) {d : ℕ}
    {a : (Fin d → A) → ℝ} (ha : Symmetric a) : Symmetric (wordTensor M d *ᵥ a) := by
  intro u τ
  simp only [Matrix.mulVec,dotProduct]
  apply (Fintype.sum_equiv (wordPerm τ).symm _ _ ?_)
  intro w
  let v := (wordPerm τ).symm w
  have hv : v ∘ τ = w := (wordPerm τ).apply_symm_apply w
  rw [show w = v ∘ τ from hv.symm,wordTensor_perm,ha]
  simp only [show v ∘ τ = wordPerm τ v from rfl, Equiv.symm_apply_apply]
theorem opNorm_wordTensor_le (M : Matrix B A ℝ) (d : ℕ) :
    ‖wordTensor M d‖ ≤ ‖M‖^d := by
  induction d with
  | zero =>
    rw [pow_zero]
    apply opNorm_le_of_sq_bound _ zero_le_one
    let : Unique (Fin 0 → A) := Pi.uniqueOfIsEmpty (fun _ : Fin 0 => A)
    let : Unique (Fin 0 → B) := Pi.uniqueOfIsEmpty (fun _ : Fin 0 => B)
    intro x
    simp [wordTensor,Matrix.mulVec,dotProduct,Fintype.sum_unique]
  | succ d ih =>
    rw [wordTensor_block,pow_succ]
    have h1 : ‖wordTensor M 1‖ = ‖M‖ := by
      let a : (Fin 1 → B) ≃ B := Equiv.funUnique (Fin 1) B
      let b : (Fin 1 → A) ≃ A := Equiv.funUnique (Fin 1) A
      have h : wordTensor M 1 = reindexMatrix a b M := by
        ext x y
        simp [wordTensor,reindexMatrix,a,b,Fin.prod_univ_one]
      rw [h,opNorm_reindex]
    exact (opNorm_reindex_le _ _ _).trans <|
      (opNorm_kroneckerReal_le _ _).trans (by rw [h1]; gcongr)
end Green17.SymmetricChaos
end
section
open Matrix Filter
open scoped BigOperators Matrix.Norms.L2Operator Topology
namespace Green17.SymmetricChaos
open Green17.Flattening
def labeledTensor {X J ι : Type} [Fintype J] (tag : X → J)
    (F : (j : J) → ({x // tag x = j} → ι) → ℝ) (z : X → ι) : ℝ :=
  ∏ j, F j (fun x => z x.val)
end Green17.SymmetricChaos
end
section
open Filter Matrix
open scoped BigOperators Topology Matrix.Norms.L2Operator
namespace Green17.SymmetricChaos
variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
theorem wordTensor_mul {C : Type} [Fintype C] [DecidableEq C]
    (M : Matrix C B ℝ) (N : Matrix B A ℝ) (d : ℕ) :
    wordTensor (M*N) d = wordTensor M d * wordTensor N d := by
  ext u w
  change (∏ j, ∑ v, M (u j) v * N v (w j)) =
    ∑ v : Fin d → B, wordTensor M d u v * wordTensor N d v w
  rw [Fintype.prod_sum]
  simp only [wordTensor, Finset.prod_mul_distrib]
theorem wordTensor_one (d : ℕ) :
    wordTensor (1 : Matrix A A ℝ) d = (1 : Matrix (Fin d → A) (Fin d → A) ℝ) := by
  classical
  ext u v
  simp only [wordTensor, Matrix.one_apply]
  by_cases h : u = v
  · subst v
    simp
  · obtain ⟨j,hj⟩ : ∃ j, u j ≠ v j := by
      by_contra! ht
      exact h (funext ht)
    rw [if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)
theorem wordTensor_pairing {C : Type} [Fintype C] [DecidableEq C]
    (M : Matrix C A ℝ) (N : Matrix C B ℝ) (d : ℕ)
    (a : (Fin d → A) → ℝ) (b : (Fin d → B) → ℝ) :
    (wordTensor M d *ᵥ a) ⬝ᵥ (wordTensor N d *ᵥ b) =
      a ⬝ᵥ (wordTensor (Mᵀ*N) d *ᵥ b) := by
  rw [dotProduct_comm (wordTensor M d *ᵥ a) (wordTensor N d *ᵥ b)]
  rw [← dotProduct_transpose_mulVec (wordTensor M d) a (wordTensor N d *ᵥ b)]
  rw [wordTensor_transpose, mulVec_mulVec, ← wordTensor_mul]
theorem wordNorm_wordTensor_mulVec_le (M : Matrix B A ℝ) (d : ℕ)
    (a : (Fin d → A) → ℝ) :
    wordNorm (wordTensor M d *ᵥ a) ≤ ‖M‖^d * wordNorm a := by
  have h := Green17.Flattening.sum_mulVec_sq_le (wordTensor M d) a
  refine (Real.sqrt_le_sqrt h).trans ?_
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  exact mul_le_mul_of_nonneg_right (opNorm_wordTensor_le M d) (Real.sqrt_nonneg _)
end Green17.SymmetricChaos
end
section
open Matrix MeasureTheory
open scoped BigOperators
namespace Green17.PhaseHaar
open Green17
noncomputable def ternaryRoleGaussianMatrix (j : Fin 3) :
    Matrix ternaryPhaseSupport (Fin 2) ℝ :=
  fun a k => Real.sqrt ((ternaryPhaseProbability : Measure ternaryPhaseSupport).real {a}) *
    ternaryNoiseScore k.succ (a.val j)
theorem ternaryPhase_role_sum (j : Fin 3) (g : Fin 3 → ℝ) :
    (∑ a : ternaryPhaseSupport,
      (ternaryPhaseProbability : Measure ternaryPhaseSupport).real {a} * g (a.val j)) =
      ∑ b, ternaryNoiseWeight b * g b := by
  classical
  let u := fun a : ternaryPhaseSupport =>
    (ternaryPhaseProbability : Measure ternaryPhaseSupport).real {a}
  change (∑ a, u a * g (a.val j)) = _
  calc
    _ = ∑ a : ternaryPhaseSupport, ∑ b : Fin 3, (if a.val j = b then u a else 0) * g b := by
      apply Finset.sum_congr rfl
      intro a _
      simp [ite_mul]
    _ = ∑ b : Fin 3, (∑ a : ternaryPhaseSupport, if a.val j = b then u a else 0) * g b := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ = _ := by simp_rw [u, ternaryPhaseProbability_uniform_role]
theorem ternaryRoleGaussianGram (j l : Fin 3) (k m : Fin 2) :
    ((ternaryRoleGaussianMatrix j)ᵀ * ternaryRoleGaussianMatrix l) k m =
      ∑ a : ternaryPhaseSupport,
        (ternaryPhaseProbability : Measure ternaryPhaseSupport).real {a} *
          (ternaryNoiseScore k.succ (a.val j) * ternaryNoiseScore m.succ (a.val l)) := by
  rw [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro a _
  rw [Matrix.transpose_apply]
  unfold ternaryRoleGaussianMatrix
  let v := (ternaryPhaseProbability : Measure ternaryPhaseSupport).real {a}
  have hv : 0 ≤ v := measureReal_nonneg
  have h : (Real.sqrt v)^2 = v := Real.sq_sqrt hv
  change (Real.sqrt v * _) * (Real.sqrt v * _) = v * _
  calc
    _ = (Real.sqrt v)^2 *
        (ternaryNoiseScore k.succ (a.val j) * ternaryNoiseScore m.succ (a.val l)) := by ring
    _ = _ := by rw [h]
theorem ternaryRoleGaussian_isometry (j : Fin 3) :
    (ternaryRoleGaussianMatrix j)ᵀ * ternaryRoleGaussianMatrix j = 1 := by
  classical
  ext k m
  rw [ternaryRoleGaussianGram, ternaryPhase_role_sum j
    (fun x => ternaryNoiseScore k.succ x * ternaryNoiseScore m.succ x),
    ternaryNoiseScore_orthogonal, Matrix.one_apply]
  by_cases hm : k=m
  · subst m
    simp
  · have hs : k.succ ≠ m.succ := fun h => hm (Fin.succ_injective _ h)
    simp [hm, hs]
end Green17.PhaseHaar
end
section
open scoped BigOperators
namespace Green17.PhaseHaar
noncomputable def rotationMatrix (s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun a b => if a = b then 1/2 else if a = 0 then s else -s
theorem rotationMatrix_cube (s : ℝ) (hs : s^2 = 3/4) :
    rotationMatrix s ^ 3 = -(1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num +decide [pow_succ,Matrix.mul_apply,Matrix.one_apply,Fin.sum_univ_two,rotationMatrix] <;>
    nlinarith [congrArg (fun z : ℝ => z * s) hs]
theorem rotationMatrix_six (s : ℝ) (hs : s^2 = 3/4) :
    rotationMatrix s ^ 6 = 1 := by
  rw [show (6:ℕ) = 3*2 from rfl, pow_mul, rotationMatrix_cube _ hs]
  simp
theorem rotationMatrix_transpose_mul_self (s : ℝ) (hs : s^2 = 3/4) :
    (rotationMatrix s).transpose * rotationMatrix s = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num +decide [Matrix.mul_apply,Matrix.one_apply,Fin.sum_univ_two,rotationMatrix] <;> nlinarith
theorem rotationMatrix_transpose_eq_pow (s : ℝ) (hs : s^2 = 3/4) :
    (rotationMatrix s).transpose = rotationMatrix s ^ 5 := by
  calc
    _ = (rotationMatrix s).transpose * rotationMatrix s ^ 6 := by rw [rotationMatrix_six _ hs,mul_one]
    _ = _ := by rw [show (6:ℕ) = 5 + 1 by decide,pow_succ',← mul_assoc,
      rotationMatrix_transpose_mul_self _ hs,one_mul]
noncomputable def centeredScore2 (a b : ℝ) (k : Fin 2) (x : Fin 3) : ℝ :=
  if k = 0 then if x = 0 then a else if x = 1 then -a else 0
  else if x = 2 then -2*b else b
set_option maxHeartbeats 1000000 in
theorem centeredScore2_role_gram (a b : ℝ) (ha : a^2 = 3/2) (hb : b^2 = 1/2)
    (j l : Fin 3) (k m : Fin 2) :
    (∑ x : Fin 3, (1/6 : ℝ) *
      (centeredScore2 a b k x * centeredScore2 a b m x +
        centeredScore2 a b k (x+j) * centeredScore2 a b m (x+l))) =
      (if j = l then (1 : Matrix (Fin 2) (Fin 2) ℝ) else
        (1/2 : ℝ) • (if l = j+1 then rotationMatrix (a*b) else (rotationMatrix (a*b)).transpose)) k m := by
  fin_cases j <;> fin_cases l <;> fin_cases k <;> fin_cases m <;>
    norm_num +decide [Fin.sum_univ_three,centeredScore2,rotationMatrix,Matrix.one_apply,
      Matrix.transpose_apply,Matrix.smul_apply,smul_eq_mul] <;> nlinarith
end Green17.PhaseHaar
end
section
open Matrix MeasureTheory
open scoped BigOperators
namespace Green17.PhaseHaar
open Green17
noncomputable def ternaryRotation : Matrix (Fin 2) (Fin 2) ℝ :=
  rotationMatrix (ternaryScaleA * ternaryScaleB)
theorem ternaryRotation_offDiagonal_sq :
    (ternaryScaleA * ternaryScaleB)^2 = (3:ℝ)/4 := by
  have ha : ternaryScaleA^2 = 3/2 := Real.sq_sqrt (by norm_num)
  have hb : ternaryScaleB^2 = 1/2 := Real.sq_sqrt (by norm_num)
  rw [mul_pow,ha,hb]
  norm_num
theorem ternaryRotation_six : ternaryRotation ^ 6 = 1 :=
  rotationMatrix_six _ ternaryRotation_offDiagonal_sq
theorem ternaryRotation_transpose_eq_pow : ternaryRotationᵀ = ternaryRotation ^ 5 :=
  rotationMatrix_transpose_eq_pow _ ternaryRotation_offDiagonal_sq
theorem ternaryRotation_transpose_mul_self : ternaryRotationᵀ * ternaryRotation = 1 :=
  rotationMatrix_transpose_mul_self _ ternaryRotation_offDiagonal_sq
theorem ternaryNoiseScore_succ_eq_centered (k : Fin 2) (x : Fin 3) :
    ternaryNoiseScore k.succ x = centeredScore2 ternaryScaleA ternaryScaleB k x := by
  fin_cases k <;> fin_cases x <;> norm_num +decide [ternaryNoiseScore,centeredScore2]
theorem ternaryRoleGaussianGram_rotation (j l : Fin 3) :
    (ternaryRoleGaussianMatrix j)ᵀ * ternaryRoleGaussianMatrix l =
      if j = l then 1 else (1/2 : ℝ) •
        (if l = j+1 then ternaryRotation else ternaryRotationᵀ) := by
  classical
  ext k m
  rw [ternaryRoleGaussianGram]
  simp only [ternaryPhaseProbability_atom,ternaryNoiseScore_succ_eq_centered]
  let w : Fin 2 → Fin 3 → ℝ := centeredScore2 ternaryScaleA ternaryScaleB
  change (∑ a : ternaryPhaseSupport, (1/6 : ℝ) *
      (w k (a.val j) * w m (a.val l))) = _
  have he : (∑ a : ternaryPhaseSupport, (1/6 : ℝ) *
      (w k (a.val j) * w m (a.val l))) =
      ∑ a : TernaryAtom, (1/6 : ℝ) * (w k (ternaryRole j a) * w m (ternaryRole l a)) :=
    Fintype.sum_equiv ternaryPhaseSupportEquiv.symm _ _ fun a => by
      have h (i : Fin 3) : ternaryRole i (ternaryPhaseSupportEquiv.symm a) = a.val i :=
        congrArg (fun t : ternaryPhaseSupport => t.val i)
          (ternaryPhaseSupportEquiv.apply_symm_apply a)
      rw [h j,h l]
  rw [he,Fintype.sum_prod_type]
  have hb : (∑ x : Fin 3, ∑ b : Bool, (1/6 : ℝ) *
      (w k (ternaryRole j (x,b)) * w m (ternaryRole l (x,b)))) =
      ∑ x : Fin 3, (1/6 : ℝ) *
        (w k x * w m x + w k (x+j) * w m (x+l)) := by
    apply Finset.sum_congr rfl
    intro x _
    simp only [Fintype.sum_bool,ternaryRole, Bool.false_eq_true,ite_false,ite_true,add_zero,mul_add]
    ring
  rw [hb]
  exact centeredScore2_role_gram ternaryScaleA ternaryScaleB
    (Real.sq_sqrt (by norm_num)) (Real.sq_sqrt (by norm_num)) j l k m
end Green17.PhaseHaar
end
section
open Matrix
open scoped BigOperators
namespace Green17.PhaseHaar
variable {S A B C : Type} [DecidableEq S]
noncomputable def siteBlockLift (M : Matrix B A ℝ) : Matrix (S × B) (S × A) ℝ :=
  fun b a => if b.1 = a.1 then M b.2 a.2 else 0
theorem siteBlockLift_transpose (M : Matrix B A ℝ) :
    (siteBlockLift (S := S) M)ᵀ = siteBlockLift Mᵀ := by
  ext a b
  simp [siteBlockLift,eq_comm]
theorem siteBlockLift_one [DecidableEq A] : siteBlockLift (S := S) (1 : Matrix A A ℝ) = 1 := by
  ext b a
  rcases b with ⟨s,b⟩
  rcases a with ⟨t,a⟩
  by_cases h : s=t <;> simp [siteBlockLift,Matrix.one_apply,h]
theorem siteBlockLift_mul [Fintype S] [Fintype B] (M : Matrix C B ℝ) (N : Matrix B A ℝ) :
    siteBlockLift (S := S) (M*N) = siteBlockLift (S := S) M * siteBlockLift (S := S) N := by
  classical
  ext c a
  rcases c with ⟨s,c⟩
  rcases a with ⟨t,a⟩
  erw [Matrix.mul_apply,Fintype.sum_prod_type]
  unfold siteBlockLift
  change (if s=t then (M*N) c a else 0) =
    ∑ r : S, ∑ b : B, (if s=r then M c b else 0) * (if r=t then N b a else 0)
  by_cases h : s=t
  · subst t
    rw [if_pos rfl,Matrix.mul_apply,Finset.sum_eq_single s]
    · simp
    · intro r _ hr
      simp [Ne.symm hr]
    · simp
  · rw [if_neg h]
    symm
    apply Finset.sum_eq_zero
    intro r _
    by_cases hr : s=r
    · subst r
      simp [h]
    · simp [hr]
theorem siteBlockLift_smul (c : ℝ) (M : Matrix B A ℝ) :
    siteBlockLift (S := S) (c • M) = c • siteBlockLift M := by
  ext a b
  by_cases h : a.1=b.1 <;> simp [siteBlockLift,h]
theorem siteBlockLift_pow [Fintype S] [Fintype A] [DecidableEq A]
    (M : Matrix A A ℝ) (k : ℕ) :
    siteBlockLift (S := S) (M^k) = (siteBlockLift M)^k := by
  induction k with
  | zero => simpa only [pow_zero] using (siteBlockLift_one (S := S) (A := A))
  | succ k ih => erw [pow_succ,pow_succ,siteBlockLift_mul,ih] <;> rfl
noncomputable def ternaryRoleSite (S : Type) [DecidableEq S] (j : Fin 3) :
    Matrix (S × ternaryPhaseSupport) (S × Fin 2) ℝ :=
  siteBlockLift (ternaryRoleGaussianMatrix j)
theorem ternaryRoleSite_isometry [Fintype S] (j : Fin 3) :
    (ternaryRoleSite S j)ᵀ * ternaryRoleSite S j = 1 := by
  unfold ternaryRoleSite
  erw [siteBlockLift_transpose,← siteBlockLift_mul,ternaryRoleGaussian_isometry,siteBlockLift_one]
theorem ternaryRoleSite_gram [Fintype S] (j l : Fin 3) :
    (ternaryRoleSite S j)ᵀ * ternaryRoleSite S l =
      if j=l then 1 else (1/2 : ℝ) •
        (if l=j+1 then siteBlockLift ternaryRotation else (siteBlockLift ternaryRotation)ᵀ) := by
  unfold ternaryRoleSite
  erw [siteBlockLift_transpose,← siteBlockLift_mul,ternaryRoleGaussianGram_rotation]
  by_cases h : j=l
  · simp [h,siteBlockLift_one]
  by_cases g : l=j+1
  · simp [h,g,siteBlockLift_smul]
  · simp [h,g,siteBlockLift_smul,siteBlockLift_transpose]
end Green17.PhaseHaar
end
section
open WithLp Filter MeasureTheory
open scoped BigOperators Topology InnerProductSpace
namespace Green17.SymmetricChaos
variable {J : Type} [Fintype J] [DecidableEq J] {q d : ℕ}
theorem tendsto_primitiveCovariance
    {I : Type} (ιs : I → Type) [∀ i, Fintype (ιs i)]
    (U : Ultrafilter I) {D : ℕ}
    (A B : HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) D)) :
    Tendsto (fun i => (D.factorial : ℝ) *
      ∑ w, (A.val i).val.ofLp w * (B.val i).val.ofLp w) (U : Filter I)
      (𝓝 ((D.factorial : ℝ) * ⟪HilbertUltra.familyClass _ U A, HilbertUltra.familyClass _ U B⟫_ℝ)) := by
  have h := (HilbertUltra.tendsto_inner_familyClass _ U A B).const_mul (D.factorial : ℝ)
  convert h using 1
  funext i
  congr 1
  change (∑ w, (A.val i).val.ofLp w * (B.val i).val.ofLp w) =
    ⟪(A.val i).val, (B.val i).val⟫_ℝ
  rw [PiLp.inner_apply]
  simp [Real.inner_apply, mul_comm]
theorem integral_chaos_posDegree_zero {ι : Type} [Fintype ι] [DecidableEq ι]
    {D : ℕ} (hD : 0 < D) (A : (Fin D → ι) → ℝ) :
    (∫ x, chaos A x ∂HermiteProduct.std ι) = 0 := by
  have hf := integral_chaos_mul_different_degrees (Nat.ne_of_gt hD) A
    (fun _ : Fin 0 → ι => (1:ℝ))
  calc
    _ = ∫ x, chaos A x * chaos (d := 0) (fun _ : Fin 0 → ι => (1:ℝ)) x
      ∂HermiteProduct.std ι := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by
        change chaos A x = chaos A x * chaos (d := 0) (fun _ : Fin 0 → ι => (1:ℝ)) x
        rw [chaos_zero_const, mul_one]
    _ = _ := hf
end Green17.SymmetricChaos
end
section
open MeasureTheory
open scoped BigOperators
namespace Green17.SymmetricChaos
open HermiteProduct
variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
theorem chaosL2_coefficients_ae (A : (Fin d → ι) → ℝ) :
    (chaosL2 A : (ι → ℝ) → ℝ) =ᵐ[std ι] chaos A :=
  (memLp_chaos A).coeFn_toLp
end Green17.SymmetricChaos
end
section
open WithLp MeasureTheory
open scoped BigOperators
namespace Green17.SymmetricChaos
variable {J : Type} {ι : Type} {N M : ℕ}
def literalTensorOfArrays [Fintype J]
    (tag : Fin N → J) (D : J → ℕ)
    (enum : ∀ j, Fin (D j) ≃ {x // tag x = j})
    (A : ∀ j, (Fin (D j) → ι) → ℝ) :
    (Fin N → ι) → ℝ :=
  labeledTensor tag (fun j z => A j (z ∘ enum j))
end Green17.SymmetricChaos
end
section
open MeasureTheory
open scoped BigOperators
namespace Green17.SymmetricChaos
open HermiteProduct
variable {J ι : Type} [Fintype J]
abbrev WickTotalSlots (D : J → ℕ) := Fintype.card (Σ j, Fin (D j))
noncomputable def canonicalWickTag (D : J → ℕ) (i : Fin (WickTotalSlots D)) : J :=
  ((Fintype.equivFin (Σ j, Fin (D j))).symm i).fst
noncomputable def canonicalWickFiber (D : J → ℕ) (j : J) :
    Fin (D j) ≃ {i // canonicalWickTag D i = j} :=
  let e := Fintype.equivFin (Σ j, Fin (D j))
  Equiv.ofBijective (fun k => ⟨e ⟨j,k⟩, by
    change (e.symm (e ⟨j,k⟩)).fst = j
    rw [e.symm_apply_apply]⟩)
    ⟨by
      intro a b h
      have hs := e.injective (congrArg Subtype.val h)
      exact eq_of_heq (Sigma.mk.inj_iff.mp hs).2, by
      intro x
      obtain ⟨⟨j',k⟩,hk⟩ := e.surjective x.val
      have hs : j' = j := by
        have ht := x.property
        change (e.symm x.val).fst = j at ht
        rwa [← hk, e.symm_apply_apply] at ht
      subst j'
      exact ⟨k, Subtype.ext hk⟩⟩
noncomputable def canonicalWickArray (D : J → ℕ)
    (A : ∀ j, (Fin (D j) → ι) → ℝ) : (Fin (WickTotalSlots D) → ι) → ℝ :=
  literalTensorOfArrays (canonicalWickTag D) D (canonicalWickFiber D) A
variable [Fintype ι] [DecidableEq ι]
noncomputable def canonicalWickL2 (D : J → ℕ)
    (A : ∀ j, (Fin (D j) → ι) → ℝ) : (ι → ℝ) →₂[std ι] ℝ :=
  chaosL2 (canonicalWickArray D A)
theorem canonicalWickL2_mean_nonempty (D : J → ℕ) (A : ∀ j, (Fin (D j) → ι) → ℝ)
    (hpos : ∃ j, 0 < D j) :
    (∫ x, (canonicalWickL2 D A : (ι → ℝ) → ℝ) x ∂std ι) = 0 := by
  obtain ⟨j,hj⟩ := hpos
  have hd : 0 < WickTotalSlots D := Fintype.card_pos_iff.mpr ⟨⟨j,⟨0,hj⟩⟩⟩
  exact (integral_congr_ae (chaosL2_coefficients_ae _)).trans
    (integral_chaos_posDegree_zero hd _)
end Green17.SymmetricChaos
end
section
open scoped BigOperators
namespace Green17.SymmetricChaos
variable {J : Type}
noncomputable def covarianceWick (K : J → J → ℝ) (x : J → ℝ) : List J → ℝ
  | [] => 1
  | a :: L => x a * covarianceWick K x L -
      ∑ j : Fin L.length, K a (L.get j) * covarianceWick K x (L.eraseIdx j.val)
termination_by L => L.length
decreasing_by
  all_goals simp only [List.length_cons, List.length_eraseIdx]
  all_goals first | omega | (split <;> omega)
@[simp] theorem covarianceWick_nil (K : J → J → ℝ) (x : J → ℝ) :
    covarianceWick K x [] = 1 := by rw [covarianceWick]
theorem covarianceWick_cons (K : J → J → ℝ) (x : J → ℝ) (a : J) (L : List J) :
    covarianceWick K x (a :: L) = x a * covarianceWick K x L -
      ∑ j : Fin L.length, K a (L.get j) * covarianceWick K x (L.eraseIdx j.val) := by
  rw [covarianceWick]
theorem coordinate_mul_covarianceWick (K : J → J → ℝ) (x : J → ℝ)
    (a : J) (L : List J) :
    x a * covarianceWick K x L = covarianceWick K x (a :: L) +
      ∑ j : Fin L.length, K a (L.get j) * covarianceWick K x (L.eraseIdx j.val) := by
  rw [covarianceWick_cons]
  ring
end Green17.SymmetricChaos
end
section
open scoped BigOperators
namespace Green17.SymmetricChaos
variable {J : Type}
abbrev WickLinearCombination (J : Type) := List (ℝ × List J)
noncomputable def wickLinearEval (K : J → J → ℝ) (x : J → ℝ)
    (terms : WickLinearCombination J) : ℝ :=
  (terms.map (fun t => t.1 * covarianceWick K x t.2)).sum
theorem wickLinearEval_append (K : J → J → ℝ) (x : J → ℝ)
    (L R : WickLinearCombination J) :
    wickLinearEval K x (L++R) = wickLinearEval K x L + wickLinearEval K x R := by
  simp [wickLinearEval]
noncomputable def wickMultiplicationTerms (K : J → J → ℝ) (a : J)
    (t : ℝ × List J) : WickLinearCombination J :=
  (t.1,a::t.2) :: List.ofFn (fun i : Fin t.2.length =>
    (t.1 * K a (t.2.get i), t.2.eraseIdx i.val))
theorem wickMultiplicationTerms_eval (K : J → J → ℝ) (x : J → ℝ)
    (a : J) (t : ℝ × List J) :
    wickLinearEval K x (wickMultiplicationTerms K a t) =
      x a * (t.1 * covarianceWick K x t.2) := by
  rcases t with ⟨c,L⟩
  unfold wickLinearEval wickMultiplicationTerms
  simp only [List.map_cons, List.sum_cons, List.map_ofFn, List.sum_ofFn]
  rw [mul_left_comm (x a), coordinate_mul_covarianceWick, mul_add, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl (fun i _ => by
    change (c * K a (L.get i)) * covarianceWick K x (L.eraseIdx i.val) = _
    exact mul_assoc _ _ _)
theorem wickMultiplyLinear_eval (K : J → J → ℝ) (x : J → ℝ)
    (a : J) (L : WickLinearCombination J) :
    wickLinearEval K x (L.flatMap (wickMultiplicationTerms K a)) =
      x a * wickLinearEval K x L := by
  induction L with
  | nil => simp [wickLinearEval]
  | cons t L ih =>
    rw [List.flatMap_cons, wickLinearEval_append, wickMultiplicationTerms_eval, ih]
    change _ = x a * (t.1 * covarianceWick K x t.2 + wickLinearEval K x L)
    rw [mul_add]
noncomputable def monomialWickExpansion (K : J → J → ℝ) : List J → WickLinearCombination J
  | [] => [(1, [])]
  | a::L => (monomialWickExpansion K L).flatMap (wickMultiplicationTerms K a)
theorem monomialWickExpansion_eval (K : J → J → ℝ) (x : J → ℝ) (L : List J) :
    wickLinearEval K x (monomialWickExpansion K L) = (L.map x).prod := by
  induction L with
  | nil => simp [monomialWickExpansion, wickLinearEval]
  | cons a L ih =>
    rw [monomialWickExpansion, wickMultiplyLinear_eval, ih, List.map_cons, List.prod_cons]
end Green17.SymmetricChaos
end
section
open MeasureTheory
open scoped BigOperators
namespace Green17.SymmetricChaos
open HermiteProduct
variable {J K ι : Type} [Fintype ι] [DecidableEq ι]
noncomputable def canonicalListWickL2 (D : J → ℕ)
    (A : ∀ j, (Fin (D j) → ι) → ℝ) (L : List J) : (ι → ℝ) →₂[std ι] ℝ :=
  canonicalWickL2 (fun i : Fin L.length => D (L.get i)) (fun i => A (L.get i))
end Green17.SymmetricChaos
end
section
open Filter WithLp
open scoped BigOperators Topology InnerProductSpace
namespace Green17.SymmetricChaos
variable {I J : Type} [Fintype J] [DecidableEq J]
variable (ιs : I → Type) [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]
def transportGradeFamilies {d e : ℕ} (h : d=e)
    (A : HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) d)) :
    HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) e) :=
  h ▸ A
noncomputable def primitiveCovarianceEval {d e : ℕ} (h : e=d)
    (A : HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) d))
    (B : HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) e)) (i : I) : ℝ :=
  (d.factorial : ℝ) * ∑ w, (A.val i).val.ofLp w * (transportArray h (B.val i).val.ofLp) w
noncomputable def primitiveCovarianceLimit (U : Ultrafilter I) {d e : ℕ} (h : e=d)
    (A : HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) d))
    (B : HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) e)) : ℝ :=
  (d.factorial : ℝ) * ⟪HilbertUltra.familyClass _ U A,
    HilbertUltra.familyClass _ U (transportGradeFamilies ιs h B)⟫_ℝ
theorem primitiveCovarianceEval_tendsto (U : Ultrafilter I) {d e : ℕ} (h : e=d)
    (A : HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) d))
    (B : HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) e)) :
    Tendsto (primitiveCovarianceEval ιs h A B) (U : Filter I)
      (𝓝 (primitiveCovarianceLimit ιs U h A B)) := by
  subst e
  exact tendsto_primitiveCovariance ιs U A B
end Green17.SymmetricChaos
end
section
open Filter WithLp
open scoped BigOperators Topology InnerProductSpace
namespace Green17.SymmetricChaos
variable {I J : Type}
variable (ιs : I → Type) [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]
noncomputable def primitiveListCovariance (U : Ultrafilter I) (D : J → ℕ)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (a b : J) : ℝ :=
  if h : D b = D a then primitiveCovarianceLimit ιs U h (B a) (B b) else 0
end Green17.SymmetricChaos
end
section
open MeasureTheory Filter
open scoped BigOperators Topology
namespace Green17.SymmetricChaos
open HermiteProduct
variable {ι : Type} [Fintype ι] [DecidableEq ι]
section Varying
variable {I : Type} (ιs : I → Type) [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]
def UniformlyGraded
    (F : ∀ i : I, (ιs i → ℝ) →₂[std (ιs i)] ℝ) : Prop :=
  ∃ D : ℕ, ∃ A : (i : I) → (k : Fin D) → (Fin k.val → ιs i) → ℝ,
    (∀ i k, Symmetric (A i k)) ∧ ∀ i, gradedChaos (A i) = F i
end Varying
end Green17.SymmetricChaos
end
section
open MeasureTheory Filter WithLp
open scoped BigOperators Topology InnerProductSpace
namespace Green17.SymmetricChaos
open HermiteProduct
variable {I J : Type}
variable (ιs : I → Type) [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]
end Green17.SymmetricChaos
end
section
open MeasureTheory Filter WithLp Matrix
open scoped BigOperators Topology InnerProductSpace
namespace Green17.SymmetricChaos
open HermiteProduct
theorem covarianceEval_eq_integral {ι : Type} [Fintype ι] [DecidableEq ι] {d e : ℕ}
    (A : (Fin d → ι) → ℝ) (B : (Fin e → ι) → ℝ) (hA : Symmetric A) (hB : Symmetric B) :
    (∫ x, chaos A x * chaos B x ∂std ι) =
      if h : e=d then (d.factorial : ℝ) * ∑ w, A w * (transportArray h B) w else 0 := by
  by_cases h : e=d
  · subst e
    rw [dif_pos rfl]
    exact integral_chaos_mul_symmetric hA hB
  · rw [dif_neg h]
    exact integral_chaos_mul_different_degrees (Ne.symm h) A B
variable {I J : Type} (ιs : I → Type)
variable [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]
theorem primitive_covariance_integral_tendsto (U : Ultrafilter I) (D : J → ℕ)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (a b : J) :
    Tendsto (fun i => ∫ x, chaos ((B a).val i).val.ofLp x * chaos ((B b).val i).val.ofLp x ∂std (ιs i))
      (U : Filter I) (𝓝 (primitiveListCovariance ιs U D B a b)) := by
  unfold primitiveListCovariance
  by_cases h : D b = D a
  · rw [dif_pos h]
    have he (i : I) : (∫ x, chaos ((B a).val i).val.ofLp x * chaos ((B b).val i).val.ofLp x
        ∂std (ιs i)) = primitiveCovarianceEval ιs h (B a) (B b) i := by
      rw [covarianceEval_eq_integral _ _ ((B a).val i).property ((B b).val i).property, dif_pos h]
      rfl
    simpa only [he] using primitiveCovarianceEval_tendsto ιs U h (B a) (B b)
  · rw [dif_neg h]
    have he (i : I) : (∫ x, chaos ((B a).val i).val.ofLp x * chaos ((B b).val i).val.ofLp x
        ∂std (ιs i)) = 0 :=
      integral_chaos_mul_different_degrees (Ne.symm h) _ _
    simpa only [he] using (tendsto_const_nhds : Tendsto (fun _ : I => (0:ℝ)) (U : Filter I) (𝓝 0))
end Green17.SymmetricChaos
end

open Green17 Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace Green17.SymmetricChaos
open HermiteProduct
set_option maxHeartbeats 1500000 in
theorem primitive_iff {I : Type} (E : I → Type) [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)]
    (U : Ultrafilter I) (d : ℕ) (v : HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := E i) d)) :
    v ∈ (primitiveTensors E U d).exists.choose ↔ HilbertUltra.familyClass _ U v ∈
      (HilbertUltra.decomposables (lowerGradeGenerators E U d))ᗮ := by
  refine Iff.trans ((primitiveTensors E U d).exists.choose_spec v) ?_
  dsimp only
  constructor
  · intro h
    rw [HilbertUltra.decomposables,Submodule.orthogonal_closure,Submodule.mem_orthogonal]
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨p,q,e,hp,hq,a,b,rfl⟩ := hz
      subst d
      exact tendsto_nhds_unique (HilbertUltra.tendsto_inner_familyClass _ U (concatFamilies E a b) v)
        (h p q rfl hp hq a b)
    | zero => exact inner_zero_left _
    | add x y _ _ hx hy => rw [inner_add_left,hx,hy,add_zero]
    | smul c x _ hx => rw [real_inner_smul_left,hx,mul_zero]
  · intro hv p q e hp hq a b
    subst d
    have hz : HilbertUltra.familyClass _ U (concatFamilies E a b) ∈ lowerGradeGenerators E U (p+q) :=
      ⟨p,q,rfl,hp,hq,a,b,rfl⟩
    have h := HilbertUltra.tendsto_inner_familyClass _ U (concatFamilies E a b) v
    rw [HilbertUltra.primitive_inner_generator_zero _ hv hz] at h
    exact h
end Green17.SymmetricChaos

variable [hwk : Fact (∀ (I J : Type) (E : I → Type) [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] (U : Ultrafilter I), U ∈ (wickFilters E J).exists.choose)]
omit hwk
section
open MeasureTheory Filter WithLp
open scoped BigOperators Topology InnerProductSpace
namespace Green17.SymmetricChaos
open HermiteProduct
variable {I J : Type}
variable (ιs : I → Type) [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]
set_option maxHeartbeats 2000000 in
include hwk in
theorem primitiveWickPolynomial_approx
    (U : Ultrafilter I) (D : J → ℕ) (hD : ∀ j, 0 < D j)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (hB : ∀ j, HilbertUltra.familyClass _ U (B j) ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιs U (D j)))ᗮ)
    (L : List J) :
    ∃ F : (i : I) → (ιs i → ℝ) →₂[std (ιs i)] ℝ,
      UniformlyGraded ιs F ∧
      (∀ i, (F i : (ιs i → ℝ) → ℝ) =ᵐ[std (ιs i)] fun x =>
        covarianceWick (primitiveListCovariance ιs U D B)
          (fun j => chaos ((B j).val i).val.ofLp x) L) ∧
      Tendsto (fun i => ‖F i - canonicalListWickL2 D (fun j => ((B j).val i).val.ofLp) L‖)
        (U : Filter I) (𝓝 0) := by
  have h := ((wickFilters ιs J).exists.choose_spec U).mp (hwk.out I J ιs U)
  exact h D hD B (fun j => (primitive_iff ιs U _ _).mpr (hB j))
    (primitiveListCovariance ιs U D B) (primitive_covariance_integral_tendsto ιs U D B)
    (covarianceWick _) (covarianceWick_nil _) (covarianceWick_cons _)
    (fun _ _ a => memLp_chaos a) L
end Green17.SymmetricChaos
end
section
open MeasureTheory Filter WithLp
open scoped BigOperators Topology InnerProductSpace
namespace Green17.SymmetricChaos
open HermiteProduct
theorem norm_integral_std_L2_le {ι : Type} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) →₂[std ι] ℝ) :
    ‖∫ x, (f : (ι → ℝ) → ℝ) x ∂std ι‖ ≤ ‖f‖ := by
  let one : (ι → ℝ) →₂[std ι] ℝ := constChaosL2 1
  have hOne : ‖one‖ ≤ 1 := by
    refine (norm_chaosL2_le _).trans ?_
    change Real.sqrt ((Nat.factorial 0 : ℕ) : ℝ) * wordNorm (fun _ : Fin 0 → ι => (1:ℝ)) ≤ 1
    norm_num [wordNorm]
  have hinner : ⟪one, f⟫_ℝ = ∫ x, (f : (ι → ℝ) → ℝ) x ∂std ι := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [chaosL2_zero_const (ι := ι) 1] with x hx
    change ((f : (ι → ℝ) → ℝ) x) * (one : (ι → ℝ) → ℝ) x = _
    change (one : (ι → ℝ) → ℝ) x = 1 at hx
    rw [hx,mul_one]
  rw [← hinner]
  exact (norm_inner_le_norm _ _).trans (by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hOne (norm_nonneg f))
variable {I J : Type} (ιs : I → Type)
variable [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]
include hwk in
theorem primitiveWick_integrable (U : Ultrafilter I) (D : J → ℕ) (hD : ∀ j, 0 < D j)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (hB : ∀ j, HilbertUltra.familyClass _ U (B j) ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιs U (D j)))ᗮ)
    (L : List J) (i : I) :
    Integrable (fun x : ιs i → ℝ =>
      covarianceWick (primitiveListCovariance ιs U D B)
        (fun j => chaos ((B j).val i).val.ofLp x) L) (std (ιs i)) := by
  letI : IsProbabilityMeasure (std (ιs i)) :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi
      (fun _ : ιs i => ProbabilityTheory.gaussianReal 0 1)))
  obtain ⟨F,_,hae,_⟩ := primitiveWickPolynomial_approx ιs U D hD B hB L
  exact ((Lp.memLp (F i)).integrable (by norm_num)).congr (hae i)
include hwk in
theorem primitiveWick_mean_limit (U : Ultrafilter I) (D : J → ℕ) (hD : ∀ j, 0 < D j)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (hB : ∀ j, HilbertUltra.familyClass _ U (B j) ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιs U (D j)))ᗮ)
    (L : List J) :
    Tendsto (fun i => ∫ x : ιs i → ℝ,
      covarianceWick (primitiveListCovariance ιs U D B)
        (fun j => chaos ((B j).val i).val.ofLp x) L ∂std (ιs i))
      (U : Filter I) (𝓝 (if L = [] then 1 else 0)) := by
  classical
  cases L with
  | nil =>
    have h (i : I) : (∫ x : ιs i → ℝ, (1:ℝ) ∂std (ιs i)) = 1 := by
      letI : IsProbabilityMeasure (std (ιs i)) :=
        inferInstanceAs (IsProbabilityMeasure (Measure.pi
          (fun _ : ιs i => ProbabilityTheory.gaussianReal 0 1)))
      simp
    simpa only [covarianceWick_nil,h,ite_true] using
      (tendsto_const_nhds : Tendsto (fun _ : I => (1:ℝ)) (U : Filter I) (𝓝 1))
  | cons j L =>
    simp only [List.cons_ne_nil, ite_false]
    obtain ⟨F,_,hae,hlim⟩ := primitiveWickPolynomial_approx ιs U D hD B hB (j::L)
    apply tendsto_zero_iff_norm_tendsto_zero.2
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
    exact Filter.Eventually.of_forall fun i => by
      letI : IsProbabilityMeasure (std (ιs i)) :=
        inferInstanceAs (IsProbabilityMeasure (Measure.pi
          (fun _ : ιs i => ProbabilityTheory.gaussianReal 0 1)))
      let W := canonicalListWickL2 D (fun b => ((B b).val i).val.ofLp) (j::L)
      have hzero : (∫ x, (W : (ιs i → ℝ) → ℝ) x ∂std (ιs i)) = 0 :=
        canonicalWickL2_mean_nonempty _ _ ⟨0, hD j⟩
      have hdiff :
          (∫ x, ((F i - W : (ιs i → ℝ) →₂[std (ιs i)] ℝ) : (ιs i → ℝ) → ℝ) x ∂std (ιs i)) =
          ∫ x, (F i : (ιs i → ℝ) → ℝ) x ∂std (ιs i) := by
        calc
          _ = ∫ x, (F i : (ιs i → ℝ) → ℝ) x - (W : (ιs i → ℝ) → ℝ) x ∂std (ιs i) :=
            integral_congr_ae (Lp.coeFn_sub (F i) W)
          _ = (∫ x, (F i : (ιs i → ℝ) → ℝ) x ∂std (ιs i)) -
              (∫ x, (W : (ιs i → ℝ) → ℝ) x ∂std (ιs i)) :=
            integral_sub ((Lp.memLp (F i)).integrable (by norm_num))
              ((Lp.memLp W).integrable (by norm_num))
          _ = _ := by rw [hzero,sub_zero]
      rw [← integral_congr_ae (hae i), ← hdiff]
      exact norm_integral_std_L2_le _
end Green17.SymmetricChaos
end
section
open MeasureTheory Filter WithLp
open scoped BigOperators Topology InnerProductSpace
namespace Green17.SymmetricChaos
open HermiteProduct
variable {I J : Type} (ιs : I → Type)
variable [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]
noncomputable def wickFormalExpectation (terms : WickLinearCombination J) : ℝ := by
  classical
  exact (terms.map (fun t => t.1 * (if t.2 = [] then 1 else 0))).sum
noncomputable def covarianceMonomialMoment (K : J → J → ℝ) (L : List J) : ℝ :=
  wickFormalExpectation (monomialWickExpansion K L)
include hwk in
theorem primitiveWickLinear_integrable (U : Ultrafilter I) (D : J → ℕ) (hD : ∀ j, 0 < D j)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (hB : ∀ j, HilbertUltra.familyClass _ U (B j) ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιs U (D j)))ᗮ)
    (terms : WickLinearCombination J) (i : I) :
    Integrable (fun x : ιs i → ℝ =>
      wickLinearEval (primitiveListCovariance ιs U D B)
        (fun j => chaos ((B j).val i).val.ofLp x) terms) (std (ιs i)) := by
  induction terms with
  | nil =>
    change Integrable (0 : (ιs i → ℝ) → ℝ) (std (ιs i))
    exact integrable_zero (ιs i → ℝ) ℝ (std (ιs i))
  | cons t L ih =>
    change Integrable ((fun x : ιs i → ℝ => t.1 * covarianceWick (primitiveListCovariance ιs U D B)
      (fun j => chaos ((B j).val i).val.ofLp x) t.2) +
      (fun x => wickLinearEval (primitiveListCovariance ιs U D B)
      (fun j => chaos ((B j).val i).val.ofLp x) L)) (std (ιs i))
    exact ((primitiveWick_integrable ιs U D hD B hB t.2 i).const_mul t.1).add ih
include hwk in
theorem primitiveWickLinear_mean_limit (U : Ultrafilter I) (D : J → ℕ) (hD : ∀ j, 0 < D j)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (hB : ∀ j, HilbertUltra.familyClass _ U (B j) ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιs U (D j)))ᗮ)
    (terms : WickLinearCombination J) :
    Tendsto (fun i => ∫ x : ιs i → ℝ,
      wickLinearEval (primitiveListCovariance ιs U D B)
        (fun j => chaos ((B j).val i).val.ofLp x) terms ∂std (ιs i))
      (U : Filter I) (𝓝 (wickFormalExpectation terms)) := by
  classical
  induction terms with
  | nil =>
    simp only [wickLinearEval,List.map_nil,List.sum_nil,wickFormalExpectation,integral_zero]
    exact tendsto_const_nhds
  | cons t L ih =>
    have h (i : I) : (∫ x : ιs i → ℝ,
        wickLinearEval (primitiveListCovariance ιs U D B)
          (fun j => chaos ((B j).val i).val.ofLp x) (t::L) ∂std (ιs i)) =
        t.1 * (∫ x : ιs i → ℝ, covarianceWick (primitiveListCovariance ιs U D B)
          (fun j => chaos ((B j).val i).val.ofLp x) t.2 ∂std (ιs i)) +
        ∫ x : ιs i → ℝ, wickLinearEval (primitiveListCovariance ιs U D B)
          (fun j => chaos ((B j).val i).val.ofLp x) L ∂std (ιs i) := by
      change (∫ x : ιs i → ℝ, t.1 * covarianceWick (primitiveListCovariance ιs U D B)
          (fun j => chaos ((B j).val i).val.ofLp x) t.2 +
        wickLinearEval (primitiveListCovariance ιs U D B)
          (fun j => chaos ((B j).val i).val.ofLp x) L ∂std (ιs i)) = _
      rw [integral_add ((primitiveWick_integrable ιs U D hD B hB t.2 i).const_mul t.1)
          (primitiveWickLinear_integrable ιs U D hD B hB L i), integral_const_mul]
    simp_rw [h]
    exact ((primitiveWick_mean_limit ιs U D hD B hB t.2).const_mul t.1).add ih
include hwk in
theorem primitive_monomial_mean_limit (U : Ultrafilter I) (D : J → ℕ) (hD : ∀ j, 0 < D j)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (hB : ∀ j, HilbertUltra.familyClass _ U (B j) ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιs U (D j)))ᗮ)
    (L : List J) :
    Tendsto (fun i => ∫ x : ιs i → ℝ,
      (L.map (fun j => chaos ((B j).val i).val.ofLp x)).prod ∂std (ιs i))
      (U : Filter I) (𝓝 (covarianceMonomialMoment (primitiveListCovariance ιs U D B) L)) := by
  have h := primitiveWickLinear_mean_limit ιs U D hD B hB
    (monomialWickExpansion (primitiveListCovariance ιs U D B) L)
  simpa only [monomialWickExpansion_eval, covarianceMonomialMoment] using h
end Green17.SymmetricChaos
end
section
open scoped BigOperators
namespace Green17.SymmetricChaos
variable {J ι : Type} [Fintype J] [DecidableEq J] {q : ℕ}
theorem symmetric_degree_one (A : (Fin 1 → ι) → ℝ) : Symmetric A := by
  intro u σ
  apply congrArg A
  funext i
  exact congrArg u (Subsingleton.elim _ _)
end Green17.SymmetricChaos
end
section
open MeasureTheory Filter WithLp
open scoped BigOperators Topology InnerProductSpace
namespace Green17.SymmetricChaos
open HermiteProduct
variable {J ι : Type} [Fintype ι] [DecidableEq ι]
theorem degree_one_is_primitive {I : Type} (ιs : I → Type) [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]
    (U : Ultrafilter I)
    (B : HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) 1)) :
    HilbertUltra.familyClass _ U B ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιs U 1))ᗮ := by
  have h : lowerGradeGenerators ιs U 1 = ∅ := by
    ext x
    constructor
    · rintro ⟨p,q,hpq,hp,hq,_⟩
      omega
    · simp
  rw [h,HilbertUltra.decomposables,Submodule.span_empty]
  have hclosed : IsClosed (↑(⊥ : Submodule ℝ (GradeLimit ιs U 1)) : Set (GradeLimit ιs U 1)) := by
    simpa only [Submodule.bot_coe] using (isClosed_singleton (x := (0 : GradeLimit ιs U 1)))
  rw [hclosed.submodule_topologicalClosure_eq]
  apply (Submodule.mem_orthogonal _ _).2
  intro y hy
  have hy0 : y = 0 := by simpa using hy
  subst y
  simp
noncomputable def constantLinearPrimitive (A : (Fin 1 → ι) → ℝ) :
    HilbertUltra.boundedFamilies (fun _ : Unit => symmetricGrade (ι := ι) 1) := by
  let a : symmetricGrade (ι := ι) 1 := ⟨toLp 2 A, symmetric_degree_one A⟩
  exact ⟨fun _ => a, ‖a‖, fun _ => le_rfl⟩
include hwk in
theorem linear_reference_moment (A : J → (Fin 1 → ι) → ℝ) (L : List J) :
    (∫ x, (L.map (fun j => chaos (A j) x)).prod ∂std ι) =
      covarianceMonomialMoment (fun a b => ∑ w, A a w * A b w) L := by
  let U : Ultrafilter Unit := pure ()
  let B := fun j => constantLinearPrimitive (A j)
  have hK (a b : J) :
      primitiveListCovariance (fun _ : Unit => ι) U (fun _ => 1) B a b =
        ∑ w, A a w * A b w := by
    unfold primitiveListCovariance
    rw [dif_pos rfl]
    have h := primitiveCovarianceEval_tendsto (fun _ : Unit => ι) U rfl (B a) (B b)
    change Tendsto _ ((pure () : Ultrafilter Unit) : Filter Unit) _ at h
    rw [Ultrafilter.coe_pure] at h
    have hh := tendsto_nhds_unique h (tendsto_pure_nhds (primitiveCovarianceEval
      (fun _ : Unit => ι) rfl (B a) (B b)) ())
    rw [hh]
    change (Nat.factorial 1 : ℝ) * (∑ w, A a w * A b w) = _
    norm_num
  have h := primitive_monomial_mean_limit (fun _ : Unit => ι) U (fun _ : J => 1)
    (by exact fun _ => Nat.one_pos) B (fun j => degree_one_is_primitive _ U (B j)) L
  change Tendsto _ ((pure () : Ultrafilter Unit) : Filter Unit) _ at h
  rw [Ultrafilter.coe_pure] at h
  have h' := tendsto_nhds_unique h (tendsto_pure_nhds
    (fun _ : Unit => ∫ x, (L.map (fun j => chaos (A j) x)).prod ∂std ι) ())
  rw [← h']
  exact congrArg (fun K => covarianceMonomialMoment K L) (funext fun a => funext (hK a))
end Green17.SymmetricChaos
end
section
open Filter
open scoped Topology
namespace Green17.SymmetricChaos
variable {ι : Type} [Fintype ι] [DecidableEq ι] {p q : ℕ}
variable {I : Type} (ιs : I → Type) [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]
noncomputable abbrev GradeFamilies (d : ℕ) := HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) d)
noncomputable abbrev gradeClass (U : Ultrafilter I) (d : ℕ) (a : GradeFamilies ιs d) :
    GradeLimit ιs U d := HilbertUltra.familyClass _ U a
end Green17.SymmetricChaos
end
section
open Set
open scoped BigOperators
namespace Green17
noncomputable def oscillatoryTaylor (n : ℕ) (y : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (n+1), y^k / (k.factorial : ℂ)
theorem iteratedDeriv_oscillator (c : ℂ) (n : ℕ) :
    iteratedDeriv n (fun x : ℝ => Complex.exp ((x:ℂ)*c)) =
      fun x : ℝ => c^n * Complex.exp ((x:ℂ)*c) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    have h₀ : HasDerivAt (fun y : ℝ => (y:ℂ)) (1:ℂ) x := by
      change HasDerivAt Complex.ofRealCLM (1:ℂ) x
      exact Complex.ofRealCLM.hasDerivAt
    have h := ((h₀.mul_const c).cexp).const_mul (c^n)
    rw [h.deriv,pow_succ]
    ring
theorem oscillatoryTaylor_bound_nonneg (n : ℕ) (x : ℝ) (hx : 0 ≤ x)
    (c : ℂ) (hc : c.re = 0) (hn : ‖c‖ = 1) :
    ‖Complex.exp ((x:ℂ)*c) - oscillatoryTaylor n ((x:ℂ)*c)‖ ≤
      x^(n+1)/(n.factorial:ℝ) := by
  let f := fun y : ℝ => Complex.exp ((y:ℂ)*c)
  let S := Icc (0:ℝ) (x+1)
  have hx1 : 0 < x+1 := by linarith
  have hdiff : ContDiff ℝ ⊤ f := by
    change ContDiff ℝ ⊤ (fun y : ℝ => Complex.exp (Complex.ofRealCLM y*c))
    exact (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp
  have hi (k : ℕ) (y : ℝ) (hy : y ∈ S) :
      iteratedDerivWithin k f S y = c^k * f y := by
    have hd : ContDiff ℝ (k:ℕ) f := hdiff.of_le le_top
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hx1)
      hd.contDiffAt hy]
    exact congrFun (iteratedDeriv_oscillator c k) y
  have hb (y : ℝ) (hy : y ∈ S) : ‖iteratedDerivWithin (n+1) f S y‖ ≤ 1 := by
    rw [hi _ _ hy, norm_mul, norm_pow, hn, one_pow, one_mul]
    dsimp [f]
    rw [Complex.norm_exp]
    simp [Complex.mul_re,hc]
  have hp : taylorWithinEval f n S 0 x = oscillatoryTaylor n ((x:ℂ)*c) := by
    unfold taylorWithinEval taylorWithin oscillatoryTaylor
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [PolynomialModule.comp_eval]
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_zero,
      PolynomialModule.eval_single, taylorCoeffWithin]
    rw [hi _ _ (show (0:ℝ) ∈ S from ⟨le_rfl,hx1.le⟩)]
    simp [f,Complex.real_smul,mul_pow,div_eq_mul_inv]
    ring
  have hdn : ContDiff ℝ (n+1:ℕ) f := hdiff.of_le le_top
  have h := taylor_mean_remainder_bound (f := f) (C := 1) hx1.le
    hdn.contDiffOn (show x ∈ S from ⟨hx,by linarith⟩) hb
  change ‖f x - taylorWithinEval f n S 0 x‖ ≤
    1 * (x-0)^(n+1)/(n.factorial:ℝ) at h
  rw [hp,one_mul,sub_zero] at h
  exact h
theorem oscillatoryTaylor_bound (n : ℕ) (x : ℝ) :
    ‖smoothPhase 1 x - oscillatoryTaylor n ((x:ℂ)*Complex.I)‖ ≤
      |x|^(n+1)/(n.factorial:ℝ) := by
  have hphase : smoothPhase 1 x = Complex.exp ((x:ℂ)*Complex.I) := by
    simp [smoothPhase]
  rw [hphase]
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx]
    exact oscillatoryTaylor_bound_nonneg n x hx Complex.I (by simp) (by simp)
  · have h := oscillatoryTaylor_bound_nonneg n (-x) (by linarith) (-Complex.I) (by simp) (by simp)
    have hz : ((-x : ℝ):ℂ) * (-Complex.I) = (x:ℂ)*Complex.I := by
      simp
    rw [hz] at h
    simpa only [abs_of_neg (lt_of_not_ge hx)] using h
end Green17
end
section
open MeasureTheory Filter
open scoped BigOperators Topology
namespace Green17
theorem oscillatoryTaylor_as_monomials (n : ℕ) (x : ℝ) :
    oscillatoryTaylor n ((x:ℂ)*Complex.I) =
      ∑ k ∈ Finset.range (n+1), (Complex.I^k/(k.factorial:ℂ)) * (x^k:ℝ) := by
  unfold oscillatoryTaylor
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_pow, Complex.ofReal_pow]
  ring
variable {X : Type} [MeasurableSpace X] {μ : Measure X}
theorem oscillatoryTaylor_integrable (f : X → ℝ)
    (h : ∀ k : ℕ, Integrable (fun x => (f x)^k) μ) (n : ℕ) :
    Integrable (fun x => oscillatoryTaylor n ((f x:ℂ)*Complex.I)) μ := by
  simp_rw [oscillatoryTaylor_as_monomials]
  exact integrable_finsetSum _ (fun k _ => (h k).ofReal.const_mul _)
theorem oscillatoryTaylor_integral (f : X → ℝ)
    (h : ∀ k : ℕ, Integrable (fun x => (f x)^k) μ) (n : ℕ) :
    (∫ x, oscillatoryTaylor n ((f x:ℂ)*Complex.I) ∂μ) =
      ∑ k ∈ Finset.range (n+1),
        (Complex.I^k/(k.factorial:ℂ)) * Complex.ofReal (∫ x, (f x)^k ∂μ) := by
  simp_rw [oscillatoryTaylor_as_monomials]
  rw [integral_finsetSum _ (fun k _ => (h k).ofReal.const_mul _)]
  simp_rw [integral_const_mul, integral_complex_ofReal]
theorem phaseIntegral_taylor_error [IsProbabilityMeasure μ] (f : X → ℝ)
    (h : ∀ k : ℕ, Integrable (fun x => (f x)^k) μ) (n : ℕ) (hen : Even (n+1)) :
    ‖(∫ x, smoothPhase 1 (f x) ∂μ) - ∫ x, oscillatoryTaylor n ((f x:ℂ)*Complex.I) ∂μ‖ ≤
      (∫ x, (f x)^(n+1) ∂μ) / (n.factorial:ℝ) := by
  have hr : Integrable (fun x => oscillatoryTaylor n ((f x:ℂ)*Complex.I)) μ :=
    oscillatoryTaylor_integrable f h n
  have hm : Integrable f μ := by simpa only [pow_one] using h 1
  have hct : Continuous (smoothPhase 1) := by
    unfold smoothPhase
    change Continuous (fun x : ℝ => Complex.exp ((1:ℂ) * Complex.ofRealCLM x * Complex.I))
    fun_prop
  have hl : Integrable (fun x => smoothPhase 1 (f x)) μ :=
    Integrable.of_bound (hct.comp_aestronglyMeasurable hm.aestronglyMeasurable) 1
      (Filter.Eventually.of_forall fun _ => (smoothPhase_norm _ _).le)
  have hi : Integrable (fun x => (f x)^(n+1) / (n.factorial:ℝ)) μ :=
    (h (n+1)).div_const _
  rw [← integral_sub hl hr, ← integral_div]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono_ae (hl.sub hr).norm hi (Filter.Eventually.of_forall fun x => ?_))
  simpa only [hen.pow_abs] using oscillatoryTaylor_bound n (f x)
theorem tendsto_phase_integral_of_moments
    {I : Type} {l : Filter I} (α : I → Type) [∀ i, MeasurableSpace (α i)]
    (ρ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (ρ i)]
    (f : ∀ i, α i → ℝ) [IsProbabilityMeasure μ] (g : X → ℝ)
    (hpf : ∀ (i : I) (k : ℕ), Integrable (fun x => (f i x)^k) (ρ i))
    (hpg : ∀ k : ℕ, Integrable (fun x => (g x)^k) μ)
    (hm : ∀ k : ℕ, Tendsto (fun i => ∫ x, (f i x)^k ∂ρ i) l
      (𝓝 (∫ x, (g x)^k ∂μ)))
    (ht : ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, Even (n+1) ∧ (∫ x, (g x)^(n+1) ∂μ)/(n.factorial:ℝ) < ε) :
    Tendsto (fun i => ∫ x, smoothPhase 1 (f i x) ∂ρ i) l
      (𝓝 (∫ x, smoothPhase 1 (g x) ∂μ)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n,hen,herr⟩ := ht (ε/4) (by positivity)
  let P (i : I) := ∫ x, oscillatoryTaylor n ((f i x:ℂ)*Complex.I) ∂ρ i
  let Q := ∫ x, oscillatoryTaylor n ((g x:ℂ)*Complex.I) ∂μ
  have hp : Tendsto P l (𝓝 Q) := by
    change Tendsto (fun i => ∫ x, oscillatoryTaylor n ((f i x:ℂ)*Complex.I) ∂ρ i) l
      (𝓝 (∫ x, oscillatoryTaylor n ((g x:ℂ)*Complex.I) ∂μ))
    simp_rw [oscillatoryTaylor_integral _ (hpf _) n]
    rw [oscillatoryTaylor_integral g hpg n]
    exact tendsto_finsetSum _ (fun k _ =>
      (Complex.continuous_ofReal.continuousAt.tendsto.comp (hm k)).const_mul _)
  have he : Tendsto (fun i => (∫ x, (f i x)^(n+1) ∂ρ i)/(n.factorial:ℝ)) l
      (𝓝 ((∫ x, (g x)^(n+1) ∂μ)/(n.factorial:ℝ))) :=
    (hm (n+1)).div_const _
  have he' := (tendsto_order.1 he).2 (ε/3) (by linarith)
  have hp' := Metric.tendsto_nhds.1 hp (ε/3) (by positivity)
  filter_upwards [he',hp'] with i hei hpi
  rw [dist_eq_norm]
  have ha := phaseIntegral_taylor_error (f i) (hpf i) n hen
  have hb := phaseIntegral_taylor_error g hpg n hen
  let Z := ∫ x, smoothPhase 1 (f i x) ∂ρ i
  let W := ∫ x, smoothPhase 1 (g x) ∂μ
  change ‖Z-W‖ < ε
  have hh : ‖Z-W‖ ≤ ‖Z-P i‖ + ‖P i-Q‖ + ‖W-Q‖ := by
    have h₀ : Z-W = ((Z-P i)+(P i-Q))+(Q-W) := by abel
    rw [h₀]
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (by rw [norm_sub_rev]))
  rw [dist_eq_norm] at hpi
  linarith
end Green17
end
section
open MeasureTheory Filter WithLp Matrix
open scoped BigOperators Topology InnerProductSpace
namespace Green17.SymmetricChaos
open HermiteProduct
variable {I J : Type} (ιs : I → Type)
variable [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]
theorem primitive_covariance_symmetric (U : Ultrafilter I) (D : J → ℕ)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (a b : J) :
    primitiveListCovariance ιs U D B a b = primitiveListCovariance ιs U D B b a := by
  have h := primitive_covariance_integral_tendsto ιs U D B a b
  have h' := primitive_covariance_integral_tendsto ιs U D B b a
  have he : (fun i => ∫ x, chaos ((B a).val i).val.ofLp x * chaos ((B b).val i).val.ofLp x ∂std (ιs i)) =
      fun i => ∫ x, chaos ((B b).val i).val.ofLp x * chaos ((B a).val i).val.ofLp x ∂std (ιs i) := by
    funext i
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun _ => mul_comm _ _
  rw [he] at h
  exact tendsto_nhds_unique h h'
theorem primitive_covariance_posSemidef [Fintype J] [DecidableEq J]
    (U : Ultrafilter I) (D : J → ℕ)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j))) :
    (Matrix.of (primitiveListCovariance ιs U D B)).PosSemidef := by
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  constructor
  · ext a b
    exact primitive_covariance_symmetric ιs U D B b a
  · intro v
    let K := primitiveListCovariance ιs U D B
    let f (i : I) (a : J) (x : ιs i → ℝ) := chaos ((B a).val i).val.ofLp x
    let F (i : I) := ∑ a, ∑ b, (v a * v b) * ∫ x, f i a x * f i b x ∂std (ιs i)
    have hF : Tendsto F (U : Filter I) (𝓝 (∑ a, ∑ b, (v a * v b) * K a b)) := by
      refine tendsto_finsetSum _ (fun a _ => tendsto_finsetSum _ (fun b _ => ?_))
      exact (primitive_covariance_integral_tendsto ιs U D B a b).const_mul _
    have hnon (i : I) : 0 ≤ F i := by
      have hi (a b : J) : Integrable (fun x => f i a x * f i b x) (std (ιs i)) :=
        (memLp_chaos ((B a).val i).val.ofLp).integrable_mul (memLp_chaos ((B b).val i).val.ofLp)
      have he : F i = ∫ x, (∑ a, v a * f i a x)^2 ∂std (ιs i) := by
        unfold F
        simp_rw [← integral_const_mul]
        calc
          _ = ∑ a, ∫ x, ∑ b, (v a*v b) * (f i a x*f i b x) ∂std (ιs i) := by
            apply Finset.sum_congr rfl
            intro a _
            exact (integral_finsetSum Finset.univ (fun b _ => (hi a b).const_mul (v a*v b))).symm
          _ = ∫ x, ∑ a, ∑ b, (v a*v b) * (f i a x*f i b x) ∂std (ιs i) :=
            (integral_finsetSum Finset.univ (fun a _ => integrable_finsetSum _ (fun b _ =>
              (hi a b).const_mul (v a*v b)))).symm
          _ = _ := by
            apply integral_congr_ae
            filter_upwards with x
            simp only [pow_two, Finset.sum_mul_sum]
            apply Finset.sum_congr rfl
            intro a _
            apply Finset.sum_congr rfl
            intro b _
            ring
      rw [he]
      exact integral_nonneg (fun x => sq_nonneg _)
    have h := ge_of_tendsto hF (Filter.Eventually.of_forall hnon)
    convert h using 1
    simp only [star_trivial, Matrix.mulVec, dotProduct, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    change v a * (K a b * v b) = (v a * v b) * K a b
    ring
end Green17.SymmetricChaos
end
section
open MeasureTheory ProbabilityTheory Filter WithLp Matrix
open scoped BigOperators Topology InnerProductSpace MatrixOrder
namespace Green17.SymmetricChaos
open HermiteProduct
variable {ι : Type} [Fintype ι] [DecidableEq ι]
theorem multiplicity_degree_one (w : Fin 1 → ι) (a : ι) :
    multiplicity w a = if w 0 = a then 1 else 0 := by
  unfold multiplicity
  by_cases h : w 0 = a
  · rw [if_pos h]
    letI : Unique {i : Fin 1 // w i = a} := ⟨⟨⟨0,h⟩⟩, fun _ => Subsingleton.elim _ _⟩
    exact Fintype.card_unique
  · rw [if_neg h]
    letI : IsEmpty {i : Fin 1 // w i = a} :=
      ⟨fun i => h ((congrArg w (Subsingleton.elim i.val 0)).symm.trans i.property)⟩
    exact Fintype.card_eq_zero
theorem raw_degree_one (w : Fin 1 → ι) (x : ι → ℝ) :
    raw (multiplicity w) x = x (w 0) := by
  classical
  unfold raw
  rw [Finset.prod_eq_single (w 0)]
  · rw [multiplicity_degree_one, if_pos rfl]
    simp [HermiteGaussian.H, Polynomial.hermite_one]
  · intro b _ hb
    rw [multiplicity_degree_one, if_neg (Ne.symm hb)]
    simp [HermiteGaussian.H, Polynomial.hermite_zero]
  · simp
theorem chaos_linear_dot (A : (Fin 1 → ι) → ℝ) (x : ι → ℝ) :
    chaos A x = ∑ a, A (fun _ => a) * x a := by
  unfold chaos
  simp_rw [raw_degree_one]
  apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) ι)
  intro w
  have h : (fun (_ : Fin 1) => w 0) = w := by
    funext i
    exact congrArg w (Subsingleton.elim _ _)
  rw [show (Equiv.funUnique (Fin 1) ι) w = w 0 from rfl, h]
theorem covariance_reference_gram (S : Matrix ι ι ℝ) (hS : S.PosSemidef)
    (a b : ι) :
    (∑ w : Fin 1 → ι, CFC.sqrt S a (w 0) * CFC.sqrt S b (w 0)) = S a b := by
  have hs : (CFC.sqrt S)ᵀ = CFC.sqrt S := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (CFC.sqrt_nonneg S).isSelfAdjoint
  have hsq := CFC.sqrt_mul_sqrt_self S hS.nonneg
  calc
    _ = ∑ k, CFC.sqrt S a k * CFC.sqrt S b k :=
      Fintype.sum_equiv (Equiv.funUnique (Fin 1) ι) _ _ (fun _ => rfl)
    _ = (CFC.sqrt S * (CFC.sqrt S)ᵀ) a b := by rw [Matrix.mul_apply]; rfl
    _ = _ := by rw [hs,hsq]
variable {I J : Type} (ιs : I → Type) [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]
variable [Fintype J] [DecidableEq J]
include hwk in
theorem primitive_moments_gaussian_reference
    (U : Ultrafilter I) (D : J → ℕ) (hD : ∀ j, 0 < D j)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (hB : ∀ j, HilbertUltra.familyClass _ U (B j) ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιs U (D j)))ᗮ)
    (L : List J) :
    let S := Matrix.of (primitiveListCovariance ιs U D B)
    Tendsto (fun i => ∫ x : ιs i → ℝ, (L.map (fun j => chaos ((B j).val i).val.ofLp x)).prod
        ∂std (ιs i)) (U : Filter I)
      (𝓝 (∫ x : J → ℝ, (L.map (fun j => ∑ k, CFC.sqrt S j k * x k)).prod ∂std J)) := by
  dsimp only
  let S := Matrix.of (primitiveListCovariance ιs U D B)
  have hS := primitive_covariance_posSemidef ιs U D B
  let A (j : J) (w : Fin 1 → J) := CFC.sqrt S j (w 0)
  have h := linear_reference_moment A L
  have hK : (fun a b => ∑ w, A a w * A b w) = primitiveListCovariance ιs U D B := by
    funext a b
    exact covariance_reference_gram S hS a b
  rw [hK] at h
  have he :
      (fun x : J → ℝ => (L.map (fun j => chaos (A j) x)).prod) =
      fun x => (L.map (fun j => ∑ k, CFC.sqrt S j k*x k)).prod := by
    funext x
    have hv : (fun j => chaos (A j) x) = fun j => ∑ k, CFC.sqrt S j k*x k := by
      funext j
      exact chaos_linear_dot (A j) x
    rw [hv]
  have h' := primitive_monomial_mean_limit ιs U D hD B hB L
  rw [← h, he] at h'
  exact h'
end Green17.SymmetricChaos
end
section
open MeasureTheory Filter WithLp Matrix
open scoped BigOperators Topology InnerProductSpace MatrixOrder
namespace Green17.SymmetricChaos
open HermiteProduct
variable {J X : Type} [Fintype J] [MeasurableSpace X]
theorem finiteLinearPower_expand (c : J → ℝ) (y : J → ℝ) (p : ℕ) :
    (∑ j, c j*y j)^p =
      ∑ u : Fin p → J, (∏ r, c (u r)) * ((List.ofFn u).map y).prod := by
  classical
  have hh := Fintype.prod_sum (fun (_ : Fin p) (j : J) => c j*y j)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hh
  rw [hh]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.prod_mul_distrib, List.map_ofFn, List.prod_ofFn]
  rfl
theorem finiteLinearPower_mean {μ : Measure X}
    (c : J → ℝ) (Y : J → X → ℝ) (p : ℕ)
    (h : ∀ u : Fin p → J, Integrable (fun x => ((List.ofFn u).map (fun j => Y j x)).prod) μ) :
    (∫ x, (∑ j, c j*Y j x)^p ∂μ) =
      ∑ u : Fin p → J, (∏ r, c (u r)) * (∫ x, ((List.ofFn u).map (fun j => Y j x)).prod ∂μ) := by
  simp_rw [finiteLinearPower_expand]
  rw [integral_finsetSum _ (fun u _ => (h u).const_mul _)]
  simp only [integral_const_mul]
theorem finiteLinearPower_integrable {μ : Measure X}
    (c : J → ℝ) (Y : J → X → ℝ) (p : ℕ)
    (h : ∀ u : Fin p → J, Integrable (fun x => ((List.ofFn u).map (fun j => Y j x)).prod) μ) :
    Integrable (fun x => (∑ j, c j*Y j x)^p) μ := by
  simp_rw [finiteLinearPower_expand]
  exact integrable_finsetSum _ (fun u _ => (h u).const_mul _)
variable [DecidableEq J]
variable {I : Type} (ιs : I → Type) [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]
include hwk in
theorem primitive_monomial_integrable
    (U : Ultrafilter I) (D : J → ℕ) (hD : ∀ j, 0 < D j)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (hB : ∀ j, HilbertUltra.familyClass _ U (B j) ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιs U (D j)))ᗮ)
    (L : List J) (i : I) :
    Integrable (fun x : ιs i → ℝ => (L.map (fun j => chaos ((B j).val i).val.ofLp x)).prod)
      (std (ιs i)) := by
  have h := primitiveWickLinear_integrable ιs U D hD B hB
    (monomialWickExpansion (primitiveListCovariance ιs U D B) L) i
  simpa only [monomialWickExpansion_eval] using h
include hwk in
theorem linear_gaussian_monomial_integrable (M : Matrix J J ℝ) (L : List J) :
    Integrable (fun x : J → ℝ => (L.map (fun j => ∑ k, M j k*x k)).prod) (std J) := by
  let U : Ultrafilter Unit := pure ()
  let A : J → (Fin 1 → J) → ℝ := fun j w => M j (w 0)
  let B := fun j => constantLinearPrimitive (A j)
  have h := primitive_monomial_integrable (fun _ : Unit => J) U (fun _ => 1)
    (fun _ => Nat.one_pos) B (fun j => degree_one_is_primitive _ U (B j)) L ()
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  have hv : (fun j => chaos (A j) x) = fun j => ∑ k, M j k*x k := by
    funext j
    exact chaos_linear_dot (A j) x
  change (L.map (fun j => chaos (A j) x)).prod = _
  rw [hv]
include hwk in
theorem primitive_projection_moment_limit
    (U : Ultrafilter I) (D : J → ℕ) (hD : ∀ j, 0 < D j)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (hB : ∀ j, HilbertUltra.familyClass _ U (B j) ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιs U (D j)))ᗮ)
    (c : J → ℝ) (p : ℕ) :
    let S := Matrix.of (primitiveListCovariance ιs U D B)
    Tendsto (fun i => ∫ x : ιs i → ℝ, (∑ j, c j * chaos ((B j).val i).val.ofLp x)^p
        ∂std (ιs i)) (U : Filter I)
      (𝓝 (∫ x : J → ℝ, (∑ j, c j * ∑ k, CFC.sqrt S j k*x k)^p ∂std J)) := by
  dsimp only
  let S := Matrix.of (primitiveListCovariance ιs U D B)
  have ha (i : I) := finiteLinearPower_mean (μ := std (ιs i)) c
    (fun j x => chaos ((B j).val i).val.ofLp x) p
    (fun u => primitive_monomial_integrable ιs U D hD B hB (List.ofFn u) i)
  have hb := finiteLinearPower_mean (μ := std J) c
    (fun j x => ∑ k, CFC.sqrt S j k * x k) p
    (fun u => linear_gaussian_monomial_integrable (CFC.sqrt S) (List.ofFn u))
  change Tendsto (fun i => ∫ x : ιs i → ℝ, (∑ j, c j * chaos ((B j).val i).val.ofLp x)^p
    ∂std (ιs i)) (U : Filter I)
    (𝓝 (∫ x : J → ℝ, (∑ j, c j * ∑ k, CFC.sqrt S j k*x k)^p ∂std J))
  rw [hb]
  simp_rw [ha]
  exact tendsto_finsetSum _ (fun u _ =>
    (primitive_moments_gaussian_reference ιs U D hD B hB (List.ofFn u)).const_mul _)
end Green17.SymmetricChaos
end
section
open MeasureTheory ProbabilityTheory Filter Matrix
open scoped BigOperators Topology MatrixOrder
namespace Green17
theorem expMoment_taylor_tail {X : Type} [MeasurableSpace X] {μ : Measure X}
    (g : X → ℝ) (hg : Integrable (fun x => Real.exp (2*|g x|)) μ)
    (hgpow : ∀ k : ℕ, Integrable (fun x => (g x)^k) μ) :
    ∀ ε : ℝ, 0 < ε →
      ∃ n : ℕ, Even (n+1) ∧ (∫ x, (g x)^(n+1) ∂μ)/(n.factorial:ℝ) < ε := by
  intro ε hε
  let M := ∫ x, Real.exp (2*|g x|) ∂μ
  have hp : Tendsto (fun m : ℕ => (1/2:ℝ)^(m+1)*M) atTop (𝓝 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1/2:ℝ)<1)
    simpa only [pow_succ, mul_zero, zero_mul] using ((h.mul_const (1/2:ℝ)).mul_const M)
  obtain ⟨m,hm⟩ := ((tendsto_order.mp hp).2 ε hε).exists
  let p := 2*(m+1)
  let n := p-1
  have hpn : n+1=p := by dsimp [n,p]; omega
  have even : Even (n+1) := by rw [hpn]; exact ⟨m+1,two_mul _⟩
  have hs (m : ℕ) : 2*(m+1) ≤ 2^(m+1) := by
    induction m with
    | zero => decide
    | succ m ih => rw [pow_succ]; omega
  have hs' : (p:ℝ) ≤ (2:ℝ)^(m+1) := by exact_mod_cast hs m
  have hcoef : (p:ℝ)*(1/2:ℝ)^p ≤ (1/2:ℝ)^(m+1) := by
    refine (mul_le_mul_of_nonneg_right hs' (by positivity)).trans_eq ?_
    dsimp [p]
    rw [pow_mul, ← mul_pow]
    norm_num
  have hpoint (x : X) : (g x)^(n+1)/(n.factorial:ℝ) ≤
      (1/2:ℝ)^(m+1) * Real.exp (2*|g x|) := by
    have h := Real.pow_div_factorial_le_exp (x := 2*|g x|) (by positivity) p
    rw [mul_pow] at h
    have hfact : (p.factorial:ℝ) = (p:ℝ)*(n.factorial:ℝ) := by
      rw [← hpn, Nat.factorial_succ]
      norm_num
    have he : (g x)^(n+1)/(n.factorial:ℝ) =
        ((p:ℝ)*(1/2:ℝ)^p) * ((2:ℝ)^p * |g x|^p / (p.factorial:ℝ)) := by
      rw [← even.pow_abs, hpn, hfact]
      have hpos : (p:ℝ) ≠ 0 := by dsimp [p]; positivity
      field_simp
      rw [← mul_pow, ← mul_pow]
      congr 1
      ring
    rw [he]
    exact (mul_le_mul_of_nonneg_left h (by positivity)).trans
      (mul_le_mul_of_nonneg_right hcoef (Real.exp_pos _).le)
  refine ⟨n,even,?_⟩
  rw [← integral_div]
  have hh := integral_mono_ae ((hgpow (n+1)).div_const (n.factorial:ℝ))
    (hg.const_mul ((1/2:ℝ)^(m+1))) (Filter.Eventually.of_forall hpoint)
  rw [integral_const_mul] at hh
  exact hh.trans_lt hm
namespace SymmetricChaos
open HermiteProduct
theorem gaussianLinear_exp_abs_integrable {J : Type} [Fintype J] (v : J → ℝ) :
    Integrable (fun x : J → ℝ => Real.exp (2*|∑ j, v j*x j|)) (std J) := by
  have h (a : ℝ) : Integrable (fun x : J → ℝ => Real.exp (a*∑ j, v j*x j)) (std J) := by
    simp only [Finset.mul_sum, Real.exp_sum, ← mul_assoc]
    exact Integrable.fintype_prod (fun j => integrable_exp_mul_gaussianReal (a*v j))
  have hp := h 2
  have hn := h (-2)
  refine (hp.add hn).mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
  · apply Measurable.aestronglyMeasurable
    fun_prop
  · rw [Real.norm_of_nonneg (Real.exp_pos _).le, Pi.add_apply]
    by_cases hx : 0 ≤ ∑ j, v j*x j
    · rw [abs_of_nonneg hx]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
    · rw [abs_of_neg (lt_of_not_ge hx), mul_neg, ← neg_mul]
      exact le_add_of_nonneg_left (Real.exp_pos _).le
end SymmetricChaos
end Green17
end
section
open MeasureTheory ProbabilityTheory Filter WithLp Matrix
open scoped BigOperators Topology InnerProductSpace MatrixOrder
namespace Green17.SymmetricChaos
open HermiteProduct
variable {I J : Type} (ιs : I → Type) [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]
variable [Fintype J] [DecidableEq J]
include hwk in
theorem primitive_gaussian_phase_limit
    (U : Ultrafilter I) (D : J → ℕ) (hD : ∀ j, 0 < D j)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (hB : ∀ j, HilbertUltra.familyClass _ U (B j) ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιs U (D j)))ᗮ)
    (c : J → ℝ) :
    let S := Matrix.of (primitiveListCovariance ιs U D B)
    Tendsto (fun i => ∫ x : ιs i → ℝ, smoothPhase 1 (∑ j, c j * chaos ((B j).val i).val.ofLp x)
        ∂std (ιs i)) (U : Filter I)
      (𝓝 (∫ x : J → ℝ, smoothPhase 1 (∑ j, c j * ∑ k, CFC.sqrt S j k*x k) ∂std J)) := by
  dsimp only
  letI : ∀ i, IsProbabilityMeasure (std (ιs i)) :=
    fun i => inferInstanceAs (IsProbabilityMeasure (Measure.pi
      (fun _ : ιs i => gaussianReal 0 1)))
  letI : IsProbabilityMeasure (std J) :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : J => gaussianReal 0 1)))
  let S := Matrix.of (primitiveListCovariance ιs U D B)
  let f (i : I) (x : ιs i → ℝ) := ∑ j, c j * chaos ((B j).val i).val.ofLp x
  let g (x : J → ℝ) := ∑ j, c j * ∑ k, CFC.sqrt S j k*x k
  change Tendsto (fun i => ∫ x, smoothPhase 1 (f i x) ∂std (ιs i))
    (U : Filter I) (𝓝 (∫ x, smoothPhase 1 (g x) ∂std J))
  have hf (i : I) (p : ℕ) : Integrable (fun x => (f i x)^p) (std (ιs i)) :=
    finiteLinearPower_integrable c _ p
      (fun u => primitive_monomial_integrable ιs U D hD B hB (List.ofFn u) i)
  have hg (p : ℕ) : Integrable (fun x => (g x)^p) (std J) :=
    finiteLinearPower_integrable c _ p
      (fun u => linear_gaussian_monomial_integrable (CFC.sqrt S) (List.ofFn u))
  have hge : Integrable (fun x => Real.exp (2*|g x|)) (std J) := by
    let v (k : J) := ∑ j, c j*CFC.sqrt S j k
    have he (x : J → ℝ) : g x = ∑ k, v k*x k := by
      dsimp [g,v]
      simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
    simpa only [← he] using gaussianLinear_exp_abs_integrable v
  apply tendsto_phase_integral_of_moments (fun i => ιs i → ℝ) (fun i => std (ιs i)) f g hf hg
  · exact fun p => primitive_projection_moment_limit ιs U D hD B hB c p
  · exact expMoment_taylor_tail g hge hg
end Green17.SymmetricChaos
end
section
open MeasureTheory ProbabilityTheory Filter Matrix WithLp
open scoped BigOperators Topology RealInnerProductSpace MatrixOrder
namespace Green17.SymmetricChaos
open HermiteProduct
variable {I J : Type} (ιs : I → Type) [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]
variable [Fintype J] [DecidableEq J]
noncomputable def primitiveVector (D : J → ℕ)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (i : I) (x : ιs i → ℝ) : EuclideanSpace ℝ J :=
  toLp 2 (fun j => chaos ((B j).val i).val.ofLp x)
theorem continuous_primitiveVector (D : J → ℕ)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j))) (i : I) :
    Continuous (primitiveVector ιs D B i) := by
  unfold primitiveVector
  exact (PiLp.continuous_toLp 2 (fun _ : J => ℝ)).comp (continuous_pi fun j => continuous_chaos _)
noncomputable def primitiveVectorLaw (D : J → ℕ)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (i : I) : Measure (EuclideanSpace ℝ J) :=
  (std (ιs i)).map (primitiveVector ιs D B i)
instance primitiveVectorLaw_isProbabilityMeasure (D : J → ℕ)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j))) (i : I) :
    IsProbabilityMeasure (primitiveVectorLaw ιs D B i) := by
  letI : IsProbabilityMeasure (std (ιs i)) :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : ιs i => gaussianReal 0 1)))
  exact (Measure.isProbabilityMeasure_map_iff (continuous_primitiveVector ιs D B i).measurable.aemeasurable).2 inferInstance
theorem primitiveVectorLaw_charFun (D : J → ℕ)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (i : I) (t : EuclideanSpace ℝ J) :
    charFun (primitiveVectorLaw ιs D B i) t =
      ∫ x : ιs i → ℝ, smoothPhase 1 (∑ j, t.ofLp j * chaos ((B j).val i).val.ofLp x) ∂std (ιs i) := by
  rw [charFun_apply, primitiveVectorLaw,
    integral_map (continuous_primitiveVector ιs D B i).measurable.aemeasurable (by fun_prop)]
  apply integral_congr_ae
  filter_upwards with x
  simp [primitiveVector, smoothPhase, PiLp.inner_apply, mul_comm]
theorem referenceGaussian_charFun (S : Matrix J J ℝ) (t : EuclideanSpace ℝ J) :
    charFun (multivariateGaussian 0 S) t =
      ∫ x : J → ℝ, smoothPhase 1 (∑ j, t.ofLp j * ∑ k, CFC.sqrt S j k*x k) ∂std J := by
  rw [charFun_apply, multivariateGaussian]
  let M := CFC.sqrt S
  have hf : (fun x : EuclideanSpace ℝ J => 0 + Matrix.toEuclideanCLM (𝕜 := ℝ) M x) =
      (Matrix.toEuclideanCLM (𝕜 := ℝ) M : EuclideanSpace ℝ J → EuclideanSpace ℝ J) := by
    funext x
    exact zero_add _
  change (∫ y, Complex.exp (Complex.ofReal (inner ℝ y t) * Complex.I)
    ∂(stdGaussian (EuclideanSpace ℝ J)).map (fun x => 0 + Matrix.toEuclideanCLM (𝕜 := ℝ) M x)) = _
  rw [hf, ← map_pi_eq_stdGaussian]
  rw [integral_map (Matrix.toEuclideanCLM (𝕜 := ℝ) M).continuous.measurable.aemeasurable
      (by fun_prop)]
  rw [integral_map (by fun_prop) (by fun_prop)]
  apply integral_congr_ae
  filter_upwards with x
  simp [Matrix.mulVec,dotProduct,PiLp.inner_apply,smoothPhase,M,mul_comm]
include hwk in
theorem primitiveVectorLaw_charFun_tendsto
    (U : Ultrafilter I) (D : J → ℕ) (hD : ∀ j, 0 < D j)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (hB : ∀ j, HilbertUltra.familyClass _ U (B j) ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιs U (D j)))ᗮ)
    (t : EuclideanSpace ℝ J) :
    Tendsto (fun i => charFun (primitiveVectorLaw ιs D B i) t) (U : Filter I)
      (𝓝 (charFun (multivariateGaussian 0 (Matrix.of (primitiveListCovariance ιs U D B))) t)) := by
  simp_rw [primitiveVectorLaw_charFun, referenceGaussian_charFun]
  exact primitive_gaussian_phase_limit ιs U D hD B hB t.ofLp
end Green17.SymmetricChaos
end
section
open MeasureTheory ProbabilityTheory Filter Matrix WithLp BoundedContinuousFunction Real
open scoped BigOperators Topology RealInnerProductSpace ENNReal
namespace Green17.SymmetricChaos
open HermiteProduct
variable {I J : Type} (ιs : I → Type) [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]
variable [Fintype J] [DecidableEq J]
set_option maxHeartbeats 1600000 in
theorem primitiveVectorLaw_secondMoment_bound (D : J → ℕ)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i : I,
      Integrable (fun z : EuclideanSpace ℝ J => ‖z‖ ^ 2) (primitiveVectorLaw ιs D B i) ∧
      (∫ z : EuclideanSpace ℝ J, ‖z‖ ^ 2 ∂primitiveVectorLaw ιs D B i) ≤ C := by
  classical
  choose R hR using fun j => (B j).property
  let C j := ((D j).factorial : ℝ) * max (R j) 0 ^ 2
  refine ⟨∑ j, C j, Finset.sum_nonneg (fun j _ => by dsimp [C]; positivity), fun i => ?_⟩
  let v := primitiveVector ιs D B i
  have hv := continuous_primitiveVector ιs D B i
  have hfun : (fun x => ‖v x‖ ^ 2) = fun x : ιs i → ℝ =>
      ∑ j, chaos ((B j).val i).val.ofLp x * chaos ((B j).val i).val.ofLp x := by
    funext x
    rw [EuclideanSpace.real_norm_sq_eq]
    apply Finset.sum_congr rfl
    intro j _
    change chaos ((B j).val i).val.ofLp x ^ 2 = _
    ring
  have hi j := integrable_chaos_mul ((B j).val i).val.ofLp ((B j).val i).val.ofLp
  have hm : AEMeasurable v (std (ιs i)) := hv.measurable.aemeasurable
  change Integrable _ ((std (ιs i)).map v) ∧ (∫ z, ‖z‖ ^ 2 ∂(std (ιs i)).map v) ≤ _
  constructor
  · apply (integrable_map_measure (by fun_prop) hm).2
    change Integrable (fun x => ‖v x‖ ^ 2) _
    rw [hfun]
    exact integrable_finsetSum _ (fun j _ => hi j)
  · rw [integral_map hm (by fun_prop), hfun, integral_finsetSum _ (fun j _ => hi j)]
    refine Finset.sum_le_sum fun j _ => (integral_chaos_sq_le _).trans ?_
    have hnorm : wordNorm ((B j).val i).val.ofLp = ‖(B j).val i‖ := by
      change _ = ‖((B j).val i).val‖
      simpa using wordNorm_eq_toLp_norm ((B j).val i).val.ofLp
    rw [hnorm]
    dsimp [C]
    gcongr
    exact (hR j i).trans (le_max_left _ _)
theorem isTightMeasureSet_of_uniformSecondMoment
    {E : Type} [NormedAddCommGroup E] [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
    (μ : I → Measure E) [∀ i, IsFiniteMeasure (μ i)]
    (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ i, Integrable (fun z => ‖z‖ ^ 2) (μ i) ∧ (∫ z, ‖z‖ ^ 2 ∂μ i) ≤ C) :
    IsTightMeasureSet (Set.range μ) := by
  refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr fun ε hε => ?_
  by_cases he : ε = ⊤
  · exact ⟨∅, isCompact_empty, by simp [he]⟩
  have hεr : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' he
  let R := 1 + C / ε.toReal
  have hR : 0 < R := by dsimp [R]; positivity
  have hR1 : 1 ≤ R := by dsimp [R]; linarith [div_nonneg hC hεr.le]
  have hRε : C ≤ R ^ 2 * ε.toReal := by
    have hq : C / ε.toReal ≤ R := by dsimp [R]; linarith
    have hm := (div_le_iff₀ hεr).mp hq
    exact hm.trans (mul_le_mul_of_nonneg_right (by nlinarith) hεr.le)
  refine ⟨Metric.closedBall 0 R, isCompact_closedBall _ _, ?_⟩
  rintro _ ⟨i,rfl⟩
  have hs : (Metric.closedBall (0:E) R)ᶜ ⊆ {z : E | R ^ 2 ≤ ‖z‖ ^ 2} := by
    intro z hz
    have hz' : R < ‖z‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    exact (pow_le_pow_left₀ hR.le hz'.le 2)
  refine (measure_mono hs).trans ?_
  rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _) he]
  have hm := (mul_meas_ge_le_integral_of_nonneg (μ := μ i)
    (Eventually.of_forall fun z => sq_nonneg ‖z‖) (h i).1 (R ^ 2)).trans (h i).2
  change R ^ 2 * ((μ i) {z : E | R ^ 2 ≤ ‖z‖ ^ 2}).toReal ≤ C at hm
  exact le_of_mul_le_mul_left (hm.trans hRε) (sq_pos_of_pos hR)
noncomputable def primitiveVectorProbability (D : J → ℕ)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (i : I) : ProbabilityMeasure (EuclideanSpace ℝ J) :=
  ⟨primitiveVectorLaw ιs D B i, inferInstance⟩
theorem euclideanWeak_of_tight_of_charFun {F : Filter I}
    {μ : I → ProbabilityMeasure (EuclideanSpace ℝ J)}
    {ν : ProbabilityMeasure (EuclideanSpace ℝ J)}
    (ht : IsTightMeasureSet (Set.range fun i => (μ i : Measure (EuclideanSpace ℝ J))))
    (hc : ∀ t : EuclideanSpace ℝ J,
      Tendsto (fun i => charFun (μ i : Measure (EuclideanSpace ℝ J)) t) F
        (𝓝 (charFun (ν : Measure (EuclideanSpace ℝ J)) t))) :
    Tendsto μ F (𝓝 ν) := by
  refine ProbabilityMeasure.tendsto_of_tight_of_separatesPoints (𝕜 := ℂ) ht
    (A := charPoly continuous_probChar (L := innerₗ (EuclideanSpace ℝ J)) continuous_inner) ?_ ?_
  · refine separatesPoints_charPoly continuous_probChar probChar_ne_one _ ?_
    exact fun v hv => DFunLike.ne_iff.mpr ⟨v, inner_self_ne_zero.mpr hv⟩
  · exact fun _ => ProbabilityMeasure.tendsto_charPoly_of_tendsto_charFun hc
include hwk in
theorem primitiveVectorProbability_tendsto
    (U : Ultrafilter I) (D : J → ℕ) (hD : ∀ j, 0 < D j)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (hB : ∀ j, HilbertUltra.familyClass _ U (B j) ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιs U (D j)))ᗮ) :
    Tendsto (primitiveVectorProbability ιs D B) (U : Filter I)
      (𝓝 (⟨multivariateGaussian 0 (Matrix.of (primitiveListCovariance ιs U D B)), inferInstance⟩ :
        ProbabilityMeasure (EuclideanSpace ℝ J))) := by
  obtain ⟨C,hC,h⟩ := primitiveVectorLaw_secondMoment_bound ιs D B
  have ht := isTightMeasureSet_of_uniformSecondMoment (primitiveVectorLaw ιs D B) C hC h
  refine euclideanWeak_of_tight_of_charFun (μ := primitiveVectorProbability ιs D B) ?_ ?_
  · exact ht
  · intro t
    exact primitiveVectorLaw_charFun_tendsto ιs U D hD B hB t
end Green17.SymmetricChaos
end
section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace Green17.SymmetricChaos
theorem tight_countable_real_of_tight_coords {I : Type} (μ : I → Measure (ℕ → ℝ))
    (h : ∀ j : ℕ, IsTightMeasureSet (Set.range fun i => (μ i).map fun x => x j)) :
    IsTightMeasureSet (Set.range μ) := by
  classical
  refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr fun ε hε => ?_
  let w (j : ℕ) : ℝ≥0∞ := 2 ^ (-1 - (j : ℤ))
  have hw (j : ℕ) : 0 < ε * w j := by
    apply ENNReal.mul_pos hε.ne'
    change (2 : ℝ≥0∞) ^ (-1 - (j : ℤ)) ≠ 0
    rw [show -1 - (j : ℤ) = -((j + 1 : ℕ) : ℤ) by omega, ENNReal.zpow_neg, zpow_natCast]
    exact ENNReal.inv_ne_zero.mpr (ENNReal.pow_ne_top ENNReal.top_ne_ofNat.symm)
  choose K hK hc using fun j =>
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp (h j) (ε * w j) (hw j)
  refine ⟨Set.pi Set.univ K, (by convert isCompact_pi_infinite hK using 1; ext x; simp [Set.mem_pi]), ?_⟩
  rintro _ ⟨i,rfl⟩
  have he : (Set.pi Set.univ K)ᶜ = ⋃ j : ℕ, (fun x : ℕ → ℝ => x j) ⁻¹' (K j)ᶜ := by
    ext x
    simp [Set.mem_pi]
  rw [he]
  refine (measure_iUnion_le _).trans ?_
  calc
    _ ≤ ∑' j, ε * w j := by
      apply ENNReal.tsum_le_tsum
      intro j
      rw [← Measure.map_apply (measurable_pi_apply j) (hK j).isClosed.measurableSet.compl]
      exact hc j _ ⟨i,rfl⟩
    _ = ε := by rw [ENNReal.tsum_mul_left]; simp [w, ENNReal.tsum_two_zpow_neg_add_one]
theorem exists_countable_real_probability_limit {I : Type} (U : Ultrafilter I)
    (μ : I → ProbabilityMeasure (ℕ → ℝ))
    (h : ∀ j : ℕ, IsTightMeasureSet
      (Set.range fun i => (μ i : Measure (ℕ → ℝ)).map fun x => x j)) :
    ∃ ν : ProbabilityMeasure (ℕ → ℝ), Tendsto μ (U : Filter I) (𝓝 ν) := by
  have ht := tight_countable_real_of_tight_coords (fun i => (μ i : Measure (ℕ → ℝ))) h
  have he : {((m : ProbabilityMeasure (ℕ → ℝ)) : Measure (ℕ → ℝ)) | m ∈ Set.range μ} =
      Set.range (fun i => (μ i : Measure (ℕ → ℝ))) := by
    ext m
    constructor
    · rintro ⟨_,⟨i,rfl⟩,rfl⟩
      exact ⟨i,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨μ i,⟨i,rfl⟩,rfl⟩
  have hc : IsCompact (closure (Set.range μ)) :=
    isCompact_closure_of_isTightMeasureSet (by rw [he]; exact ht)
  obtain ⟨ν,_,hν⟩ := hc.ultrafilter_le_nhds (U.map μ)
    (.trans (by simp) (monotone_principal subset_closure))
  exact ⟨ν,hν⟩
end Green17.SymmetricChaos
end
section
open MeasureTheory ProbabilityTheory Filter Matrix WithLp
open scoped BigOperators Topology
namespace Green17.SymmetricChaos
open HermiteProduct
variable {I : Type} (ιs : I → Type) [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]
noncomputable def countablePrimitiveProbability
    (D : ℕ → ℕ) (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (i : I) : ProbabilityMeasure (ℕ → ℝ) := by
  letI : IsProbabilityMeasure (std (ιs i)) := inferInstanceAs
    (IsProbabilityMeasure (Measure.pi (fun _ : ιs i => gaussianReal 0 1)))
  let p : ProbabilityMeasure (ιs i → ℝ) := ⟨std (ιs i),inferInstance⟩
  exact p.map (f := fun x j => chaos ((B j).val i).val.ofLp x) (measurable_pi_iff.mpr (fun j => (continuous_chaos _).measurable)).aemeasurable
theorem countablePrimitiveProbability_coord_tight
    (D : ℕ → ℕ) (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (j : ℕ) :
    IsTightMeasureSet (Set.range fun i =>
      (countablePrimitiveProbability ιs D B i : Measure (ℕ → ℝ)).map fun x => x j) := by
  let μ (i : I) := (std (ιs i)).map (chaos ((B j).val i).val.ofLp)
  have he (i : I) : (countablePrimitiveProbability ιs D B i : Measure (ℕ → ℝ)).map
      (fun x => x j) = μ i := by
    change ((std (ιs i)).map (fun x k => chaos ((B k).val i).val.ofLp x)).map (fun x : ℕ → ℝ => x j) = _
    rw [Measure.map_map (measurable_pi_apply _) (measurable_pi_lambda (fun x k => chaos ((B k).val i).val.ofLp x) (fun k => (continuous_chaos _).measurable))]
    rfl
  simp_rw [he]
  letI (i : I) : IsProbabilityMeasure (μ i) :=
    letI : IsProbabilityMeasure (std (ιs i)) := inferInstanceAs
      (IsProbabilityMeasure (Measure.pi (fun _ : ιs i => gaussianReal 0 1)))
    (Measure.isProbabilityMeasure_map_iff (continuous_chaos _).measurable.aemeasurable).2 inferInstance
  obtain ⟨R,hR⟩ := (B j).property
  refine isTightMeasureSet_of_uniformSecondMoment μ ((D j).factorial * max R 0 ^ 2) (by positivity) fun i => ?_
  let Y := chaos ((B j).val i).val.ofLp
  have hm := (continuous_chaos ((B j).val i).val.ofLp).measurable.aemeasurable (μ := std (ιs i))
  change Integrable (fun z : ℝ => ‖z‖^2) ((std (ιs i)).map Y) ∧ _
  constructor
  · apply (integrable_map_measure (by fun_prop) hm).2
    simpa [Function.comp_def,Real.norm_eq_abs,sq_abs,pow_two] using
      integrable_chaos_mul ((B j).val i).val.ofLp ((B j).val i).val.ofLp
  · change (∫ z : ℝ, ‖z‖^2 ∂(std (ιs i)).map Y) ≤ _
    rw [integral_map hm (by fun_prop)]
    simp only [Real.norm_eq_abs,sq_abs]
    simp only [pow_two]
    refine (integral_chaos_sq_le _).trans ?_
    rw [wordNorm_eq_toLp_norm]
    have hb : ‖toLp 2 ((B j).val i).val.ofLp‖ ≤ max R 0 := (hR i).trans (le_max_left _ _)
    gcongr
    simpa only [pow_two] using pow_le_pow_left₀ (norm_nonneg _) hb 2
include hwk in
theorem exists_countable_primitive_model (U : Ultrafilter I)
    (D : ℕ → ℕ) (hD : ∀ j, 0 < D j)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (hB : ∀ j, HilbertUltra.familyClass _ U (B j) ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιs U (D j)))ᗮ) :
    ∃ ν : ProbabilityMeasure (ℕ → ℝ),
      Tendsto (countablePrimitiveProbability ιs D B) (U : Filter I) (𝓝 ν) ∧
      ∀ (J : Type) [Fintype J] [DecidableEq J] (f : J → ℕ),
        ((ν : Measure (ℕ → ℝ)).map (fun x => toLp 2 (fun j => x (f j))) : Measure (EuclideanSpace ℝ J)) =
        multivariateGaussian 0 (Matrix.of (primitiveListCovariance ιs U (D ∘ f) (fun j => B (f j)))) := by
  obtain ⟨ν,hν⟩ := exists_countable_real_probability_limit U
    (countablePrimitiveProbability ιs D B) (countablePrimitiveProbability_coord_tight ιs D B)
  refine ⟨ν,hν,?_⟩
  intro J _ _ f
  let g : (ℕ → ℝ) → EuclideanSpace ℝ J := fun x => toLp 2 (fun j => x (f j))
  have hg : Continuous g := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => continuous_apply _)
  have hgν := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hν hg
  have he (i : I) : (countablePrimitiveProbability ιs D B i).map hg.measurable.aemeasurable =
      primitiveVectorProbability ιs (D ∘ f) (fun j => B (f j)) i := by
    apply Subtype.ext
    change ((std (ιs i)).map (fun x k => chaos ((B k).val i).val.ofLp x)).map g = _
    rw [Measure.map_map hg.measurable (measurable_pi_lambda (fun x k => chaos ((B k).val i).val.ofLp x) (fun k => (continuous_chaos _).measurable))]
    rfl
  simp_rw [he] at hgν
  exact congrArg (fun m : ProbabilityMeasure (EuclideanSpace ℝ J) => m.toMeasure)
    (tendsto_nhds_unique hgν
      (primitiveVectorProbability_tendsto ιs U (D ∘ f) (fun j => hD (f j)) _ (fun j => hB (f j))))
end Green17.SymmetricChaos
end
section
open MeasureTheory ProbabilityTheory Filter Matrix WithLp
open scoped BigOperators Topology
namespace Green17.SymmetricChaos
open HermiteProduct
variable {I : Type} (ιs : I → Type) [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]
abbrev AmbientMarginals (U : Ultrafilter I) (D : ℕ → ℕ)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (ν : ProbabilityMeasure (ℕ → ℝ)) : Prop :=
  ∀ (J : Type) [Fintype J] [DecidableEq J] (f : J → ℕ),
    ((ν : Measure (ℕ → ℝ)).map (fun x => toLp 2 (fun j => x (f j))) : Measure (EuclideanSpace ℝ J)) =
      multivariateGaussian 0 (Matrix.of (primitiveListCovariance ιs U (D ∘ f) (fun j => B (f j))))
variable (U : Ultrafilter I) (D : ℕ → ℕ) (hD : ∀ j, 0 < D j)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (hB : ∀ j, HilbertUltra.familyClass _ U (B j) ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιs U (D j)))ᗮ)
    (ν : ProbabilityMeasure (ℕ → ℝ)) (hν : AmbientMarginals ιs U D B ν)
include hD hB hν
end Green17.SymmetricChaos
end
section
open Matrix
open scoped BigOperators
namespace Green17.SymmetricChaos
variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
theorem wordTensor_appendWord (M : Matrix B A ℝ) {p q : ℕ}
    (u : Fin p → B) (v : Fin q → B) (a : Fin p → A) (b : Fin q → A) :
    wordTensor M (p+q) (appendWord u v) (appendWord a b) =
      wordTensor M p u a * wordTensor M q v b := by
  simp [wordTensor, Fin.prod_univ_add, appendWord, ← finSumFinEquiv_apply_left, ← finSumFinEquiv_apply_right]
theorem wordTensor_mulVec_appendTensor (M : Matrix B A ℝ) {p q : ℕ}
    (a : (Fin p → A) → ℝ) (b : (Fin q → A) → ℝ) :
    wordTensor M (p+q) *ᵥ appendTensor a b =
      appendTensor (wordTensor M p *ᵥ a)
        (wordTensor M q *ᵥ b) := by
  funext w
  obtain ⟨⟨u,v⟩,rfl⟩ := appendWordEquiv.surjective w
  change (wordTensor M (p+q) *ᵥ appendTensor a b) (appendWord u v) =
    appendTensor (wordTensor M p *ᵥ a) (wordTensor M q *ᵥ b) (appendWord u v)
  rw [appendTensor_appendWord]
  simp only [Matrix.mulVec,dotProduct]
  rw [Finset.sum_mul_sum]
  rw [← Fintype.sum_prod_type (fun z : (Fin p → A) × (Fin q → A) =>
    wordTensor M p u z.1 * a z.1 * (wordTensor M q v z.2 * b z.2))]
  apply Fintype.sum_equiv (appendWordEquiv (ι := A) (d := p) (e := q)).symm
  intro z
  obtain ⟨⟨x,y⟩,rfl⟩ := (appendWordEquiv (ι := A) (d := p) (e := q)).surjective z
  rw [Equiv.symm_apply_apply]
  change wordTensor M (p+q) (appendWord u v) (appendWord x y) *
      appendTensor a b (appendWord x y) = _
  rw [wordTensor_appendWord,appendTensor_appendWord]
  ring
end Green17.SymmetricChaos
end
section
open Matrix WithLp
open scoped BigOperators
namespace Green17.SymmetricChaos
variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
theorem wordTensor_mulVec_symmetrize (M : Matrix B A ℝ) {d : ℕ}
    (a : (Fin d → A) → ℝ) :
    wordTensor M d *ᵥ symmetrize a = symmetrize (wordTensor M d *ᵥ a) := by
  funext u
  change (∑ v, wordTensor M d u v * symmetrize a v) = _
  unfold symmetrize
  calc
    _ = (d.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin d), ∑ v : Fin d → A,
        wordTensor M d u v * a (v ∘ σ) := by
      calc
        _ = ∑ v : Fin d → A, ∑ σ : Equiv.Perm (Fin d),
            (d.factorial : ℝ)⁻¹ * (wordTensor M d u v * a (v ∘ σ)) := by
          simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun v _ => Finset.sum_congr rfl (fun σ _ => ?_))
          ring
        _ = _ := by
          rw [Finset.sum_comm]
          simp only [Finset.mul_sum]
    _ = _ := by
      congr 1
      apply Finset.sum_congr rfl
      intro σ _
      change (∑ v, wordTensor M d u v * a (v ∘ σ)) =
        ∑ v, wordTensor M d (u ∘ σ) v * a v
      calc
        _ = ∑ v, wordTensor M d (u ∘ σ) (v ∘ σ) * a (v ∘ σ) := by
          simp only [wordTensor_perm]
        _ = _ := sum_wordPerm (fun v => wordTensor M d (u ∘ σ) v * a v) σ
noncomputable def roleTensorGrade (M : Matrix B A ℝ) {d : ℕ}
    (a : symmetricGrade (ι := A) d) : symmetricGrade (ι := B) d :=
  ⟨toLp 2 (wordTensor M d *ᵥ a.val.ofLp),wordTensor_symmetry M a.property⟩
theorem roleTensorGrade_concat (M : Matrix B A ℝ) {p q : ℕ}
    (a : symmetricGrade (ι := A) p) (b : symmetricGrade (ι := A) q) :
    roleTensorGrade M (concatGrade a b) =
      concatGrade (roleTensorGrade M a) (roleTensorGrade M b) := by
  apply Subtype.ext
  apply WithLp.ofLp_injective 2
  change wordTensor M (p+q) *ᵥ symmetrize (appendTensor a.val.ofLp b.val.ofLp) =
    symmetrize (appendTensor (wordTensor M p *ᵥ a.val.ofLp) (wordTensor M q *ᵥ b.val.ofLp))
  rw [wordTensor_mulVec_symmetrize,wordTensor_mulVec_appendTensor]
end Green17.SymmetricChaos
end
section
open Matrix WithLp Filter
open scoped Topology BigOperators InnerProductSpace Matrix.Norms.L2Operator
namespace Green17.SymmetricChaos
variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
theorem roleTensorGrade_adjoint (M : Matrix B A ℝ) {d : ℕ}
    (a : symmetricGrade (ι := A) d) (b : symmetricGrade (ι := B) d) :
    ⟪b, roleTensorGrade M a⟫_ℝ = ⟪roleTensorGrade Mᵀ b,a⟫_ℝ := by
  change inner ℝ b.val (toLp 2 (wordTensor M d *ᵥ a.val.ofLp)) =
    inner ℝ (toLp 2 (wordTensor Mᵀ d *ᵥ b.val.ofLp)) a.val
  simp only [PiLp.inner_apply,Real.inner_apply]
  change b.val.ofLp ⬝ᵥ (wordTensor M d *ᵥ a.val.ofLp) =
    (wordTensor Mᵀ d *ᵥ b.val.ofLp) ⬝ᵥ a.val.ofLp
  rw [← wordTensor_transpose, dotProduct_comm ((wordTensor M d)ᵀ *ᵥ b.val.ofLp)]
  exact (dotProduct_transpose_mulVec (wordTensor M d) a.val.ofLp b.val.ofLp).symm
theorem norm_roleTensorGrade_le (M : Matrix B A ℝ) {d : ℕ} (a : symmetricGrade (ι := A) d) :
    ‖roleTensorGrade M a‖ ≤ ‖M‖^d * ‖a‖ := by
  change ‖toLp 2 (wordTensor M d *ᵥ a.val.ofLp)‖ ≤ ‖M‖^d * ‖a.val‖
  rw [← wordNorm_eq_toLp_norm]
  refine (wordNorm_wordTensor_mulVec_le M d _).trans_eq ?_
  rw [wordNorm_eq_toLp_norm]
variable {I : Type} (α β : I → Type) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
  [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
noncomputable def roleTensorFamilies (M : ∀ i, Matrix (β i) (α i) ℝ) {C : ℝ}
    (hC : 0 ≤ C) (hM : ∀ i, ‖M i‖ ≤ C) {d : ℕ} (a : GradeFamilies α d) : GradeFamilies β d :=
  ⟨fun i => roleTensorGrade (M i) (a.val i),by
    obtain ⟨R,hR⟩ := a.property
    refine ⟨C^d * max R 0,fun i => (norm_roleTensorGrade_le _ _).trans ?_⟩
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hM i) d)
      ((hR i).trans (le_max_left _ _)) (norm_nonneg _) (by positivity)⟩
theorem roleTensorFamilies_concat (M : ∀ i, Matrix (β i) (α i) ℝ) {C : ℝ}
    (hC : 0 ≤ C) (hM : ∀ i, ‖M i‖ ≤ C) {p q : ℕ}
    (a : GradeFamilies α p) (b : GradeFamilies α q) :
    roleTensorFamilies α β M hC hM (concatFamilies α a b) =
      concatFamilies β (roleTensorFamilies α β M hC hM a) (roleTensorFamilies α β M hC hM b) := by
  apply Subtype.ext
  exact funext fun i => roleTensorGrade_concat (M i) (a.val i) (b.val i)
theorem roleTensorFamilies_primitive (U : Ultrafilter I)
    (M : ∀ i, Matrix (β i) (α i) ℝ) {C D : ℝ}
    (hC : 0 ≤ C) (hM : ∀ i, ‖M i‖ ≤ C) (hD : 0 ≤ D) (hMT : ∀ i, ‖(M i)ᵀ‖ ≤ D)
    {d : ℕ} (a : GradeFamilies α d)
    (ha : gradeClass α U d a ∈ (HilbertUltra.decomposables (lowerGradeGenerators α U d))ᗮ) :
    gradeClass β U d (roleTensorFamilies α β M hC hM a) ∈
      (HilbertUltra.decomposables (lowerGradeGenerators β U d))ᗮ := by
  rw [HilbertUltra.decomposables,Submodule.orthogonal_closure,Submodule.mem_orthogonal]
  intro z hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨p,q,he,hp,hq,b,c,rfl⟩ := hz
    subst d
    let T := fun i => (M i)ᵀ
    let X := roleTensorFamilies α β M hC hM a
    let Y := concatFamilies β b c
    let Y' := roleTensorFamilies β α T hD hMT Y
    have hy : gradeClass α U (p+q) Y' ∈ lowerGradeGenerators α U (p+q) := by
      unfold Y' Y
      rw [roleTensorFamilies_concat]
      exact ⟨p,q,rfl,hp,hq,_,_,rfl⟩
    have h0 := HilbertUltra.primitive_inner_generator_zero _ ha hy
    have h1 := HilbertUltra.tendsto_inner_familyClass _ U Y X
    have h2 := HilbertUltra.tendsto_inner_familyClass _ U Y' a
    have heq (i : I) : ⟪Y.val i,X.val i⟫_ℝ = ⟪Y'.val i,a.val i⟫_ℝ :=
      roleTensorGrade_adjoint (M i) (a.val i) (Y.val i)
    simp_rw [heq] at h1
    exact (tendsto_nhds_unique h1 h2).trans h0
  | zero => exact inner_zero_left _
  | add x y _ _ hx hy => rw [inner_add_left,hx,hy,add_zero]
  | smul c x _ hx => rw [real_inner_smul_left,hx,mul_zero]
end Green17.SymmetricChaos
end
section
open Filter Matrix MeasureTheory WithLp
open scoped Matrix.Norms.L2Operator InnerProductSpace BigOperators
namespace Green17.SymmetricChaos
open HermiteProduct
theorem roleMatrix_opNorm_le_one {A B : Type} [Fintype A] [Fintype B] [DecidableEq A]
    (M : Matrix B A ℝ) (hM : Mᵀ * M = 1) :
    ‖M‖ ≤ 1 := by
  apply Green17.Flattening.opNorm_le_of_sq_bound _ zero_le_one
  intro a
  have h := dotProduct_transpose_mulVec M a (M *ᵥ a)
  rw [Matrix.mulVec_mulVec,hM,Matrix.one_mulVec] at h
  simp only [dotProduct,← pow_two] at h
  simpa only [one_pow,one_mul] using h.symm.le
theorem roleMatrix_transpose_opNorm_le_one {A B : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (M : Matrix B A ℝ) (hM : Mᵀ * M = 1) :
    ‖Mᵀ‖ ≤ 1 := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial M,Matrix.l2_opNorm_conjTranspose]
  exact roleMatrix_opNorm_le_one M hM
theorem roleTensorGrade_crossInner
    {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (M : Matrix C A ℝ) (N : Matrix C B ℝ) {d : ℕ}
    (a : symmetricGrade (ι := A) d) (b : symmetricGrade (ι := B) d) :
    ⟪roleTensorGrade M a,roleTensorGrade N b⟫_ℝ =
      a.val.ofLp ⬝ᵥ (wordTensor (Mᵀ*N) d *ᵥ b.val.ofLp) := by
  change inner ℝ (toLp 2 (wordTensor M d *ᵥ a.val.ofLp))
    (toLp 2 (wordTensor N d *ᵥ b.val.ofLp)) = _
  rw [PiLp.inner_apply]
  simp only [Real.inner_apply]
  exact wordTensor_pairing M N d a.val.ofLp b.val.ofLp
variable (U : Ultrafilter ℕ) (α β : ℕ → Type)
  [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
end Green17.SymmetricChaos
end
section
open Filter Matrix WithLp
open scoped Matrix.Norms.L2Operator BigOperators InnerProductSpace
namespace Green17.SymmetricChaos
variable {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C]
theorem wordTensor_smul (c : ℝ) (M : Matrix B A ℝ) (d : ℕ) :
    wordTensor (c • M) d = (c^d) • wordTensor M d := by
  ext a b
  simp [wordTensor, Finset.prod_mul_distrib]
theorem roleTensorGrade_identity {d : ℕ} (a : symmetricGrade (ι := A) d) :
    roleTensorGrade (1 : Matrix A A ℝ) a = a := by
  apply Subtype.ext
  change toLp 2 (wordTensor (1 : Matrix A A ℝ) d *ᵥ a.val.ofLp) = a.val
  rw [wordTensor_one, Matrix.one_mulVec, toLp_ofLp]
theorem roleTensorGrade_mul (M : Matrix C B ℝ) (N : Matrix B A ℝ) {d : ℕ}
    (a : symmetricGrade (ι := A) d) :
    roleTensorGrade (M*N) a = roleTensorGrade M (roleTensorGrade N a) := by
  apply Subtype.ext
  change toLp 2 (wordTensor (M*N) d *ᵥ a.val.ofLp) =
    toLp 2 (wordTensor M d *ᵥ (wordTensor N d *ᵥ a.val.ofLp))
  rw [wordTensor_mul, mulVec_mulVec]
noncomputable def roleTensorGradeLinear (M : Matrix B A ℝ) (d : ℕ) :
    symmetricGrade (ι := A) d →ₗ[ℝ] symmetricGrade (ι := B) d where
  toFun := roleTensorGrade M
  map_add' a b := by
    apply Subtype.ext
    change toLp 2 (wordTensor M d *ᵥ (a.val.ofLp + b.val.ofLp)) =
      toLp 2 (wordTensor M d *ᵥ a.val.ofLp + wordTensor M d *ᵥ b.val.ofLp)
    rw [Matrix.mulVec_add]
  map_smul' c a := by
    apply Subtype.ext
    change toLp 2 (wordTensor M d *ᵥ (c • a.val.ofLp)) =
      toLp 2 (c • (wordTensor M d *ᵥ a.val.ofLp))
    rw [Matrix.mulVec_smul]
noncomputable def roleTensorGradeOperator (M : Matrix B A ℝ) (d : ℕ) :
    symmetricGrade (ι := A) d →L[ℝ] symmetricGrade (ι := B) d :=
  (roleTensorGradeLinear M d).mkContinuous (‖M‖^d) (norm_roleTensorGrade_le M)
theorem roleTensorGradeOperator_bound (M : Matrix B A ℝ) (d : ℕ) :
    ‖roleTensorGradeOperator M d‖ ≤ ‖M‖^d :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) (norm_roleTensorGrade_le M)
theorem roleTensorGradeOperator_mul (M : Matrix C B ℝ) (N : Matrix B A ℝ) (d : ℕ) :
    roleTensorGradeOperator (M*N) d =
      (roleTensorGradeOperator M d).comp (roleTensorGradeOperator N d) :=
  ContinuousLinearMap.ext (roleTensorGrade_mul M N)
theorem roleTensorGradeOperator_one (d : ℕ) :
    roleTensorGradeOperator (1 : Matrix A A ℝ) d = 1 :=
  ContinuousLinearMap.ext roleTensorGrade_identity
theorem roleTensorGradeOperator_pow (M : Matrix A A ℝ) (d k : ℕ) :
    roleTensorGradeOperator (M^k) d = (roleTensorGradeOperator M d)^k := by
  induction k with
  | zero => simpa only [pow_zero] using (roleTensorGradeOperator_one (A := A) d)
  | succ k ih =>
    rw [pow_succ,roleTensorGradeOperator_mul,ih,pow_succ]
    rfl
theorem roleTensorGradeOperator_adjoint (M : Matrix B A ℝ) (d : ℕ) :
    (roleTensorGradeOperator M d).adjoint = roleTensorGradeOperator Mᵀ d := by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).2
  intro y x
  exact (roleTensorGrade_adjoint M x y).symm
end Green17.SymmetricChaos
end
section
open Matrix
namespace Green17.PhaseHaar
open Green17.SymmetricChaos
variable {S : Type} [Fintype S] [DecidableEq S]
noncomputable def ternarySiteRotation (S : Type) [DecidableEq S] :
    Matrix (S × Fin 2) (S × Fin 2) ℝ := siteBlockLift ternaryRotation
theorem ternarySiteRotation_six : (ternarySiteRotation S)^6 = 1 := by
  unfold ternarySiteRotation
  rw [← siteBlockLift_pow, ternaryRotation_six, siteBlockLift_one]
theorem ternarySiteRotation_transpose_pow :
    (ternarySiteRotation S)ᵀ = (ternarySiteRotation S)^5 := by
  unfold ternarySiteRotation
  rw [siteBlockLift_transpose, ternaryRotation_transpose_eq_pow, siteBlockLift_pow]
theorem ternaryGradeRotation_six (d : ℕ) :
    (roleTensorGradeOperator (ternarySiteRotation S) d)^6 = 1 := by
  rw [← roleTensorGradeOperator_pow, ternarySiteRotation_six, roleTensorGradeOperator_one]
theorem ternarySiteRotation_isometry :
    (ternarySiteRotation S)ᵀ * ternarySiteRotation S = 1 := by
  unfold ternarySiteRotation
  erw [siteBlockLift_transpose,← siteBlockLift_mul,ternaryRotation_transpose_mul_self,siteBlockLift_one]
theorem ternaryGradeRotation_adjoint (d : ℕ) :
    (roleTensorGradeOperator (ternarySiteRotation S) d).adjoint =
      (roleTensorGradeOperator (ternarySiteRotation S) d)^5 := by
  rw [roleTensorGradeOperator_adjoint,ternarySiteRotation_transpose_pow,roleTensorGradeOperator_pow]
theorem ternaryRoleSite_wordGram (j l : Fin 3) (d : ℕ) :
    wordTensor ((ternaryRoleSite S j)ᵀ * ternaryRoleSite S l) d =
      if j=l then 1 else ((1/2 : ℝ)^d) •
        (if l=j+1 then wordTensor (ternarySiteRotation S) d
          else (wordTensor (ternarySiteRotation S) d)ᵀ) := by
  rw [ternaryRoleSite_gram]
  by_cases h : j=l
  · simp [h,wordTensor_one]
  by_cases g : l=j+1
  · simp [h,g,wordTensor_smul,ternarySiteRotation]
  · simp [h,g,wordTensor_smul,ternarySiteRotation]
end Green17.PhaseHaar
end
section
open Filter
open scoped InnerProductSpace
namespace Green17.HilbertUltra
variable (E : ℕ → Type) [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
variable (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
include hU
theorem limitOperator_identity
    (S : ∀ i, E i →L[ℝ] E i) (C : ℝ) (hS : ∀ i, ‖S i‖ ≤ C)
    (h : ∀ i x, S i x = x) :
    limitOperator E E U S C hS = 1 := by
  ext v
  obtain ⟨a,rfl⟩ := familyClass_surjective E U hU v
  rw [limitOperator_familyClass]
  change familyClass E U (mapFamily E E S C hS a) = familyClass E U a
  congr 1
  apply Subtype.ext
  exact funext fun i => h i (a.val i)
theorem limitOperator_mul
    (T S R : ∀ i, E i →L[ℝ] E i) (C D F : ℝ)
    (hT : ∀ i, ‖T i‖ ≤ C) (hS : ∀ i, ‖S i‖ ≤ D) (hR : ∀ i, ‖R i‖ ≤ F)
    (h : ∀ i x, R i x = T i (S i x)) :
    limitOperator E E U R F hR =
      limitOperator E E U T C hT * limitOperator E E U S D hS := by
  ext v
  obtain ⟨a,rfl⟩ := familyClass_surjective E U hU v
  change limitOperator E E U R F hR (familyClass E U a) =
    limitOperator E E U T C hT (limitOperator E E U S D hS (familyClass E U a))
  rw [limitOperator_familyClass,limitOperator_familyClass,limitOperator_familyClass]
  congr 1
  apply Subtype.ext
  exact funext fun i => h i (a.val i)
theorem limitOperator_pow_of_bound
    (T : ∀ i, E i →L[ℝ] E i) (C : ℝ) (hT : ∀ i, ‖T i‖ ≤ C)
    (D : ℕ → ℝ) (hPow : ∀ k i, ‖(T i)^k‖ ≤ D k) (k : ℕ) :
    (limitOperator E E U T C hT)^k =
      limitOperator E E U (fun i => (T i)^k) (D k) (hPow k) := by
  induction k with
  | zero =>
    rw [pow_zero]
    symm
    exact limitOperator_identity E U hU _ _ _ (fun i x => by simp)
  | succ k ih =>
    rw [pow_succ',ih]
    symm
    exact limitOperator_mul E U hU T (fun i => (T i)^k) _
      C (D k) (D (k+1)) hT (hPow k) (hPow (k+1)) (fun i x => by rw [pow_succ']; rfl)
omit hU
variable [∀ i, CompleteSpace (E i)]
theorem limitOperator_adjoint_of_pointwise
    (T S : ∀ i, E i →L[ℝ] E i) (C D : ℝ)
    (hT : ∀ i, ‖T i‖ ≤ C) (hS : ∀ i, ‖S i‖ ≤ D)
    (h : ∀ i, (T i).adjoint = S i) :
    (limitOperator E E U T C hT).adjoint = limitOperator E E U S D hS := by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).2
  intro y x
  calc
    _ = ⟪x,limitOperator E E U S D hS y⟫_ℝ := real_inner_comm _ _
    _ = ⟪limitOperator E E U T C hT x,y⟫_ℝ :=
      (limitOperator_adjoint_pair E E U T S C D hT hS
        (fun i a b => by rw [← h i]; exact ((T i).adjoint_inner_right a b).symm) x y).symm
    _ = ⟪y,limitOperator E E U T C hT x⟫_ℝ := real_inner_comm y (limitOperator E E U T C hT x)
end Green17.HilbertUltra
end
section
open scoped InnerProductSpace
namespace Green17
namespace ReducingPrefix
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
section Adjoint
variable [CompleteSpace H]
theorem orthogonal_invariant_of_adjoint (M : Submodule ℝ H) (T : H →L[ℝ] H)
    (hT : ∀ x ∈ M, T.adjoint x ∈ M) (y : H) (hy : y ∈ Mᗮ) :
    T y ∈ Mᗮ := by
  apply (M.mem_orthogonal (T y)).mpr
  intro x hx
  rw [← T.adjoint_inner_left]
  exact (M.mem_orthogonal y).mp hy _ (hT x hx)
end Adjoint
end ReducingPrefix
end Green17
end
section
open Set
open scoped InnerProductSpace
namespace Green17.ReducingPrefix
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
noncomputable def sixOrbitPrefix (T : H →L[ℝ] H) (v : ℕ → H) (n : ℕ) :
    Submodule ℝ H :=
  Submodule.span ℝ (Set.range fun a : Fin n × Fin 6 => (T ^ a.2.val) (v a.1.val))
theorem sixOrbitPrefix_finite (T : H →L[ℝ] H) (v : ℕ → H) (n : ℕ) :
    FiniteDimensional ℝ (sixOrbitPrefix T v n) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
theorem sixOrbitPrefix_mem_base (T : H →L[ℝ] H) (v : ℕ → H) (n : ℕ)
    (i : Fin n) : v i.val ∈ sixOrbitPrefix T v n := by
  unfold sixOrbitPrefix
  apply Submodule.subset_span
  exact ⟨(i,0),by simp⟩
theorem sixOrbitPrefix_invariant (T : H →L[ℝ] H) (hT : T^6 = 1)
    (v : ℕ → H) (n : ℕ) (x : H) (hx : x ∈ sixOrbitPrefix T v n) :
    T x ∈ sixOrbitPrefix T v n := by
  unfold sixOrbitPrefix at hx ⊢
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨⟨i,k⟩,rfl⟩ := hz
    apply Submodule.subset_span
    have he : T ((T ^ k.val) (v i.val)) = (T^(k.val+1)) (v i.val) := by
      rw [pow_succ']
      rfl
    by_cases h : k.val+1 < 6
    · exact ⟨(i,⟨k.val+1,h⟩),he.symm⟩
    · have hk : k.val+1=6 := by omega
      refine ⟨(i,0),?_⟩
      rw [he,hk,hT]
      simp
  | zero => simpa only [map_zero] using (Submodule.zero_mem _)
  | add x y _ _ hx hy => simpa only [map_add] using Submodule.add_mem _ hx hy
  | smul a x _ hx => simpa only [map_smul] using Submodule.smul_mem _ a hx
theorem sixOrbitPrefix_pow_invariant (T : H →L[ℝ] H) (hT : T^6 = 1)
    (v : ℕ → H) (n k : ℕ) (x : H) (hx : x ∈ sixOrbitPrefix T v n) :
    (T^k) x ∈ sixOrbitPrefix T v n := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    rw [pow_succ']
    exact sixOrbitPrefix_invariant T hT v n _ ih
theorem sixOrbitPrefix_cross_zero (T : H →L[ℝ] H) (hT : T^6 = 1) (hAdj : T.adjoint = T^5)
    (v : ℕ → H) (n k : ℕ) (x y : H)
    (hx : x ∈ sixOrbitPrefix T v n) (hy : y ∈ (sixOrbitPrefix T v n)ᗮ) :
    ⟪x,(T^k) y⟫_ℝ = 0 ∧ ⟪y,(T^k) x⟫_ℝ = 0 := by
  let P := sixOrbitPrefix T v n
  have hadj (z : H) (hz : z ∈ P) : (T^k).adjoint z ∈ P := by
    rw [show (T^k).adjoint = (T.adjoint)^k by
      change star (T^k) = (star T)^k
      exact star_pow T k,
      hAdj, ← pow_mul]
    exact sixOrbitPrefix_pow_invariant T hT v n _ z hz
  exact ⟨(P.mem_orthogonal _).1 (orthogonal_invariant_of_adjoint P _ hadj y hy) x hx,
    (P.mem_orthogonal' _).1 hy _ (sixOrbitPrefix_pow_invariant T hT v n k x hx)⟩
end Green17.ReducingPrefix
end
section
open Filter Matrix
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator
namespace Green17.PhaseHaar
open Green17.SymmetricChaos Green17.HilbertUltra
variable (S : ℕ → Type) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
noncomputable abbrev ternaryRoleGrade (d : ℕ) (i : ℕ) : Type _ :=
  ↥(symmetricGrade (ι := S i × Fin 2) d)
noncomputable def ternaryRotationFamily (d : ℕ) (i : ℕ) :
    ternaryRoleGrade S d i →L[ℝ] ternaryRoleGrade S d i :=
  roleTensorGradeOperator (ternarySiteRotation (S i)) d
theorem ternaryRotationFamily_bound (d i : ℕ) : ‖ternaryRotationFamily S d i‖ ≤ 1 := by
  have hm : ‖ternarySiteRotation (S i)‖ ≤ 1 :=
    roleMatrix_opNorm_le_one _ (ternarySiteRotation_isometry (S := S i))
  exact (roleTensorGradeOperator_bound (ternarySiteRotation (S i)) d).trans
    (by simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) hm d)
theorem ternaryRotationFamily_pow_bound (d k i : ℕ) : ‖(ternaryRotationFamily S d i)^k‖ ≤ 1 := by
  cases k with
  | zero =>
    rw [pow_zero]
    exact ContinuousLinearMap.norm_id_le
  | succ k =>
    refine (norm_pow_le' (ternaryRotationFamily S d i) (Nat.succ_pos k)).trans ?_
    simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg (ternaryRotationFamily S d i)) (ternaryRotationFamily_bound S d i) (k+1)
noncomputable def ternaryLimitRotation (U : Ultrafilter ℕ) (d : ℕ) :
    GradeLimit (fun i => S i × Fin 2) U d →L[ℝ] GradeLimit (fun i => S i × Fin 2) U d :=
  limitOperator (ternaryRoleGrade S d) (ternaryRoleGrade S d) U (ternaryRotationFamily S d) 1
    (ternaryRotationFamily_bound S d)
theorem ternaryLimitRotation_pow (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop) (d k : ℕ) :
    (ternaryLimitRotation S U d)^k =
      limitOperator (ternaryRoleGrade S d) (ternaryRoleGrade S d) U
        (fun i => (ternaryRotationFamily S d i)^k) 1 (ternaryRotationFamily_pow_bound S d k) :=
  limitOperator_pow_of_bound _ U hU _ _ _ (fun _ => 1) (ternaryRotationFamily_pow_bound S d) k
theorem ternaryLimitRotation_six (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop) (d : ℕ) :
    (ternaryLimitRotation S U d)^6 = 1 := by
  rw [ternaryLimitRotation_pow S U hU]
  exact limitOperator_identity _ U hU _ _ _ (fun i a => by
    change (((roleTensorGradeOperator (ternarySiteRotation (S i)) d)^6) a) = a
    rw [ternaryGradeRotation_six]
    rfl)
theorem ternaryLimitRotation_adjoint (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop) (d : ℕ) :
    (ternaryLimitRotation S U d).adjoint = (ternaryLimitRotation S U d)^5 := by
  rw [ternaryLimitRotation_pow S U hU]
  exact limitOperator_adjoint_of_pointwise _ U _ _ _ _ _ _ (fun i => ternaryGradeRotation_adjoint (S := S i) d)
theorem ternaryLimitRotation_primitive (U : Ultrafilter ℕ) (d : ℕ)
    (a : GradeFamilies (fun i => S i × Fin 2) d)
    (ha : gradeClass _ U d a ∈ (HilbertUltra.decomposables (lowerGradeGenerators _ U d))ᗮ) :
    ternaryLimitRotation S U d (gradeClass _ U d a) ∈
      (HilbertUltra.decomposables (lowerGradeGenerators _ U d))ᗮ := by
  unfold ternaryLimitRotation
  rw [limitOperator_familyClass]
  exact roleTensorFamilies_primitive _ _ U (fun i => ternarySiteRotation (S i))
    zero_le_one (fun i => roleMatrix_opNorm_le_one _ (ternarySiteRotation_isometry (S := S i)))
    zero_le_one (fun i => roleMatrix_transpose_opNorm_le_one _ (ternarySiteRotation_isometry (S := S i))) a ha
end Green17.PhaseHaar
end
section
open Filter Matrix WithLp
open scoped Topology BigOperators InnerProductSpace Matrix.Norms.L2Operator
namespace Green17.SymmetricChaos
variable {I : Type} (ιs : I → Type) [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]
noncomputable def primitivePairCovariance (U : Ultrafilter I) {d e : ℕ}
    (A : GradeFamilies ιs d) (B : GradeFamilies ιs e) : ℝ :=
  if h : e=d then primitiveCovarianceLimit ιs U h A B else 0
theorem primitivePairCovariance_transport (U : Ultrafilter I) {d e d' e' : ℕ}
    (A : GradeFamilies ιs d) (B : GradeFamilies ιs e) (ha : d=d') (hb : e=e') :
    primitivePairCovariance ιs U (transportGradeFamilies ιs ha A) (transportGradeFamilies ιs hb B) =
      primitivePairCovariance ιs U A B := by subst d'; subst e'; rfl
variable (α β γ : I → Type)
  [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
  [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
  [∀ i, Fintype (γ i)] [∀ i, DecidableEq (γ i)]
end Green17.SymmetricChaos
end
section
open Filter Matrix WithLp
open scoped Topology InnerProductSpace BigOperators Matrix.Norms.L2Operator
namespace Green17.PhaseHaar
open Green17.SymmetricChaos Green17.HilbertUltra
def roleRotationPower (j l : Fin 3) : ℕ :=
  if j=l then 0 else if l=j+1 then 1 else 5
noncomputable def roleDamping (j l : Fin 3) (d : ℕ) : ℝ :=
  if j=l then 1 else (1/2)^d
variable {A : Type} [Fintype A] [DecidableEq A]
theorem ternaryRoleSite_wordGram_pow (j l : Fin 3) (d : ℕ) :
    wordTensor ((ternaryRoleSite A j)ᵀ * ternaryRoleSite A l) d =
      (roleDamping j l d) • wordTensor ((ternarySiteRotation A) ^ roleRotationPower j l) d := by
  rw [ternaryRoleSite_wordGram]
  by_cases h : j=l
  · simp [h,roleDamping,roleRotationPower,wordTensor_one]
  by_cases g : l=j+1
  · simp [h,g,roleDamping,roleRotationPower]
  · simp [h,g,roleDamping,roleRotationPower,wordTensor_transpose,ternarySiteRotation_transpose_pow]
theorem ternaryRoleSite_crossInner (j l : Fin 3) (d : ℕ)
    (a b : symmetricGrade (ι := A × Fin 2) d) :
    ⟪roleTensorGrade (ternaryRoleSite A j) a, roleTensorGrade (ternaryRoleSite A l) b⟫_ℝ =
      roleDamping j l d * ⟪a, (roleTensorGradeOperator (ternarySiteRotation A) d ^ roleRotationPower j l) b⟫_ℝ := by
  rw [roleTensorGrade_crossInner,ternaryRoleSite_wordGram_pow,
    Matrix.smul_mulVec,dotProduct_smul,← roleTensorGradeOperator_pow]
  congr 1
  change _ = inner ℝ a.val (toLp 2 (wordTensor ((ternarySiteRotation A)^roleRotationPower j l) d *ᵥ b.val.ofLp))
  simp only [PiLp.inner_apply,Real.inner_apply]
  rfl
variable (S : ℕ → Type) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
noncomputable def ternaryRoleImage (j : Fin 3) {d : ℕ} (a : GradeFamilies (fun i => S i × Fin 2) d) :
    GradeFamilies (fun i => S i × ternaryPhaseSupport) d :=
  roleTensorFamilies (fun i => S i × Fin 2) (fun i => S i × ternaryPhaseSupport)
    (fun i => ternaryRoleSite (S i) j) zero_le_one
    (fun i => roleMatrix_opNorm_le_one _ (ternaryRoleSite_isometry (S := S i) j)) a
theorem ternaryLimitRole_crossInner (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (j l : Fin 3) (d : ℕ) (a b : GradeFamilies (fun i => S i × Fin 2) d) :
    ⟪gradeClass _ U d (ternaryRoleImage S j a),gradeClass _ U d (ternaryRoleImage S l b)⟫_ℝ =
      roleDamping j l d *
        ⟪gradeClass _ U d a, (ternaryLimitRotation S U d ^ roleRotationPower j l) (gradeClass _ U d b)⟫_ℝ := by
  let E := ternaryRoleGrade S d
  let k := roleRotationPower j l
  let T (i : ℕ) := (ternaryRotationFamily S d i)^k
  let L := limitOperator E E U T 1 (ternaryRotationFamily_pow_bound S d k)
  have hL : (ternaryLimitRotation S U d)^k = L := ternaryLimitRotation_pow S U hU d k
  rw [show (ternaryLimitRotation S U d)^roleRotationPower j l = L from hL]
  have h1 := HilbertUltra.tendsto_inner_familyClass _ U (ternaryRoleImage S j a) (ternaryRoleImage S l b)
  have h2 := HilbertUltra.tendsto_inner_limitOperator E E U T 1
    (ternaryRotationFamily_pow_bound S d k) b a
  have hf (i : ℕ) : ⟪(ternaryRoleImage S j a).val i,(ternaryRoleImage S l b).val i⟫_ℝ =
      roleDamping j l d * ⟪T i (b.val i),a.val i⟫_ℝ := by
    exact (ternaryRoleSite_crossInner j l d (a.val i) (b.val i)).trans
      (congrArg (roleDamping j l d * ·) (real_inner_comm (T i (b.val i)) (a.val i)))
  simp_rw [hf] at h1
  exact (tendsto_nhds_unique h1 (h2.const_mul _)).trans
    (congrArg (roleDamping j l d * ·) (real_inner_comm (gradeClass _ U d a) (L (gradeClass _ U d b))))
end Green17.PhaseHaar
end
section
open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped ProbabilityTheory
namespace Green17.SymmetricChaos
abbrev HasGaussianCoordinateLaws (ν : ProbabilityMeasure (ℕ → ℝ)) (K : ℕ → ℕ → ℝ) :=
  ∀ (J : Type) [Fintype J] [DecidableEq J] (f : J → ℕ),
    ((ν : Measure (ℕ → ℝ)).map (fun x => toLp 2 (fun j => x (f j))) : Measure (EuclideanSpace ℝ J)) =
      multivariateGaussian 0 (Matrix.of (fun a b => K (f a) (f b)))
variable (ν : ProbabilityMeasure (ℕ → ℝ)) (K : ℕ → ℕ → ℝ)
    (hν : HasGaussianCoordinateLaws ν K)
include hν
theorem gaussianCoordinateLaws_isGaussianProcess {T : Type} (f : T → ℕ) :
    IsGaussianProcess (fun j (x : ℕ → ℝ) => x (f j)) (ν : Measure (ℕ → ℝ)) := by
  classical
  constructor
  intro s
  let g (x : ℕ → ℝ) : EuclideanSpace ℝ s := toLp 2 (fun j => x (f j.val))
  have hg : Continuous g := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => continuous_apply _)
  have hmap : (ν : Measure (ℕ → ℝ)).map g =
      multivariateGaussian 0 (Matrix.of (fun a b : s => K (f a.val) (f b.val))) :=
    hν s (fun j => f j.val)
  refine ⟨?_⟩
  change IsGaussian ((ν : Measure (ℕ → ℝ)).map ((EuclideanSpace.equiv s ℝ) ∘ g))
  rw [← Measure.map_map (by fun_prop) hg.measurable,hmap]
  infer_instance
theorem gaussianCoordinateLaws_covariance
    (hps : ∀ (f : Bool → ℕ), (Matrix.of (fun a b => K (f a) (f b))).PosSemidef)
    (a b : ℕ) :
    cov[fun x : ℕ → ℝ => x a, fun x : ℕ → ℝ => x b; (ν : Measure (ℕ → ℝ))] = K a b := by
  let f : Bool → ℕ := fun u => if u then b else a
  let g (x : ℕ → ℝ) : EuclideanSpace ℝ Bool := toLp 2 (fun j => x (f j))
  have hg : Continuous g := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => continuous_apply _)
  have hmap : (ν : Measure (ℕ → ℝ)).map g =
      multivariateGaussian 0 (Matrix.of (fun a b => K (f a) (f b))) := hν Bool f
  have hval := covariance_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ Bool)) (hps f) false true
  rw [← hmap, covariance_map] at hval
  · exact hval
  · exact (EuclideanSpace.proj false).continuous.aemeasurable.aestronglyMeasurable
  · exact (EuclideanSpace.proj true).continuous.aemeasurable.aestronglyMeasurable
  · exact hg.measurable.aemeasurable
end Green17.SymmetricChaos
end
section
open Filter MeasureTheory ProbabilityTheory Matrix
open scoped ProbabilityTheory
namespace Green17.SymmetricChaos
variable {I : Type} (ιs : I → Type) [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]
variable (U : Ultrafilter I) (D : ℕ → ℕ) (B : ∀ j, GradeFamilies ιs (D j))
variable (ν : ProbabilityMeasure (ℕ → ℝ)) (hν : AmbientMarginals ιs U D B ν)
include hν
theorem primitiveCoordinateLaws : HasGaussianCoordinateLaws ν (primitiveListCovariance ιs U D B) :=
  hν
end Green17.SymmetricChaos
end
section
open Filter MeasureTheory ProbabilityTheory
open scoped InnerProductSpace
namespace Green17.SymmetricChaos
variable {K : Type} [Encodable K]
variable (S : ℕ → Type) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable (U : Ultrafilter ℕ) (D : K → ℕ) (A : ∀ k, GradeFamilies S (D k))
noncomputable def dependentCatalogueDegrees (n : ℕ) : ℕ :=
  (Function.partialInv (Encodable.encode : K → ℕ) n).elim 1 D
noncomputable def dependentCatalogueLift (o : Option K) : GradeFamilies S (o.elim 1 D) :=
  match o with
  | none => 0
  | some k => A k
noncomputable def dependentCatalogueFamily (n : ℕ) :
    GradeFamilies S (dependentCatalogueDegrees D n) :=
  dependentCatalogueLift S D A (Function.partialInv (Encodable.encode : K → ℕ) n)
theorem dependentCatalogueDegrees_encode (k : K) :
    dependentCatalogueDegrees D (Encodable.encode k) = D k := by
  unfold dependentCatalogueDegrees
  rw [Function.partialInv_left Encodable.encode_injective]
  rfl
theorem dependentCatalogueFamily_encode (k : K) :
    transportGradeFamilies S (dependentCatalogueDegrees_encode D k)
      (dependentCatalogueFamily S D A (Encodable.encode k)) = A k := by
  have he (x y : Option K) (h : x=y) :
      transportGradeFamilies S (congrArg (fun o : Option K => o.elim 1 D) h)
        (dependentCatalogueLift S D A x) = dependentCatalogueLift S D A y := by subst y; rfl
  exact he _ _ (Function.partialInv_left Encodable.encode_injective k)
theorem dependentCatalogue_pos (hD : ∀ k, 0 < D k) (n : ℕ) :
    0 < dependentCatalogueDegrees D n := by
  unfold dependentCatalogueDegrees
  cases Function.partialInv (Encodable.encode : K → ℕ) n with
  | none => exact Nat.one_pos
  | some k => exact hD k
theorem dependentCatalogue_primitive
    (hA : ∀ k, gradeClass S U (D k) (A k) ∈ (HilbertUltra.decomposables (lowerGradeGenerators S U (D k)))ᗮ)
    (n : ℕ) :
    gradeClass S U (dependentCatalogueDegrees D n) (dependentCatalogueFamily S D A n) ∈
       (HilbertUltra.decomposables (lowerGradeGenerators S U (dependentCatalogueDegrees D n)))ᗮ := by
  unfold dependentCatalogueFamily dependentCatalogueDegrees
  cases Function.partialInv (Encodable.encode : K → ℕ) n with
  | none =>
    change HilbertUltra.familyClassLinear (fun i => symmetricGrade (ι := S i) 1) U 0 ∈ _
    rw [map_zero]
    exact Submodule.zero_mem _
  | some k => exact hA k
theorem dependentCatalogue_covariance_encode (k l : K) :
    primitiveListCovariance S U (dependentCatalogueDegrees D) (dependentCatalogueFamily S D A)
        (Encodable.encode k) (Encodable.encode l) = primitivePairCovariance S U (A k) (A l) := by
  let Q := dependentCatalogueFamily S D A
  change primitivePairCovariance S U (Q (Encodable.encode k)) (Q (Encodable.encode l)) = _
  exact (primitivePairCovariance_transport S U (Q (Encodable.encode k)) (Q (Encodable.encode l))
      (dependentCatalogueDegrees_encode D k) (dependentCatalogueDegrees_encode D l)).symm.trans (by
        rw [dependentCatalogueFamily_encode S D A k,dependentCatalogueFamily_encode S D A l])
include hwk in
theorem exists_dependentCatalogue_model (hD : ∀ k, 0 < D k)
    (hA : ∀ k, gradeClass S U (D k) (A k) ∈ (HilbertUltra.decomposables (lowerGradeGenerators S U (D k)))ᗮ) :
    ∃ ν : ProbabilityMeasure (ℕ → ℝ),
      Tendsto (countablePrimitiveProbability S (dependentCatalogueDegrees D)
        (dependentCatalogueFamily S D A)) (U : Filter ℕ) (nhds ν) ∧
      AmbientMarginals S U (dependentCatalogueDegrees D) (dependentCatalogueFamily S D A) ν :=
  exists_countable_primitive_model S U (dependentCatalogueDegrees D) (dependentCatalogue_pos D hD)
    (dependentCatalogueFamily S D A) (dependentCatalogue_primitive S U D A hA)
end Green17.SymmetricChaos
end
section
open Filter
open scoped InnerProductSpace
namespace Green17.PhaseHaar
open Green17.SymmetricChaos Green17.ReducingPrefix
variable (S : ℕ → Type) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
variable (d : ℕ) (v : ℕ → GradeLimit (fun i => S i × Fin 2) U d)
noncomputable abbrev ternaryRolePrefix (m : ℕ) :=
  sixOrbitPrefix (ternaryLimitRotation S U d) v m
include hU
theorem ternaryRolePrefix_crossCovariance_zero (m : ℕ) (j l : Fin 3)
    (a b : GradeFamilies (fun i => S i × Fin 2) d)
    (ha : gradeClass _ U d a ∈ ternaryRolePrefix S U d v m)
    (hb : gradeClass _ U d b ∈ (ternaryRolePrefix S U d v m)ᗮ) :
    primitivePairCovariance _ U (ternaryRoleImage S j a) (ternaryRoleImage S l b) = 0 ∧
    primitivePairCovariance _ U (ternaryRoleImage S j b) (ternaryRoleImage S l a) = 0 := by
  have h := sixOrbitPrefix_cross_zero
    (ternaryLimitRotation S U d) (ternaryLimitRotation_six S U hU d)
    (ternaryLimitRotation_adjoint S U hU d) v m (roleRotationPower j l) _ _ ha hb
  simp only [primitivePairCovariance,dif_pos rfl,primitiveCovarianceLimit]
  have eq1 : transportGradeFamilies (fun i => S i × ternaryPhaseSupport) (rfl : d=d)
      (ternaryRoleImage S l b) = ternaryRoleImage S l b := rfl
  have eq2 : transportGradeFamilies (fun i => S i × ternaryPhaseSupport) (rfl : d=d)
      (ternaryRoleImage S l a) = ternaryRoleImage S l a := rfl
  rw [eq1,eq2]
  change ((d.factorial : ℝ) *
    ⟪gradeClass _ U d (ternaryRoleImage S j a), gradeClass _ U d (ternaryRoleImage S l b)⟫_ℝ = 0) ∧
    ((d.factorial : ℝ) *
    ⟪gradeClass _ U d (ternaryRoleImage S j b), gradeClass _ U d (ternaryRoleImage S l a)⟫_ℝ = 0)
  rw [ternaryLimitRole_crossInner S U hU j l d a b,ternaryLimitRole_crossInner S U hU j l d b a,
    h.1,h.2]
  simp
end Green17.PhaseHaar
end
section
open Filter
open scoped InnerProductSpace
namespace Green17.PhaseHaar
open Green17.SymmetricChaos Green17.ReducingPrefix
variable (S : ℕ → Type) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop) (d : ℕ)
noncomputable abbrev rolePrimitiveSpace :=
  (HilbertUltra.decomposables (lowerGradeGenerators (fun i => S i × Fin 2) U d))ᗮ
include hU
theorem rolePrimitiveSpace_rotation (x : GradeLimit (fun i => S i × Fin 2) U d)
    (hx : x ∈ rolePrimitiveSpace S U d) :
    ternaryLimitRotation S U d x ∈ rolePrimitiveSpace S U d := by
  obtain ⟨a,rfl⟩ := HilbertUltra.familyClass_surjective (ternaryRoleGrade S d) U hU x
  exact ternaryLimitRotation_primitive S U d a hx
include hU
theorem rolePrimitiveSpace_rotation_pow (k : ℕ) (x : GradeLimit (fun i => S i × Fin 2) U d)
    (hx : x ∈ rolePrimitiveSpace S U d) :
    ((ternaryLimitRotation S U d)^k) x ∈ rolePrimitiveSpace S U d := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    rw [pow_succ']
    exact rolePrimitiveSpace_rotation S U hU d _ ih
theorem ternaryRolePrefix_le_primitive (v : ℕ → GradeLimit (fun i => S i × Fin 2) U d)
    (hv : ∀ n, v n ∈ rolePrimitiveSpace S U d) (m : ℕ) :
    ternaryRolePrefix S U d v m ≤ rolePrimitiveSpace S U d := by
  unfold ternaryRolePrefix sixOrbitPrefix
  apply Submodule.span_le.2
  rintro _ ⟨⟨i,k⟩,rfl⟩
  exact rolePrimitiveSpace_rotation_pow S U hU d k.val _ (hv i.val)
theorem exists_ternaryPrimitivePrefix_split (v : ℕ → GradeLimit (fun i => S i × Fin 2) U d)
    (hv : ∀ n, v n ∈ rolePrimitiveSpace S U d) (m : ℕ) (x : GradeLimit (fun i => S i × Fin 2) U d)
    (hx : x ∈ rolePrimitiveSpace S U d) :
    ∃ p ∈ ternaryRolePrefix S U d v m,
      ∃ t ∈ (ternaryRolePrefix S U d v m)ᗮ,
        p ∈ rolePrimitiveSpace S U d ∧ t ∈ rolePrimitiveSpace S U d ∧ x = p+t := by
  let P := ternaryRolePrefix S U d v m
  letI : FiniteDimensional ℝ P := sixOrbitPrefix_finite (ternaryLimitRotation S U d) v m
  obtain ⟨p,hp,t,ht,h⟩ := P.exists_add_mem_mem_orthogonal x
  have hp' := ternaryRolePrefix_le_primitive S U hU d v hv m hp
  refine ⟨p,hp,t,ht,hp',?_,h⟩
  have he : x-p=t := by rw [h]; abel
  rw [← he]
  exact Submodule.sub_mem _ hx hp'
end Green17.PhaseHaar
end
section
open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory
namespace Green17.SymmetricChaos
theorem gaussianCoordinateLaws_indep_prefix_tail
    (ν : ProbabilityMeasure (ℕ → ℝ)) (K : ℕ → ℕ → ℝ) (hν : HasGaussianCoordinateLaws ν K)
    (hps : ∀ (f : Bool → ℕ), (Matrix.of (fun a b => K (f a) (f b))).PosSemidef)
    {P T : Type} (pf : P → ℕ) (tail : T → ℕ)
    (hz : ∀ p t, K (pf p) (tail t) = 0) :
    IndepFun (fun (x : ℕ → ℝ) p => x (pf p)) (fun (x : ℕ → ℝ) t => x (tail t))
      (ν : Measure (ℕ → ℝ)) := by
  have h := gaussianCoordinateLaws_isGaussianProcess ν K hν (Sum.elim pf tail)
  have he : (fun j (x : ℕ → ℝ) => x (Sum.elim pf tail j)) =
      Sum.elim (fun p (x : ℕ → ℝ) => x (pf p)) (fun t (x : ℕ → ℝ) => x (tail t)) := by
    funext j x
    cases j <;> rfl
  rw [he] at h
  refine h.indepFun_of_covariance_eq_zero
    (fun p => (measurable_pi_apply (pf p)).aemeasurable)
    (fun t => (measurable_pi_apply (tail t)).aemeasurable) (fun p t => ?_)
  rw [gaussianCoordinateLaws_covariance ν K hν hps]
  exact hz p t
end Green17.SymmetricChaos
end
section
open Filter MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory InnerProductSpace Matrix.Norms.L2Operator
namespace Green17.PhaseHaar
open Green17.SymmetricChaos
variable (S : ℕ → Type) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
variable (d : ℕ)
theorem ternaryRoleImage_primitive (j : Fin 3)
    (A : GradeFamilies (fun i => S i × Fin 2) d)
    (h : gradeClass _ U d A ∈ rolePrimitiveSpace S U d) :
    gradeClass _ U d (ternaryRoleImage S j A) ∈
      (HilbertUltra.decomposables (lowerGradeGenerators _ U d))ᗮ := by
  exact roleTensorFamilies_primitive _ _ U (fun i => ternaryRoleSite (S i) j)
    zero_le_one (fun i => roleMatrix_opNorm_le_one _ (ternaryRoleSite_isometry (S := S i) j))
    zero_le_one (fun i => roleMatrix_transpose_opNorm_le_one _ (ternaryRoleSite_isometry (S := S i) j)) A h
end Green17.PhaseHaar
end
section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology InnerProductSpace ProbabilityTheory
namespace Green17.PhaseHaar
open Green17.SymmetricChaos
variable {K : Type} [Encodable K]
variable (S : ℕ → Type) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable (U : Ultrafilter ℕ) (D : K → ℕ)
variable (A : ∀ k, GradeFamilies (fun i => S i × Fin 2) (D k))
noncomputable def ternaryMixedRoleFamily (p : K × Fin 3) :
    GradeFamilies (fun i => S i × ternaryPhaseSupport) (D p.1) :=
  ternaryRoleImage S p.2 (A p.1)
noncomputable abbrev ternaryMixedRoleDegree :=
  dependentCatalogueDegrees (D ∘ (Prod.fst : K × Fin 3 → K))
noncomputable abbrev ternaryMixedRoleCatalogue :=
  dependentCatalogueFamily (fun i => S i × ternaryPhaseSupport) (D ∘ Prod.fst)
    (ternaryMixedRoleFamily S D A)
def ternaryMixedRoleLabel (k : K) (j : Fin 3) : ℕ :=
  Encodable.encode (k,j)
noncomputable abbrev TernaryMixedRoleMarginals (ν : ProbabilityMeasure (ℕ → ℝ)) : Prop :=
  AmbientMarginals (fun i => S i × ternaryPhaseSupport) U
    (ternaryMixedRoleDegree D) (ternaryMixedRoleCatalogue S D A) ν
include hwk in
theorem exists_ternaryMixedRole_model (hD : ∀ k, 0 < D k)
    (hA : ∀ k, gradeClass _ U (D k) (A k) ∈ rolePrimitiveSpace S U (D k)) :
    ∃ ν : ProbabilityMeasure (ℕ → ℝ),
      Tendsto (countablePrimitiveProbability (fun i => S i × ternaryPhaseSupport)
        (ternaryMixedRoleDegree D) (ternaryMixedRoleCatalogue S D A)) (U : Filter ℕ) (𝓝 ν) ∧
      TernaryMixedRoleMarginals S U D A ν :=
  exists_dependentCatalogue_model _ U _ _
    (fun p : K × Fin 3 => hD p.1)
    (fun p => ternaryRoleImage_primitive S U (D p.1) p.2 (A p.1) (hA p.1))
theorem ternaryMixedRole_covariance_label (a b : K) (j l : Fin 3) :
    primitiveListCovariance (fun i => S i × ternaryPhaseSupport) U
      (ternaryMixedRoleDegree D) (ternaryMixedRoleCatalogue S D A)
      (ternaryMixedRoleLabel a j) (ternaryMixedRoleLabel b l) =
      primitivePairCovariance _ U (ternaryRoleImage S j (A a)) (ternaryRoleImage S l (A b)) :=
  dependentCatalogue_covariance_encode _ U _ (ternaryMixedRoleFamily S D A) (a,j) (b,l)
end Green17.PhaseHaar
end
section
open Matrix
open scoped BigOperators MatrixOrder
namespace Green17.SymmetricChaos
variable {A B : Type} [Fintype A] [Fintype B]
def maskRows (p : A → Bool) (M : Matrix A B ℝ) : Matrix A B ℝ :=
  fun i j => if p i then M i j else 0
theorem gram_eq_mask_add_complement (p : A → Bool) (M : Matrix A B ℝ) :
    Mᵀ * M = (maskRows p M)ᵀ * maskRows p M +
      (maskRows (fun i => !p i) M)ᵀ * maskRows (fun i => !p i) M := by
  ext x y
  simp only [Matrix.add_apply,Matrix.mul_apply,Matrix.transpose_apply,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases h : p i <;> simp [maskRows,h]
theorem gram_sub_maskGram_posSemidef (p : A → Bool) (M : Matrix A B ℝ) :
    (Mᵀ * M - (maskRows p M)ᵀ * maskRows p M).PosSemidef := by
  rw [gram_eq_mask_add_complement p M,add_sub_cancel_left]
  let N := maskRows (fun i => !p i) M
  change (Nᵀ * N).PosSemidef
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.posSemidef_conjTranspose_mul_self N
end Green17.SymmetricChaos
end
section
open Matrix MeasureTheory
open scoped BigOperators
namespace Green17.PhaseHaar
open Green17.SymmetricChaos
def ternaryDiagonalRow (a : ternaryPhaseSupport) : Bool :=
  !(ternaryPhaseSupportEquiv.symm a).2
theorem ternaryDiagonal_mask_atom (j : Fin 3) (x : Fin 3) (b : Bool) (k : Fin 2) :
    maskRows ternaryDiagonalRow (ternaryRoleGaussianMatrix j) (ternaryPhaseSupportEquiv (x,b)) k =
      if b then 0 else Real.sqrt (1/6 : ℝ) * ternaryNoiseScore k.succ x := by
  have h : ternaryDiagonalRow (ternaryPhaseSupportEquiv (x,b)) = !b := by
    unfold ternaryDiagonalRow
    rw [Equiv.symm_apply_apply]
  unfold maskRows
  rw [h]
  cases b
  · simp only [Bool.not_false,ite_true,Bool.false_eq_true,ite_false,ternaryRoleGaussianMatrix]
    rw [ternaryPhaseProbability_atom]
    simp [ternaryPhaseSupportEquiv,ternaryRole]
  · simp
theorem ternaryDiagonal_mask_same (j l : Fin 3) :
    maskRows ternaryDiagonalRow (ternaryRoleGaussianMatrix j) =
      maskRows ternaryDiagonalRow (ternaryRoleGaussianMatrix l) := by
  ext a k
  obtain ⟨⟨x,b⟩,rfl⟩ := ternaryPhaseSupportEquiv.surjective a
  rw [ternaryDiagonal_mask_atom,ternaryDiagonal_mask_atom]
theorem ternaryDiagonal_mask_gram (j : Fin 3) :
    (maskRows ternaryDiagonalRow (ternaryRoleGaussianMatrix j))ᵀ *
      maskRows ternaryDiagonalRow (ternaryRoleGaussianMatrix j) =
      (1/2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  classical
  ext k m
  let P := maskRows ternaryDiagonalRow (ternaryRoleGaussianMatrix j)
  change (∑ a : ternaryPhaseSupport, P a k * P a m) = _
  have hp : (∑ a : ternaryPhaseSupport, P a k * P a m) =
      ∑ b : TernaryAtom, P (ternaryPhaseSupportEquiv b) k * P (ternaryPhaseSupportEquiv b) m :=
    Fintype.sum_equiv ternaryPhaseSupportEquiv.symm _ _ (fun a => by rw [Equiv.apply_symm_apply])
  rw [hp,Fintype.sum_prod_type]
  have hs : (Real.sqrt (1/6 : ℝ))^2 = 1/6 := Real.sq_sqrt (by norm_num)
  have he : (∑ x : Fin 3, ∑ b : Bool, P (ternaryPhaseSupportEquiv (x,b)) k *
      P (ternaryPhaseSupportEquiv (x,b)) m) =
        (1/2 : ℝ) * ∑ x, ternaryNoiseWeight x * (ternaryNoiseScore k.succ x * ternaryNoiseScore m.succ x) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    simp only [P,Fintype.sum_bool,ternaryDiagonal_mask_atom, if_true, Bool.false_eq_true,
      if_false,zero_mul,add_zero,zero_add,ternaryNoiseWeight]
    calc
      _ = (Real.sqrt (1/6 : ℝ))^2 * (ternaryNoiseScore k.succ x * ternaryNoiseScore m.succ x) := by ring
      _ = _ := by rw [hs]; ring
  rw [he,ternaryNoiseScore_orthogonal,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
  by_cases h : k=m
  · subst m; simp
  · have h' : k.succ ≠ m.succ := fun hh => h (Fin.succ_injective _ hh)
    simp [h,h']
end Green17.PhaseHaar
end
section
open Matrix
open scoped BigOperators
namespace Green17.PhaseHaar
open Green17.SymmetricChaos
variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
def wordMask {d : ℕ} (p : B → Bool) (u : Fin d → B) : Bool :=
  decide (∀ i, p (u i) = true)
theorem wordTensor_maskRows (M : Matrix B A ℝ) (p : B → Bool) (d : ℕ) :
    wordTensor (maskRows p M) d = maskRows (wordMask p) (wordTensor M d) := by
  classical
  ext u v
  by_cases h : ∀ i, p (u i) = true
  · simp [wordTensor,maskRows,wordMask,h]
  · push_neg at h
    obtain ⟨i,hi⟩ := h
    have hh : ¬ ∀ j, p (u j) = true := fun h => hi (h i)
    simp only [wordTensor,maskRows,wordMask,decide_eq_false hh,Bool.false_eq_true,ite_false]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
variable {S : Type} [Fintype S] [DecidableEq S]
theorem ternaryRoleSite_mask_diag (j : Fin 3) :
    maskRows (fun a : S × ternaryPhaseSupport => ternaryDiagonalRow a.2) (ternaryRoleSite S j) =
      siteBlockLift (maskRows ternaryDiagonalRow (ternaryRoleGaussianMatrix j)) := by
  ext a b
  by_cases h : a.1=b.1 <;> cases hp : ternaryDiagonalRow a.2 <;>
    simp [maskRows,ternaryRoleSite,siteBlockLift,h,hp]
theorem ternaryRoleSite_mask_same (j l : Fin 3) :
    maskRows (fun a : S × ternaryPhaseSupport => ternaryDiagonalRow a.2) (ternaryRoleSite S j) =
      maskRows (fun a : S × ternaryPhaseSupport => ternaryDiagonalRow a.2) (ternaryRoleSite S l) := by
  rw [ternaryRoleSite_mask_diag,ternaryRoleSite_mask_diag,ternaryDiagonal_mask_same]
theorem ternaryRoleSite_mask_gram (j : Fin 3) :
    let P := maskRows (fun a : S × ternaryPhaseSupport => ternaryDiagonalRow a.2) (ternaryRoleSite S j)
    Pᵀ * P = (1/2 : ℝ) • (1 : Matrix (S × Fin 2) (S × Fin 2) ℝ) := by
  dsimp only
  erw [ternaryRoleSite_mask_diag,siteBlockLift_transpose,← siteBlockLift_mul,
    ternaryDiagonal_mask_gram,siteBlockLift_smul,siteBlockLift_one]
noncomputable def ternaryDiagWord (S : Type) [Fintype S] [DecidableEq S]
    (j : Fin 3) (d : ℕ) :
    Matrix (Fin d → S × ternaryPhaseSupport) (Fin d → S × Fin 2) ℝ :=
  maskRows (wordMask (fun a : S × ternaryPhaseSupport => ternaryDiagonalRow a.2))
    (wordTensor (ternaryRoleSite S j) d)
theorem ternaryDiagWord_same (j l : Fin 3) (d : ℕ) :
    ternaryDiagWord S j d = ternaryDiagWord S l d := by
  unfold ternaryDiagWord
  rw [← wordTensor_maskRows,← wordTensor_maskRows,ternaryRoleSite_mask_same]
theorem ternaryDiagWord_gram (j : Fin 3) (d : ℕ) :
    (ternaryDiagWord S j d)ᵀ * ternaryDiagWord S j d =
      ((1/2 : ℝ)^d) • (1 : Matrix (Fin d → S × Fin 2) (Fin d → S × Fin 2) ℝ) := by
  unfold ternaryDiagWord
  rw [← wordTensor_maskRows,wordTensor_transpose,← wordTensor_mul,
    ternaryRoleSite_mask_gram,wordTensor_smul,wordTensor_one]
end Green17.PhaseHaar
end
section
open Matrix
open scoped BigOperators MatrixOrder
namespace Green17.PhaseHaar
open Green17.SymmetricChaos
variable {S J : Type} [Fintype S] [DecidableEq S] [Fintype J]
noncomputable def ternaryRoleColumns (d : ℕ) (r : J → Fin 3)
    (A : Matrix (Fin d → S × Fin 2) J ℝ) :
    Matrix (Fin d → S × ternaryPhaseSupport) J ℝ :=
  fun u j => (wordTensor (ternaryRoleSite S (r j)) d *ᵥ (fun a => A a j)) u
theorem ternaryRoleColumns_mask_eq (d : ℕ) (r : J → Fin 3)
    (A : Matrix (Fin d → S × Fin 2) J ℝ) :
    maskRows (wordMask (fun a : S × ternaryPhaseSupport => ternaryDiagonalRow a.2))
      (ternaryRoleColumns d r A) = (ternaryDiagWord S 0 d)*A := by
  classical
  ext u j
  let p := wordMask (d := d) (fun a : S × ternaryPhaseSupport => ternaryDiagonalRow a.2)
  have h : (ternaryDiagWord S (r j) d) = ternaryDiagWord S 0 d := ternaryDiagWord_same (r j) 0 d
  calc
    _ = ((ternaryDiagWord S (r j) d)*A) u j := by
      unfold ternaryRoleColumns ternaryDiagWord
      by_cases hu : p u
      · simp [Matrix.mul_apply,Matrix.mulVec,dotProduct,maskRows,p,hu]
      · simp [Matrix.mul_apply,maskRows,p,hu]
    _ = _ := by rw [h]
theorem ternaryRoleColumns_common_floor (d : ℕ) (r : J → Fin 3)
    (A : Matrix (Fin d → S × Fin 2) J ℝ) :
    ((ternaryRoleColumns d r A)ᵀ * ternaryRoleColumns d r A -
      ((1/2 : ℝ)^d) • (Aᵀ*A)).PosSemidef := by
  let p := wordMask (d := d) (fun a : S × ternaryPhaseSupport => ternaryDiagonalRow a.2)
  have hm := gram_sub_maskGram_posSemidef p (ternaryRoleColumns d r A)
  rw [ternaryRoleColumns_mask_eq] at hm
  have hg : ((ternaryDiagWord S 0 d)*A)ᵀ * ((ternaryDiagWord S 0 d)*A) =
      ((1/2 : ℝ)^d) • (Aᵀ*A) := by
    rw [Matrix.transpose_mul,Matrix.mul_assoc,←Matrix.mul_assoc (ternaryDiagWord S 0 d)ᵀ,
      ternaryDiagWord_gram,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul]
  rwa [hg] at hm
end Green17.PhaseHaar
end
section
open Matrix Filter
open scoped BigOperators Topology MatrixOrder
namespace Green17.SymmetricChaos
variable {I J : Type} [Fintype J]
theorem matrix_posSemidef_of_entry_tendsto {L : Filter I} [L.NeBot]
    (M : I → Matrix J J ℝ) (G : Matrix J J ℝ)
    (hM : ∀ᶠ i in L, (M i).PosSemidef)
    (h : ∀ a b, Tendsto (fun i => M i a b) L (𝓝 (G a b))) : G.PosSemidef := by
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  constructor
  · ext a b
    change star (G b a) = G a b
    rw [star_trivial]
    have he : (fun i => M i a b) =ᶠ[L] (fun i => M i b a) := by
      filter_upwards [hM] with i hi
      have hh := congrArg (fun A : Matrix J J ℝ => A a b) hi.isHermitian
      simpa only [Matrix.conjTranspose_apply,star_trivial] using hh.symm
    exact tendsto_nhds_unique (h b a) ((h a b).congr' he)
  · intro x
    have ha : Tendsto (fun i => ∑ a, ∑ b, x a * (M i a b * x b)) L
        (𝓝 (∑ a, ∑ b, x a * (G a b * x b))) :=
      tendsto_finsetSum _ (fun a _ => tendsto_finsetSum _ (fun b _ =>
        ((h a b).mul_const (x b)).const_mul (x a)))
    have hb : ∀ᶠ i in L, 0 ≤ ∑ a, ∑ b, x a * (M i a b * x b) := by
      filter_upwards [hM] with i hi
      simpa only [star_trivial,Matrix.mulVec,dotProduct,Finset.mul_sum] using
        (Matrix.posSemidef_iff_dotProduct_mulVec.mp hi).2 x
    simpa only [star_trivial,Matrix.mulVec,dotProduct,Finset.mul_sum] using ge_of_tendsto ha hb
end Green17.SymmetricChaos
end
section
open Matrix WithLp Filter
open scoped Topology BigOperators InnerProductSpace MatrixOrder
namespace Green17.PhaseHaar
open Green17.SymmetricChaos
variable (S : ℕ → Type) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable {J : Type} [Fintype J]
theorem ternaryLimitGram_common_floor (U : Ultrafilter ℕ) (d : ℕ)
    (r : J → Fin 3) (a : J → GradeFamilies (fun i => S i × Fin 2) d) :
    (Matrix.of (fun j k => ⟪gradeClass _ U d (ternaryRoleImage S (r j) (a j)),
                            gradeClass _ U d (ternaryRoleImage S (r k) (a k))⟫_ℝ) -
      ((1/2 : ℝ)^d) •
        (Matrix.of (fun j k => ⟪gradeClass _ U d (a j),gradeClass _ U d (a k)⟫_ℝ))).PosSemidef := by
  let A (i : ℕ) : Matrix (Fin d → S i × Fin 2) J ℝ :=
    fun x j => ((a j).val i).val.ofLp x
  let E (i : ℕ) := ternaryRoleColumns d r (A i)
  let M (i : ℕ) := (E i)ᵀ * E i - ((1/2 : ℝ)^d) • ((A i)ᵀ * A i)
  apply matrix_posSemidef_of_entry_tendsto (L := (U : Filter ℕ)) M _ (.of_forall fun i => ternaryRoleColumns_common_floor d r (A i))
  intro j k
  have h1 := HilbertUltra.tendsto_inner_familyClass _ U
    (ternaryRoleImage S (r j) (a j)) (ternaryRoleImage S (r k) (a k))
  have h2 := HilbertUltra.tendsto_inner_familyClass _ U (a j) (a k)
  have hE (i : ℕ) : ((E i)ᵀ * E i) j k =
      ⟪(ternaryRoleImage S (r j) (a j)).val i,(ternaryRoleImage S (r k) (a k)).val i⟫_ℝ := by
    change (∑ x, E i x j * E i x k) =
      inner ℝ ((ternaryRoleImage S (r j) (a j)).val i).val ((ternaryRoleImage S (r k) (a k)).val i).val
    rw [PiLp.inner_apply]
    simp only [Real.inner_apply]
    rfl
  have hA (i : ℕ) : ((A i)ᵀ * A i) j k = ⟪(a j).val i,(a k).val i⟫_ℝ := by
    change (∑ x, A i x j * A i x k) = inner ℝ ((a j).val i).val ((a k).val i).val
    rw [PiLp.inner_apply]
    simp only [Real.inner_apply,A]
  have hm (i : ℕ) : M i j k =
      ⟪(ternaryRoleImage S (r j) (a j)).val i,(ternaryRoleImage S (r k) (a k)).val i⟫_ℝ -
        ((1/2 : ℝ)^d) * ⟪(a j).val i,(a k).val i⟫_ℝ := by
    change ((E i)ᵀ * E i) j k - ((1/2 : ℝ)^d) * ((A i)ᵀ * A i) j k = _
    rw [hE,hA]
  simp only [hm]
  exact h1.sub (h2.const_mul _)
end Green17.PhaseHaar
end
section
open Filter Matrix
open scoped BigOperators MatrixOrder InnerProductSpace
namespace Green17.PhaseHaar
open Green17.SymmetricChaos
variable (S : ℕ → Type) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable {J : Type} [Fintype J] [DecidableEq J]
theorem primitivePairCovariance_same_grade {I : Type} (ιs : I → Type)
    [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]
    (U : Ultrafilter I) (d : ℕ) (a b : GradeFamilies ιs d) :
    primitivePairCovariance ιs U a b =
      (d.factorial : ℝ) * ⟪gradeClass _ U d a,gradeClass _ U d b⟫_ℝ := by
  simp only [primitivePairCovariance,dif_pos rfl,primitiveCovarianceLimit]
  rfl
theorem ternaryPrimitiveCovariance_common_floor (U : Ultrafilter ℕ) (d : ℕ)
    (r : J → Fin 3) (a : J → GradeFamilies (fun i => S i × Fin 2) d)
    (c : ℝ) (hc : c ≤ (1/2 : ℝ)^d) :
    (Matrix.of (fun j k => primitivePairCovariance _ U
      (ternaryRoleImage S (r j) (a j)) (ternaryRoleImage S (r k) (a k))) -
      c • Matrix.of (fun j k => primitivePairCovariance _ U (a j) (a k))).PosSemidef := by
  let G := Matrix.of (fun j k => primitivePairCovariance _ U
    (ternaryRoleImage S (r j) (a j)) (ternaryRoleImage S (r k) (a k)))
  let Q := Matrix.of (fun j k => primitivePairCovariance _ U (a j) (a k))
  let t := (1/2 : ℝ)^d
  have h1 : (G - t • Q).PosSemidef := by
    convert (ternaryLimitGram_common_floor S U d r a).smul
      (show 0 ≤ (d.factorial : ℝ) by positivity) using 1
    ext j k
    simp only [G,Q,t,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.of_apply,
      primitivePairCovariance_same_grade]
    ring
  have hQ : Q.PosSemidef :=
    primitive_covariance_posSemidef (fun i => S i × Fin 2) U (fun _ : J => d) a
  have h2 := hQ.smul (sub_nonneg.mpr hc : 0 ≤ t-c)
  have he : G - t • Q + (t-c) • Q = G-c • Q := by ext; simp; ring
  exact he ▸ h1.add h2
end Green17.PhaseHaar
end
section
open MeasureTheory ProbabilityTheory Filter Matrix WithLp
open scoped Topology Matrix.Norms.L2Operator
namespace Green17.PhaseHaar
open Green17.SymmetricChaos HermiteProduct
variable (N : ℕ → ℕ) (hN : ∀ i, 0 < N i) (U : Ultrafilter ℕ)
abbrev FullRoleSpace (i : ℕ) := Fin (N i) × Fin 2
end Green17.PhaseHaar
end
section
open MeasureTheory ProbabilityTheory WithLp
namespace Green17.SymmetricChaos
def coordinateRelabel (f : ℕ → ℕ) (x : ℕ → ℝ) : ℕ → ℝ :=
  fun n => x (f n)
theorem measurable_coordinateRelabel (f : ℕ → ℕ) : Measurable (coordinateRelabel f) :=
  measurable_pi_iff.mpr (fun n => measurable_pi_apply (f n))
theorem gaussianCoordinateLaws_relabel (ν : ProbabilityMeasure (ℕ → ℝ)) (K : ℕ → ℕ → ℝ)
    (hν : HasGaussianCoordinateLaws ν K) (f : ℕ → ℕ) :
    HasGaussianCoordinateLaws (ν.map (measurable_coordinateRelabel f).aemeasurable) (fun a b => K (f a) (f b)) := by
  intro J _ _ g
  let G (x : ℕ → ℝ) : EuclideanSpace ℝ J := toLp 2 (fun j => x (g j))
  have hG : Measurable G := (PiLp.continuous_toLp 2 _).measurable.comp
    (measurable_pi_iff.mpr fun j => measurable_pi_apply (g j))
  change ((ν : Measure (ℕ → ℝ)).map (coordinateRelabel f)).map G = _
  rw [Measure.map_map hG (measurable_coordinateRelabel f)]
  exact hν J (f ∘ g)
theorem gaussianCoordinateLaws_unique (ν μ : ProbabilityMeasure (ℕ → ℝ)) (K : ℕ → ℕ → ℝ)
    (hν : HasGaussianCoordinateLaws ν K) (hμ : HasGaussianCoordinateLaws μ K) : ν = μ := by
  classical
  apply Subtype.ext
  change (ν : Measure (ℕ → ℝ)) = (μ : Measure (ℕ → ℝ))
  letI : IsProbabilityMeasure (ν : Measure (ℕ → ℝ)) := ν.property
  letI : IsProbabilityMeasure (μ : Measure (ℕ → ℝ)) := μ.property
  refine ext_of_generate_finite (measurableCylinders (fun _ : ℕ => ℝ))
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders ?_ (by simp)
  intro s hs
  obtain ⟨J,A,hA,rfl⟩ := (mem_measurableCylinders s).mp hs
  let g (x : ℕ → ℝ) : EuclideanSpace ℝ J := toLp 2 (fun j => x j.val)
  have hg : Measurable g := (PiLp.continuous_toLp 2 _).measurable.comp
    (measurable_pi_iff.mpr fun j => measurable_pi_apply j.val)
  let e := MeasurableEquiv.toLp 2 (J → ℝ)
  have hpre : cylinder J A = g ⁻¹' (e.symm ⁻¹' A) := by ext x; rfl
  have heq : (ν : Measure (ℕ → ℝ)).map g = (μ : Measure (ℕ → ℝ)).map g :=
    (hν J Subtype.val).trans (hμ J Subtype.val).symm
  rw [hpre,← Measure.map_apply hg (e.symm.measurable hA),heq,
    Measure.map_apply hg (e.symm.measurable hA)]
end Green17.SymmetricChaos
end
section
open MeasureTheory Filter Matrix WithLp
namespace Green17.SymmetricChaos
variable {I : Type} (S : I → Type) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable (U : Ultrafilter I)
variable (D E : ℕ → ℕ)
variable (A : ∀ n, GradeFamilies S (D n)) (B : ∀ n, GradeFamilies S (E n))
variable (f : ℕ → ℕ)
theorem ambientMarginals_coordinateRelabel
    (ν : ProbabilityMeasure (ℕ → ℝ)) (hν : AmbientMarginals S U E B ν)
    (hC : ∀ a b, primitiveListCovariance S U E B (f a) (f b) =
      primitiveListCovariance S U D A a b) :
    AmbientMarginals S U D A ((ν.map (measurable_coordinateRelabel f).aemeasurable)) := by
  have H := gaussianCoordinateLaws_relabel ν (primitiveListCovariance S U E B)
    (primitiveCoordinateLaws S U E B ν hν) f
  have hK : (fun a b => primitiveListCovariance S U E B (f a) (f b)) =
      primitiveListCovariance S U D A := funext fun a => funext (hC a)
  rw [hK] at H
  intro J _ _ g
  exact H J g
theorem primitiveListCovariance_coordinateRelabel
    (hD : ∀ n, E (f n) = D n)
    (hA : ∀ n, transportGradeFamilies S (hD n) (B (f n)) = A n)
    (a b : ℕ) :
    primitiveListCovariance S U E B (f a) (f b) =
      primitiveListCovariance S U D A a b := by
  change primitivePairCovariance S U (B (f a)) (B (f b)) =
    primitivePairCovariance S U (A a) (A b)
  rw [← primitivePairCovariance_transport S U _ _ (hD a) (hD b),hA,hA]
end Green17.SymmetricChaos
end
section
open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped BigOperators ProbabilityTheory RealInnerProductSpace
namespace Green17.SymmetricChaos
variable {J : Type} [Fintype J] [DecidableEq J]
theorem multivariateGaussian_zero_linear_relation (S : Matrix J J ℝ) (hS : S.PosSemidef)
    (t : EuclideanSpace ℝ J) (hz : t.ofLp ⬝ᵥ (S *ᵥ t.ofLp) = 0) :
    ∀ᵐ z ∂multivariateGaussian 0 S, inner ℝ t z = 0 := by
  let P := multivariateGaussian (0 : EuclideanSpace ℝ J) S
  let L : EuclideanSpace ℝ J →L[ℝ] ℝ := innerSL ℝ t
  have hLp : MemLp L 2 P := L.comp_memLp' (IsGaussian.memLp_two_id (μ := P))
  have hvar : Var[L; P] = 0 := by
    change Var[fun u => inner ℝ t u; P] = 0
    rw [← covarianceBilin_self IsGaussian.memLp_two_id, covarianceBilin_multivariateGaussian hS]
    exact hz
  have hm : ∫ z, L z ∂P = 0 := by
    rw [ContinuousLinearMap.integral_comp_id_comm IsGaussian.integrable_id,
      integral_id_multivariateGaussian, map_zero]
  have ha := ae_eq_integral_of_variance_eq_zero hLp hvar
  change (∀ᵐ z ∂P, L z = ∫ z, L z ∂P) at ha
  rw [hm] at ha
  simpa only [L,innerSL_apply_apply] using ha
theorem gaussianCoordinateLaws_linear_relation
    (ν : ProbabilityMeasure (ℕ → ℝ)) (K : ℕ → ℕ → ℝ) (hν : HasGaussianCoordinateLaws ν K)
    (f : J → ℕ) (t : J → ℝ)
    (hS : (Matrix.of fun a b => K (f a) (f b)).PosSemidef)
    (hz : t ⬝ᵥ ((Matrix.of fun a b => K (f a) (f b)) *ᵥ t) = 0) :
    ∀ᵐ x ∂(ν : Measure (ℕ → ℝ)), ∑ j, t j * x (f j) = 0 := by
  let g (x : ℕ → ℝ) : EuclideanSpace ℝ J := toLp 2 (fun j => x (f j))
  have hg : Continuous g := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => continuous_apply _)
  have h := multivariateGaussian_zero_linear_relation _ hS (toLp 2 t) hz
  have hmap : (ν : Measure (ℕ → ℝ)).map g =
      multivariateGaussian 0 (Matrix.of fun a b => K (f a) (f b)) := hν J f
  rw [← hmap] at h
  have h' := ae_of_ae_map hg.measurable.aemeasurable h
  filter_upwards [h'] with x hx
  simpa [PiLp.inner_apply,Real.inner_apply,g,mul_comm] using hx
end Green17.SymmetricChaos
end
section
open MeasureTheory Filter ProbabilityTheory
open scoped InnerProductSpace
namespace Green17.PhaseHaar
open Green17.SymmetricChaos
variable (S : ℕ → Type) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
include hU
theorem ternaryRoleImage_sameCovariance {d e : ℕ} (j : Fin 3)
    (a : GradeFamilies (fun i => S i × Fin 2) d) (b : GradeFamilies (fun i => S i × Fin 2) e) :
    primitivePairCovariance _ U (ternaryRoleImage S j a) (ternaryRoleImage S j b) =
      primitivePairCovariance _ U a b := by
  by_cases h : e=d
  · subst e
    rw [primitivePairCovariance_same_grade, primitivePairCovariance_same_grade,
      ternaryLimitRole_crossInner S U hU]
    simp [roleDamping,roleRotationPower]
  · simp only [primitivePairCovariance,dif_neg h]
variable {K : Type} [Encodable K] (D : K → ℕ)
  (A : ∀ k, GradeFamilies (fun i => S i × Fin 2) (D k))
theorem ternaryMixedRole_sameRoleCovariance (k l : K) (j : Fin 3) :
    primitiveListCovariance (fun i => S i × ternaryPhaseSupport) U
      (ternaryMixedRoleDegree D) (ternaryMixedRoleCatalogue S D A)
      (ternaryMixedRoleLabel k j) (ternaryMixedRoleLabel l j) =
      primitivePairCovariance _ U (A k) (A l) := by
  rw [ternaryMixedRole_covariance_label S U D A,ternaryRoleImage_sameCovariance S U hU]
end Green17.PhaseHaar
end
section
open Filter MeasureTheory
namespace Green17.SymmetricChaos
variable {J K : Type} [Encodable J] [Encodable K]
variable (S : ℕ → Type) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] (U : Ultrafilter ℕ)
variable (D : J → ℕ) (E : K → ℕ)
variable (A : ∀ j, GradeFamilies S (D j)) (B : ∀ k, GradeFamilies S (E k))
noncomputable def encodedCatalogueSubset (f : J → K) (z : K) (n : ℕ) : ℕ :=
  Encodable.encode ((Function.partialInv (Encodable.encode : J → ℕ) n).elim z f)
theorem encodedCatalogueSubset_encode (f : J → K) (z : K) (j : J) :
    encodedCatalogueSubset f z (Encodable.encode j) = Encodable.encode (f j) := by
  unfold encodedCatalogueSubset
  rw [Function.partialInv_left Encodable.encode_injective]
  rfl
theorem ambientMarginals_encodedSubset (f : J → K) (z : K)
    (hd : ∀ j, E (f j) = D j)
    (hb : ∀ j, transportGradeFamilies S (hd j) (B (f j)) = A j)
    (hz : E z = 1) (hBz : transportGradeFamilies S hz (B z) = 0)
    (ν : ProbabilityMeasure (ℕ → ℝ))
    (hν : AmbientMarginals S U (dependentCatalogueDegrees E) (dependentCatalogueFamily S E B) ν) :
    AmbientMarginals S U (dependentCatalogueDegrees D) (dependentCatalogueFamily S D A)
      (ν.map (measurable_coordinateRelabel (encodedCatalogueSubset f z)).aemeasurable) := by
  let q := encodedCatalogueSubset f z
  let label (p : Option J) : K := p.elim z f
  have hd' (p : Option J) : E (label p) = p.elim 1 D := by
    cases p with
    | none => exact hz
    | some j => exact hd j
  have hb' (p : Option J) :
      transportGradeFamilies S (hd' p) (B (label p)) = dependentCatalogueLift S D A p := by
    cases p with
    | none => exact hBz
    | some j => exact hb j
  have d' (n : ℕ) : dependentCatalogueDegrees E (q n) = dependentCatalogueDegrees D n :=
    (dependentCatalogueDegrees_encode E (label _)).trans (hd' _)
  have ht (n : ℕ) : transportGradeFamilies S (d' n) (dependentCatalogueFamily S E B (q n)) =
      dependentCatalogueFamily S D A n := by
    let p := Function.partialInv (Encodable.encode : J → ℕ) n
    let l := label p
    let α := dependentCatalogueDegrees_encode E l
    let β := hd' p
    have hs {d e w : ℕ} (h : d = e) (h' : e = w) (u : GradeFamilies S d) :
        transportGradeFamilies S (h.trans h') u =
        transportGradeFamilies S h' (transportGradeFamilies S h u) := by subst e w; rfl
    change transportGradeFamilies S (α.trans β) (dependentCatalogueFamily S E B (Encodable.encode l)) =
      dependentCatalogueLift S D A p
    rw [hs α β]
    rw [show transportGradeFamilies S α (dependentCatalogueFamily S E B (Encodable.encode l)) = B l from
      dependentCatalogueFamily_encode S E B l]
    exact hb' p
  apply ambientMarginals_coordinateRelabel S U _ _ _ _ q ν hν
  exact primitiveListCovariance_coordinateRelabel S U _ _ _ _ q d' ht
end Green17.SymmetricChaos
end
section
open MeasureTheory ProbabilityTheory Filter Matrix
namespace Green17.PhaseHaar
open Green17.SymmetricChaos
variable {J K : Type} [Encodable J] [Encodable K]
variable (S : ℕ → Type) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
variable (s : J → ∀ i, S i) (D : K → ℕ)
variable (A : ∀ k, GradeFamilies (fun i => S i × Fin 2) (D k))
abbrev PhysicalResidualLabel (J K : Type) := (J × Fin 2) ⊕ (K ⊕ K)
end Green17.PhaseHaar
end
section
open Filter MeasureTheory ProbabilityTheory Matrix
namespace Green17.PhaseHaar
open Green17.SymmetricChaos
abbrev ComplementResidualIndex := (ℕ × ℕ) ⊕ Unit
variable (N : ℕ → ℕ) (hN : ∀ i, 0 < N i)
variable (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
variable (d : ℕ → ℕ → ℕ) (A : ∀ m k, GradeFamilies (FullRoleSpace N) (d m k))
end Green17.PhaseHaar
end
section
open MeasureTheory Filter Matrix
open scoped InnerProductSpace Topology
namespace Green17.PhaseHaar
open Green17.SymmetricChaos
abbrev GlobalResidualLabel := PhysicalResidualLabel ℕ ComplementResidualIndex
variable (N : ℕ → ℕ) (hN : ∀ i, 0 < N i) (U : Ultrafilter ℕ)
variable (hU : (U : Filter ℕ) ≤ atTop)
variable (d : ℕ → ℕ → ℕ) (A : ∀ m k, GradeFamilies (FullRoleSpace N) (d m k))
end Green17.PhaseHaar
end
section
open MeasureTheory ProbabilityTheory Filter WithLp Matrix
namespace Green17.PhaseHaar
open Green17.SymmetricChaos
variable (N : ℕ → ℕ) (hN : ∀ i, 0 < N i) (U : Ultrafilter ℕ)
variable (hU : (U : Filter ℕ) ≤ atTop)
variable (d : ℕ → ℕ → ℕ) (A : ∀ m k, GradeFamilies (FullRoleSpace N) (d m k))
def residualKeyAt (n : ℕ) : ComplementResidualIndex :=
  (Encodable.decode (α := ComplementResidualIndex) n).getD (.inr ())
def residualRoleRead (j : Fin 3) : (ℕ → ℝ) → ℕ → ℝ :=
  coordinateRelabel (fun n => ternaryMixedRoleLabel (Sum.inr (Sum.inr (residualKeyAt n)) : GlobalResidualLabel) j)
end Green17.PhaseHaar
end
section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace Green17
namespace PrefixHitting
theorem measureReal_three_accepts_pos {Ω : Type} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsFiniteMeasure ν] (B D₀ D₁ D₂ : Set Ω)
    (hB : 0 < ν.real B)
    (h₀ : ν.real (B \ D₀) ≤ ν.real B / 4)
    (h₁ : ν.real (B \ D₁) ≤ ν.real B / 4)
    (h₂ : ν.real (B \ D₂) ≤ ν.real B / 4) :
    0 < ν.real (D₀ ∩ D₁ ∩ D₂) := by
  let A := D₀ ∩ D₁ ∩ D₂
  let C := (B \ D₀) ∪ (B \ D₁) ∪ (B \ D₂)
  have hsub : B ⊆ A ∪ C := by
    intro x hx
    by_cases h0 : x ∈ D₀
    · by_cases h1 : x ∈ D₁
      · by_cases h2 : x ∈ D₂
        · exact Or.inl ⟨⟨h0,h1⟩,h2⟩
        · exact Or.inr (Or.inr ⟨hx,h2⟩)
      · exact Or.inr (Or.inl (Or.inr ⟨hx,h1⟩))
    · exact Or.inr (Or.inl (Or.inl ⟨hx,h0⟩))
  have hu := (measureReal_mono (μ := ν) hsub (measure_ne_top ν _)).trans (measureReal_union_le (μ := ν) A C)
  have hc := (measureReal_union_le (μ := ν) ((B \ D₀) ∪ (B \ D₁)) (B \ D₂)).trans
    (add_le_add_left (measureReal_union_le (μ := ν) (B \ D₀) (B \ D₁)) _)
  change 0 < ν.real A
  change ν.real C ≤ _ at hc
  linarith
theorem exists_positive_good_prefix {A : Type} [m : MeasurableSpace A]
    (μ : Measure A) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m) (hℱ : (⨆ n, ℱ n) = m)
    (D : Set A) (hD : MeasurableSet D) (hpos : 0 < μ D) :
    ∃ n, 0 < μ {x | (μ[Dᶜ.indicator (fun _ => (1:ℝ)) | ℱ n]) x ≤ 1/4} := by
  let f := Dᶜ.indicator (fun _ : A => (1:ℝ))
  have hfi : Integrable f μ := (integrable_const _).indicator hD.compl
  have hfm : StronglyMeasurable[⨆ n, ℱ n] f := by
    rw [hℱ]
    exact stronglyMeasurable_const.indicator hD.compl
  have hlim := hfi.tendsto_ae_condExp hfm
  let G (n : ℕ) : Set A := {x | (μ[f | ℱ n]) x ≤ 1/4}
  have hev : ∀ᵐ x ∂μ, x ∈ D → x ∈ ⋃ n, G n := by
    filter_upwards [hlim] with x h
    intro hx
    have hfx : f x = 0 := Set.indicator_of_notMem (by simpa using hx) _
    rw [hfx] at h
    have ht : ∀ᶠ n in atTop, (μ[f | ℱ n]) x < 1/4 :=
      h.eventually (gt_mem_nhds (by norm_num))
    obtain ⟨n,hn⟩ := ht.exists
    exact mem_iUnion.mpr ⟨n,hn.le⟩
  have H := measure_mono_ae hev
  exact exists_measure_pos_of_not_measure_iUnion_null (hpos.trans_le H).ne'
theorem sameSetHit_of_prefix_conditionals
    {A Ω : Type} [mA : MeasurableSpace A] [mΩ : MeasurableSpace Ω]
    (μ : Measure A) [IsProbabilityMeasure μ] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (F : Filtration ℕ mA) (J : Filtration ℕ mΩ) (hF : (⨆ n, F n) = mA)
    (X : Fin 3 → Ω → A)
    (hXm : ∀ j, Measurable (X j))
    (hPrefixM : ∀ n j, @Measurable Ω A (J n) (F n) (X j))
    (hPrefixHit : ∀ n B, MeasurableSet[F n] B → 0 < μ B →
      0 < ν (X 0 ⁻¹' B ∩ X 1 ⁻¹' B ∩ X 2 ⁻¹' B))
    (D : Set A) (hD : MeasurableSet D) (hDpos : 0 < μ D)
    (hCond : ∀ n j,
      (ν[(X j ⁻¹' Dᶜ).indicator (fun _ => (1:ℝ)) | J n]) =ᵐ[ν]
        fun x => (μ[Dᶜ.indicator (fun _ => (1:ℝ)) | F n]) (X j x)) :
    0 < ν (X 0 ⁻¹' D ∩ X 1 ⁻¹' D ∩ X 2 ⁻¹' D) := by
  obtain ⟨n,hn⟩ := exists_positive_good_prefix μ F hF D hD hDpos
  let f := Dᶜ.indicator (fun _ : A => (1:ℝ))
  let S : Set A := {x | (μ[f | F n]) x ≤ 1/4}
  have hS : MeasurableSet[F n] S := by
    have hm : @Measurable A ℝ (F n) _ (μ[f | F n]) := stronglyMeasurable_condExp.measurable
    exact hm measurableSet_Iic
  let B := X 0 ⁻¹' S ∩ X 1 ⁻¹' S ∩ X 2 ⁻¹' S
  have hB : MeasurableSet[J n] B :=
    ((hPrefixM n 0 hS).inter (hPrefixM n 1 hS)).inter (hPrefixM n 2 hS)
  have hBp : 0 < ν.real B := ENNReal.toReal_pos (hPrefixHit n S hS hn).ne' (measure_ne_top ν B)
  have hfail (j : Fin 3) : ν.real (B \ (X j ⁻¹' D)) ≤ ν.real B/4 := by
    let U := X j ⁻¹' Dᶜ
    have hU : MeasurableSet U := hXm j hD.compl
    let b := U.indicator (fun _ : Ω => (1:ℝ))
    have hbi : Integrable b ν := (integrable_const _).indicator hU
    have hSimp : ∫ x in B, b x ∂ν = ν.real (B \ (X j ⁻¹' D)) := by
      rw [integral_indicator hU, setIntegral_const, smul_eq_mul, mul_one, measureReal_restrict_apply hU]
      congr 1
      ext x
      simp [U, and_comm]
    rw [← hSimp, ← setIntegral_condExp (J.le n) hbi hB]
    have hae : ∀ᵐ x ∂ν.restrict B, (ν[b | J n]) x ≤ (1/4 : ℝ) := by
      rw [ae_restrict_iff' (J.le n B hB)]
      filter_upwards [hCond n j] with x hx
      intro hxB
      rw [hx]
      have hxS : X j x ∈ S := by
        fin_cases j
        · exact hxB.1.1
        · exact hxB.1.2
        · exact hxB.2
      exact hxS
    have H := integral_mono_ae integrable_condExp.integrableOn (integrable_const _) hae
    rw [setIntegral_const, smul_eq_mul] at H
    exact H.trans_eq (by ring)
  have hp := measureReal_three_accepts_pos ν B (X 0 ⁻¹' D) (X 1 ⁻¹' D) (X 2 ⁻¹' D)
    hBp (hfail 0) (hfail 1) (hfail 2)
  exact ENNReal.toReal_pos_iff.mp hp |>.1
end PrefixHitting
end Green17
end
section
open MeasureTheory ProbabilityTheory Set
namespace Green17.PrefixHitting
theorem condExp_jointHead_eq_integral_tail {Ω H T : Type}
    [MeasurableSpace Ω] [MeasurableSpace H] [MeasurableSpace T]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → H) (Y : Ω → T) (hx : Measurable X) (hy : Measurable Y)
    (hind : IndepFun X Y μ)
    (g : H × T → ℝ) (hg : StronglyMeasurable g)
    (hgi : Integrable (fun ω => g (X ω,Y ω)) μ) :
    μ[(fun ω => g (X ω,Y ω)) | MeasurableSpace.comap X inferInstance] =ᵐ[μ]
      fun ω => ∫ y, g (X ω,y) ∂μ.map Y := by
  let A := μ.map X
  let B := μ.map Y
  let Z : Ω → H × T := fun ω => (X ω,Y ω)
  have : IsProbabilityMeasure A := (Measure.isProbabilityMeasure_map_iff hx.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure B := (Measure.isProbabilityMeasure_map_iff hy.aemeasurable).mpr inferInstance
  have hz : Measurable Z := hx.prodMk hy
  have he : μ.map Z = A.prod B := hind.map_prod_eq_prod_map_map hx.aemeasurable hy.aemeasurable
  have hi : Integrable g (A.prod B) := by
    rw [← he]
    exact (integrable_map_measure hg.aestronglyMeasurable hz.aemeasurable).2 hgi
  let q (x : H) := ∫ y, g (x,y) ∂B
  have hq : StronglyMeasurable q := hg.integral_prod_right'
  have hqi : Integrable (q ∘ X) μ := hi.integral_prod_left.comp_measurable hx
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hx.comap_le hgi
     (fun _ _ _ => hqi.integrableOn) ?_ ?_
  · intro s hs _
    obtain ⟨t,ht,rfl⟩ := hs
    have htZ : Z ⁻¹' (t ×ˢ univ) = X ⁻¹' t := by ext ω; simp [Z]
    change (∫ ω in X ⁻¹' t, q (X ω) ∂μ) = ∫ ω in X ⁻¹' t, g (Z ω) ∂μ
    rw [← setIntegral_map ht hq.aestronglyMeasurable hx.aemeasurable]
    rw [← htZ, ← setIntegral_map (ht.prod MeasurableSet.univ) hg.aestronglyMeasurable hz.aemeasurable,
      he]
    simpa only [setIntegral_univ,q,A] using (setIntegral_prod (s := t) (t := univ) g hi.integrableOn).symm
  · change AEStronglyMeasurable[MeasurableSpace.comap X inferInstance] (q ∘ X) μ
    have hXm : @Measurable Ω H (MeasurableSpace.comap X inferInstance) _ X := fun s hs => ⟨s,hs,rfl⟩
    exact (hq.measurable.comp hXm).stronglyMeasurable.aestronglyMeasurable
theorem condExp_jointHead_eq_marginal {Ω M H P T : Type}
    [MeasurableSpace Ω] [MeasurableSpace M] [MeasurableSpace H] [MeasurableSpace P]
    [MeasurableSpace T] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (μ : Measure M) [IsProbabilityMeasure μ]
    (X : Ω → M) (hm : MeasurePreserving X ν μ)
    (H₀ : Ω → H) (hH₀ : Measurable H₀)
    (p : M → P) (hp : Measurable p) (t : M → T) (ht : Measurable t)
    (s : H → P) (hs : Measurable s) (hsel : p ∘ X = s ∘ H₀)
    (hI : IndepFun p t μ) (hJ : IndepFun H₀ (t ∘ X) ν)
    (g : P × T → ℝ) (hg : StronglyMeasurable g)
    (hi : Integrable (fun x => g (p x,t x)) μ) :
    ν[(fun x => g (p (X x),t (X x))) | MeasurableSpace.comap H₀ inferInstance] =ᵐ[ν]
      (μ[(fun x => g (p x,t x)) | MeasurableSpace.comap p inferInstance]) ∘ X := by
  let u (x : H × T) := g (s x.1,x.2)
  have hu : StronglyMeasurable u := (hg.measurable.comp
    ((hs.comp measurable_fst).prodMk measurable_snd)).stronglyMeasurable
  have hs' (x : Ω) : p (X x) = s (H₀ x) := congrFun hsel x
  have hfun : (fun x => u (H₀ x,(t ∘ X) x)) = (fun x => g (p x,t x)) ∘ X := by
    funext x
    simp only [Function.comp_apply,u,hs']
  have hi' : Integrable (fun x => u (H₀ x,(t ∘ X) x)) ν := by
    have hiMap : Integrable (fun x => g (p x,t x)) (ν.map X) := by rwa [hm.map_eq]
    rw [hfun]
    exact hiMap.comp_measurable hm.measurable
  have hL := condExp_jointHead_eq_integral_tail ν H₀ (t ∘ X) hH₀ (ht.comp hm.measurable)
    hJ u hu hi'
  rw [hfun] at hL
  have hR := condExp_jointHead_eq_integral_tail μ p t hp ht hI g hg hi
  have hR' := ae_of_ae_map hm.measurable.aemeasurable (by rwa [hm.map_eq])
  have hTail : ν.map (t ∘ X) = μ.map t := by
    rw [← Measure.map_map ht hm.measurable,hm.map_eq]
  filter_upwards [hL,hR'] with x hLx hRx
  refine hLx.trans (Eq.trans ?_ hRx.symm)
  simp only [u,← hs',hTail]
end Green17.PrefixHitting
end
section
open MeasureTheory Set Filter
namespace Green17.PrefixHitting
variable {P : ℕ → Type} [∀ n, MeasurableSpace (P n)]
variable (r : ∀ n l, n ≤ l → P l → P n)
def compatibleHeadPaths : Set (∀ n, P n) :=
  {p | ∀ n l (h : n ≤ l), r n l h (p l) = p n}
def compatibleHead (n : ℕ) (p : compatibleHeadPaths r) : P n := p.val n
theorem measurable_compatibleHead (n : ℕ) : Measurable (compatibleHead r n) :=
  (measurable_pi_apply n).comp measurable_subtype_coe
theorem measurableSet_compatibleHeadPaths [∀ n, MeasurableEq (P n)]
    (hr : ∀ n l h, Measurable (r n l h)) : MeasurableSet (compatibleHeadPaths r) := by
  classical
  unfold compatibleHeadPaths
  have h (n l : ℕ) : MeasurableSet {p : (∀ n, P n) | ∀ h : n ≤ l, r n l h (p l) = p n} := by
    by_cases hnl : n ≤ l
    · have he : {p : (∀ n, P n) | ∀ h : n ≤ l, r n l h (p l) = p n} =
        {p : (∀ n, P n) | r n l hnl (p l) = p n} := by
        ext p
        exact ⟨fun h => h hnl,fun h _ => h⟩
      rw [he]
      exact measurableSet_eq_fun ((hr n l hnl).comp (measurable_pi_apply l)) (measurable_pi_apply n)
    · have he : {p : (∀ n, P n) | ∀ h : n ≤ l, r n l h (p l) = p n} = univ := by
        ext p
        exact ⟨fun _ => mem_univ _,fun _ hp => (hnl hp).elim⟩
      rw [he]
      exact MeasurableSet.univ
  have he : {p : (∀ n, P n) | ∀ n l (h : n ≤ l), r n l h (p l) = p n} =
      ⋂ n, ⋂ l, {p : (∀ n, P n) | ∀ h : n ≤ l, r n l h (p l) = p n} := by
    ext p
    simp only [mem_iInter, mem_setOf_eq]
  rw [he]
  exact MeasurableSet.iInter (fun n => MeasurableSet.iInter (h n))
def compatibleHeadFiltration (hr : ∀ n l h, Measurable (r n l h)) :
    Filtration ℕ (inferInstance : MeasurableSpace (compatibleHeadPaths r)) where
  seq n := MeasurableSpace.comap (compatibleHead r n) inferInstance
  mono' := by
    intro n l h B hB
    obtain ⟨B,hB,rfl⟩ := hB
    refine ⟨(r n l h) ⁻¹' B, hr n l h hB,?_⟩
    ext p
    change r n l h (p.val l) ∈ B ↔ p.val n ∈ B
    rw [p.property n l h]
  le' n := (measurable_compatibleHead r n).comap_le
theorem compatibleHeadFiltration_exhausts (hr : ∀ n l h, Measurable (r n l h)) :
    (⨆ n, compatibleHeadFiltration r hr n) = (inferInstance : MeasurableSpace (compatibleHeadPaths r)) := by
  change (⨆ n, MeasurableSpace.comap (compatibleHead r n) inferInstance) =
    MeasurableSpace.comap (Subtype.val : compatibleHeadPaths r → (∀ n, P n)) inferInstance
  rw [MeasurableSpace.comap_process_pi]
  rfl
theorem compatibleHead_measure_ext (hr : ∀ n l h, Measurable (r n l h))
    (μ ν : Measure (compatibleHeadPaths r)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ n, μ.map (compatibleHead r n) = ν.map (compatibleHead r n)) : μ = ν := by
  let F := compatibleHeadFiltration r hr
  let C : Set (Set (compatibleHeadPaths r)) := ⋃ n, {B | MeasurableSet[F n] B}
  have hgen : (inferInstance : MeasurableSpace (compatibleHeadPaths r)) = MeasurableSpace.generateFrom C := by
    rw [show MeasurableSpace.generateFrom C = ⨆ n, F n from
      MeasurableSpace.generateFrom_iUnion_measurableSet F]
    exact (compatibleHeadFiltration_exhausts r hr).symm
  have hC : IsPiSystem C := by
    intro B hB S hS _
    obtain ⟨n,hn⟩ := mem_iUnion.mp hB
    obtain ⟨l,hl⟩ := mem_iUnion.mp hS
    exact mem_iUnion.mpr ⟨max n l, (F.mono (Nat.le_max_left n l) _ hn).inter
      (F.mono (Nat.le_max_right n l) _ hl)⟩
  refine Measure.ext_of_generateFrom_of_iUnion C (fun _ => univ) hgen hC ?_
    (fun _ => mem_iUnion.mpr ⟨0,(MeasurableSet.univ : MeasurableSet[F 0] univ)⟩)
    (fun _ => measure_ne_top μ _) ?_
  · ext x
    exact iff_true_intro (mem_iUnion.mpr ⟨0,mem_univ x⟩)
  · intro B hB
    obtain ⟨n,hn⟩ := mem_iUnion.mp hB
    obtain ⟨S,hS,rfl⟩ := hn
    rw [← Measure.map_apply (measurable_compatibleHead r n) hS,h n,
      Measure.map_apply (measurable_compatibleHead r n) hS]
theorem exists_compatibleHeadLift {Ω : Type} [MeasurableSpace Ω]
    [∀ n, MeasurableEq (P n)] (hr : ∀ n l h, Measurable (r n l h))
    (ν : Measure Ω) (x : Ω → (∀ n, P n)) (hx : Measurable x)
    (x₀ : compatibleHeadPaths r) (ha : ∀ᵐ ω ∂ν, x ω ∈ compatibleHeadPaths r) :
    ∃ y : Ω → compatibleHeadPaths r, Measurable y ∧
      (Subtype.val ∘ y) =ᵐ[ν] x := by
  classical
  let B := x ⁻¹' compatibleHeadPaths r
  let z : Ω → (∀ n, P n) := B.piecewise x (fun _ => x₀.val)
  have hB : MeasurableSet B := hx (measurableSet_compatibleHeadPaths r hr)
  have hz : Measurable z := Measurable.piecewise hB hx measurable_const
  have hz' (ω : Ω) : z ω ∈ compatibleHeadPaths r := by
    by_cases hw : ω ∈ B
    · rw [show z ω = x ω from piecewise_eq_of_mem B _ _ hw]
      exact hw
    · rw [show z ω = x₀.val from piecewise_eq_of_notMem B _ _ hw]
      exact x₀.property
  refine ⟨fun ω => ⟨z ω,hz' ω⟩,hz.subtype_mk,?_⟩
  filter_upwards [ha] with ω hω
  change z ω = x ω
  exact piecewise_eq_of_mem B x (fun _ => x₀.val) hω
end Green17.PrefixHitting
end
section
open MeasureTheory Set
namespace Green17.PrefixHitting
variable {Ω : Type} [mΩ : MeasurableSpace Ω]
  {P : ℕ → Type} [∀ n, MeasurableSpace (P n)]
def observedPrefixFiltration (p : ∀ n, Ω → P n) (hp : ∀ n, Measurable (p n))
    (r : ∀ n l, n ≤ l → P l → P n) (hr : ∀ n l h, Measurable (r n l h))
    (he : ∀ n l h, p n = r n l h ∘ p l) : Filtration ℕ mΩ where
  seq n := MeasurableSpace.comap (p n) inferInstance
  mono' := by
    intro n l h
    change MeasurableSpace.comap (p n) inferInstance ≤ MeasurableSpace.comap (p l) inferInstance
    rw [he n l h]
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (hr n l h).comap_le
  le' n := (hp n).comap_le
theorem observations_prod_exhaust {Ω' : Type} [mΩ' : MeasurableSpace Ω']
    {Q : ℕ → Type} [∀ n, MeasurableSpace (Q n)]
    (p : ∀ n, Ω → P n) (q : ∀ n, Ω' → Q n)
    (hp : (⨆ n, MeasurableSpace.comap (p n) inferInstance) = mΩ)
    (hq : (⨆ n, MeasurableSpace.comap (q n) inferInstance) = mΩ') :
    (⨆ n, MeasurableSpace.comap (Prod.map (p n) (q n)) inferInstance) =
      (inferInstance : MeasurableSpace (Ω × Ω')) := by
  change (⨆ n, ((inferInstance : MeasurableSpace (P n)).prod
    (inferInstance : MeasurableSpace (Q n))).comap (Prod.map (p n) (q n))) = mΩ.prod mΩ'
  simp_rw [MeasurableSpace.comap_prodMap]
  unfold MeasurableSpace.prod
  rw [iSup_sup_eq]
  have h1 := congrArg (MeasurableSpace.comap (Prod.fst : Ω × Ω' → Ω)) hp
  have h2 := congrArg (MeasurableSpace.comap (Prod.snd : Ω × Ω' → Ω')) hq
  rw [MeasurableSpace.comap_iSup] at h1 h2
  rw [h1,h2]
theorem observations_id_exhaust :
    (⨆ _n : ℕ, MeasurableSpace.comap (id : Ω → Ω) inferInstance) = mΩ := by
  simp
theorem rawPrefix_exhaust {B : Type} [MeasurableSpace B] :
    (⨆ n, MeasurableSpace.comap (rawPrefix (B := B) n) inferInstance) =
      (inferInstance : MeasurableSpace (ℕ → B)) := by
  apply le_antisymm
  · exact iSup_le fun n => (measurable_rawPrefix n).comap_le
  · change (⨆ i : ℕ, MeasurableSpace.comap (fun z : ℕ → B => z i) inferInstance) ≤ _
    apply iSup_le
    intro i
    apply le_iSup_of_le (i+1)
    have H : (fun z : ℕ → B => z i) =
        (fun y : Fin (i+1) → B => y ⟨i,Nat.lt_succ_self i⟩) ∘ rawPrefix (i+1) := rfl
    rw [H,← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply _).comap_le
def rawPrefixTransition {B : Type} (n l : ℕ) (h : n ≤ l)
    (x : Fin l → B) (i : Fin n) : B := x (Fin.castLE h i)
theorem measurable_rawPrefixTransition {B : Type} [MeasurableSpace B] (n l : ℕ) (h : n ≤ l) :
    Measurable (rawPrefixTransition (B := B) n l h) :=
  measurable_pi_iff.mpr fun _ => measurable_pi_apply _
end Green17.PrefixHitting
end
section
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace Green17
abbrev RoleHybridSite : Bool → Type
  | false => Fin 3
  | true => ℝ × ℝ
instance roleHybridSiteMeasurable : (b : Bool) → MeasurableSpace (RoleHybridSite b)
  | false => inferInstanceAs (MeasurableSpace (Fin 3))
  | true => inferInstanceAs (MeasurableSpace (ℝ × ℝ))
end Green17
end
section
open MeasureTheory Filter
open scoped BigOperators
namespace Green17.PhaseHaar
open Green17.PrefixHitting
variable {R : Type} [MeasurableSpace R] (γ : Measure R) [IsProbabilityMeasure γ]
abbrev RoleRawSpace (R : Type) (b : Bool) := R × (ℕ → RoleHybridSite b)
end Green17.PhaseHaar
end
section
open MeasureTheory
namespace Green17
theorem measurePreserving_interleave {A B C D : Type}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    (a : Measure A) (b : Measure B) (c : Measure C) (d : Measure D)
    [IsFiniteMeasure a] [IsFiniteMeasure b] [IsFiniteMeasure c] [IsFiniteMeasure d] :
    MeasurePreserving (fun x : (A×B) × (C×D) => ((x.1.1,x.2.1),(x.1.2,x.2.2)))
      ((a.prod b).prod (c.prod d)) ((a.prod c).prod (b.prod d)) := by
  have e1 := measurePreserving_prodAssoc a b (c.prod d)
  have e2 := (MeasurePreserving.id a).prod (measurePreserving_prodAssoc b c d).symm
  have e3 := (MeasurePreserving.id a).prod
    ((Measure.measurePreserving_swap (μ := b) (ν := c)).prod (MeasurePreserving.id d))
  have e4 := (MeasurePreserving.id a).prod (measurePreserving_prodAssoc c b d)
  have e5 := (measurePreserving_prodAssoc a c (b.prod d)).symm
  exact e5.comp (e4.comp (e3.comp (e2.comp e1)))
end Green17
end
section
open MeasureTheory Filter
namespace Green17.PhaseHaar
open Green17.SymmetricChaos Green17.PrefixHitting
abbrev JointRawResidualSpace := (ℕ → ℝ) × (ℕ → ternaryPhaseSupport)
abbrev ResidualWord (b : Bool) := RoleRawSpace (ℕ → ℝ) b
def fullTernaryTerminalRead (j : Fin 3) (x : JointRawResidualSpace) : ResidualWord false :=
  (residualRoleRead j x.1,rawWordRole j x.2)
variable (ξ γ : Measure (ℕ → ℝ)) [IsProbabilityMeasure ξ] [IsProbabilityMeasure γ]
end Green17.PhaseHaar
end
section
open scoped BigOperators Topology MatrixOrder Matrix.Norms.L2Operator
open MeasureTheory ProbabilityTheory Set
namespace Green17
namespace GaussianPrefix
theorem stdGaussian_open_pos {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    (stdGaussian E).IsOpenPosMeasure := by
  let b := stdOrthonormalBasis ℝ E
  let κ : Measure ℝ := gaussianReal 0 1
  have : κ.IsOpenPosMeasure :=
    (gaussianReal_absolutelyContinuous' (μ := 0) (v := 1) (by norm_num)).isOpenPosMeasure
  rw [stdGaussian_eq_map_pi_orthonormalBasis b]
  have hf : Continuous (fun x : Fin (Module.finrank ℝ E) → ℝ => ∑ i, x i • b i) := by fun_prop
  have hsurj : Function.Surjective (fun x : Fin (Module.finrank ℝ E) → ℝ => ∑ i, x i • b i) :=
    fun x => ⟨(b.repr x).ofLp,b.sum_repr x⟩
  exact hf.isOpenPosMeasure_map hsurj
theorem multivariateGaussian_zero_neighborhood_pos {ι : Type} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) {U : Set (EuclideanSpace ℝ ι)} (hU : U ∈ 𝓝 0) :
    0 < multivariateGaussian 0 S U := by
  have := stdGaussian_open_pos (E := EuclideanSpace ℝ ι)
  obtain ⟨U',hsub,hopen,hzero⟩ := mem_nhds_iff.mp hU
  let A := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)
  have hp : 0 < stdGaussian (EuclideanSpace ℝ ι) (A ⁻¹' U') :=
    (hopen.preimage A.continuous).measure_pos _ ⟨0, by simpa [A] using hzero⟩
  have hmap : multivariateGaussian 0 S U' =
      stdGaussian (EuclideanSpace ℝ ι) (A ⁻¹' U') := by
    unfold multivariateGaussian
    simp only [zero_add]
    rw [Measure.map_apply A.continuous.measurable hopen.measurableSet]
  rw [← hmap] at hp
  exact hp.trans_le (measure_mono hsub)
theorem multivariateGaussian_zero_add {ι : Type} [Fintype ι] [DecidableEq ι]
    (S R : Matrix ι ι ℝ) (hS : S.PosSemidef) (hR : R.PosSemidef) :
    multivariateGaussian 0 (S+R) =
      (multivariateGaussian 0 S).conv (multivariateGaussian 0 R) := by
  apply Measure.ext_of_charFun
  funext x
  rw [charFun_conv,charFun_multivariateGaussian (hS.add hR),
    charFun_multivariateGaussian hS,charFun_multivariateGaussian hR,← Complex.exp_add]
  congr 1
  rw [Matrix.add_mulVec, dotProduct_add, Complex.ofReal_add]
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
  ring
theorem multivariateGaussian_covariance_split {ι : Type} [Fintype ι] [DecidableEq ι]
    (S C : Matrix ι ι ℝ) (hC : C.PosSemidef) (hR : (S-C).PosSemidef) :
    multivariateGaussian 0 S =
      (multivariateGaussian 0 C).conv (multivariateGaussian 0 (S-C)) := by
  rw [← multivariateGaussian_zero_add _ _ hC hR]
  congr 1
  abel
section CommonCopy
variable {J ι : Type} [Fintype J] [DecidableEq J] [Fintype ι] [DecidableEq ι]
noncomputable def repeatMap : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ (J × ι) :=
  (show EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ (J × ι) from {
    toFun := fun x => WithLp.toLp 2 (fun i => x i.2)
    map_add' := by intro x y; ext i; rfl
    map_smul' := by intro c x; ext i; rfl }).toContinuousLinearMap
omit [DecidableEq J] [DecidableEq ι] in
@[simp] theorem repeatMap_apply (x : EuclideanSpace ℝ ι) (i : J × ι) :
    repeatMap x i = x i.2 := rfl
def copyMatrix : Matrix (J × ι) ι ℝ :=
  Matrix.of fun i a => if i.2 = a then 1 else 0
noncomputable def commonCov (c : ℝ) : Matrix (J × ι) (J × ι) ℝ :=
  c • (copyMatrix * (copyMatrix (J := J) (ι := ι)).conjTranspose)
omit [DecidableEq J] in
theorem commonCov_posSemidef (c : ℝ) (hc : 0 ≤ c) :
    (commonCov (J := J) (ι := ι) c).PosSemidef :=
  (Matrix.posSemidef_self_mul_conjTranspose copyMatrix).smul hc
omit [Fintype J] [DecidableEq J] in
theorem commonCov_apply (c : ℝ) (i j : J × ι) :
    commonCov c i j = c * (if i.2 = j.2 then 1 else 0) := by
  unfold commonCov
  rw [Matrix.smul_apply]
  erw [Matrix.mul_apply]
  simp [copyMatrix,Matrix.mul_apply,Finset.sum_ite_eq]
noncomputable def commonDraw (c : ℝ) : Measure (EuclideanSpace ℝ ι) :=
  (stdGaussian (EuclideanSpace ℝ ι)).map (fun x => √c • x)
theorem map_scaled_repeat_eq_common (c : ℝ) (hc : 0 ≤ c) :
    (stdGaussian (EuclideanSpace ℝ ι)).map (√c • (repeatMap (J := J) (ι := ι))) =
      multivariateGaussian 0 (commonCov (J := J) (ι := ι) c) := by
  let L := √c • (repeatMap (J := J) (ι := ι))
  change (stdGaussian (EuclideanSpace ℝ ι)).map L = _
  have hC := commonCov_posSemidef (J := J) (ι := ι) c hc
  apply IsGaussian.ext
  · change (∫ x, x ∂((stdGaussian (EuclideanSpace ℝ ι)).map L)) =
      (∫ x, x ∂(multivariateGaussian 0 (commonCov (J := J) (ι := ι) c)))
    rw [L.integral_id_map IsGaussian.integrable_id,integral_id_stdGaussian,
      integral_id_multivariateGaussian,map_zero]
  · rw [← ContinuousLinearMap.toBilinForm_inj]
    refine LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun (J × ι) ℝ).toBasis fun i j => ?_
    rw [ContinuousLinearMap.toBilinForm_apply,ContinuousLinearMap.toBilinForm_apply,
      covarianceBilin_apply_eq_cov,covarianceBilin_apply_eq_cov]
    have hcoord (i : J × ι) :
        (fun u => inner ℝ ((EuclideanSpace.basisFun (J × ι) ℝ).toBasis i) u) =
          (fun u : EuclideanSpace ℝ (J × ι) => u i) := by
      funext u
      change inner ℝ ((EuclideanSpace.basisFun (J × ι) ℝ) i) u = _
      simp [EuclideanSpace.basisFun_apply,EuclideanSpace.inner_single_left]
    rw [hcoord,hcoord,covariance_eval_multivariateGaussian hC,covariance_map]
    · have hL (i : J × ι) : (fun u : EuclideanSpace ℝ (J × ι) => u i) ∘ L =
          fun z : EuclideanSpace ℝ ι => √c * z i.2 := by
        funext z
        rfl
      rw [hL,hL,covariance_const_mul_left,covariance_const_mul_right]
      rw [← multivariateGaussian_zero_one,covariance_eval_multivariateGaussian Matrix.PosSemidef.one,
        Matrix.one_apply,commonCov_apply]
      by_cases h : i.2 = j.2 <;> simp [h,← pow_two,Real.sq_sqrt hc]
    · exact (EuclideanSpace.proj i).continuous.aemeasurable.aestronglyMeasurable
    · exact (EuclideanSpace.proj j).continuous.aemeasurable.aestronglyMeasurable
    · exact L.continuous.aemeasurable
    all_goals exact IsGaussian.memLp_two_id
theorem repeat_commonDraw_eq_common (c : ℝ) (hc : 0 ≤ c) :
    (commonDraw (ι := ι) c).map (repeatMap (J := J) (ι := ι)) =
      multivariateGaussian 0 (commonCov (J := J) (ι := ι) c) := by
  unfold commonDraw
  rw [Measure.map_map (repeatMap (J := J) (ι := ι)).continuous.measurable (by fun_prop),
    ← map_scaled_repeat_eq_common c hc]
  congr 1
theorem common_residual_split (c : ℝ) (hc : 0 ≤ c) (S : Matrix (J × ι) (J × ι) ℝ)
    (hR : (S-commonCov c).PosSemidef) :
    ((commonDraw (ι := ι) c).prod (multivariateGaussian 0 (S-commonCov c))).map
      (fun q : EuclideanSpace ℝ ι × EuclideanSpace ℝ (J × ι) => repeatMap q.1 + q.2) =
      multivariateGaussian 0 S := by
  let U := commonDraw (ι := ι) c
  let R := multivariateGaussian 0 (S-commonCov c)
  let D := repeatMap (J := J) (ι := ι)
  have : IsProbabilityMeasure U := by
    unfold U commonDraw
    exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have h : (U.map D).prod R = (U.prod R).map (Prod.map D id) := by
    simpa only [Measure.map_id] using
      (Measure.map_prod_map U R D.continuous.measurable measurable_id)
  rw [multivariateGaussian_covariance_split S (commonCov c) (commonCov_posSemidef c hc) hR,
    ← repeat_commonDraw_eq_common c hc, Measure.conv]
  change _ = ((U.map D).prod R).map _
  rw [h, Measure.map_map (by fun_prop) (D.continuous.measurable.prodMap measurable_id)]
  rfl
omit [DecidableEq ι] in
theorem commonDraw_isProbability (c : ℝ) : IsProbabilityMeasure (commonDraw (ι := ι) c) := by
  unfold commonDraw
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
end CommonCopy
end GaussianPrefix
end Green17
end
section
open Filter WithLp
open scoped InnerProductSpace BigOperators
namespace Green17.PhaseHaar
open Green17.SymmetricChaos Green17.ReducingPrefix
variable (S : ℕ → Type) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop) (d : ℕ)
set_option maxHeartbeats 1200000 in
include hU in
theorem exists_normalizedRolePrefix_basis
    (v : ℕ → GradeLimit (fun i => S i × Fin 2) U d)
    (hv : ∀ n, v n ∈ rolePrimitiveSpace S U d) (m : ℕ) :
    ∃ (n : ℕ) (A : Fin n → GradeFamilies (fun i => S i × Fin 2) d),
      (∀ j, gradeClass _ U d (A j) ∈ ternaryRolePrefix S U d v m) ∧
      (∀ j, gradeClass _ U d (A j) ∈ rolePrimitiveSpace S U d) ∧
      (∀ j k, primitivePairCovariance _ U (A j) (A k) = if j=k then 1 else 0) ∧
      ∀ x ∈ ternaryRolePrefix S U d v m, ∃ c : Fin n → ℝ,
        x = ∑ j, c j • gradeClass _ U d (A j) := by
  let P := ternaryRolePrefix S U d v m
  letI : FiniteDimensional ℝ P := sixOrbitPrefix_finite (ternaryLimitRotation S U d) v m
  let n := Module.finrank ℝ P
  let b := stdOrthonormalBasis ℝ P
  let s := Real.sqrt (d.factorial : ℝ)
  have hs : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hs2 : s^2 = (d.factorial : ℝ) := Real.sq_sqrt (by positivity)
  have hsInv : (d.factorial : ℝ) * (s⁻¹*s⁻¹) = 1 := by
    rw [← hs2]
    field_simp
  have hb (j : Fin n) :
      ∃ B : GradeFamilies (fun i => S i × Fin 2) d, gradeClass _ U d B = (b j).val :=
    HilbertUltra.familyClass_surjective (ternaryRoleGrade S d) U hU ((b j).val)
  choose B hB using hb
  let A (j : Fin n) := s⁻¹ • B j
  have hA (j : Fin n) : gradeClass _ U d (A j) = s⁻¹ • (b j).val := by
    have h := map_smul (HilbertUltra.familyClassLinear (ternaryRoleGrade S d) U) s⁻¹ (B j)
    change gradeClass _ U d (A j) = s⁻¹ • gradeClass _ U d (B j) at h
    rw [hB] at h
    exact h
  have hp (j : Fin n) : gradeClass _ U d (A j) ∈ P := by
    rw [hA]
    exact Submodule.smul_mem P _ (b j).property
  refine ⟨n,A,hp,fun j => ternaryRolePrefix_le_primitive S U hU d v hv m (hp j),?_,?_⟩
  · intro j k
    have horth : ⟪(b j).val,(b k).val⟫_ℝ = if j=k then 1 else 0 :=
      (orthonormal_iff_ite.mp b.orthonormal) j k
    rw [primitivePairCovariance_same_grade,hA,hA,
      real_inner_smul_left (b j).val (s⁻¹ • (b k).val) s⁻¹,
      real_inner_smul_right (b j).val (b k).val s⁻¹,horth]
    by_cases h : j=k
    · simp only [h,ite_true,mul_one]
      exact hsInv
    · simp [h]
  · intro x hx
    let y : P := ⟨x,hx⟩
    refine ⟨fun j => s * (b.repr y).ofLp j,?_⟩
    have hsum := congrArg Subtype.val (b.sum_repr y)
    have he : x = ∑ j, (b.repr y).ofLp j • (b j).val := by
      symm
      simpa only [Submodule.coe_sum,Submodule.coe_smul] using hsum
    rw [he]
    apply Finset.sum_congr rfl
    intro j _
    let c : ℝ := (b.repr y).ofLp j
    let z := (b j).val
    change c • z = (s*c) • gradeClass _ U d (A j)
    have hec : c = (s*c)*s⁻¹ := by field_simp
    calc
      _ = ((s*c)*s⁻¹) • z := congrArg (fun r : ℝ => r • z) hec
      _ = (s*c) • (s⁻¹ • z) := (smul_smul (s*c) s⁻¹ z).symm
      _ = _ := congrArg (fun w => (s*c) • w) (hA j).symm
end Green17.PhaseHaar
end
section
open MeasureTheory Filter ProbabilityTheory Matrix
open scoped InnerProductSpace BigOperators
namespace Green17.PhaseHaar
open Green17.SymmetricChaos
variable (S : ℕ → Type) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
variable {K : Type} [Encodable K] (D : K → ℕ)
  (A : ∀ k, GradeFamilies (fun i => S i × Fin 2) (D k))
theorem primitivePairCovariance_homogeneousSum_zero {J : Type} [Fintype J]
    (d : ℕ) (f : J → K) (hD : ∀ j, D (f j) = d) (c : J → ℝ)
    (hz : ∑ j, c j • gradeClass _ U d
      (transportGradeFamilies (fun i => S i × Fin 2) (hD j) (A (f j))) = 0) :
    c ⬝ᵥ ((Matrix.of (fun a b => primitivePairCovariance _ U (A (f a)) (A (f b)))) *ᵥ c) = 0 := by
  let V (j : J) := transportGradeFamilies (fun i => S i × Fin 2) (hD j) (A (f j))
  let x (j : J) := gradeClass _ U d (V j)
  have hc (a b : J) : primitivePairCovariance (fun i => S i × Fin 2) U (A (f a)) (A (f b)) =
      (d.factorial : ℝ) * ⟪x a,x b⟫_ℝ := by
    rw [← primitivePairCovariance_transport _ U _ _ (hD a) (hD b)]
    exact primitivePairCovariance_same_grade _ U d (V a) (V b)
  change ∑ a, c a * ∑ b, primitivePairCovariance _ U (A (f a)) (A (f b)) * c b = 0
  simp only [hc]
  calc
    _ = (d.factorial : ℝ) * ⟪∑ a, c a • x a,∑ b, c b • x b⟫_ℝ := by
      simp only [sum_inner,inner_sum,Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
      rw [real_inner_smul_left (x b) (c a • x a) (c b),
        real_inner_smul_right (x b) (x a) (c a),real_inner_comm (x a) (x b)]
      ring
    _ = 0 := by rw [show ∑ j, c j • x j = 0 from hz,inner_zero_left,mul_zero]
include hU in
theorem ternaryMixedRole_linearIdentity_ae
    (ν : ProbabilityMeasure (ℕ → ℝ)) (hν : TernaryMixedRoleMarginals S U D A ν)
    {J : Type} [Fintype J] [DecidableEq J] (j : Fin 3)
    (d : ℕ) (f : J → K) (hD : ∀ a, D (f a) = d) (c : J → ℝ)
    (hz : ∑ a, c a • gradeClass _ U d
      (transportGradeFamilies (fun i => S i × Fin 2) (hD a) (A (f a))) = 0) :
    ∀ᵐ x ∂(ν : Measure (ℕ → ℝ)), ∑ a, c a * x (ternaryMixedRoleLabel (f a) j) = 0 := by
  let β (i : ℕ) := S i × ternaryPhaseSupport
  let E := ternaryMixedRoleDegree D
  let B := ternaryMixedRoleCatalogue S D A
  let C := primitiveListCovariance β U E B
  let g (a : J) := ternaryMixedRoleLabel (f a) j
  apply gaussianCoordinateLaws_linear_relation ν C (primitiveCoordinateLaws β U E B ν hν) g c
  · exact primitive_covariance_posSemidef β U (E ∘ g) (fun a => B (g a))
  · have hc : (Matrix.of (fun a b => C (g a) (g b))) =
        Matrix.of (fun a b => primitivePairCovariance _ U (A (f a)) (A (f b))) := by
      ext a b
      exact ternaryMixedRole_sameRoleCovariance S U hU D A (f a) (f b) j
    rw [hc]
    exact primitivePairCovariance_homogeneousSum_zero S U D A d f hD c hz
end Green17.PhaseHaar
end
section
open Filter
open scoped BigOperators InnerProductSpace
namespace Green17.PhaseHaar
open Green17.SymmetricChaos
variable {K : Type}
variable (S : ℕ → Type) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
variable (D : K → ℕ) (A : ∀ k, GradeFamilies (fun i => S i × Fin 2) (D k))
variable (v : ∀ d, ℕ → GradeLimit (fun i => S i × Fin 2) U d) (m : ℕ → ℕ → ℕ)
structure RoleProjectionData where
  size : ℕ → ℕ → ℕ
  head : ∀ n d, Fin (size n d) → GradeFamilies (fun i => S i × Fin 2) d
  pend : ∀ n k, GradeFamilies (fun i => S i × Fin 2) (D k)
  coeff : ∀ n k, Fin (size n (D k)) → ℝ
  head_mem : ∀ n d j, gradeClass _ U d (head n d j) ∈ ternaryRolePrefix S U d (v d) (m n d)
  head_primitive : ∀ n d j, gradeClass _ U d (head n d j) ∈ rolePrimitiveSpace S U d
  head_normal : ∀ n d j k, primitivePairCovariance _ U (head n d j) (head n d k) = if j=k then 1 else 0
  head_span : ∀ n d z, z ∈ ternaryRolePrefix S U d (v d) (m n d) →
    ∃ c : Fin (size n d) → ℝ, z = ∑ j, c j • gradeClass _ U d (head n d j)
  pend_mem : ∀ n k, gradeClass _ U (D k) (pend n k) ∈ (ternaryRolePrefix S U (D k) (v (D k)) (m n (D k)))ᗮ
  pend_primitive : ∀ n k, gradeClass _ U (D k) (pend n k) ∈ rolePrimitiveSpace S U (D k)
  split : ∀ n k, gradeClass _ U (D k) (A k) =
    (∑ j, coeff n k j • gradeClass _ U (D k) (head n (D k) j)) + gradeClass _ U (D k) (pend n k)
include hU in
theorem exists_roleProjectionData
    (hv : ∀ d i, v d i ∈ rolePrimitiveSpace S U d)
    (hA : ∀ k, gradeClass _ U (D k) (A k) ∈ rolePrimitiveSpace S U (D k)) :
    Nonempty (RoleProjectionData S U D A v m) := by
  classical
  have H (n d : ℕ) := exists_normalizedRolePrefix_basis S U hU d (v d) (hv d) (m n d)
  choose size H hH hpH hnH spanH using H
  have Hp (n : ℕ) (k : K) :
      ∃ (t : GradeFamilies (fun i => S i × Fin 2) (D k)) (c : Fin (size n (D k)) → ℝ),
        gradeClass _ U (D k) t ∈ (ternaryRolePrefix S U (D k) (v (D k)) (m n (D k)))ᗮ ∧
        gradeClass _ U (D k) t ∈ rolePrimitiveSpace S U (D k) ∧
        gradeClass _ U (D k) (A k) =
          (∑ j, c j • gradeClass _ U (D k) (H n (D k) j)) + gradeClass _ U (D k) t := by
    obtain ⟨p,hp,t,ht,_,htp,he⟩ := exists_ternaryPrimitivePrefix_split S U hU (D k)
      (v (D k)) (hv (D k)) (m n (D k)) (gradeClass _ U (D k) (A k)) (hA k)
    obtain ⟨a,ha⟩ := HilbertUltra.familyClass_surjective (ternaryRoleGrade S (D k)) U hU t
    change gradeClass _ U (D k) a = t at ha
    obtain ⟨c,hc⟩ := spanH n (D k) p hp
    refine ⟨a,c,?_,?_,?_⟩
    · rwa [ha]
    · rwa [ha]
    · rwa [ha,← hc]
  choose tails coeff htm htp hEq using Hp
  exact ⟨⟨size,H,tails,coeff,hH,hpH,hnH,spanH,htm,htp,hEq⟩⟩
end Green17.PhaseHaar
end
section
open MeasureTheory Filter ProbabilityTheory
open scoped Topology InnerProductSpace ProbabilityTheory
namespace Green17.PhaseHaar
open Green17.SymmetricChaos
variable (S : ℕ → Type) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
variable (v : ∀ d, ℕ → GradeLimit (fun i => S i × Fin 2) U d) (m : ℕ → ℕ)
include hU
theorem ternaryRolePrefix_crossCovariance_mixed_zero (d e : ℕ) (j l : Fin 3)
    (a : GradeFamilies (fun i => S i × Fin 2) d) (b : GradeFamilies (fun i => S i × Fin 2) e)
    (ha : gradeClass _ U d a ∈ ternaryRolePrefix S U d (v d) (m d))
    (hb : gradeClass _ U e b ∈ (ternaryRolePrefix S U e (v e) (m e))ᗮ) :
    primitivePairCovariance _ U (ternaryRoleImage S j a) (ternaryRoleImage S l b) = 0 := by
  by_cases h : e=d
  · subst e
    exact (ternaryRolePrefix_crossCovariance_zero S U hU d (v d) (m d) j l a b ha hb).1
  · simp only [primitivePairCovariance,dif_neg h]
variable {K : Type} [Encodable K] (D : K → ℕ)
  (A : ∀ k, GradeFamilies (fun i => S i × Fin 2) (D k))
theorem ternaryMixedRole_split_independent {P T : Type}
    (ν : ProbabilityMeasure (ℕ → ℝ)) (hν : TernaryMixedRoleMarginals S U D A ν)
    (p : P → K) (t : T → K)
    (hp : ∀ i, gradeClass _ U (D (p i)) (A (p i)) ∈
      ternaryRolePrefix S U (D (p i)) (v (D (p i))) (m (D (p i))))
    (ht : ∀ i, gradeClass _ U (D (t i)) (A (t i)) ∈
      (ternaryRolePrefix S U (D (t i)) (v (D (t i))) (m (D (t i))))ᗮ) :
    IndepFun (fun (x : ℕ → ℝ) (z : P × Fin 3) => x (ternaryMixedRoleLabel (p z.1) z.2))
      (fun (x : ℕ → ℝ) (z : T × Fin 3) => x (ternaryMixedRoleLabel (t z.1) z.2))
      (ν : Measure (ℕ → ℝ)) := by
  let β (i : ℕ) := S i × ternaryPhaseSupport
  let E := ternaryMixedRoleDegree D
  let B := ternaryMixedRoleCatalogue S D A
  let C := primitiveListCovariance β U E B
  have hps (g : Bool → ℕ) : (Matrix.of (fun a b => C (g a) (g b))).PosSemidef :=
    primitive_covariance_posSemidef β U (E ∘ g) (fun z => B (g z))
  refine gaussianCoordinateLaws_indep_prefix_tail ν C (primitiveCoordinateLaws β U E B ν hν) hps
    (fun z : P × Fin 3 => ternaryMixedRoleLabel (p z.1) z.2)
    (fun z : T × Fin 3 => ternaryMixedRoleLabel (t z.1) z.2) (fun a b => ?_)
  change primitiveListCovariance β U E B _ _ = 0
  rw [ternaryMixedRole_covariance_label S U D A]
  exact ternaryRolePrefix_crossCovariance_mixed_zero S U hU v m _ _ a.2 b.2
    (A (p a.1)) (A (t b.1)) (hp a.1) (ht b.1)
end Green17.PhaseHaar
end
section
open Filter MeasureTheory ProbabilityTheory
open scoped Topology InnerProductSpace ProbabilityTheory
namespace Green17.PhaseHaar
open Green17.SymmetricChaos
variable {K : Type} [Encodable K]
variable (S : ℕ → Type) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
variable (D : K → ℕ) (A : ∀ k, GradeFamilies (fun i => S i × Fin 2) (D k))
variable (v : ∀ d, ℕ → GradeLimit (fun i => S i × Fin 2) U d) (m : ℕ → ℕ → ℕ)
variable (R : RoleProjectionData S U D A v m)
abbrev PositiveDegree := {d : ℕ // 0 < d}
abbrev RoleProjectedHead (n : ℕ) := Σ d : PositiveDegree, Fin (R.size n d.val)
abbrev RoleProjectedLabel :=
  K ⊕ ((Σ n : ℕ, RoleProjectedHead S U D A v m R n) ⊕ (ℕ × K))
def RoleProjectedLabel.base (k : K) :
    RoleProjectedLabel S U D A v m R := .inl k
def RoleProjectedLabel.head (n : ℕ) (k : RoleProjectedHead S U D A v m R n) :
    RoleProjectedLabel S U D A v m R := .inr (.inl ⟨n,k⟩)
def RoleProjectedLabel.pend (n : ℕ) (k : K) :
    RoleProjectedLabel S U D A v m R := .inr (.inr (n,k))
def RoleProjectedLabel.degree : RoleProjectedLabel S U D A v m R → ℕ
  | .inl k => D k
  | .inr (.inl k) => k.2.1.val
  | .inr (.inr k) => D k.2
noncomputable def RoleProjectedLabel.family :
    ∀ k : RoleProjectedLabel S U D A v m R, GradeFamilies (fun i => S i × Fin 2)
      (RoleProjectedLabel.degree S U D A v m R k)
  | .inl k => A k
  | .inr (.inl ⟨n, ⟨d,j⟩⟩) => R.head n d.val j
  | .inr (.inr (n,k)) => R.pend n k
theorem RoleProjectedLabel.degree_pos (hD : ∀ k, 0 < D k)
    (k : RoleProjectedLabel S U D A v m R) :
    0 < RoleProjectedLabel.degree S U D A v m R k := by
  rcases k with k | ⟨n,⟨d,k⟩⟩ | ⟨n,k⟩
  · exact hD k
  · exact d.property
  · exact hD k
theorem RoleProjectedLabel.family_primitive
    (hA : ∀ k, gradeClass _ U (D k) (A k) ∈ rolePrimitiveSpace S U (D k))
    (k : RoleProjectedLabel S U D A v m R) :
    gradeClass _ U _ (RoleProjectedLabel.family S U D A v m R k) ∈
      rolePrimitiveSpace S U (RoleProjectedLabel.degree S U D A v m R k) := by
  rcases k with k | ⟨n,⟨d,k⟩⟩ | ⟨n,k⟩
  · exact hA k
  · exact R.head_primitive n d.val k
  · exact R.pend_primitive n k
noncomputable abbrev RoleProjectedMarginals (ν : ProbabilityMeasure (ℕ → ℝ)) :=
  TernaryMixedRoleMarginals S U (RoleProjectedLabel.degree S U D A v m R)
    (RoleProjectedLabel.family S U D A v m R) ν
include hwk in
theorem exists_ternaryProjectedCatalogue_model
    (hD : ∀ k, 0 < D k)
    (hA : ∀ k, gradeClass _ U (D k) (A k) ∈ rolePrimitiveSpace S U (D k)) :
    ∃ ν : ProbabilityMeasure (ℕ → ℝ), RoleProjectedMarginals S U D A v m R ν := by
  obtain ⟨ν,_,hν⟩ := exists_ternaryMixedRole_model S U
    (RoleProjectedLabel.degree S U D A v m R) (RoleProjectedLabel.family S U D A v m R)
    (RoleProjectedLabel.degree_pos S U D A v m R hD)
    (RoleProjectedLabel.family_primitive S U D A v m R hA)
  exact ⟨ν,hν⟩
include hU in
theorem RoleProjectedCatalogue_independent (ν : ProbabilityMeasure (ℕ → ℝ))
    (hν : RoleProjectedMarginals S U D A v m R ν) (n : ℕ) :
    IndepFun
      (fun (x : ℕ → ℝ) (z : RoleProjectedHead S U D A v m R n × Fin 3) =>
        x (ternaryMixedRoleLabel (RoleProjectedLabel.head S U D A v m R n z.1) z.2))
      (fun (x : ℕ → ℝ) (z : K × Fin 3) =>
        x (ternaryMixedRoleLabel (RoleProjectedLabel.pend S U D A v m R n z.1) z.2))
      (ν : Measure (ℕ → ℝ)) :=
  ternaryMixedRole_split_independent S U hU v (m n)
    (RoleProjectedLabel.degree S U D A v m R)
    (RoleProjectedLabel.family S U D A v m R)
    ν hν (RoleProjectedLabel.head S U D A v m R n) (RoleProjectedLabel.pend S U D A v m R n)
    (fun ⟨d,j⟩ => R.head_mem n d.val j) (R.pend_mem n)
end Green17.PhaseHaar
end
section
open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators InnerProductSpace
namespace Green17.PhaseHaar
open Green17.SymmetricChaos
variable {K : Type} [Encodable K]
variable (S : ℕ → Type) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
variable (D : K → ℕ) (A : ∀ k, GradeFamilies (fun i => S i × Fin 2) (D k))
variable (v : ∀ d, ℕ → GradeLimit (fun i => S i × Fin 2) U d) (m : ℕ → ℕ → ℕ)
variable (R : RoleProjectionData S U D A v m)
include hU in
theorem RoleProjectedCatalogue_split_ae_at
    (hD : ∀ k, 0 < D k)
    (ν : ProbabilityMeasure (ℕ → ℝ)) (hν : RoleProjectedMarginals S U D A v m R ν)
    (n : ℕ) (k : K) (j : Fin 3) :
    ∀ᵐ x ∂(ν : Measure (ℕ → ℝ)),
      x (ternaryMixedRoleLabel (RoleProjectedLabel.base S U D A v m R k) j) =
        (∑ i : Fin (R.size n (D k)), R.coeff n k i *
          x (ternaryMixedRoleLabel (RoleProjectedLabel.head S U D A v m R n ⟨⟨D k,hD k⟩,i⟩) j)) +
        x (ternaryMixedRoleLabel (RoleProjectedLabel.pend S U D A v m R n k) j) := by
  classical
  let J := Unit ⊕ (Fin (R.size n (D k)) ⊕ Unit)
  let f : J → RoleProjectedLabel S U D A v m R :=
    Sum.elim (fun _ => RoleProjectedLabel.base S U D A v m R k)
      (Sum.elim (fun i => RoleProjectedLabel.head S U D A v m R n ⟨⟨D k,hD k⟩,i⟩)
        (fun _ => RoleProjectedLabel.pend S U D A v m R n k))
  let c : J → ℝ := Sum.elim (fun _ => 1) (Sum.elim (fun i => -R.coeff n k i) (fun _ => -1))
  let G := RoleProjectedLabel.degree S U D A v m R
  let B := RoleProjectedLabel.family S U D A v m R
  have hf (a : J) : G (f a) = D k := by rcases a with a | a | a <;> rfl
  have hz : ∑ i, c i • gradeClass _ U (D k)
      (transportGradeFamilies (fun n => S n × Fin 2) (hf i) (B (f i))) = 0 := by
    change (∑ i : J, _) = _
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [Fintype.sum_unique, c, Sum.elim_inl, one_smul]
    change gradeClass _ U (D k) (A k) +
      ((∑ i : Fin (R.size n (D k)), (-R.coeff n k i) •
        gradeClass _ U (D k) (R.head n (D k) i)) + (-1 : ℝ) • gradeClass _ U (D k) (R.pend n k)) = 0
    simp only [neg_smul, Finset.sum_neg_distrib, neg_one_smul]
    rw [R.split n k]
    simp only [one_smul, neg_one_smul]
    abel
  have he := ternaryMixedRole_linearIdentity_ae S U hU G B ν hν j (D k) f hf c hz
  filter_upwards [he] with x hx
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at hx
  simp only [J,f,c,Sum.elim_inl,Sum.elim_inr,Fintype.sum_unique,one_mul,neg_mul,
    Finset.sum_neg_distrib] at hx
  linarith
include hU in
theorem RoleProjectedCatalogue_split_ae
    (hD : ∀ k, 0 < D k)
    (ν : ProbabilityMeasure (ℕ → ℝ)) (hν : RoleProjectedMarginals S U D A v m R ν) :
    ∀ᵐ x ∂(ν : Measure (ℕ → ℝ)), ∀ n k j,
      x (ternaryMixedRoleLabel (RoleProjectedLabel.base S U D A v m R k) j) =
        (∑ i : Fin (R.size n (D k)), R.coeff n k i *
          x (ternaryMixedRoleLabel (RoleProjectedLabel.head S U D A v m R n ⟨⟨D k,hD k⟩,i⟩) j)) +
        x (ternaryMixedRoleLabel (RoleProjectedLabel.pend S U D A v m R n k) j) := by
  simp only [ae_all_iff]
  exact RoleProjectedCatalogue_split_ae_at S U hU D A v m R hD ν hν
end Green17.PhaseHaar
end
section
open Matrix
open scoped BigOperators MatrixOrder
namespace Green17.SymmetricChaos
variable {J K : Type} [Fintype J] [Fintype K]
theorem matrix_posSemidef_of_fiberBlocks (w : J → K) (M : Matrix J J ℝ)
    (hz : ∀ a b, w a ≠ w b → M a b = 0)
    (h : ∀ k, (M.submatrix (fun a : {x // w x = k} => a.val)
      (fun a : {x // w x = k} => a.val)).PosSemidef) :
    M.PosSemidef := by
  classical
  let e := Equiv.sigmaFiberEquiv w
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  constructor
  · ext a b
    rw [Matrix.conjTranspose_apply,star_trivial]
    by_cases he : w a = w b
    · exact congrArg (fun N : Matrix {x // w x = w b} {x // w x = w b} ℝ =>
        N ⟨a,he⟩ ⟨b,rfl⟩) (h (w b)).isHermitian
    · rw [hz b a (Ne.symm he),hz a b he]
  · intro x
    simp only [star_trivial,Matrix.mulVec,dotProduct,Finset.mul_sum]
    have ha (a : J) : (∑ b, x a * (M a b * x b)) =
        ∑ b : {b // w b = w a}, x a * (M a b.val * x b.val) := by
      have hh := Finset.sum_subtype_eq_sum_filter (s := (Finset.univ : Finset J))
        (p := fun b => w b = w a) (fun b => x a * (M a b * x b))
      rw [Finset.subtype_univ, Finset.sum_filter] at hh
      rw [hh]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      by_cases he : w b = w a
      · rw [if_pos he]
      · rw [if_neg he,hz a b (Ne.symm he),zero_mul,mul_zero]
    calc
      _ = ∑ a, ∑ b : {b // w b = w a}, x a * (M a b.val * x b.val) := Finset.sum_congr rfl (fun a _ => ha a)
      _ = ∑ a : Σ k, {b // w b = k}, ∑ b : {b // w b = a.1}, x a.2.val * (M a.2.val b.val * x b.val) := by
        apply Fintype.sum_equiv e.symm
        intro a
        rfl
      _ = ∑ k, ∑ a : {b // w b = k}, ∑ b : {b // w b = k}, x a.val * (M a.val b.val * x b.val) :=
        Fintype.sum_sigma _
      _ ≥ 0 := by
        apply Finset.sum_nonneg
        intro k _
        have hh := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (h k)).2
          (fun a : {b // w b = k} => x a.val)
        simpa only [star_trivial,Matrix.mulVec,dotProduct,Finset.mul_sum,Matrix.submatrix_apply] using hh
end Green17.SymmetricChaos
end
section
open Filter Matrix
open scoped MatrixOrder
namespace Green17.PhaseHaar
open Green17.SymmetricChaos
variable (S : ℕ → Type) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable {J : Type} [Fintype J] [DecidableEq J]
theorem ternaryRoleImage_transport {d e : ℕ} (h : d=e)
    (j : Fin 3) (a : GradeFamilies (fun i => S i × Fin 2) d) :
    transportGradeFamilies _ h (ternaryRoleImage S j a) =
      ternaryRoleImage S j (transportGradeFamilies _ h a) := by
  subst e
  rfl
theorem ternaryMixedGradeCovariance_common_floor (U : Ultrafilter ℕ) (D : ℕ)
    (g : J → Fin (D+1)) (r : J → Fin 3)
    (a : ∀ j, GradeFamilies (fun i => S i × Fin 2) (g j).val) :
    (Matrix.of (fun j k => primitivePairCovariance _ U
      (ternaryRoleImage S (r j) (a j)) (ternaryRoleImage S (r k) (a k))) -
      ((1/2 : ℝ)^D) • Matrix.of (fun j k => primitivePairCovariance _ U (a j) (a k))).PosSemidef := by
  apply matrix_posSemidef_of_fiberBlocks g
  · intro j k hjk
    have he : (g k).val ≠ (g j).val := fun h => hjk ((Fin.ext h).symm)
    simp [primitivePairCovariance,he]
  · intro d
    let T := {j : J // g j = d}
    let b (j : T) := transportGradeFamilies (fun i => S i × Fin 2) (congrArg Fin.val j.property) (a j.val)
    have hq : (1/2 : ℝ)^D ≤ (1/2 : ℝ)^d.val :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have h := ternaryPrimitiveCovariance_common_floor S U d.val
      (fun j : T => r j.val) b ((1/2 : ℝ)^D) hq
    convert h using 1
    ext j k
    simp only [Matrix.submatrix_apply,Matrix.sub_apply,Matrix.of_apply,Matrix.smul_apply]
    have he1 : primitivePairCovariance (fun i => S i × Fin 2) U (a j.val) (a k.val) =
        primitivePairCovariance (fun i => S i × Fin 2) U (b j) (b k) :=
      (primitivePairCovariance_transport _ U _ _ (congrArg Fin.val j.property) (congrArg Fin.val k.property)).symm
    have he2 : primitivePairCovariance (fun i => S i × ternaryPhaseSupport) U
        (ternaryRoleImage S (r j.val) (a j.val)) (ternaryRoleImage S (r k.val) (a k.val)) =
        primitivePairCovariance (fun i => S i × ternaryPhaseSupport) U
          (ternaryRoleImage S (r j.val) (b j)) (ternaryRoleImage S (r k.val) (b k)) := by
      have he := (primitivePairCovariance_transport (fun i => S i × ternaryPhaseSupport) U
        (ternaryRoleImage S (r j.val) (a j.val)) (ternaryRoleImage S (r k.val) (a k.val))
        (congrArg Fin.val j.property) (congrArg Fin.val k.property)).symm
      rw [ternaryRoleImage_transport,ternaryRoleImage_transport] at he
      exact he
    rw [he1,he2]
end Green17.PhaseHaar
end
section
open Matrix Filter
open scoped MatrixOrder
namespace Green17.PhaseHaar
open Green17.SymmetricChaos
variable (S : ℕ → Type) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable {J : Type} [Fintype J] [DecidableEq J]
theorem ternaryGaussianPrefix_commonCov_sub_posSemidef
    (U : Ultrafilter ℕ) (D : ℕ) (g : J → Fin (D+1))
    (a : ∀ j, GradeFamilies (fun i => S i × Fin 2) (g j).val)
    (hA : ∀ j k, primitivePairCovariance _ U (a j) (a k) = if j=k then 1 else 0) :
    (Matrix.of (fun j k : Fin 3 × J => primitivePairCovariance _ U
      (ternaryRoleImage S j.1 (a j.2)) (ternaryRoleImage S k.1 (a k.2))) -
      Green17.GaussianPrefix.commonCov ((1/2 : ℝ)^D)).PosSemidef := by
  have h := ternaryMixedGradeCovariance_common_floor S U D
    (fun j : Fin 3 × J => g j.2) Prod.fst (fun j => a j.2)
  have he :
      ((1/2 : ℝ)^D) • (Matrix.of (fun j k : Fin 3 × J => primitivePairCovariance _ U (a j.2) (a k.2))) =
        Green17.GaussianPrefix.commonCov ((1/2 : ℝ)^D) := by
    ext j k
    rw [Green17.GaussianPrefix.commonCov_apply,Matrix.smul_apply,Matrix.of_apply,smul_eq_mul,hA]
  rw [he] at h
  exact h
end Green17.PhaseHaar
end
section
open Filter MeasureTheory ProbabilityTheory Matrix
open scoped MatrixOrder
namespace Green17.PhaseHaar
open Green17.SymmetricChaos
variable {K : Type} [Encodable K]
variable (S : ℕ → Type) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable (U : Ultrafilter ℕ)
variable (D : K → ℕ) (A : ∀ k, GradeFamilies (fun i => S i × Fin 2) (D k))
variable (v : ∀ d, ℕ → GradeLimit (fun i => S i × Fin 2) U d) (m : ℕ → ℕ → ℕ)
variable (R : RoleProjectionData S U D A v m)
theorem RoleProjectedCatalogue_head_normal {J : Type} [DecidableEq J]
    (n : ℕ) (f : J ↪ RoleProjectedHead S U D A v m R n) (i j : J) :
    primitivePairCovariance _ U (R.head n (f i).1.val (f i).2)
      (R.head n (f j).1.val (f j).2) = if i = j then 1 else 0 := by
  classical
  rcases hi : f i with ⟨⟨di,hdi⟩,ki⟩
  rcases hj : f j with ⟨⟨dj,hdj⟩,kj⟩
  by_cases h : dj=di
  · subst dj
    have he : ki=kj ↔ i=j := by
      constructor
      · intro h'
        apply f.injective
        rw [hi,hj,h']
      · rintro rfl
        cases hi.symm.trans hj
        rfl
    simpa only [he] using R.head_normal n di ki kj
  · have hn : i ≠ j := by
      rintro rfl
      exact h (congrArg (fun q => q.1.val) (hj.symm.trans hi))
    change primitivePairCovariance _ U (R.head n di ki) (R.head n dj kj) = _
    simp only [primitivePairCovariance, dif_neg h, if_neg hn]
theorem RoleProjectedCatalogue_finiteHeadFloor {J : Type} [Fintype J] [DecidableEq J]
    (n b : ℕ) (f : J ↪ RoleProjectedHead S U D A v m R n)
    (hb : ∀ j, (f j).1.val ≤ b) :
    (Matrix.of (fun i j : Fin 3 × J =>
      primitiveListCovariance (fun t => S t × ternaryPhaseSupport) U
        (ternaryMixedRoleDegree (RoleProjectedLabel.degree S U D A v m R))
        (ternaryMixedRoleCatalogue S (RoleProjectedLabel.degree S U D A v m R)
          (RoleProjectedLabel.family S U D A v m R))
        (ternaryMixedRoleLabel (RoleProjectedLabel.head S U D A v m R n (f i.2)) i.1)
        (ternaryMixedRoleLabel (RoleProjectedLabel.head S U D A v m R n (f j.2)) j.1)) -
      Green17.GaussianPrefix.commonCov ((1/2 : ℝ)^b)).PosSemidef := by
  classical
  let g (j : J) : Fin (b+1) := ⟨(f j).1.val, Nat.lt_succ_of_le (hb j)⟩
  let a (j : J) : GradeFamilies (fun i => S i × Fin 2) (g j).val :=
    R.head n (f j).1.val (f j).2
  have ha (i j : J) : primitivePairCovariance _ U (a i) (a j) = if i=j then 1 else 0 :=
    RoleProjectedCatalogue_head_normal S U D A v m R n f i j
  convert ternaryGaussianPrefix_commonCov_sub_posSemidef S U b g a ha using 1
  congr 1
  ext i j
  simp only [Matrix.of_apply, ternaryMixedRole_covariance_label]
  rfl
end Green17.PhaseHaar
end
section
open Filter MeasureTheory ProbabilityTheory Matrix WithLp
namespace Green17.PhaseHaar
open Green17.SymmetricChaos
variable {K : Type} [Encodable K]
variable (S : ℕ → Type) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
variable (D : K → ℕ) (A : ∀ k, GradeFamilies (fun i => S i × Fin 2) (D k))
variable (v : ∀ d, ℕ → GradeLimit (fun i => S i × Fin 2) U d) (m : ℕ → ℕ → ℕ)
variable (R : RoleProjectionData S U D A v m)
variable {J : Type} [Fintype J] [DecidableEq J]
include hU in
theorem RoleProjectedCatalogue_finiteHead_roleLaw (ν : ProbabilityMeasure (ℕ → ℝ))
    (hν : RoleProjectedMarginals S U D A v m R ν) (n : ℕ)
    (f : J ↪ RoleProjectedHead S U D A v m R n) (j : Fin 3) :
    ((ν : Measure (ℕ → ℝ)).map (fun x => toLp 2 (fun p : J =>
      x (ternaryMixedRoleLabel (RoleProjectedLabel.head S U D A v m R n (f p)) j)))) =
      stdGaussian (EuclideanSpace ℝ J) := by
  let idx (p : J) := ternaryMixedRoleLabel (RoleProjectedLabel.head S U D A v m R n (f p)) j
  change ((ν : Measure (ℕ → ℝ)).map (fun x => toLp 2 (fun p : J => x (idx p))) : Measure (EuclideanSpace ℝ J)) = _
  rw [hν J idx, ← multivariateGaussian_zero_one]
  congr 1
  ext p q
  change primitiveListCovariance _ U
    (ternaryMixedRoleDegree (RoleProjectedLabel.degree S U D A v m R))
    (ternaryMixedRoleCatalogue S (RoleProjectedLabel.degree S U D A v m R)
       (RoleProjectedLabel.family S U D A v m R)) (idx p) (idx q) = _
  rw [ternaryMixedRole_sameRoleCovariance S U hU]
  simp only [Matrix.one_apply]
  exact RoleProjectedCatalogue_head_normal S U D A v m R n f p q
end Green17.PhaseHaar
end
section
open Filter MeasureTheory ProbabilityTheory Matrix WithLp
namespace Green17.PhaseHaar
open Green17.SymmetricChaos Green17.ReducingPrefix
variable {K : Type}
variable (S : ℕ → Type) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
variable (D : K → ℕ) (A : ∀ k, GradeFamilies (fun i => S i × Fin 2) (D k))
variable (v : ∀ d, ℕ → GradeLimit (fun i => S i × Fin 2) U d) (m : ℕ → ℕ → ℕ)
variable (R : RoleProjectionData S U D A v m)
include hU in
theorem RoleProjectionData.size_zero_of_window_zero (n d : ℕ) (hm : m n d = 0) :
    R.size n d = 0 := by
  by_contra h
  let j : Fin (R.size n d) := ⟨0,Nat.pos_of_ne_zero h⟩
  have hM := R.head_mem n d j
  have he : ternaryRolePrefix S U d (v d) 0 = ⊥ := by
    unfold ternaryRolePrefix sixOrbitPrefix
    rw [Set.range_eq_empty,Submodule.span_empty]
  rw [hm,he,Submodule.mem_bot] at hM
  have H := R.head_normal n d j j
  rw [primitivePairCovariance_same_grade _ U d,hM,inner_zero_left,mul_zero,if_pos rfl] at H
  exact zero_ne_one H
abbrev RoleProjectedBoundedHead (n b : ℕ) :=
  Σ d : {d : Fin (b+1) // 0 < d.val}, Fin (R.size n d.val.val)
include hU in
theorem exists_projectedHead_finiteEquiv (n b : ℕ)
    (hb : ∀ d, b < d → m n d = 0) :
    ∃ e : RoleProjectedBoundedHead S U D A v m R n b ≃ RoleProjectedHead S U D A v m R n,
      ∀ j, (e j).1.val ≤ b := by
  classical
  let f (j : RoleProjectedBoundedHead S U D A v m R n b) :
      RoleProjectedHead S U D A v m R n := ⟨⟨j.1.val.val,j.1.property⟩,j.2⟩
  have hf : Function.Injective f := by
    rintro ⟨⟨⟨a,ha⟩,ha'⟩,i⟩ ⟨⟨⟨b,hb⟩,hb'⟩,j⟩ H
    have he : a = b := congrArg (fun q => q.1.val) H
    subst b
    have hj : i=j := by simpa only [f,Sigma.mk.inj_iff,heq_eq_eq,true_and] using H
    cases hj
    rfl
  have hs : Function.Surjective f := by
    rintro ⟨⟨d,hd⟩,j⟩
    have hdb : d ≤ b := by
      by_contra! hlt
      have hsz := RoleProjectionData.size_zero_of_window_zero S U hU D A v m R n d (hb d hlt)
      exact Fin.elim0 (Fin.cast hsz j)
    exact ⟨⟨⟨⟨d,Nat.lt_succ_of_le hdb⟩,hd⟩,j⟩,rfl⟩
  refine ⟨Equiv.ofBijective f ⟨hf,hs⟩,?_⟩
  intro j
  exact Nat.le_of_lt_succ j.1.val.isLt
end Green17.PhaseHaar
end
section
open Filter MeasureTheory
open scoped BigOperators InnerProductSpace
namespace Green17.PhaseHaar
open Green17.SymmetricChaos
variable {K : Type}
variable (S : ℕ → Type) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable (U : Ultrafilter ℕ)
variable (D : K → ℕ) (A : ∀ k, GradeFamilies (fun i => S i × Fin 2) (D k))
variable (v : ∀ d, ℕ → GradeLimit (fun i => S i × Fin 2) U d) (m : ℕ → ℕ → ℕ)
variable (R : RoleProjectionData S U D A v m)
theorem RoleProjectionData.pend_zero_of_mem (n : ℕ) (k : K)
    (h : gradeClass _ U (D k) (A k) ∈ ternaryRolePrefix S U (D k) (v (D k)) (m n (D k))) :
    gradeClass _ U (D k) (R.pend n k) = 0 := by
  let P := ternaryRolePrefix S U (D k) (v (D k)) (m n (D k))
  let b := ∑ j : Fin (R.size n (D k)), R.coeff n k j • gradeClass _ U (D k) (R.head n (D k) j)
  have hb : b ∈ P := Submodule.sum_mem _ (fun i _ => P.smul_mem _ (R.head_mem n (D k) i))
  have he : gradeClass _ U (D k) (A k) - b = gradeClass _ U (D k) (R.pend n k) := by
    change gradeClass _ U (D k) (A k) - (∑ j : Fin (R.size n (D k)), R.coeff n k j • gradeClass _ U (D k) (R.head n (D k) j)) = _
    rw [R.split n k]
    abel
  have ht : gradeClass _ U (D k) (R.pend n k) ∈ P ⊓ Pᗮ :=
    ⟨he ▸ P.sub_mem h hb, R.pend_mem n k⟩
  rwa [P.inf_orthogonal_eq_bot, Submodule.mem_bot] at ht
variable [Encodable K]
theorem RoleProjectedCatalogue_pend_zero_ae (hU : (U : Filter ℕ) ≤ atTop)
    (ν : ProbabilityMeasure (ℕ → ℝ)) (hν : RoleProjectedMarginals S U D A v m R ν)
    (n : ℕ) (k : K) (j : Fin 3)
    (h : gradeClass _ U (D k) (A k) ∈ ternaryRolePrefix S U (D k) (v (D k)) (m n (D k))) :
    ∀ᵐ x ∂(ν : Measure (ℕ → ℝ)),
      x (ternaryMixedRoleLabel (RoleProjectedLabel.pend S U D A v m R n k) j) = 0 := by
  have hz := RoleProjectionData.pend_zero_of_mem S U D A v m R n k h
  let G := RoleProjectedLabel.degree S U D A v m R
  let B := RoleProjectedLabel.family S U D A v m R
  let f (_ : Unit) := RoleProjectedLabel.pend S U D A v m R n k
  have hzero : ∑ a : Unit, (1 : ℝ) • gradeClass _ U (D k)
      (transportGradeFamilies (fun i => S i × Fin 2) (show G (f a) = D k from rfl) (B (f a))) = 0 := by
    simp only [Fintype.sum_unique,one_smul]
    change gradeClass _ U (D k) (R.pend n k) = 0
    exact hz
  have hl := ternaryMixedRole_linearIdentity_ae S U hU G B ν hν j (D k) f (fun _ => rfl)
    (fun _ => 1) hzero
  simpa only [Fintype.sum_unique,one_mul] using hl
end Green17.PhaseHaar
end
section
open Filter MeasureTheory
open scoped BigOperators InnerProductSpace
namespace Green17.PhaseHaar
open Green17.SymmetricChaos Green17.ReducingPrefix
variable {K : Type} [Encodable K]
variable (S : ℕ → Type) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable (U : Ultrafilter ℕ)
variable (D : K → ℕ) (A : ∀ k, GradeFamilies (fun i => S i × Fin 2) (D k))
noncomputable def originalWindowGenerators (d i : ℕ) :
    GradeLimit (fun i => S i × Fin 2) U d :=
  ((Function.partialInv (Encodable.encode : K → ℕ) i).elim 0 fun k =>
    if h : D k = d then gradeClass _ U d
      (transportGradeFamilies (fun i => S i × Fin 2) h (A k)) else 0)
theorem originalWindowGenerators_encode (k : K) :
    originalWindowGenerators S U D A (D k) (Encodable.encode k) = gradeClass _ U (D k) (A k) := by
  unfold originalWindowGenerators
  rw [Function.partialInv_left Encodable.encode_injective]
  simp only [Option.elim_some, dif_pos rfl]
  rfl
theorem originalWindowGenerators_primitive
    (hA : ∀ k, gradeClass _ U (D k) (A k) ∈ rolePrimitiveSpace S U (D k)) :
    ∀ d i, originalWindowGenerators S U D A d i ∈ rolePrimitiveSpace S U d := by
  intro d i
  unfold originalWindowGenerators
  cases he : Function.partialInv (Encodable.encode : K → ℕ) i with
  | none => exact (rolePrimitiveSpace S U d).zero_mem
  | some k =>
    dsimp only [Option.elim_some]
    split
    · rename_i h
      subst d
      exact hA k
    · exact (rolePrimitiveSpace S U d).zero_mem
def originalWindowSizes (n d : ℕ) : ℕ := if d ≤ n then n else 0
theorem originalWindowSizes_cutoff (n d : ℕ) (h : n < d) : originalWindowSizes n d = 0 := by
  simp [originalWindowSizes, Nat.not_le.mpr h]
theorem originalWindowSizes_mono (d : ℕ) : Monotone (originalWindowSizes · d) := by
  intro n l h
  by_cases hn : d ≤ n
  · simpa [originalWindowSizes,hn,hn.trans h] using h
  · simp [originalWindowSizes,hn]
theorem originalWindow_contains (n : ℕ) (k : K) (hd : D k ≤ n) (hk : Encodable.encode k < n) :
    gradeClass _ U (D k) (A k) ∈ ternaryRolePrefix S U (D k)
      (originalWindowGenerators S U D A (D k)) (originalWindowSizes n (D k)) := by
  unfold ternaryRolePrefix originalWindowSizes
  rw [if_pos hd,← originalWindowGenerators_encode S U D A k]
  exact sixOrbitPrefix_mem_base _ _ n ⟨Encodable.encode k,hk⟩
theorem ternaryRolePrefix_mono (d : ℕ) (w : ℕ → GradeLimit (fun i => S i × Fin 2) U d) :
    Monotone (ternaryRolePrefix S U d w) := by
  intro n l h
  unfold ternaryRolePrefix sixOrbitPrefix
  apply Submodule.span_mono
  rintro _ ⟨⟨i,j⟩,rfl⟩
  exact ⟨(Fin.castLE h i,j),rfl⟩
variable (R : RoleProjectionData S U D A (originalWindowGenerators S U D A) originalWindowSizes)
theorem originalWindow_recovers_ae (hU : (U : Filter ℕ) ≤ atTop) (hD : ∀ k, 0 < D k)
    (ν : ProbabilityMeasure (ℕ → ℝ))
    (hν : RoleProjectedMarginals S U D A (originalWindowGenerators S U D A) originalWindowSizes R ν) :
    ∀ᵐ x ∂(ν : Measure (ℕ → ℝ)), ∀ (n : ℕ) (k : K) (j : Fin 3), D k ≤ n → Encodable.encode k < n →
      x (ternaryMixedRoleLabel (RoleProjectedLabel.base S U D A _ _ R k) j) =
        ∑ l, R.coeff n k l * x (ternaryMixedRoleLabel
          (RoleProjectedLabel.head S U D A _ _ R n ⟨⟨D k,hD k⟩,l⟩) j) := by
  have hzero (n : ℕ) (k : K) (j : Fin 3) : ∀ᵐ x ∂(ν : Measure (ℕ → ℝ)),
      D k ≤ n → Encodable.encode k < n →
      x (ternaryMixedRoleLabel (RoleProjectedLabel.pend S U D A _ _ R n k) j) = 0 := by
    by_cases h : D k ≤ n ∧ Encodable.encode k < n
    · filter_upwards [RoleProjectedCatalogue_pend_zero_ae S U D A _ _ R hU ν hν n k j
        (originalWindow_contains S U D A n k h.1 h.2)] with x hx
      exact fun _ _ => hx
    · exact Filter.Eventually.of_forall fun _ a b => (h ⟨a,b⟩).elim
  have hzero' : ∀ᵐ x ∂(ν : Measure (ℕ → ℝ)), ∀ n k j, D k ≤ n → Encodable.encode k < n →
      x (ternaryMixedRoleLabel (RoleProjectedLabel.pend S U D A _ _ R n k) j) = 0 := by
    simp only [ae_all_iff]
    exact fun n k j a b => (hzero n k j).mono (fun _ hx => hx a b)
  filter_upwards [RoleProjectedCatalogue_split_ae S U hU D A _ _ R hD ν hν,hzero'] with x hx hz
  intro n k j a b
  simpa only [hz n k j a b,add_zero] using hx n k j
end Green17.PhaseHaar
end
section
open Filter MeasureTheory
open scoped BigOperators InnerProductSpace
namespace Green17.PhaseHaar
open Green17.SymmetricChaos
variable {K : Type} [Encodable K]
variable (S : ℕ → Type) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
variable (D : K → ℕ) (A : ∀ k, GradeFamilies (fun i => S i × Fin 2) (D k))
variable (v : ∀ d, ℕ → GradeLimit (fun i => S i × Fin 2) U d) (m : ℕ → ℕ → ℕ)
variable (R : RoleProjectionData S U D A v m)
include hU in
theorem RoleProjectedCatalogue_ae_in_window
    (ν : ProbabilityMeasure (ℕ → ℝ)) (hν : RoleProjectedMarginals S U D A v m R ν)
    (n : ℕ) (l : RoleProjectedLabel S U D A v m R) (j : Fin 3)
    (d : {d : ℕ // 0 < d}) (hd : RoleProjectedLabel.degree S U D A v m R l = d.val)
    (c : Fin (R.size n d.val) → ℝ)
    (hc : gradeClass _ U d.val
      (transportGradeFamilies (fun i => S i × Fin 2) hd (RoleProjectedLabel.family S U D A v m R l))
      = ∑ a, c a • gradeClass _ U d.val (R.head n d.val a)) :
    ∀ᵐ x ∂(ν : Measure (ℕ → ℝ)), x (ternaryMixedRoleLabel l j) =
      ∑ a, c a * x (ternaryMixedRoleLabel (RoleProjectedLabel.head S U D A v m R n ⟨d,a⟩) j) := by
  classical
  let J := Unit ⊕ Fin (R.size n d.val)
  let f : J → RoleProjectedLabel S U D A v m R :=
    Sum.elim (fun _ => l) (fun a => RoleProjectedLabel.head S U D A v m R n ⟨d,a⟩)
  let b : J → ℝ := Sum.elim (fun _ => 1) (fun a => -c a)
  let D' := RoleProjectedLabel.degree S U D A v m R
  let B' := RoleProjectedLabel.family S U D A v m R
  have hf (a : J) : D' (f a) = d.val := by
    cases a
    · exact hd
    · rfl
  have hz : ∑ a, b a • gradeClass _ U d.val
      (transportGradeFamilies (fun i => S i × Fin 2) (hf a) (B' (f a))) = 0 := by
    change (∑ a : J, _) = _
    rw [Fintype.sum_sum_type]
    simp only [Fintype.sum_unique,b,Sum.elim_inl,one_smul]
    change gradeClass _ U d.val (transportGradeFamilies (fun i => S i × Fin 2) hd (B' l)) +
      (∑ a : Fin (R.size n d.val), (-c a) • gradeClass _ U d.val (R.head n d.val a)) = 0
    rw [hc]
    simp only [neg_smul,Finset.sum_neg_distrib,add_neg_cancel]
  have H := ternaryMixedRole_linearIdentity_ae S U hU D' B' ν hν j d.val f hf b hz
  filter_upwards [H] with x hx
  rw [Fintype.sum_sum_type] at hx
  simp only [Fintype.sum_unique,b,f,Sum.elim_inl,Sum.elim_inr,one_mul,neg_mul,Finset.sum_neg_distrib] at hx
  linarith
include hU in
theorem exists_nestedProjectedIdentities (hm : ∀ d, Monotone (m · d))
    (ν : ProbabilityMeasure (ℕ → ℝ)) (hν : RoleProjectedMarginals S U D A v m R ν) :
    ∃ C : ∀ n l, n ≤ l → ∀ d : PositiveDegree, Fin (R.size n d.val) → Fin (R.size l d.val) → ℝ,
      ∀ᵐ x ∂(ν : Measure (ℕ → ℝ)), ∀ n l (h : n ≤ l) d a j,
        x (ternaryMixedRoleLabel (RoleProjectedLabel.head S U D A v m R n ⟨d,a⟩) j) =
        ∑ b, C n l h d a b * x (ternaryMixedRoleLabel (RoleProjectedLabel.head S U D A v m R l ⟨d,b⟩) j) := by
  classical
  have hC (n l : ℕ) (h : n ≤ l) (d : PositiveDegree) (a : Fin (R.size n d.val)) :=
    R.head_span l d.val _ ((ternaryRolePrefix_mono S U d.val (v d.val) (hm d.val h))
      (R.head_mem n d.val a))
  choose C hC using hC
  refine ⟨C,?_⟩
  have H (n l : ℕ) (d : PositiveDegree) (a : Fin (R.size n d.val)) (j : Fin 3) :
      ∀ᵐ x ∂(ν : Measure (ℕ → ℝ)), ∀ h : n ≤ l,
        x (ternaryMixedRoleLabel (RoleProjectedLabel.head S U D A v m R n ⟨d,a⟩) j) =
        ∑ b, C n l h d a b * x (ternaryMixedRoleLabel (RoleProjectedLabel.head S U D A v m R l ⟨d,b⟩) j) := by
    by_cases h : n ≤ l
    · have hh := RoleProjectedCatalogue_ae_in_window S U hU D A v m R ν hν l
        (RoleProjectedLabel.head S U D A v m R n ⟨d,a⟩) j d rfl (C n l h d a) (hC n l h d a)
      filter_upwards [hh] with x hx
      exact fun _ => hx
    · exact Filter.Eventually.of_forall fun _ h' => (h h').elim
  have H' : ∀ᵐ x ∂(ν : Measure (ℕ → ℝ)), ∀ n l d a j h,
      x (ternaryMixedRoleLabel (RoleProjectedLabel.head S U D A v m R n ⟨d,a⟩) j) =
      ∑ b, C n l h d a b * x (ternaryMixedRoleLabel (RoleProjectedLabel.head S U D A v m R l ⟨d,b⟩) j) := by
    simp only [ae_all_iff]
    intro n l d a j h
    exact (H n l d a j).mono (fun _ hx => hx h)
  exact H'.mono (fun _ hx n l h d a j => hx n l d a j h)
end Green17.PhaseHaar
end
section
open MeasureTheory Filter
open scoped BigOperators
namespace Green17.PhaseHaar
open Green17.SymmetricChaos Green17.PrefixHitting
variable {K : Type} [Encodable K]
variable (S : ℕ → Type) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable (U : Ultrafilter ℕ)
variable (D : K → ℕ) (A : ∀ k, GradeFamilies (fun i => S i × Fin 2) (D k))
variable (v : ∀ d, ℕ → GradeLimit (fun i => S i × Fin 2) U d) (m : ℕ → ℕ → ℕ)
variable (R : RoleProjectionData S U D A v m)
abbrev GaussianHeadCoefficients := ∀ n l, n ≤ l → ∀ d : PositiveDegree,
  Fin (R.size n d.val) → Fin (R.size l d.val) → ℝ
noncomputable def gaussianHeadTransition (C : GaussianHeadCoefficients S U D A v m R)
    (n l : ℕ) (h : n ≤ l) (z : RoleProjectedHead S U D A v m R l → ℝ)
    (k : RoleProjectedHead S U D A v m R n) : ℝ :=
  ∑ b, C n l h k.1 k.2 b * z ⟨k.1,b⟩
theorem measurable_gaussianHeadTransition (C : GaussianHeadCoefficients S U D A v m R)
    (n l : ℕ) (h : n ≤ l) : Measurable (gaussianHeadTransition S U D A v m R C n l h) := by
  apply measurable_pi_iff.mpr
  intro k
  exact Finset.measurable_sum _ fun b _ => measurable_const.mul (measurable_pi_apply (⟨k.1,b⟩ : RoleProjectedHead S U D A v m R l))
def gaussianHeadPath (j : Fin 3) (x : ℕ → ℝ) (n : ℕ)
    (k : RoleProjectedHead S U D A v m R n) : ℝ :=
  x (ternaryMixedRoleLabel (RoleProjectedLabel.head S U D A v m R n k) j)
theorem measurable_gaussianHeadPath (j : Fin 3) : Measurable (gaussianHeadPath S U D A v m R j) :=
  measurable_pi_iff.mpr fun n => measurable_pi_iff.mpr fun k => measurable_pi_apply _
theorem exists_gaussianHeadPath_compatible (hU : (U : Filter ℕ) ≤ atTop)
    (hm : ∀ d, Monotone (m · d)) (ν : ProbabilityMeasure (ℕ → ℝ))
    (hν : RoleProjectedMarginals S U D A v m R ν) :
    ∃ C : GaussianHeadCoefficients S U D A v m R,
      ∀ᵐ x ∂(ν : Measure (ℕ → ℝ)), ∀ j,
        gaussianHeadPath S U D A v m R j x ∈ compatibleHeadPaths (gaussianHeadTransition S U D A v m R C) := by
  obtain ⟨C,hC⟩ := exists_nestedProjectedIdentities S U hU D A v m R hm ν hν
  refine ⟨C,hC.mono ?_⟩
  intro x hx j n l h
  funext k
  exact (hx n l h k.1 k.2 j).symm
variable (C : GaussianHeadCoefficients S U D A v m R)
abbrev GaussianCompatibleHeadPath := compatibleHeadPaths (gaussianHeadTransition S U D A v m R C)
end Green17.PhaseHaar
end
section
open MeasureTheory ProbabilityTheory
open scoped BigOperators Topology
namespace Green17.GaussianPrefix
private theorem pi_const_ac_fin (μ ν : Measure ℝ) [SigmaFinite μ] [SigmaFinite ν]
    (h : μ ≪ ν) (n : ℕ) :
    (Measure.pi fun _ : Fin n => μ) ≪ (Measure.pi fun _ : Fin n => ν) := by
  induction n with
  | zero =>
    rw [Measure.pi_of_empty, Measure.pi_of_empty]
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    have hm := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0).symm.map_eq
    have hn := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => ν) 0).symm.map_eq
    rw [← hm, ← hn]
    exact (h.prod ih).map e.symm.measurable
private theorem pi_const_ac {ι : Type} [Fintype ι] (μ ν : Measure ℝ)
    [SigmaFinite μ] [SigmaFinite ν] (h : μ ≪ ν) :
    (Measure.pi fun _ : ι => μ) ≪ (Measure.pi fun _ : ι => ν) := by
  let e := (Fintype.equivFin ι).symm
  rw [← Measure.pi_map_piCongrLeft e (fun _ => μ),
    ← Measure.pi_map_piCongrLeft e (fun _ => ν)]
  exact (pi_const_ac_fin μ ν h _).map (MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) e).measurable
private theorem stdGaussian_euclidean_eq {ι : Type} [Fintype ι] :
    stdGaussian (EuclideanSpace ℝ ι) =
      (Measure.pi fun _ : ι => gaussianReal 0 1).map (WithLp.toLp 2) := by
  classical
  rw [stdGaussian_eq_map_pi_orthonormalBasis (EuclideanSpace.basisFun ι ℝ)]
  congr 1
  funext x
  exact (EuclideanSpace.basisFun ι ℝ).sum_repr (WithLp.toLp 2 x)
theorem stdGaussian_euclidean_ac_volume {ι : Type} [Fintype ι] :
    (stdGaussian (EuclideanSpace ℝ ι) ≪ volume) ∧
    (volume ≪ stdGaussian (EuclideanSpace ℝ ι)) := by
  rw [stdGaussian_euclidean_eq, ← (PiLp.volume_preserving_toLp ι).map_eq]
  constructor
  · exact (pi_const_ac _ _ (gaussianReal_absolutelyContinuous 0 one_ne_zero)).map
      (PiLp.volume_preserving_toLp ι).measurable
  · exact (pi_const_ac _ _ (gaussianReal_absolutelyContinuous' 0 one_ne_zero)).map
      (PiLp.volume_preserving_toLp ι).measurable
theorem commonDraw_ac_volume {ι : Type} [Fintype ι] (c : ℝ) (hc : 0 < c) :
    (commonDraw (ι := ι) c ≪ volume) ∧ (volume ≪ commonDraw (ι := ι) c) := by
  unfold commonDraw
  have hc' := (Real.sqrt_pos.mpr hc).ne'
  have hm : Measurable (fun x : EuclideanSpace ℝ ι => √c • x) := by fun_prop
  obtain ⟨h₁, h₂⟩ := stdGaussian_euclidean_ac_volume (ι := ι)
  have h₁ := h₁.map hm
  have h₂ := h₂.map hm
  have hmap : (volume : Measure (EuclideanSpace ℝ ι)).map (fun x => √c • x) =
      ENNReal.ofReal |(√c ^ Module.finrank ℝ (EuclideanSpace ℝ ι))⁻¹| • volume :=
    Measure.map_addHaar_smul volume hc'
  rw [hmap] at h₁ h₂
  have hne : ENNReal.ofReal (|(√c ^ Module.finrank ℝ (EuclideanSpace ℝ ι))⁻¹|) ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr (abs_pos.mpr (inv_ne_zero (pow_ne_zero _ hc')))
  exact ⟨h₁.trans Measure.smul_absolutelyContinuous, (Measure.absolutelyContinuous_smul hne).trans h₂⟩
end Green17.GaussianPrefix
end
section
open MeasureTheory Set
open scoped ENNReal Topology
namespace Green17
namespace PrefixHitting
theorem exists_good_shift_neighborhood
    {G : Type} [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [T2Space G] [MeasurableSpace G] [BorelSpace G] [MeasurableAdd₂ G]
    (ν : Measure G) [ν.IsAddLeftInvariant] [ν.InnerRegular] [IsLocallyFiniteMeasure ν]
    (B : Set G) (hB : MeasurableSet B) (hpos : 0 < ν B) :
    ∃ V : Set G, IsOpen V ∧ 0 ∈ V ∧
      ∀ a ∈ V, ∀ b ∈ V, ∀ c ∈ V,
        0 < ν (((a + ·) ⁻¹' B) ∩ ((b + ·) ⁻¹' B) ∩ ((c + ·) ⁻¹' B)) := by
  obtain ⟨K,hKB,hK,hKpos⟩ := hB.exists_lt_isCompact (r := 0) hpos
  have hKtop : ν K ≠ ∞ := hK.measure_lt_top.ne
  have hKmeas : MeasurableSet K := hK.isClosed.measurableSet
  have hKreal : 0 < ν.real K := ENNReal.toReal_pos hKpos.ne' hKtop
  let r := ENNReal.ofReal (ν.real K/4)
  have hr : r ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
  obtain ⟨U,hKU,hU,hUval⟩ := hK.exists_isOpen_lt_add (μ := ν) hr
  have hUtop : ν U ≠ ∞ := (hUval.trans_le le_top).ne
  have hUr : ν.real U < ν.real K + ν.real K/4 := by
    have hu : (ν K+r) ≠ ∞ := ENNReal.add_ne_top.mpr ⟨hKtop,ENNReal.ofReal_ne_top⟩
    have h := (ENNReal.toReal_lt_toReal hUtop hu).2 hUval
    rw [ENNReal.toReal_add hKtop ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity)] at h
    exact h
  have hdiff : ν.real (U \ K) ≤ ν.real K/4 := by
    have h := measureReal_sdiff_add_inter (μ := ν) hKmeas hUtop (s := U)
    rw [inter_eq_right.mpr hKU] at h
    linarith
  have hopen : IsOpen ((fun p : G × G => p.1 + p.2) ⁻¹' U) :=
    hU.preimage (continuous_fst.add continuous_snd)
  have hU0 : ({0} : Set G) ×ˢ K ⊆ (fun p : G × G => p.1+p.2) ⁻¹' U := by
    rintro ⟨a,k⟩ ⟨ha,hk⟩
    change a = 0 at ha
    subst a
    simpa using hKU hk
  obtain ⟨V,W,hV,_,hV0,hKW,hVW⟩ := generalized_tube_lemma isCompact_singleton hK hopen hU0
  refine ⟨V,hV,hV0 (by simp),?_⟩
  intro a ha b hb c hc
  let S (v : G) := (v + ·) ⁻¹' K
  have hLoss (v : G) (hv : v ∈ V) : ν.real (K \ S v) ≤ ν.real K/4 := by
    have hs : K \ S v ⊆ (v + ·) ⁻¹' (U \ K) := by
      intro x hx
      exact ⟨hVW (show (v,x) ∈ V ×ˢ W from ⟨hv,hKW hx.1⟩),hx.2⟩
    have htop : ν ((v + ·) ⁻¹' (U \ K)) ≠ ∞ := by
      rw [measure_preimage_add]
      exact measure_ne_top_of_subset sdiff_subset hUtop
    have hh := (measureReal_mono (μ := ν) hs htop)
    rw [show ν.real ((v + ·) ⁻¹' (U \ K)) = ν.real (U \ K) from
      congrArg ENNReal.toReal (measure_preimage_add ν v _)] at hh
    exact hh.trans hdiff
  let ν' := ν.restrict K
  let : IsFiniteMeasure ν' := ⟨by simpa [ν'] using hK.measure_lt_top (μ := ν)⟩
  have hp : 0 < ν'.real univ := by
    simpa [ν',Measure.real] using hKreal
  have hS (v : G) : MeasurableSet (S v) :=
    ((continuous_const.add continuous_id).measurable) hKmeas
  have hRest (v : G) (hv : v ∈ V) : ν'.real (univ \ S v) ≤ ν'.real univ/4 := by
    have he : (univ \ S v) ∩ K = K \ S v := by ext x; simp [and_comm]
    have hma : MeasurableSet (univ \ S v) := MeasurableSet.univ.diff (hS v)
    unfold ν'
    rw [measureReal_restrict_apply hma,he,measureReal_restrict_apply MeasurableSet.univ,univ_inter]
    exact hLoss v hv
  have hpos' := measureReal_three_accepts_pos ν' univ (S a) (S b) (S c)
    hp (hRest a ha) (hRest b hb) (hRest c hc)
  have hh := ENNReal.toReal_pos_iff.mp hpos' |>.1
  exact hh.trans_le ((Measure.restrict_le_self (μ := ν) (s := K) (S a ∩ S b ∩ S c)) |>.trans (measure_mono (by
    intro z hz
    exact ⟨⟨hKB hz.1.1,hKB hz.1.2⟩,hKB hz.2⟩)))
theorem sameSetHit_common_add
    {G : Type} [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [T2Space G] [MeasurableSpace G] [BorelSpace G] [MeasurableAdd₂ G]
    (μ γ : Measure G) [μ.IsAddLeftInvariant] [μ.InnerRegular] [IsLocallyFiniteMeasure μ]
    [IsProbabilityMeasure γ]
    (ξ : Measure (G × G × G)) [IsProbabilityMeasure ξ]
    (hac : μ ≪ γ)
    (hzero : ∀ V : Set G, IsOpen V → 0 ∈ V → 0 < ξ (V ×ˢ (V ×ˢ V)))
    (B : Set G) (hB : MeasurableSet B) (hpos : 0 < γ B)
    (hrev : γ ≪ μ) :
    0 < (γ.prod ξ) {q | q.2.1+q.1 ∈ B ∧ q.2.2.1+q.1 ∈ B ∧ q.2.2.2+q.1 ∈ B} := by
  have hmpos : 0 < μ B := by
    by_contra! h
    exact hpos.ne' (hrev (nonpos_iff_eq_zero.mp h))
  obtain ⟨V,hV,hV0,hVhit⟩ := exists_good_shift_neighborhood μ B hB hmpos
  let A : Set (G × (G × G × G)) :=
    {q | q.2.1+q.1 ∈ B ∧ q.2.2.1+q.1 ∈ B ∧ q.2.2.2+q.1 ∈ B}
  have hA : MeasurableSet A := by
    change MeasurableSet
      (((fun q : G × (G × G × G) => q.2.1+q.1) ⁻¹' B) ∩
        (((fun q : G × (G × G × G) => q.2.2.1+q.1) ⁻¹' B) ∩
        ((fun q : G × (G × G × G) => q.2.2.2+q.1) ⁻¹' B)))
    exact (hB.preimage (by fun_prop)).inter ((hB.preimage (by fun_prop)).inter (hB.preimage (by fun_prop)))
  rw [show {q : G × (G × G × G) | _} = A from rfl, Measure.prod_apply_symm hA]
  let J (s : G × G × G) := γ ((fun x : G => (x,s)) ⁻¹' A)
  have hJ : Measurable J := measurable_measure_prodMk_right hA
  rw [lintegral_pos_iff_support hJ]
  refine (hzero V hV hV0).trans_le (measure_mono ?_)
  intro s hs
  have H := hVhit s.1 hs.1 s.2.1 hs.2.1 s.2.2 hs.2.2
  have He : ((fun x : G => (x,s)) ⁻¹' A) =
      ((s.1+·) ⁻¹' B) ∩ ((s.2.1+·) ⁻¹' B) ∩ ((s.2.2+·) ⁻¹' B) := by
    ext x
    simp only [A,mem_preimage,mem_inter_iff,mem_ofPred_eq]
    tauto
  change J s ≠ 0
  intro he
  exact H.ne' (He ▸ hac he)
end PrefixHitting
end Green17
end
section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology
namespace Green17.GaussianPrefix
variable {ι : Type} [Fintype ι]
def role (j : Fin 3) (x : EuclideanSpace ℝ (Fin 3 × ι)) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i => x (j,i))
omit [Fintype ι] in
theorem continuous_role (j : Fin 3) : Continuous (role (ι := ι) j) := by
  unfold role
  exact (PiLp.continuous_toLp 2 (β := fun _ : ι => ℝ)).comp
    (continuous_pi fun _ => (EuclideanSpace.proj _).continuous)
omit [Fintype ι] in
@[simp] theorem role_zero (j : Fin 3) :
    role (ι := ι) j 0 = 0 := by ext i; rfl
end Green17.GaussianPrefix
end
section
open MeasureTheory Set
open scoped ENNReal Topology
namespace Green17.PrefixHitting
theorem sameSetHit_prod_common_add
    {G E : Type}
    [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [MeasurableAdd₂ G]
    [AddGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [T2Space E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] [MeasurableAdd₂ E]
    (μG γG : Measure G) (μE γE : Measure E)
    [IsProbabilityMeasure γG] [IsProbabilityMeasure γE]
    [SigmaFinite μG] [SigmaFinite μE]
    [(μG.prod μE).IsAddLeftInvariant] [(μG.prod μE).InnerRegular]
    [IsLocallyFiniteMeasure (μG.prod μE)]
    (ξG : Measure (G × G × G)) (ξE : Measure (E × E × E))
    [IsProbabilityMeasure ξG] [IsProbabilityMeasure ξE]
    (hG : μG ≪ γG) (hG' : γG ≪ μG)
    (hE : μE ≪ γE) (hE' : γE ≪ μE)
    (hsG : chargesNeighborhoods ξG (0,0,0))
    (hsE : chargesNeighborhoods ξE (0,0,0))
    (B : Set (G × E)) (hm : MeasurableSet B) (hp : 0 < (γG.prod γE) B) :
    0 < ((γG.prod γE).prod (ξG.prod ξE))
      {q | (q.2.1.1 + q.1.1, q.2.2.1 + q.1.2) ∈ B ∧
        (q.2.1.2.1 + q.1.1, q.2.2.2.1 + q.1.2) ∈ B ∧
        (q.2.1.2.2 + q.1.1, q.2.2.2.2 + q.1.2) ∈ B} := by
  let T := (G × G × G) × (E × E × E)
  let W := G × E
  let f : T → W × W × W := fun z =>
    ((z.1.1,z.2.1),(z.1.2.1,z.2.2.1),(z.1.2.2,z.2.2.2))
  have hf : Continuous f := by dsimp [f]; fun_prop
  let ξ := (ξG.prod ξE).map f
  have : IsProbabilityMeasure ξ :=
    (Measure.isProbabilityMeasure_map_iff hf.measurable.aemeasurable).mpr inferInstance
  have hs : chargesNeighborhoods ξ (0,0,0) := by
    have h := chargesNeighborhoods_prod ξG ξE (0,0,0) (0,0,0) hsG hsE
    exact chargesNeighborhoods_map _ f hf.measurable hf _ h
  have HH := sameSetHit_common_add (μG.prod μE) (γG.prod γE) ξ (hG.prod hE)
    (triple_zero_neighborhood ξ hs) B hm hp (hG'.prod hE')
  let D : Set (W × (W × W × W)) := {q |
    q.2.1 + q.1 ∈ B ∧ q.2.2.1 + q.1 ∈ B ∧ q.2.2.2 + q.1 ∈ B}
  have hD : MeasurableSet D := (hm.preimage (by fun_prop)).inter
    ((hm.preimage (by fun_prop)).inter (hm.preimage (by fun_prop)))
  change 0 < ((γG.prod γE).prod ξ) D at HH
  rw [show (γG.prod γE).prod ξ = ((γG.prod γE).prod (ξG.prod ξE)).map (Prod.map id f) by
    simpa [ξ] using (Measure.map_prod_map (γG.prod γE) (ξG.prod ξE) measurable_id hf.measurable),
    Measure.map_apply (measurable_id.prodMap hf.measurable) hD] at HH
  exact HH
end Green17.PrefixHitting
end
section
open MeasureTheory Set
open scoped ENNReal
namespace Green17.PrefixHitting
theorem sameSetHit_product_of_common_splits
    {G E : Type}
    [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [MeasurableAdd₂ G]
    [AddGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E] [T2Space E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] [MeasurableAdd₂ E]
    (μG γG : Measure G) (μE γE : Measure E)
    [IsProbabilityMeasure γG] [IsProbabilityMeasure γE] [SigmaFinite μG] [SigmaFinite μE]
    [(μG.prod μE).IsAddLeftInvariant] [(μG.prod μE).InnerRegular]
    [IsLocallyFiniteMeasure (μG.prod μE)]
    (ξG : Measure (G × G × G)) (ξE : Measure (E × E × E))
    [IsProbabilityMeasure ξG] [IsProbabilityMeasure ξE]
    (hG : μG ≪ γG) (hG' : γG ≪ μG) (hE : μE ≪ γE) (hE' : γE ≪ μE)
    (hsG : chargesNeighborhoods ξG (0,0,0)) (hsE : chargesNeighborhoods ξE (0,0,0))
    (B : Set (G × E)) (hm : MeasurableSet B) (hp : 0 < (γG.prod γE) B) :
    0 < (((γG.prod ξG).map (fun q => (q.2.1+q.1,q.2.2.1+q.1,q.2.2.2+q.1))).prod
      ((γE.prod ξE).map (fun q => (q.2.1+q.1,q.2.2.1+q.1,q.2.2.2+q.1))))
      {q | (q.1.1,q.2.1) ∈ B ∧ (q.1.2.1,q.2.2.1) ∈ B ∧ (q.1.2.2,q.2.2.2) ∈ B} := by
  let FG : G × (G × G × G) → G × G × G := fun q => (q.2.1+q.1,q.2.2.1+q.1,q.2.2.2+q.1)
  let FE : E × (E × E × E) → E × E × E := fun q => (q.2.1+q.1,q.2.2.1+q.1,q.2.2.2+q.1)
  have hg : Measurable FG := by dsimp [FG]; fun_prop
  have he : Measurable FE := by dsimp [FE]; fun_prop
  let T : Set ((G × G × G) × (E × E × E)) :=
    {q | (q.1.1,q.2.1) ∈ B ∧ (q.1.2.1,q.2.2.1) ∈ B ∧ (q.1.2.2,q.2.2.2) ∈ B}
  have hT : MeasurableSet T := (hm.preimage (by fun_prop)).inter
    ((hm.preimage (by fun_prop)).inter (hm.preimage (by fun_prop)))
  change 0 < (((γG.prod ξG).map FG).prod ((γE.prod ξE).map FE)) T
  rw [Measure.map_prod_map _ _ hg he]
  let f : ((G×E) × ((G×G×G)×(E×E×E))) → _ :=
    fun q => ((q.1.1,q.2.1),(q.1.2,q.2.2))
  have hf : MeasurePreserving f ((γG.prod γE).prod (ξG.prod ξE)) ((γG.prod ξG).prod (γE.prod ξE)) :=
    measurePreserving_interleave γG γE ξG ξE
  rw [← hf.map_eq,Measure.map_map (hg.prodMap he) hf.measurable,
    Measure.map_apply ((hg.prodMap he).comp hf.measurable) hT]
  exact sameSetHit_prod_common_add μG γG μE γE ξG ξE hG hG' hE hE' hsG hsE B hm hp
end Green17.PrefixHitting
end
section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology
namespace Green17.PrefixHitting
theorem map_roles_of_common_split {K W : Type}
    [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]
    [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]
    [AddCommGroup W] [TopologicalSpace W] [IsTopologicalAddGroup W]
    [SecondCountableTopology W] [MeasurableSpace W] [BorelSpace W]
    (μ : Measure K) [IsProbabilityMeasure μ] (ν : Measure W) [IsProbabilityMeasure ν]
    (law : Measure W) (D : K → W) (hD : Continuous D)
    (r : W →+ (K × K × K)) (hr : Continuous r)
    (hdiag : ∀ x, r (D x) = (x,x,x))
    (hLaw : (μ.prod ν).map (fun q => D q.1 + q.2) = law) :
    law.map r = (μ.prod (ν.map r)).map (fun q =>
      (q.2.1+q.1,q.2.2.1+q.1,q.2.2.2+q.1)) := by
  rw [← hLaw,Measure.map_map hr.measurable (by fun_prop)]
  rw [show μ.prod (ν.map r) = (μ.prod ν).map (Prod.map id r) by
    simpa only [Measure.map_id] using Measure.map_prod_map μ ν measurable_id hr.measurable]
  rw [Measure.map_map (by fun_prop) (measurable_id.prodMap hr.measurable)]
  congr 1
  funext q
  simp only [Function.comp_apply,map_add,hdiag]
  exact Prod.ext (add_comm _ _) (Prod.ext (add_comm _ _) (add_comm _ _))
open PhaseHaar GaussianPrefix
variable {G S B ι : Type} [AddCommGroup G] [Countable G] [AddCommGroup B]
  [Fintype ι] [DecidableEq ι]
noncomputable def allPhaseRoles (F : G →+ (S → B)) (L : Set (Fin 3 → S)) :
    phaseDual (phaseResonance F L) →+ (phaseDual (⊥ : AddSubgroup G) ×
      phaseDual (⊥ : AddSubgroup G) × phaseDual (⊥ : AddSubgroup G)) :=
  (phaseRole F L 0).prod ((phaseRole F L 1).prod (phaseRole F L 2))
omit [Countable G] in
theorem continuous_allPhaseRoles (F : G →+ (S → B)) (L : Set (Fin 3 → S)) :
    Continuous (allPhaseRoles F L) := by
  have hf (j : Fin 3) : Continuous (phaseRole F L j) := by
    unfold phaseRole
    exact continuous_pullbackPhase _ _ _ _
  change Continuous (fun x => (phaseRole F L 0 x,phaseRole F L 1 x,phaseRole F L 2 x))
  exact (hf 0).prodMk ((hf 1).prodMk (hf 2))
def allGaussianRoles :
    EuclideanSpace ℝ (Fin 3 × ι) →+ (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) where
  toFun x := (role 0 x,role 1 x,role 2 x)
  map_zero' := by simp
  map_add' x y := by
    have hr (j : Fin 3) : role j (x+y) = role j x + role j y := by ext k; rfl
    simp [hr]
omit [Fintype ι] [DecidableEq ι] in
theorem continuous_allGaussianRoles : Continuous (allGaussianRoles (ι := ι)) :=
  (continuous_role 0).prodMk ((continuous_role 1).prodMk (continuous_role 2))
theorem phase_gaussian_sameSet
    (F : G →+ (S → B)) (hF : Function.Injective F)
    (L : Set (Fin 3 → S)) (hL : ∀ s, (fun _ => s) ∈ L)
    (c : ℝ) (hc : 0 < c) (cov : Matrix (Fin 3 × ι) (Fin 3 × ι) ℝ)
    (hcov : (cov - commonCov c).PosSemidef)
    (W : Set (phaseDual (⊥ : AddSubgroup G) × EuclideanSpace ℝ ι)) (hW : MeasurableSet W)
    (hpos : 0 < ((phaseHaar (⊥ : AddSubgroup G)).prod (commonDraw (ι := ι) c)) W) :
    0 < (((phaseHaar (phaseResonance F L)).map (allPhaseRoles F L)).prod
      ((multivariateGaussian 0 cov).map allGaussianRoles))
        {q | (q.1.1,q.2.1) ∈ W ∧ (q.1.2.1,q.2.2.1) ∈ W ∧ (q.1.2.2,q.2.2.2) ∈ W} := by
  let γG := phaseHaar (⊥ : AddSubgroup G)
  let γE := commonDraw (ι := ι) c
  let lawG := phaseHaar (phaseResonance F L)
  let lawE := multivariateGaussian 0 cov
  let νE := multivariateGaussian 0 (cov - commonCov c)
  let rG := allPhaseRoles F L
  let rE := allGaussianRoles (ι := ι)
  let νG' := lawG.map rG
  let νE' := νE.map rE
  have : IsProbabilityMeasure γE := commonDraw_isProbability c
  have hrG : Continuous rG := continuous_allPhaseRoles F L
  have hrE : Continuous rE := continuous_allGaussianRoles
  have : IsProbabilityMeasure νG' :=
    (Measure.isProbabilityMeasure_map_iff hrG.measurable.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure νE' :=
    (Measure.isProbabilityMeasure_map_iff hrE.measurable.aemeasurable).mpr inferInstance
  have hsG : chargesNeighborhoods νG' (0,0,0) := by
    have h := chargesNeighborhoods_map lawG rG hrG.measurable hrG 0
      (phaseHaar_charges_zero (phaseResonance F L))
    simpa only [map_zero, Prod.zero_eq_mk] using h
  have hsE : chargesNeighborhoods νE' (0,0,0) := by
    have h := chargesNeighborhoods_map νE rE hrE.measurable hrE 0
      (fun U hU hu => multivariateGaussian_zero_neighborhood_pos _ (hU.mem_nhds hu))
    simpa only [map_zero, Prod.zero_eq_mk] using h
  obtain ⟨he,he'⟩ := commonDraw_ac_volume (ι := ι) c hc
  have hgTransfer := map_roles_of_common_split γG lawG lawG (phaseDiagonal F hF L hL)
    (continuous_pullbackPhase _ _ _ _) rG hrG
    (fun x => by
      change (phaseRole F L 0 (phaseDiagonal F hF L hL x),
        phaseRole F L 1 (phaseDiagonal F hF L hL x),phaseRole F L 2 (phaseDiagonal F hF L hL x)) = _
      simp only [phaseRole_diagonal]) (map_phase_common_add F hF L hL)
  have heTransfer := map_roles_of_common_split γE νE lawE (repeatMap (J := Fin 3) (ι := ι))
    repeatMap.continuous rE hrE
    (fun _ => rfl) (common_residual_split c hc.le cov hcov)
  change 0 < ((lawG.map rG).prod (lawE.map rE)) _
  rw [hgTransfer,heTransfer]
  exact sameSetHit_product_of_common_splits γG γG volume γE νG' νE' .rfl .rfl he' he hsG hsE W hW hpos
end Green17.PrefixHitting
end
section
open Filter MeasureTheory ProbabilityTheory Matrix WithLp
open scoped MatrixOrder Topology ENNReal
namespace Green17.PhaseHaar
open Green17.SymmetricChaos Green17.PrefixHitting Green17.GaussianPrefix
variable {K : Type} [Encodable K]
variable (S : ℕ → Type) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable (U : Ultrafilter ℕ)
variable (D : K → ℕ) (A : ∀ k, GradeFamilies (fun i => S i × Fin 2) (D k))
variable (v : ∀ d, ℕ → GradeLimit (fun i => S i × Fin 2) U d) (m : ℕ → ℕ → ℕ)
variable (R : RoleProjectionData S U D A v m)
variable {J : Type} [Fintype J] [DecidableEq J]
noncomputable def projectedFiniteHead (n : ℕ) (f : J ↪ RoleProjectedHead S U D A v m R n)
    (x : ℕ → ℝ) : EuclideanSpace ℝ (Fin 3 × J) :=
  toLp 2 (fun p => x (ternaryMixedRoleLabel (RoleProjectedLabel.head S U D A v m R n (f p.2)) p.1))
variable {G L B : Type} [AddCommGroup G] [Countable G] [AddCommGroup B]
theorem RoleProjectedCatalogue_phaseRaw_sameSet (ν : ProbabilityMeasure (ℕ → ℝ))
    (hν : RoleProjectedMarginals S U D A v m R ν) (n b a : ℕ)
    (f : J ↪ RoleProjectedHead S U D A v m R n) (hb : ∀ j, (f j).1.val ≤ b)
    (F : G →+ (L → B)) (hF : Function.Injective F)
    (P : Set (Fin 3 → L)) (hP : ∀ s, (fun _ => s) ∈ P)
    (β : Measure (Fin a → Fin 3)) [SFinite β]
    (W : Set ((phaseDual (⊥ : AddSubgroup G) × EuclideanSpace ℝ J) × (Fin a → Fin 3)))
    (hW : MeasurableSet W)
    (hpos : 0 < (((phaseHaar (⊥ : AddSubgroup G)).prod (stdGaussian (EuclideanSpace ℝ J))).prod β) W) :
    0 < ((((phaseHaar (phaseResonance F P)).map (allPhaseRoles F P)).prod
      (((ν : Measure (ℕ → ℝ)).map (projectedFiniteHead S U D A v m R n f)).map
        allGaussianRoles)).prod
        (Measure.pi (fun _ : Fin a => (ternaryPhaseProbability : Measure ternaryPhaseSupport))))
      {q | ((q.1.1.1,q.1.2.1), fun i => (q.2 i).val 0) ∈ W ∧
        ((q.1.1.2.1,q.1.2.2.1), fun i => (q.2 i).val 1) ∈ W ∧
        ((q.1.1.2.2,q.1.2.2.2), fun i => (q.2 i).val 2) ∈ W} := by
  let γ := phaseHaar (⊥ : AddSubgroup G)
  let c : ℝ := (1/2)^b
  let idx (p : Fin 3 × J) := ternaryMixedRoleLabel
    (RoleProjectedLabel.head S U D A v m R n (f p.2)) p.1
  let C : Matrix (Fin 3 × J) (Fin 3 × J) ℝ :=
    Matrix.of (primitiveListCovariance _ U
      (ternaryMixedRoleDegree (RoleProjectedLabel.degree S U D A v m R) ∘ idx)
      (fun j => ternaryMixedRoleCatalogue S (RoleProjectedLabel.degree S U D A v m R)
        (RoleProjectedLabel.family S U D A v m R) (idx j)))
  have hc : 0 < c := by dsimp [c]; positivity
  have hC : (C - commonCov c).PosSemidef :=
    RoleProjectedCatalogue_finiteHeadFloor S U D A v m R n b f hb
  have hm : (ν : Measure (ℕ → ℝ)).map (projectedFiniteHead S U D A v m R n f) =
      multivariateGaussian 0 C := hν (Fin 3 × J) idx
  have := commonDraw_isProbability (ι := J) c
  have hac : (stdGaussian (EuclideanSpace ℝ J)) ≪ commonDraw c :=
    stdGaussian_euclidean_ac_volume.1.trans (commonDraw_ac_volume c hc).2
  rw [hm]
  let X (j : Fin 3) (q : (phaseDual (⊥ : AddSubgroup G) × phaseDual (⊥ : AddSubgroup G)
      × phaseDual (⊥ : AddSubgroup G)) ×
      (EuclideanSpace ℝ J × EuclideanSpace ℝ J × EuclideanSpace ℝ J)) :=
    if j = 0 then (q.1.1,q.2.1) else if j = 1 then (q.1.2.1,q.2.2.1) else (q.1.2.2,q.2.2.2)
  have hall (p : Fin 3 → Prop) : (∀ j, p j) ↔ p 0 ∧ p 1 ∧ p 2 := by
    refine ⟨fun h => ⟨h 0,h 1,h 2⟩,?_⟩
    intro h j
    fin_cases j
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  let Y (j : Fin 3) (q : Fin a → ternaryPhaseSupport) := fun i => (q i).val j
  have hX (V : Set _) (hV : MeasurableSet V) (hp : 0 < (γ.prod (stdGaussian (EuclideanSpace ℝ J))) V) :
      0 < (((phaseHaar (phaseResonance F P)).map (allPhaseRoles F P)).prod
        ((multivariateGaussian 0 C).map allGaussianRoles)) {q | ∀ j, X j q ∈ V} := by
    have hpos' : 0 < (γ.prod (commonDraw c)) V := by
      by_contra! hz
      exact hp.ne' ((Measure.AbsolutelyContinuous.rfl.prod hac) (nonpos_iff_eq_zero.mp hz))
    have h := phase_gaussian_sameSet F hF P hP c hc C hC V hV hpos'
    simpa [hall,X] using h
  have hY (w : Fin a → Fin 3) :
      0 < (Measure.pi (fun _ : Fin a => (ternaryPhaseProbability : Measure ternaryPhaseSupport)))
        {q | ∀ j, Y j q = w} := by
    rw [show _ = (1/6 : ℝ≥0∞)^a from ternaryRawPrefix_diagonal_mass a w]
    exact pos_iff_ne_zero.mpr (pow_ne_zero _ (by norm_num : (1/6 : ℝ≥0∞) ≠ 0))
  simpa [hall,X,Y] using
    (sameSetHit_prod_discreteDiagonal _ β _ _ X Y hX hY W hW hpos)
end Green17.PhaseHaar
end
section
open MeasureTheory ProbabilityTheory Filter WithLp
open scoped BigOperators
namespace Green17.PhaseHaar
open Green17.SymmetricChaos Green17.PrefixHitting
variable {K : Type} [Encodable K]
variable (S : ℕ → Type) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable (U : Ultrafilter ℕ)
variable (D : K → ℕ) (A : ∀ k, GradeFamilies (fun i => S i × Fin 2) (D k))
variable (R : RoleProjectionData S U D A (originalWindowGenerators S U D A) originalWindowSizes)
theorem gaussianHeadPath_sameMarginal_at (hU : (U : Filter ℕ) ≤ atTop)
    (ν : ProbabilityMeasure (ℕ → ℝ)) (hν : RoleProjectedMarginals S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R ν)
    (n : ℕ) (j l : Fin 3) :
    ((ν : Measure (ℕ → ℝ)).map (fun x => gaussianHeadPath S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R j x n)) =
      ((ν : Measure (ℕ → ℝ)).map (fun x => gaussianHeadPath S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R l x n)) := by
  classical
  obtain ⟨e,_⟩ := exists_projectedHead_finiteEquiv S U hU D A (originalWindowGenerators S U D A) (originalWindowSizes) R n n (originalWindowSizes_cutoff n)
  let J := RoleProjectedBoundedHead S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R n n
  letI : Fintype J := inferInstance
  letI : DecidableEq J := Classical.decEq _
  let b (x : EuclideanSpace ℝ J) (a : RoleProjectedHead S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R n) := x (e.symm a)
  have hb : Measurable b := measurable_pi_iff.mpr fun a => (PiLp.continuous_apply _ _ _).measurable
  let Q (p : Fin 3) (x : ℕ → ℝ) : EuclideanSpace ℝ J :=
    toLp 2 (fun a => x (ternaryMixedRoleLabel (RoleProjectedLabel.head S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R n (e a)) p))
  have hQ (p : Fin 3) : Measurable (Q p) :=
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => continuous_apply _)).measurable
  have he (p : Fin 3) : (fun x => gaussianHeadPath S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R p x n) = b ∘ Q p := by
    funext x a
    simp [b,Q,gaussianHeadPath]
  have hq (p : Fin 3) : (ν : Measure (ℕ → ℝ)).map (Q p) = stdGaussian (EuclideanSpace ℝ J) :=
    RoleProjectedCatalogue_finiteHead_roleLaw S U hU D A (originalWindowGenerators S U D A) (originalWindowSizes) R ν hν n e.toEmbedding p
  rw [he j,he l,← Measure.map_map hb (hQ j),← Measure.map_map hb (hQ l),hq j,hq l]
theorem exists_gaussianTerminal (hU : (U : Filter ℕ) ≤ atTop)
    (ν : ProbabilityMeasure (ℕ → ℝ)) (hν : RoleProjectedMarginals S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R ν) :
    ∃ C : GaussianHeadCoefficients S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R,
    ∃ X : Fin 3 → (ℕ → ℝ) → GaussianCompatibleHeadPath S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R C,
      (∀ j, Measurable (X j)) ∧
      (∀ j, (Subtype.val ∘ X j) =ᵐ[(ν : Measure (ℕ → ℝ))] gaussianHeadPath S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R j) ∧
      ∀ j l, (ν : Measure (ℕ → ℝ)).map (X j) = (ν : Measure (ℕ → ℝ)).map (X l) := by
  obtain ⟨C,hC⟩ := exists_gaussianHeadPath_compatible S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R hU originalWindowSizes_mono ν hν
  let r := gaussianHeadTransition S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R C
  have hr := measurable_gaussianHeadTransition S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R C
  let z : compatibleHeadPaths r := ⟨fun _ _ => 0,fun n l h => by
    funext a
    simp [r,gaussianHeadTransition]⟩
  have H (j : Fin 3) := exists_compatibleHeadLift r hr (ν : Measure (ℕ → ℝ))
    (gaussianHeadPath S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R j) (measurable_gaussianHeadPath S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R j) z
    (hC.mono fun _ hx => hx j)
  choose X hX hXa using H
  refine ⟨C,X,hX,hXa,?_⟩
  intro j l
  have : IsProbabilityMeasure ((ν : Measure (ℕ → ℝ)).map (X j)) :=
    (Measure.isProbabilityMeasure_map_iff (hX j).aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure ((ν : Measure (ℕ → ℝ)).map (X l)) :=
    (Measure.isProbabilityMeasure_map_iff (hX l).aemeasurable).mpr inferInstance
  apply compatibleHead_measure_ext r hr
  intro n
  rw [Measure.map_map (measurable_compatibleHead r n) (hX j),
      Measure.map_map (measurable_compatibleHead r n) (hX l)]
  have HE (p : Fin 3) : compatibleHead r n ∘ X p =ᵐ[(ν : Measure (ℕ → ℝ))]
      (fun x => gaussianHeadPath S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R p x n) := (hXa p).mono fun _ hx => congrFun hx n
  rw [Measure.map_congr (HE j),Measure.map_congr (HE l)]
  exact gaussianHeadPath_sameMarginal_at S U D A R hU ν hν n j l
noncomputable def gaussianTerminalOriginal (C : GaussianHeadCoefficients S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R) (hD : ∀ k, 0 < D k)
    (z : GaussianCompatibleHeadPath S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R C) (k : K) : ℝ :=
  let n := max (D k) (Encodable.encode k + 1)
  ∑ j, R.coeff n k j * z.val n ⟨⟨D k,hD k⟩,j⟩
theorem measurable_gaussianTerminalOriginal (C : GaussianHeadCoefficients S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R) (hD : ∀ k, 0 < D k) : Measurable (gaussianTerminalOriginal S U D A R C hD) := by
  apply measurable_pi_iff.mpr
  intro k
  unfold gaussianTerminalOriginal
  refine Finset.measurable_sum _ fun j _ => measurable_const.mul ?_
  exact (measurable_pi_apply (⟨⟨D k,hD k⟩,j⟩ : RoleProjectedHead S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R
      (max (D k) (Encodable.encode k + 1)))).comp
    (measurable_compatibleHead (gaussianHeadTransition S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R C) _)
noncomputable def gaussianTerminalTail (C : GaussianHeadCoefficients S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R) (hD : ∀ k, 0 < D k) (n : ℕ)
    (z : GaussianCompatibleHeadPath S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R C) (k : K) : ℝ :=
  gaussianTerminalOriginal S U D A R C hD z k -
    ∑ j, R.coeff n k j * z.val n ⟨⟨D k,hD k⟩,j⟩
theorem measurable_gaussianTerminalTail (C : GaussianHeadCoefficients S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R) (hD : ∀ k, 0 < D k) (n : ℕ) :
    Measurable (gaussianTerminalTail S U D A R C hD n) := by
  apply measurable_pi_iff.mpr
  intro k
  refine ((measurable_pi_apply k).comp (measurable_gaussianTerminalOriginal S U D A R C hD)).sub ?_
  refine Finset.measurable_sum _ fun j _ => measurable_const.mul ?_
  exact (measurable_pi_apply (⟨⟨D k,hD k⟩,j⟩ : RoleProjectedHead S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R n)).comp
    (measurable_compatibleHead (gaussianHeadTransition S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R C) n)
theorem gaussianTerminalOriginal_actual (C : GaussianHeadCoefficients S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R) (hD : ∀ k, 0 < D k) (hU : (U : Filter ℕ) ≤ atTop)
    (ν : ProbabilityMeasure (ℕ → ℝ)) (hν : RoleProjectedMarginals S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R ν)
    (j : Fin 3) (X : (ℕ → ℝ) → GaussianCompatibleHeadPath S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R C)
    (hX : (Subtype.val ∘ X) =ᵐ[(ν : Measure (ℕ → ℝ))] gaussianHeadPath S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R j) :
    ∀ᵐ x ∂(ν : Measure (ℕ → ℝ)), ∀ k,
      gaussianTerminalOriginal S U D A R C hD (X x) k =
        x (ternaryMixedRoleLabel (RoleProjectedLabel.base S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R k) j) := by
  filter_upwards [hX,originalWindow_recovers_ae S U D A R hU hD ν hν] with x hx hrec
  intro k
  let n := max (D k) (Encodable.encode k + 1)
  change (∑ a, R.coeff n k a * (X x).val n ⟨⟨D k,hD k⟩,a⟩) = _
  change (X x).val = _ at hx
  rw [hx]
  exact (hrec n k j (Nat.le_max_left _ _) ((Nat.lt_succ_self _).trans_le (Nat.le_max_right _ _))).symm
theorem gaussianTerminalTail_actual (C : GaussianHeadCoefficients S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R) (hD : ∀ k, 0 < D k) (hU : (U : Filter ℕ) ≤ atTop)
    (ν : ProbabilityMeasure (ℕ → ℝ)) (hν : RoleProjectedMarginals S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R ν)
    (j : Fin 3) (X : (ℕ → ℝ) → GaussianCompatibleHeadPath S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R C)
    (hX : (Subtype.val ∘ X) =ᵐ[(ν : Measure (ℕ → ℝ))] gaussianHeadPath S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R j) :
    ∀ᵐ x ∂(ν : Measure (ℕ → ℝ)), ∀ n k,
      gaussianTerminalTail S U D A R C hD n (X x) k =
        x (ternaryMixedRoleLabel (RoleProjectedLabel.pend S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R n k) j) := by
  filter_upwards [hX,gaussianTerminalOriginal_actual S U D A R C hD hU ν hν j X hX,
    RoleProjectedCatalogue_split_ae S U hU D A (originalWindowGenerators S U D A) (originalWindowSizes) R hD ν hν] with x hx hbase hsplit
  intro n k
  unfold gaussianTerminalTail
  change (X x).val = _ at hx
  rw [hbase k,hx,hsplit n k j]
  simp only [gaussianHeadPath]
  abel
theorem gaussianTerminal_jointHead_independent (C : GaussianHeadCoefficients S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R) (hD : ∀ k, 0 < D k) (hU : (U : Filter ℕ) ≤ atTop)
    (ν : ProbabilityMeasure (ℕ → ℝ)) (hν : RoleProjectedMarginals S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R ν)
    (X : Fin 3 → (ℕ → ℝ) → GaussianCompatibleHeadPath S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R C)
    (hX : ∀ j, (Subtype.val ∘ X j) =ᵐ[(ν : Measure (ℕ → ℝ))] gaussianHeadPath S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R j)
    (n : ℕ) (j : Fin 3) :
    IndepFun (fun (x : ℕ → ℝ) (l : Fin 3) => (X l x).val n)
      (gaussianTerminalTail S U D A R C hD n ∘ X j) (ν : Measure (ℕ → ℝ)) := by
  let Q : (RoleProjectedHead S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R n × Fin 3 → ℝ) →
      (Fin 3 → RoleProjectedHead S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R n → ℝ) := fun z l a => z (a,l)
  let T : (K × Fin 3 → ℝ) → (K → ℝ) := fun z a => z (a,j)
  have hQ : Measurable Q := measurable_pi_iff.mpr fun l => measurable_pi_iff.mpr fun a => measurable_pi_apply _
  have hT : Measurable T := measurable_pi_iff.mpr fun a => measurable_pi_apply _
  have hi := (RoleProjectedCatalogue_independent S U hU D A (originalWindowGenerators S U D A) (originalWindowSizes) R ν hν n).comp hQ hT
  have hX' : ∀ᵐ x ∂(ν : Measure (ℕ → ℝ)), ∀ l,
      (Subtype.val ∘ X l) x = gaussianHeadPath S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R l x := by
    simp only [ae_all_iff]
    exact hX
  apply hi.congr
  · filter_upwards [hX'] with x hx
    funext l a
    have he := congrFun (congrFun (hx l) n) a
    exact he.symm
  · filter_upwards [gaussianTerminalTail_actual S U D A R C hD hU ν hν j (X j) (hX j)] with x hx
    funext a
    exact (hx n a).symm
noncomputable def gaussianObserveSplit (hD : ∀ k, 0 < D k) (n : ℕ)
    (z : (RoleProjectedHead S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R n → ℝ) × (K → ℝ)) (k : K) : ℝ :=
  (∑ j, R.coeff n k j * z.1 ⟨⟨D k,hD k⟩,j⟩) + z.2 k
theorem measurable_gaussianObserveSplit (hD : ∀ k, 0 < D k) (n : ℕ) :
    Measurable (gaussianObserveSplit S U D A R hD n) := by
  refine measurable_pi_iff.mpr fun k => Measurable.add ?_ ((measurable_pi_apply k).comp measurable_snd)
  exact Finset.measurable_sum _ fun a _ => measurable_const.mul
    ((measurable_pi_apply (⟨⟨D k,hD k⟩,a⟩ : RoleProjectedHead S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R n)).comp measurable_fst)
theorem gaussianObserveSplit_recovers (C : GaussianHeadCoefficients S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R)
    (hD : ∀ k, 0 < D k) (n : ℕ) (z : GaussianCompatibleHeadPath S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R C) :
    gaussianObserveSplit S U D A R hD n (z.val n,gaussianTerminalTail S U D A R C hD n z) =
      gaussianTerminalOriginal S U D A R C hD z := by
  funext k
  unfold gaussianObserveSplit gaussianTerminalTail
  simp only [Prod.fst, Prod.snd]
  linarith
end Green17.PhaseHaar
end
section
open Filter MeasureTheory ProbabilityTheory
namespace Green17.PhaseHaar
open Green17.SymmetricChaos
variable {K : Type} [Encodable K]
variable (S : ℕ → Type) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable (U : Ultrafilter ℕ)
variable (D : K → ℕ) (A : ∀ k, GradeFamilies (fun i => S i × Fin 2) (D k))
variable (R : RoleProjectionData S U D A (originalWindowGenerators S U D A) originalWindowSizes)
noncomputable def projectedBaseRole (p : K × Fin 3) :
    RoleProjectedLabel S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R × Fin 3 :=
  (RoleProjectedLabel.base S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R p.1,p.2)
noncomputable def projectedBaseRename (z : K) : ℕ → ℕ :=
  encodedCatalogueSubset (projectedBaseRole S U D A R) (projectedBaseRole S U D A R (z,0))
theorem projectedBaseRename_role (z k : K) (j : Fin 3) :
    projectedBaseRename S U D A R z (ternaryMixedRoleLabel k j) =
      ternaryMixedRoleLabel (RoleProjectedLabel.base S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R k) j :=
  encodedCatalogueSubset_encode _ _ (k,j)
set_option maxHeartbeats 500000 in
theorem projectedBaseRename_map (z : K) (hz : D z = 1)
    (hAz : transportGradeFamilies (fun i => S i × Fin 2) hz (A z) = 0)
    (ν ξ : ProbabilityMeasure (ℕ → ℝ))
    (hν : RoleProjectedMarginals S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R ν)
    (hξ : TernaryMixedRoleMarginals S U D A ξ) :
    ν.map (measurable_coordinateRelabel (projectedBaseRename S U D A R z)).aemeasurable = ξ := by
  let E := RoleProjectedLabel.degree S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R
  let B := RoleProjectedLabel.family S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R
  let DE : (K × Fin 3) → ℕ := D ∘ Prod.fst
  let EE : (RoleProjectedLabel S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R × Fin 3) → ℕ := E ∘ Prod.fst
  let b := ternaryMixedRoleFamily S D A
  let b' := ternaryMixedRoleFamily S E B
  let f := projectedBaseRole S U D A R
  have hd (p) : EE (f p) = DE p := rfl
  have hb (p) : transportGradeFamilies (fun i => S i × ternaryPhaseSupport) (hd p) (b' (f p)) = b p := rfl
  have he : EE (f (z,0)) = 1 := hz
  have hBz : transportGradeFamilies (fun i => S i × ternaryPhaseSupport) he (b' (f (z,0))) = 0 := by
    have H {d : ℕ} (e : d = 1) (T : GradeFamilies (fun i => S i × Fin 2) d)
        (ht : transportGradeFamilies _ e T = 0) :
        transportGradeFamilies _ e (ternaryRoleImage S 0 T) = 0 := by
      subst d
      change T = 0 at ht
      rw [ht]
      apply Subtype.ext
      funext i
      change roleTensorGrade (ternaryRoleSite (S i) 0) 0 = 0
      exact map_zero (roleTensorGradeOperator (ternaryRoleSite (S i) 0) 1)
    exact H hz (A z) hAz
  have h := ambientMarginals_encodedSubset (fun i => S i × ternaryPhaseSupport) U DE EE b b'
      f (f (z,0)) hd hb he hBz ν hν
  exact gaussianCoordinateLaws_unique _ _ _
    (primitiveCoordinateLaws _ U _ _ _ h) (primitiveCoordinateLaws _ U _ _ _ hξ)
end Green17.PhaseHaar
end
section
open MeasureTheory ProbabilityTheory
namespace Green17.PrefixHitting
theorem indepFun_product_heads_tails
    {Ω Ξ H T I J : Type}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace H]
    [MeasurableSpace T] [MeasurableSpace I] [MeasurableSpace J]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure Ξ) [IsProbabilityMeasure ν]
    (p : Ω → H) (t : Ω → T) (q : Ξ → I) (s : Ξ → J)
    (hp : Measurable p) (ht : Measurable t) (hq : Measurable q) (hs : Measurable s)
    (h0 : IndepFun p t μ) (h1 : IndepFun q s ν) :
    IndepFun (fun x : Ω × Ξ => (p x.1,q x.2)) (fun x => (t x.1,s x.2)) (μ.prod ν) := by
  let A := μ.map p
  let B := μ.map t
  let C := ν.map q
  let D := ν.map s
  have : IsProbabilityMeasure A := (Measure.isProbabilityMeasure_map_iff hp.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure B := (Measure.isProbabilityMeasure_map_iff ht.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure C := (Measure.isProbabilityMeasure_map_iff hq.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure D := (Measure.isProbabilityMeasure_map_iff hs.aemeasurable).mpr inferInstance
  have hA : μ.map (fun x => (p x,t x)) = A.prod B := h0.map_prod_eq_prod_map_map hp.aemeasurable ht.aemeasurable
  have hC : ν.map (fun x => (q x,s x)) = C.prod D := h1.map_prod_eq_prod_map_map hq.aemeasurable hs.aemeasurable
  let f : Ω → H × T := fun x => (p x,t x)
  let g : Ξ → I × J := fun x => (q x,s x)
  let e : (H × T) × (I × J) → (H × I) × (T × J) :=
    fun z => ((z.1.1,z.2.1),(z.1.2,z.2.2))
  have he : MeasurePreserving e ((A.prod B).prod (C.prod D)) ((A.prod C).prod (B.prod D)) :=
    Green17.measurePreserving_interleave A B C D
  apply (indepFun_iff_map_prod_eq_prod_map_map
    ((hp.comp measurable_fst).prodMk (hq.comp measurable_snd)).aemeasurable
    ((ht.comp measurable_fst).prodMk (hs.comp measurable_snd)).aemeasurable).2
  change (μ.prod ν).map (e ∘ Prod.map f g) =
    ((μ.prod ν).map (Prod.map p q)).prod ((μ.prod ν).map (Prod.map t s))
  rw [← Measure.map_map he.measurable ((hp.prodMk ht).prodMap (hq.prodMk hs)),
    ← Measure.map_prod_map μ ν (hp.prodMk ht) (hq.prodMk hs), hA,hC,
    ← Measure.map_prod_map μ ν hp hq, ← Measure.map_prod_map μ ν ht hs]
  exact he.map_eq
end Green17.PrefixHitting
end
section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal
namespace Green17.PrefixHitting
theorem sameSetHit_of_independent_observations
    {M Ω : Type} [mM : MeasurableSpace M] [mΩ : MeasurableSpace Ω]
    (μ : Measure M) [IsProbabilityMeasure μ] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (F : Filtration ℕ mM) (J : Filtration ℕ mΩ) (hF : (⨆ n, F n) = mM)
    (X : Fin 3 → Ω → M) (hXm : ∀ j, MeasurePreserving (X j) ν μ)
    (P T H : ℕ → Type) [∀ n, MeasurableSpace (P n)] [∀ n, MeasurableSpace (T n)]
    [∀ n, MeasurableSpace (H n)]
    (p : ∀ n, M → P n) (t : ∀ n, M → T n) (q : ∀ n, Ω → H n)
    (hp : ∀ n, Measurable (p n)) (ht : ∀ n, Measurable (t n)) (hq : ∀ n, Measurable (q n))
    (hFp : ∀ n, F n = MeasurableSpace.comap (p n) inferInstance)
    (hJq : ∀ n, J n = MeasurableSpace.comap (q n) inferInstance)
    (s : ∀ n, Fin 3 → H n → P n) (hs : ∀ n j, Measurable (s n j))
    (hsel : ∀ n j, (p n) ∘ X j = (s n j) ∘ q n)
    (hmarg : ∀ n, IndepFun (p n) (t n) μ) (hjoint : ∀ n j, IndepFun (q n) ((t n) ∘ X j) ν)
    (hHit : ∀ n B, MeasurableSet[F n] B → 0 < μ B →
      0 < ν (X 0 ⁻¹' B ∩ X 1 ⁻¹' B ∩ X 2 ⁻¹' B))
    (D : Set M) (hD : MeasurableSet D) (hpos : 0 < μ D)
    (V : ∀ n, Set (P n × T n)) (hV : ∀ n, MeasurableSet (V n))
    (hrec : ∀ n, ∀ᵐ x ∂μ, (p n x,t n x) ∈ V n ↔ x ∈ D) :
    0 < ν (X 0 ⁻¹' D ∩ X 1 ⁻¹' D ∩ X 2 ⁻¹' D) := by
  refine sameSetHit_of_prefix_conditionals μ ν F J hF X (fun j => (hXm j).measurable)
    ?_ hHit D hD hpos ?_
  · intro n j
    rw [hFp,hJq]
    intro B hB
    obtain ⟨B,hB,rfl⟩ := hB
    refine ⟨(s n j) ⁻¹' B, hs n j hB, ?_⟩
    change (s n j ∘ q n) ⁻¹' B = (p n ∘ X j) ⁻¹' B
    rw [hsel]
  · intro n j
    rw [hFp,hJq]
    let f := Dᶜ.indicator (fun _ : M => (1:ℝ))
    let g := (V n)ᶜ.indicator (fun _ => (1:ℝ))
    have hf : Integrable f μ := (integrable_const _).indicator hD.compl
    have hg : StronglyMeasurable g :=
      (measurable_const.indicator ((hV n).compl)).stronglyMeasurable
    have he : (fun x => g (p n x,t n x)) =ᵐ[μ] f := by
      filter_upwards [hrec n] with x hx
      classical
      simp [g,f,Set.indicator_apply,hx]
    have he' := ae_of_ae_map (hXm j).measurable.aemeasurable (by rwa [(hXm j).map_eq] :
      ∀ᵐ x ∂ν.map (X j), g (p n x,t n x) = f x)
    have h := condExp_jointHead_eq_marginal ν μ (X j) (hXm j) (q n) (hq n)
      (p n) (hp n) (t n) (ht n) (s n j) (hs n j) (hsel n j) (hmarg n) (hjoint n j)
      g hg (hf.congr he.symm)
    have hL : (fun x => g (p n (X j x),t n (X j x))) =ᵐ[ν]
        (X j ⁻¹' Dᶜ).indicator (fun _ => (1:ℝ)) := by
      filter_upwards [he'] with x hx
      classical
      simpa [f, Set.indicator_apply] using hx
    have hR := ae_of_ae_map (hXm j).measurable.aemeasurable
      (show ∀ᵐ x ∂ν.map (X j), (μ[(fun x => g (p n x,t n x)) | MeasurableSpace.comap (p n) inferInstance]) x =
        (μ[f | MeasurableSpace.comap (p n) inferInstance]) x by
        rw [(hXm j).map_eq]
        exact condExp_congr_ae he)
    exact (condExp_congr_ae hL.symm).trans (h.trans hR)
end Green17.PrefixHitting
end
section
open MeasureTheory ProbabilityTheory Filter Set
namespace Green17.PhaseHaar
open Green17.SymmetricChaos Green17.PrefixHitting
variable {K : Type} [Encodable K]
variable (S : ℕ → Type) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable (U : Ultrafilter ℕ)
variable (D : K → ℕ) (A : ∀ k, GradeFamilies (fun i => S i × Fin 2) (D k))
variable (R : RoleProjectionData S U D A (originalWindowGenerators S U D A) originalWindowSizes)
variable {G B L : Type} [AddCommGroup G] [Countable G] [AddCommGroup B]
variable (F : G →+ (L → B)) (P : Set (Fin 3 → L))
abbrev PhaseMargin := phaseDual (⊥ : AddSubgroup G)
abbrev PhaseJoint := phaseDual (phaseResonance F P)
abbrev GaussianTerm (C : GaussianHeadCoefficients S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R) :=
  GaussianCompatibleHeadPath S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R C
abbrev ProductTerminalMargin (C : GaussianHeadCoefficients S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R) :=
  ((PhaseMargin (G := G) × GaussianTerm S U D A R C) × (ℕ → Fin 3))
abbrev ProductTerminalJoint :=
  ((PhaseJoint F P × (ℕ → ℝ)) × (ℕ → ternaryPhaseSupport))
noncomputable def productTerminalJointLaw (ν : ProbabilityMeasure (ℕ → ℝ)) :
    Measure (ProductTerminalJoint F P) :=
  ((phaseHaar (phaseResonance F P)).prod (ν : Measure (ℕ → ℝ))).prod rawJointWordLaw
instance productTerminalJointProbability (ν : ProbabilityMeasure (ℕ → ℝ)) :
    IsProbabilityMeasure (productTerminalJointLaw F P ν) :=
  inferInstanceAs (IsProbabilityMeasure (((phaseHaar (phaseResonance F P)).prod
    (ν : Measure (ℕ → ℝ))).prod rawJointWordLaw))
noncomputable def productTerminalMarginalLaw (C : GaussianHeadCoefficients S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R)
    (γ : Measure (GaussianTerm S U D A R C)) :
    Measure (ProductTerminalMargin S U D A R (G := G) C) :=
  ((phaseHaar (⊥ : AddSubgroup G)).prod γ).prod rawMarginalWordLaw
instance productTerminalMarginalProbability (C : GaussianHeadCoefficients S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R)
    (γ : Measure (GaussianTerm S U D A R C)) [IsProbabilityMeasure γ] :
    IsProbabilityMeasure (productTerminalMarginalLaw S U D A R (G := G) C γ) :=
  inferInstanceAs (IsProbabilityMeasure (((phaseHaar (⊥ : AddSubgroup G)).prod γ).prod rawMarginalWordLaw))
noncomputable def productTerminalRole (C : GaussianHeadCoefficients S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R)
    (X : Fin 3 → (ℕ → ℝ) → GaussianTerm S U D A R C) (j : Fin 3) :
    ProductTerminalJoint F P → ProductTerminalMargin S U D A R (G := G) C :=
  Prod.map (Prod.map (phaseRole F P j) (X j)) (rawWordRole j)
theorem measurePreserving_productTerminalRole (C : GaussianHeadCoefficients S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R)
    (ν : ProbabilityMeasure (ℕ → ℝ)) (γ : Measure (GaussianTerm S U D A R C))
    [IsProbabilityMeasure γ] (X : Fin 3 → (ℕ → ℝ) → GaussianTerm S U D A R C)
    (hX : ∀ j, MeasurePreserving (X j) (ν : Measure (ℕ → ℝ)) γ)
    (hF : Function.Injective F) (hP : ∀ s, (fun _ => s) ∈ P) (j : Fin 3) :
    MeasurePreserving (productTerminalRole S U D A R F P C X j) (productTerminalJointLaw F P ν)
      (productTerminalMarginalLaw S U D A R (G := G) C γ) := by
  have hφ : MeasurePreserving (phaseRole F P j) (phaseHaar (phaseResonance F P))
      (phaseHaar (⊥ : AddSubgroup G)) :=
    ⟨(continuous_pullbackPhase _ _ _ _).measurable,map_phaseRole_haar F hF P hP j⟩
  exact (hφ.prod (hX j)).prod (measurePreserving_rawWordRole j)
abbrev ProductTerminalHead (n : ℕ) :=
  (PhaseMargin (G := G) × (RoleProjectedHead S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R n → ℝ)) × (Fin n → Fin 3)
abbrev ProductTerminalTail (n : ℕ) := (K → ℝ) × ({i : ℕ // n ≤ i} → Fin 3)
noncomputable def productTerminalHead (C : GaussianHeadCoefficients S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R) (n : ℕ) :
    ProductTerminalMargin S U D A R (G := G) C → ProductTerminalHead S U D A R (G := G) n :=
  Prod.map (Prod.map id (compatibleHead (gaussianHeadTransition S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R C) n)) (rawPrefix n)
theorem measurable_productTerminalHead (C : GaussianHeadCoefficients S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R) (n : ℕ) :
    Measurable (productTerminalHead S U D A R (G := G) C n) :=
  (measurable_id.prodMap (measurable_compatibleHead (gaussianHeadTransition S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R C) n)).prodMap
    (measurable_rawPrefix n)
noncomputable def productTerminalTail (C : GaussianHeadCoefficients S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R)
    (hD : ∀ k, 0 < D k) (n : ℕ) :
    ProductTerminalMargin S U D A R (G := G) C → ProductTerminalTail (K := K) n :=
  Prod.map (gaussianTerminalTail S U D A R C hD n ∘ Prod.snd) (rawTail n)
theorem measurable_productTerminalTail (C : GaussianHeadCoefficients S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R)
    (hD : ∀ k, 0 < D k) (n : ℕ) :
    Measurable (productTerminalTail S U D A R (G := G) C hD n) :=
  ((measurable_gaussianTerminalTail S U D A R C hD n).comp measurable_snd).prodMap (measurable_rawTail n)
noncomputable def productTerminalTransition (C : GaussianHeadCoefficients S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R)
    (n l : ℕ) (h : n ≤ l) :
    ProductTerminalHead S U D A R (G := G) l → ProductTerminalHead S U D A R (G := G) n :=
  Prod.map (Prod.map id (gaussianHeadTransition S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R C n l h)) (rawPrefixTransition n l h)
theorem measurable_productTerminalTransition (C : GaussianHeadCoefficients S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R)
    (n l : ℕ) (h : n ≤ l) : Measurable (productTerminalTransition S U D A R (G := G) C n l h) :=
  (measurable_id.prodMap (measurable_gaussianHeadTransition S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R C n l h)).prodMap
    (measurable_rawPrefixTransition n l h)
theorem productTerminalHead_transition (C : GaussianHeadCoefficients S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R)
    (n l : ℕ) (h : n ≤ l) :
    productTerminalHead S U D A R (G := G) C n =
      productTerminalTransition S U D A R (G := G) C n l h ∘ productTerminalHead S U D A R (G := G) C l := by
  funext p
  change ((p.1.1,p.1.2.val n),rawPrefix n p.2) =
    ((p.1.1,gaussianHeadTransition S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R C n l h (p.1.2.val l)),rawPrefix n p.2)
  rw [p.1.2.property n l h]
theorem productTerminalHead_exhausts (C : GaussianHeadCoefficients S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R) :
    (⨆ n, MeasurableSpace.comap (productTerminalHead S U D A R (G := G) C n) inferInstance) =
      (inferInstance : MeasurableSpace (ProductTerminalMargin S U D A R (G := G) C)) :=
  observations_prod_exhaust _ _
    (observations_prod_exhaust _ _ observations_id_exhaust
      (compatibleHeadFiltration_exhausts _ (measurable_gaussianHeadTransition S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R C))) rawPrefix_exhaust
end Green17.PhaseHaar
end
section
open MeasureTheory ProbabilityTheory Filter Set
namespace Green17.PhaseHaar
open Green17.SymmetricChaos Green17.PrefixHitting
variable {K : Type} [Encodable K]
variable (S : ℕ → Type) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable (U : Ultrafilter ℕ)
variable (D : K → ℕ) (A : ∀ k, GradeFamilies (fun i => S i × Fin 2) (D k))
variable (R : RoleProjectionData S U D A (originalWindowGenerators S U D A) originalWindowSizes)
variable {G B L : Type} [AddCommGroup G] [Countable G] [AddCommGroup B]
variable (F : G →+ (L → B)) (P : Set (Fin 3 → L))
noncomputable def productTerminalJointHead (C : GaussianHeadCoefficients S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R)
    (X : Fin 3 → (ℕ → ℝ) → GaussianTerm S U D A R C) (n : ℕ) (x : ProductTerminalJoint F P)
    (j : Fin 3) : ProductTerminalHead S U D A R (G := G) n :=
  productTerminalHead S U D A R C n (productTerminalRole S U D A R F P C X j x)
theorem productTerminalJointHead_transition (C : GaussianHeadCoefficients S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R)
    (X : Fin 3 → (ℕ → ℝ) → GaussianTerm S U D A R C) (n l : ℕ) (h : n ≤ l) :
    productTerminalJointHead S U D A R F P C X n =
      (fun f j => productTerminalTransition S U D A R (G := G) C n l h (f j)) ∘
      productTerminalJointHead S U D A R F P C X l := by
  funext x j
  exact congrFun (productTerminalHead_transition S U D A R (G := G) C n l h)
    (productTerminalRole S U D A R F P C X j x)
theorem productTerminalJointHead_indep (C : GaussianHeadCoefficients S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R)
    (X : Fin 3 → (ℕ → ℝ) → GaussianTerm S U D A R C) (hXm : ∀ j, Measurable (X j))
    (ν : ProbabilityMeasure (ℕ → ℝ)) (hν : RoleProjectedMarginals S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R ν)
    (hX : ∀ j, (Subtype.val ∘ X j) =ᵐ[(ν : Measure (ℕ → ℝ))] gaussianHeadPath S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R j)
    (hU : (U : Filter ℕ) ≤ atTop) (hD : ∀ k, 0 < D k) (n : ℕ) (j : Fin 3) :
    IndepFun (productTerminalJointHead S U D A R F P C X n)
      (productTerminalTail S U D A R C hD n ∘ productTerminalRole S U D A R F P C X j)
      (productTerminalJointLaw F P ν) := by
  let p (φ : PhaseJoint F P) (j : Fin 3) := phaseRole F P j φ
  let g (x : ℕ → ℝ) (j : Fin 3) := (X j x).val n
  let t := gaussianTerminalTail S U D A R C hD n ∘ X j
  let raw (x : {i : ℕ // n ≤ i} → ternaryPhaseSupport) (i : {i : ℕ // n ≤ i}) := rawRole j (x i)
  have hp : Measurable p := measurable_pi_iff.mpr fun _ => (continuous_pullbackPhase _ _ _ _).measurable
  have hg : Measurable g := measurable_pi_iff.mpr fun j =>
    (measurable_compatibleHead (gaussianHeadTransition S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R C) n).comp (hXm j)
  have ht : Measurable t := (measurable_gaussianTerminalTail S U D A R C hD n).comp (hXm j)
  have hr : Measurable raw := measurable_pi_iff.mpr fun i => (measurable_rawRole j).comp (measurable_pi_apply i)
  have ha := indepFun_product_heads_tails (phaseHaar (phaseResonance F P)) (ν : Measure (ℕ → ℝ))
    p (fun _ => ()) g t hp measurable_const hg ht (indepFun_const_right p ())
    (gaussianTerminal_jointHead_independent S U D A R C hD hU ν hν X hX n j)
  have ha' := ha.comp measurable_id measurable_snd
  have hb := (infiniteRawPrefix_independent (ternaryPhaseProbability : Measure ternaryPhaseSupport) n).comp
    measurable_id hr
  let e (z : ((Fin 3 → PhaseMargin (G := G)) ×
      (Fin 3 → RoleProjectedHead S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R n → ℝ)) × (Fin n → ternaryPhaseSupport))
      (l : Fin 3) : ProductTerminalHead S U D A R (G := G) n :=
    ((z.1.1 l,z.1.2 l),fun i => rawRole l (z.2 i))
  have he : Measurable e := by
    apply measurable_pi_iff.mpr
    intro l
    refine (((measurable_pi_apply l).comp (measurable_fst.comp measurable_fst)).prodMk
      ((measurable_pi_apply l).comp (measurable_snd.comp measurable_fst))).prodMk ?_
    exact measurable_pi_iff.mpr fun i => (measurable_rawRole l).comp ((measurable_pi_apply i).comp measurable_snd)
  have h := indepFun_product_heads_tails
    ((phaseHaar (phaseResonance F P)).prod (ν : Measure (ℕ → ℝ))) rawJointWordLaw
    (fun z => (p z.1,g z.2)) (fun z => t z.2)
    (rawPrefix n) (raw ∘ rawTail n)
    ((hp.comp measurable_fst).prodMk (hg.comp measurable_snd)) (ht.comp measurable_snd)
    (measurable_rawPrefix n) (hr.comp (measurable_rawTail n)) ha' hb
  exact h.comp he measurable_id
end Green17.PhaseHaar
end
section
open MeasureTheory ProbabilityTheory Filter Set WithLp
open scoped ENNReal
namespace Green17.PhaseHaar
open Green17.SymmetricChaos Green17.PrefixHitting Green17.GaussianPrefix
variable {K : Type} [Encodable K]
variable (S : ℕ → Type) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable (U : Ultrafilter ℕ)
variable (D : K → ℕ) (A : ∀ k, GradeFamilies (fun i => S i × Fin 2) (D k))
variable (R : RoleProjectionData S U D A (originalWindowGenerators S U D A) originalWindowSizes)
variable {G B L : Type} [AddCommGroup G] [Countable G] [AddCommGroup B]
variable (F : G →+ (L → B)) (P : Set (Fin 3 → L))
theorem productTerminal_finite_sameSet (C : GaussianHeadCoefficients S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R)
    (X : Fin 3 → (ℕ → ℝ) → GaussianTerm S U D A R C) (hXm : ∀ j, Measurable (X j))
    (ν : ProbabilityMeasure (ℕ → ℝ)) (hν : RoleProjectedMarginals S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R ν)
    (hX : ∀ j, (Subtype.val ∘ X j) =ᵐ[(ν : Measure (ℕ → ℝ))] gaussianHeadPath S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R j)
    (hU : (U : Filter ℕ) ≤ atTop) (hF : Function.Injective F) (hP : ∀ s, (fun _ => s) ∈ P)
    (n : ℕ) (E : Set (ProductTerminalHead S U D A R (G := G) n)) (hE : MeasurableSet E)
    (hpos : 0 < (productTerminalMarginalLaw S U D A R (G := G) C ((ν : Measure (ℕ → ℝ)).map (X 0)))
      (productTerminalHead S U D A R C n ⁻¹' E)) :
    0 < (productTerminalJointLaw F P ν) {x | ∀ j,
      productTerminalJointHead S U D A R F P C X n x j ∈ E} := by
  classical
  obtain ⟨e,he⟩ := exists_projectedHead_finiteEquiv S U hU D A (originalWindowGenerators S U D A) (originalWindowSizes) R n n (originalWindowSizes_cutoff n)
  let J := RoleProjectedBoundedHead S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R n n
  letI : Fintype J := inferInstance
  letI : DecidableEq J := Classical.decEq _
  let b (x : EuclideanSpace ℝ J) (i : RoleProjectedHead S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R n) := x (e.symm i)
  have hb : Measurable b := measurable_pi_iff.mpr fun i => (PiLp.continuous_apply 2 _ _).measurable
  let resize : ((PhaseMargin (G := G) × EuclideanSpace ℝ J) × (Fin n → Fin 3)) →
      ProductTerminalHead S U D A R (G := G) n :=
    Prod.map (Prod.map id b) id
  have hresize : Measurable resize := (measurable_id.prodMap hb).prodMap measurable_id
  let E' := resize ⁻¹' E
  have hE' : MeasurableSet E' := hresize hE
  let β := Measure.pi (fun _ : Fin n => rawSingleMarginal)
  let γ := (ν : Measure (ℕ → ℝ)).map (X 0)
  have hγ : IsProbabilityMeasure γ :=
    (Measure.isProbabilityMeasure_map_iff (hXm 0).aemeasurable).mpr inferInstance
  let roleG (j : Fin 3) (x : ℕ → ℝ) : EuclideanSpace ℝ J :=
    toLp 2 (fun i => x (ternaryMixedRoleLabel (RoleProjectedLabel.head S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R n (e i)) j))
  have hroleG (j : Fin 3) : Measurable (roleG j) :=
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => continuous_apply _)).measurable
  have hroleG_std (j : Fin 3) : (ν : Measure (ℕ → ℝ)).map (roleG j) = stdGaussian (EuclideanSpace ℝ J) :=
    RoleProjectedCatalogue_finiteHead_roleLaw S U hU D A (originalWindowGenerators S U D A) (originalWindowSizes) R ν hν n e.toEmbedding j
  let AHead := compatibleHead (gaussianHeadTransition S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R C) n
  have hAHead : Measurable AHead := measurable_compatibleHead _ _
  have hHead (j : Fin 3) : AHead ∘ X j =ᵐ[(ν : Measure (ℕ → ℝ))] b ∘ roleG j := by
    filter_upwards [hX j] with x hx
    funext i
    change (X j x).val = _ at hx
    change (X j x).val n i = _
    rw [hx]
    simp [gaussianHeadPath,b,roleG]
  have hγmap : γ.map AHead = (stdGaussian (EuclideanSpace ℝ J)).map b := by
    rw [show γ = (ν : Measure (ℕ → ℝ)).map (X 0) from rfl,Measure.map_map hAHead (hXm 0),
      Measure.map_congr (hHead 0),← Measure.map_map hb (hroleG 0),hroleG_std 0]
  have hmarg : (productTerminalMarginalLaw S U D A R (G := G) C γ).map
        (productTerminalHead S U D A R C n) =
      (((phaseHaar (⊥ : AddSubgroup G)).prod (stdGaussian (EuclideanSpace ℝ J))).prod β).map resize := by
    unfold productTerminalMarginalLaw productTerminalHead resize
    rw [← Measure.map_prod_map _ _ (measurable_id.prodMap hAHead) (measurable_rawPrefix n),
      ← Measure.map_prod_map _ _ (measurable_id.prodMap hb) measurable_id,
      ← Measure.map_prod_map _ _ measurable_id hAHead,
      ← Measure.map_prod_map _ _ measurable_id hb, hγmap,
      show rawMarginalWordLaw.map (rawPrefix n) = β from infiniteRawPrefix_map _ n]
    simp only [Measure.map_id]
  have hp' : 0 < (((phaseHaar (⊥ : AddSubgroup G)).prod (stdGaussian (EuclideanSpace ℝ J))).prod β) E' := by
    rw [← Measure.map_apply hresize hE,← hmarg,Measure.map_apply (measurable_productTerminalHead S U D A R C n) hE]
    exact hpos
  have hfin := RoleProjectedCatalogue_phaseRaw_sameSet S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R ν hν n n n e.toEmbedding he F hF P hP β E' hE' hp'
  let FF := projectedFiniteHead S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R n e.toEmbedding
  have hFF : Measurable FF :=
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => continuous_apply _)).measurable
  let gg := (allGaussianRoles (ι := J)) ∘ FF
  have hgg : Measurable gg := continuous_allGaussianRoles.measurable.comp hFF
  let M := Prod.map (Prod.map (allPhaseRoles F P) gg) (rawPrefix (B := ternaryPhaseSupport) n)
  have hM : Measurable M := ((continuous_allPhaseRoles F P).measurable.prodMap hgg).prodMap (measurable_rawPrefix n)
  let E'' := {q : ((PhaseMargin (G := G) × PhaseMargin (G := G) × PhaseMargin (G := G)) ×
      (EuclideanSpace ℝ J × EuclideanSpace ℝ J × EuclideanSpace ℝ J)) × (Fin n → ternaryPhaseSupport) |
    ((q.1.1.1,q.1.2.1), fun i => (q.2 i).val 0) ∈ E' ∧
    ((q.1.1.2.1,q.1.2.2.1), fun i => (q.2 i).val 1) ∈ E' ∧
    ((q.1.1.2.2,q.1.2.2.2), fun i => (q.2 i).val 2) ∈ E'}
  have hmE : MeasurableSet E'' := by
    apply MeasurableSet.inter _ (MeasurableSet.inter _ _)
    all_goals
      apply hE'.preimage
      refine (by fun_prop : Measurable _).prodMk ?_
      exact measurable_pi_iff.mpr fun i => (measurable_rawRole _).comp ((measurable_pi_apply i).comp measurable_snd)
  have hmap : (productTerminalJointLaw F P ν).map M =
      ((((phaseHaar (phaseResonance F P)).map (allPhaseRoles F P)).prod
      (((ν : Measure (ℕ → ℝ)).map FF).map allGaussianRoles)).prod
        (Measure.pi (fun _ : Fin n => (ternaryPhaseProbability : Measure ternaryPhaseSupport)))) := by
    unfold productTerminalJointLaw M
    rw [← Measure.map_prod_map _ _ ((continuous_allPhaseRoles F P).measurable.prodMap hgg) (measurable_rawPrefix n),
      ← Measure.map_prod_map _ _ (continuous_allPhaseRoles F P).measurable hgg,
      ← Measure.map_map continuous_allGaussianRoles.measurable hFF,
      show rawJointWordLaw.map (rawPrefix n) = _ from infiniteRawPrefix_map _ n]
  have hposJ : 0 < (productTerminalJointLaw F P ν) (M ⁻¹' E'') := by
    rw [← Measure.map_apply hM hmE,hmap]
    exact hfin
  have hfull (j : Fin 3) : ∀ᵐ x ∂(productTerminalJointLaw F P ν),
      AHead (X j x.1.2) = b (roleG j x.1.2) := by
    have hp : MeasurePreserving (fun x : ProductTerminalJoint F P => x.1.2)
        (productTerminalJointLaw F P ν) (ν : Measure (ℕ → ℝ)) :=
      MeasurePreserving.comp measurePreserving_snd measurePreserving_fst
    have h : ∀ᵐ y ∂(productTerminalJointLaw F P ν).map (fun x : ProductTerminalJoint F P => x.1.2),
        AHead (X j y) = b (roleG j y) := by
      rw [hp.map_eq]
      exact hHead j
    exact ae_of_ae_map hp.measurable.aemeasurable h
  have hs : (M ⁻¹' E'') =ᵐ[productTerminalJointLaw F P ν]
      {x | ∀ j, productTerminalJointHead S U D A R F P C X n x j ∈ E} := by
    filter_upwards [hfull 0,hfull 1,hfull 2] with x h0 h1 h2
    change (x ∈ M ⁻¹' E'') = _
    have h0' : resize (((allPhaseRoles F P x.1.1).1,(gg x.1.2).1), fun i => (x.2 i.val).val 0) =
        productTerminalJointHead S U D A R F P C X n x 0 := by
      change ((phaseRole F P 0 x.1.1,b (roleG 0 x.1.2)),_) = ((phaseRole F P 0 x.1.1,AHead (X 0 x.1.2)),_)
      rw [h0] <;> rfl
    have h1' : resize (((allPhaseRoles F P x.1.1).2.1,(gg x.1.2).2.1), fun i => (x.2 i.val).val 1) =
        productTerminalJointHead S U D A R F P C X n x 1 := by
      change ((phaseRole F P 1 x.1.1,b (roleG 1 x.1.2)),_) = ((phaseRole F P 1 x.1.1,AHead (X 1 x.1.2)),_)
      rw [h1] <;> rfl
    have h2' : resize (((allPhaseRoles F P x.1.1).2.2,(gg x.1.2).2.2), fun i => (x.2 i.val).val 2) =
        productTerminalJointHead S U D A R F P C X n x 2 := by
      change ((phaseRole F P 2 x.1.1,b (roleG 2 x.1.2)),_) = ((phaseRole F P 2 x.1.1,AHead (X 2 x.1.2)),_)
      rw [h2] <;> rfl
    apply propext
    change
      (resize (((allPhaseRoles F P x.1.1).1,(gg x.1.2).1), fun i => (x.2 i.val).val 0) ∈ E ∧
       resize (((allPhaseRoles F P x.1.1).2.1,(gg x.1.2).2.1), fun i => (x.2 i.val).val 1) ∈ E ∧
       resize (((allPhaseRoles F P x.1.1).2.2,(gg x.1.2).2.2), fun i => (x.2 i.val).val 2) ∈ E) ↔ _
    rw [h0',h1',h2']
    refine ⟨?_,fun h => ⟨h 0,h 1,h 2⟩⟩
    intro h j
    fin_cases j
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  rwa [← measure_congr hs]
end Green17.PhaseHaar
end
section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal
namespace Green17.PhaseHaar
open Green17.SymmetricChaos Green17.PrefixHitting
private theorem indepFun_push_preserving {Ω M H T : Type}
    [MeasurableSpace Ω] [MeasurableSpace M] [MeasurableSpace H] [MeasurableSpace T]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (μ : Measure M) [IsProbabilityMeasure μ]
    (f : Ω → M) (hf : MeasurePreserving f ν μ) (p : M → H) (t : M → T)
    (hp : Measurable p) (ht : Measurable t) (h : IndepFun (p ∘ f) (t ∘ f) ν) :
    IndepFun p t μ := by
  apply (indepFun_iff_map_prod_eq_prod_map_map hp.aemeasurable ht.aemeasurable).2
  have H := h.map_prod_eq_prod_map_map
    (hp.comp hf.measurable).aemeasurable (ht.comp hf.measurable).aemeasurable
  rw [show (fun x => ((p ∘ f) x,(t ∘ f) x)) = (fun x => (p x,t x)) ∘ f from rfl,
    ← Measure.map_map (hp.prodMk ht) hf.measurable, ← Measure.map_map hp hf.measurable,
    ← Measure.map_map ht hf.measurable, hf.map_eq] at H
  exact H
variable {K : Type} [Encodable K]
variable (S : ℕ → Type) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable (U : Ultrafilter ℕ)
variable (D : K → ℕ) (A : ∀ k, GradeFamilies (fun i => S i × Fin 2) (D k))
variable (R : RoleProjectionData S U D A (originalWindowGenerators S U D A) originalWindowSizes)
variable {G B L : Type} [AddCommGroup G] [Countable G] [AddCommGroup B]
variable (F : G →+ (L → B)) (P : Set (Fin 3 → L))
abbrev ProductTerminalObservation := (PhaseMargin (G := G) × (K → ℝ)) × (ℕ → Fin 3)
noncomputable def productTerminalObserve (C : GaussianHeadCoefficients S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R)
    (hD : ∀ k, 0 < D k) :
    ProductTerminalMargin S U D A R (G := G) C → ProductTerminalObservation (G := G) (K := K) :=
  Prod.map (Prod.map id (gaussianTerminalOriginal S U D A R C hD)) id
theorem measurable_productTerminalObserve (C : GaussianHeadCoefficients S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R)
    (hD : ∀ k, 0 < D k) : Measurable (productTerminalObserve S U D A R (G := G) C hD) :=
  (measurable_id.prodMap (measurable_gaussianTerminalOriginal S U D A R C hD)).prodMap measurable_id
noncomputable def productTerminalObserveSplit (hD : ∀ k, 0 < D k) (n : ℕ)
    (z : ProductTerminalHead S U D A R (G := G) n × ProductTerminalTail (K := K) n) :
    ProductTerminalObservation (G := G) (K := K) :=
  ((z.1.1.1,gaussianObserveSplit S U D A R hD n (z.1.1.2,z.2.1)),rawJoin n (z.1.2,z.2.2))
theorem measurable_productTerminalObserveSplit (hD : ∀ k, 0 < D k) (n : ℕ) :
    Measurable (productTerminalObserveSplit S U D A R (G := G) hD n) := by
  let T := ProductTerminalHead S U D A R (G := G) n × ProductTerminalTail (K := K) n
  have h1 : Measurable (fun z : T => z.1.1.1) := by fun_prop
  have h2 : Measurable (fun z : T => gaussianObserveSplit S U D A R hD n (z.1.1.2,z.2.1)) :=
    (measurable_gaussianObserveSplit S U D A R hD n).comp (by fun_prop)
  have h3 : Measurable (fun z : T => rawJoin n (z.1.2,z.2.2)) :=
    (measurable_rawJoin n).comp (by fun_prop)
  exact (h1.prodMk h2).prodMk h3
theorem productTerminal_sameSet (C : GaussianHeadCoefficients S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R)
    (X : Fin 3 → (ℕ → ℝ) → GaussianTerm S U D A R C) (hXm : ∀ j, Measurable (X j))
    (ν : ProbabilityMeasure (ℕ → ℝ)) (hν : RoleProjectedMarginals S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R ν)
    (hX : ∀ j, (Subtype.val ∘ X j) =ᵐ[(ν : Measure (ℕ → ℝ))] gaussianHeadPath S U D A (originalWindowGenerators S U D A) (originalWindowSizes) R j)
    (hγ : ∀ j, (ν : Measure (ℕ → ℝ)).map (X j) = (ν : Measure (ℕ → ℝ)).map (X 0))
    (hU : (U : Filter ℕ) ≤ atTop) (hF : Function.Injective F) (hP : ∀ s, (fun _ => s) ∈ P)
    (hD : ∀ k, 0 < D k) (Q : Set (ProductTerminalObservation (G := G) (K := K))) (hQ : MeasurableSet Q)
    (hpos : 0 < (productTerminalMarginalLaw S U D A R (G := G) C ((ν : Measure (ℕ → ℝ)).map (X 0)))
      (productTerminalObserve S U D A R C hD ⁻¹' Q)) :
    0 < (productTerminalJointLaw F P ν) {x | ∀ j,
      productTerminalObserve S U D A R C hD (productTerminalRole S U D A R F P C X j x) ∈ Q} := by
  let γ := (ν : Measure (ℕ → ℝ)).map (X 0)
  have : IsProbabilityMeasure γ := (Measure.isProbabilityMeasure_map_iff (hXm 0).aemeasurable).mpr inferInstance
  let μ := productTerminalMarginalLaw S U D A R (G := G) C γ
  let η := productTerminalJointLaw F P ν
  have : IsProbabilityMeasure μ := inferInstanceAs
    (IsProbabilityMeasure (productTerminalMarginalLaw S U D A R (G := G) C γ))
  have : IsProbabilityMeasure η := inferInstanceAs (IsProbabilityMeasure (productTerminalJointLaw F P ν))
  let Y := productTerminalRole S U D A R F P C X
  have hY (j : Fin 3) : MeasurePreserving (Y j) η μ :=
    measurePreserving_productTerminalRole S U D A R F P C ν γ X (fun l => ⟨hXm l,hγ l⟩) hF hP j
  let p := productTerminalHead S U D A R (G := G) C
  let t := productTerminalTail S U D A R (G := G) C hD
  let q := productTerminalJointHead S U D A R F P C X
  have hp := measurable_productTerminalHead S U D A R (G := G) C
  have ht := measurable_productTerminalTail S U D A R (G := G) C hD
  have hq (n : ℕ) : Measurable (q n) := measurable_pi_iff.mpr fun j => (hp n).comp (hY j).measurable
  let r := productTerminalTransition S U D A R (G := G) C
  have hr := measurable_productTerminalTransition S U D A R (G := G) C
  let A' := observedPrefixFiltration p hp r hr (productTerminalHead_transition S U D A R C)
  let J' := observedPrefixFiltration q hq (fun n l h f j => r n l h (f j))
    (fun n l h => measurable_pi_iff.mpr fun j => (hr n l h).comp (measurable_pi_apply j))
    (productTerminalJointHead_transition S U D A R F P C X)
  have hA' : (⨆ n, A' n) = (inferInstance :
      MeasurableSpace (ProductTerminalMargin S U D A R (G := G) C)) :=
    productTerminalHead_exhausts S U D A R C
  have hI := productTerminalJointHead_indep S U D A R F P C X hXm ν hν hX hU hD
  have hmarg (n : ℕ) : IndepFun (p n) (t n) μ :=
    indepFun_push_preserving η μ (Y 0) (hY 0) (p n) (t n) (hp n) (ht n)
      ((hI n 0).comp (measurable_pi_apply 0) measurable_id)
  have hall (u : Fin 3 → Prop) : (∀ j, u j) ↔ (u 0 ∧ u 1) ∧ u 2 := by
    refine ⟨fun h => ⟨⟨h 0,h 1⟩,h 2⟩,?_⟩
    intro h j
    fin_cases j
    · exact h.1.1
    · exact h.1.2
    · exact h.2
  have hHit (n : ℕ) (B : Set _) (hB : MeasurableSet[A' n] B) (hpos : 0 < μ B) :
      0 < η (Y 0 ⁻¹' B ∩ Y 1 ⁻¹' B ∩ Y 2 ⁻¹' B) := by
    obtain ⟨E,hE,rfl⟩ := hB
    have he := productTerminal_finite_sameSet S U D A R F P C X hXm ν hν hX hU hF hP n E hE hpos
    simp only [hall] at he
    exact he
  let O := productTerminalObserve S U D A R (G := G) C hD
  let O' := productTerminalObserveSplit S U D A R (G := G) hD
  have hrec (n : ℕ) (x : ProductTerminalMargin S U D A R (G := G) C) :
      O' n (p n x,t n x) = O x := by
    change ((x.1.1,gaussianObserveSplit S U D A R hD n (x.1.2.val n,
      gaussianTerminalTail S U D A R C hD n x.1.2)),rawJoin n (rawPrefix n x.2,rawTail n x.2)) =
      ((x.1.1,gaussianTerminalOriginal S U D A R C hD x.1.2),x.2)
    rw [gaussianObserveSplit_recovers,rawJoin_recovers]
  have hH := sameSetHit_of_independent_observations μ η A' J' hA' Y hY _ _ _ p t q hp ht hq
    (fun _ => rfl) (fun _ => rfl) (fun _ j x => x j) (fun _ j => measurable_pi_apply j)
    (fun _ _ => rfl) hmarg hI hHit (O ⁻¹' Q)
    ((measurable_productTerminalObserve S U D A R C hD) hQ) hpos
    (fun n => O' n ⁻¹' Q) (fun n => (measurable_productTerminalObserveSplit S U D A R hD n) hQ)
    (fun n => Filter.Eventually.of_forall fun x => by
      change O' n (p n x,t n x) ∈ Q ↔ O x ∈ Q
      rw [hrec])
  simp only [hall]
  exact hH
end Green17.PhaseHaar
end
section
open Filter MeasureTheory ProbabilityTheory
namespace Green17.PhaseHaar
open Green17.SymmetricChaos Green17.PrefixHitting
variable {K : Type} [Encodable K]
variable (S : ℕ → Type) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable (U : Ultrafilter ℕ)
variable (D : K → ℕ) (A : ∀ k, GradeFamilies (fun i => S i × Fin 2) (D k))
variable {G B L : Type} [AddCommGroup G] [Countable G] [AddCommGroup B]
variable (F : G →+ (L → B)) (P : Set (Fin 3 → L))
noncomputable def originalCatalogueRole (j : Fin 3) :
    ProductTerminalJoint F P → ProductTerminalObservation (G := G) (K := K) :=
  Prod.map (Prod.map (phaseRole F P j) (fun x k => x (ternaryMixedRoleLabel k j))) (rawWordRole j)
theorem measurable_originalCatalogueRole (j : Fin 3) :
    Measurable (originalCatalogueRole F P (K := K) j) :=
  ((continuous_pullbackPhase _ _ _ _).measurable.prodMap
    (measurable_pi_iff.mpr fun _ => measurable_pi_apply _)).prodMap (measurable_rawWordRole j)
set_option maxHeartbeats 1100000 in
include hwk in
theorem originalCatalogue_sameSet
    (hU : (U : Filter ℕ) ≤ atTop) (hF : Function.Injective F)
    (hP : ∀ s, (fun _ => s) ∈ P)
    (hD : ∀ k, 0 < D k)
    (hA : ∀ k, gradeClass _ U (D k) (A k) ∈ rolePrimitiveSpace S U (D k))
    (z : K) (hz : D z = 1)
    (hAz : transportGradeFamilies (fun i => S i × Fin 2) hz (A z) = 0)
    (ξ : ProbabilityMeasure (ℕ → ℝ)) (hξ : TernaryMixedRoleMarginals S U D A ξ)
    (Q : Set (ProductTerminalObservation (G := G) (K := K))) (hQ : MeasurableSet Q)
    (hpos : 0 < (productTerminalJointLaw F P ξ)
      (originalCatalogueRole F P 0 ⁻¹' Q)) :
    0 < (productTerminalJointLaw F P ξ) {x | ∀ j, originalCatalogueRole F P j x ∈ Q} := by
  obtain ⟨R⟩ := exists_roleProjectionData S U hU D A (originalWindowGenerators S U D A)
    originalWindowSizes (originalWindowGenerators_primitive S U D A hA) hA
  obtain ⟨ν,hν⟩ := exists_ternaryProjectedCatalogue_model S U D A
    (originalWindowGenerators S U D A) originalWindowSizes R hD hA
  obtain ⟨C,X,hXm,hX,hγ⟩ := exists_gaussianTerminal S U D A R hU ν hν
  let q := coordinateRelabel (projectedBaseRename S U D A R z)
  have hq : MeasurePreserving q (ν : Measure (ℕ → ℝ)) (ξ : Measure (ℕ → ℝ)) :=
    ⟨measurable_coordinateRelabel _, by
      rw [← ProbabilityMeasure.toMeasure_map ν (measurable_coordinateRelabel (projectedBaseRename S U D A R z)).aemeasurable]
      rw [projectedBaseRename_map S U D A R z hz hAz ν ξ hν hξ]⟩
  let Lf : ProductTerminalJoint F P → ProductTerminalJoint F P :=
    Prod.map (Prod.map id q) id
  have hLf : MeasurePreserving Lf (productTerminalJointLaw F P ν) (productTerminalJointLaw F P ξ) :=
    ((MeasurePreserving.id _).prod hq).prod (MeasurePreserving.id _)
  let Y := productTerminalRole S U D A R F P C X
  let O := productTerminalObserve S U D A R (G := G) C hD
  let M := productTerminalMarginalLaw S U D A R (G := G) C ((ν : Measure _).map (X 0))
  have : IsProbabilityMeasure ((ν : Measure _).map (X 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hXm 0).aemeasurable).mpr inferInstance
  have hY (j : Fin 3) : MeasurePreserving (Y j) (productTerminalJointLaw F P ν) M :=
    measurePreserving_productTerminalRole S U D A R F P C ν _ X (fun l => ⟨hXm l,hγ l 0⟩) hF hP j
  have hO : Measurable O := measurable_productTerminalObserve S U D A R C hD
  have hEq (j : Fin 3) : (O ∘ Y j) =ᵐ[productTerminalJointLaw F P ν]
      (originalCatalogueRole F P j ∘ Lf) := by
    have H : ∀ᵐ x ∂(ν : Measure (ℕ → ℝ)), ∀ k,
        gaussianTerminalOriginal S U D A R C hD (X j x) k = q x (ternaryMixedRoleLabel k j) := by
      filter_upwards [gaussianTerminalOriginal_actual S U D A R C hD hU ν hν j (X j) (hX j)] with x hx k
      simpa only [q,coordinateRelabel,projectedBaseRename_role] using hx k
    have hk : MeasurePreserving (fun x : ProductTerminalJoint F P => x.1.2)
        (productTerminalJointLaw F P ν) (ν : Measure (ℕ → ℝ)) :=
      measurePreserving_snd.comp measurePreserving_fst
    filter_upwards [hk.quasiMeasurePreserving.ae H] with x hx
    change ((phaseRole F P j x.1.1,gaussianTerminalOriginal S U D A R C hD (X j x.1.2)),
      rawWordRole j x.2) = ((phaseRole F P j x.1.1,fun k => q x.1.2 (ternaryMixedRoleLabel k j)),rawWordRole j x.2)
    rw [funext hx]
  have hm : 0 < M (O ⁻¹' Q) := by
    rw [← (hY 0).measure_preimage (hO hQ).nullMeasurableSet]
    change 0 < (productTerminalJointLaw F P ν) ((O ∘ Y 0) ⁻¹' Q)
    have hset : (O ∘ Y 0) ⁻¹' Q =ᵐ[productTerminalJointLaw F P ν]
        (Lf ⁻¹' (originalCatalogueRole F P 0 ⁻¹' Q)) :=
      (hEq 0).mono fun x e => by
        change ((O ∘ Y 0) x ∈ Q) = ((originalCatalogueRole F P 0 ∘ Lf) x ∈ Q)
        rw [e]
    rw [measure_congr hset]
    change 0 < (productTerminalJointLaw F P ν) (Lf ⁻¹' (originalCatalogueRole F P 0 ⁻¹' Q))
    rw [hLf.measure_preimage (measurable_originalCatalogueRole F P 0 hQ).nullMeasurableSet]
    exact hpos
  have hj := productTerminal_sameSet S U D A R F P C X hXm ν hν hX (fun j => hγ j 0) hU hF hP hD Q hQ hm
  have he : {x | ∀ j, O (Y j x) ∈ Q} =ᵐ[productTerminalJointLaw F P ν]
      (Lf ⁻¹' {x | ∀ j, originalCatalogueRole F P j x ∈ Q}) := by
    have H : ∀ᵐ x ∂(productTerminalJointLaw F P ν), ∀ j,
        (O ∘ Y j) x = (originalCatalogueRole F P j ∘ Lf) x := ae_all_iff.mpr hEq
    filter_upwards [H] with x hx
    change (∀ j, O (Y j x) ∈ Q) = (∀ j, originalCatalogueRole F P j (Lf x) ∈ Q)
    exact propext <| forall_congr' fun j => by rw [show O (Y j x) = originalCatalogueRole F P j (Lf x) from hx j]
  rw [measure_congr he] at hj
  have hAll : MeasurableSet {x | ∀ j, originalCatalogueRole F P (K := K) j x ∈ Q} := by
    rw [show {x | ∀ j, originalCatalogueRole F P (K := K) j x ∈ Q} =
      ⋂ j, (originalCatalogueRole F P (K := K) j ⁻¹' Q) from Set.ofPred_forall _]
    exact MeasurableSet.iInter fun j => measurable_originalCatalogueRole F P j hQ
  rwa [hLf.measure_preimage hAll.nullMeasurableSet] at hj
end Green17.PhaseHaar
end
section
open Filter MeasureTheory ProbabilityTheory
namespace Green17.PhaseHaar
open Green17.SymmetricChaos Green17.PrefixHitting
variable {G B L : Type} [AddCommGroup G] [Countable G] [AddCommGroup B]
variable (F : G →+ (L → B)) (P : Set (Fin 3 → L))
noncomputable def phaseResidualRole (j : Fin 3) :
    ProductTerminalJoint F P → PhaseMargin (G := G) × ResidualWord false :=
  fun x => (phaseRole F P j x.1.1,fullTernaryTerminalRead j (x.1.2,x.2))
theorem measurable_phaseResidualRole (j : Fin 3) :
    Measurable (phaseResidualRole F P j) :=
  ((continuous_pullbackPhase _ _ _ _).measurable.comp (measurable_fst.comp measurable_fst)).prodMk
    (((measurable_coordinateRelabel _).comp (measurable_snd.comp measurable_fst)).prodMk
      ((measurable_rawWordRole _).comp measurable_snd))
def residualCatalogueObserve :
    ProductTerminalObservation (G := G) (K := GlobalResidualLabel) →
        PhaseMargin (G := G) × ResidualWord false :=
  fun x => (x.1.1,(fun n => x.1.2 (.inr (.inr (residualKeyAt n)))),x.2)
theorem measurable_residualCatalogueObserve :
    Measurable (residualCatalogueObserve (G := G)) :=
  (measurable_fst.comp measurable_fst).prodMk
    ((measurable_pi_iff.mpr fun n =>
      (measurable_pi_apply (.inr (.inr (residualKeyAt n)) : GlobalResidualLabel)).comp
        (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
end Green17.PhaseHaar
end
end

open Green17 Green17.PhaseHaar Green17.SymmetricChaos Green17.HermiteProduct
open MeasureTheory Filter ProbabilityTheory WithLp
open scoped Topology Matrix InnerProductSpace
noncomputable section
namespace Green17.PhaseHaar
variable (N : ℕ → ℕ) (U : Ultrafilter ℕ) (D : GlobalResidualLabel → ℕ)
variable (A : ∀ k, GradeFamilies (fun i => Fin (N i) × Fin 2) (D k))
def coordChaos (n i : ℕ) (x : (Fin (N i) × ternaryPhaseSupport) → ℝ) : ℝ :=
  (Function.partialInv (Encodable.encode : GlobalResidualLabel × Fin 3 → ℕ) n).elim
    (chaos (fun _ : Fin 1 → Fin (N i) × ternaryPhaseSupport => 0) x)
    (fun p => chaos (((ternaryRoleImage (fun i => Fin (N i)) p.2 (A p.1)).val i).val.ofLp) x)
theorem coordChaos_eq (n i : ℕ) (x : (Fin (N i) × ternaryPhaseSupport) → ℝ) :
    coordChaos N D A n i x = chaos (((ternaryMixedRoleCatalogue (fun i => Fin (N i)) D A n).val i).val.ofLp) x := by
  suffices h : ∀ o : Option (GlobalResidualLabel × Fin 3),
      o.elim (chaos (fun _ : Fin 1 → Fin (N i) × ternaryPhaseSupport => 0) x)
        (fun p => chaos (((ternaryRoleImage (fun i => Fin (N i)) p.2 (A p.1)).val i).val.ofLp) x) =
      chaos (((dependentCatalogueLift (fun i => Fin (N i) × ternaryPhaseSupport) (D ∘ Prod.fst)
        (ternaryMixedRoleFamily (fun i => Fin (N i)) D A) o).val i).val.ofLp) x from
    h (Function.partialInv (Encodable.encode : GlobalResidualLabel × Fin 3 → ℕ) n)
  rintro (_ | p) <;> rfl
theorem coordChaos_limit (a b : ℕ) :
    Tendsto (fun i => ∫ x, coordChaos N D A a i x * coordChaos N D A b i x
      ∂std (Fin (N i) × ternaryPhaseSupport)) (U : Filter ℕ)
      (𝓝 (primitiveListCovariance (fun i => Fin (N i) × ternaryPhaseSupport) U
        (ternaryMixedRoleDegree D) (ternaryMixedRoleCatalogue (fun i => Fin (N i)) D A) a b)) := by
  simp_rw [coordChaos_eq]
  exact primitive_covariance_integral_tendsto _ _ _ _ _ _
end Green17.PhaseHaar

set_option maxHeartbeats 3000000 in
theorem catalogue_iff (ν : ProbabilityMeasure (ℕ → ℝ)) :
    ν ∈ catalogueLaws.exists.choose ↔
    ∃ (N : ℕ → ℕ) (U : Ultrafilter ℕ), (U : Filter ℕ) ≤ atTop ∧
      ∃ (D : GlobalResidualLabel → ℕ) (A : ∀ k, GradeFamilies (fun i => Fin (N i) × Fin 2) (D k)),
        (∀ k, 0 < D k) ∧
        (∀ k, gradeClass _ U _ (A k) ∈ rolePrimitiveSpace (fun i => Fin (N i)) U (D k)) ∧
        (∃ k, D k = 1 ∧ ∀ i, ((A k).val i).val = 0) ∧
        TernaryMixedRoleMarginals (fun i => Fin (N i)) U D A ν := by
  refine Iff.trans (catalogueLaws.exists.choose_spec ν) ?_
  dsimp only
  constructor
  · rintro ⟨N,U,hU,D,A,hd,ha,hz,C,hC,hM⟩
    refine ⟨N,U,hU,D,A,hd,fun j => (primitive_iff _ U _ _).mp (ha j),hz,?_⟩
    have he : C = primitiveListCovariance (fun i => Fin (N i) × ternaryPhaseSupport) U
        (ternaryMixedRoleDegree D) (ternaryMixedRoleCatalogue (fun i => Fin (N i)) D A) :=
      funext fun a => funext fun b => tendsto_nhds_unique (hC a b) (coordChaos_limit N U D A a b)
    subst C
    exact hM
  · rintro ⟨N,U,hU,D,A,hd,ha,hz,hM⟩
    exact ⟨N,U,hU,D,A,hd,fun j => (primitive_iff _ U _ _).mpr (ha j),hz,_,
      coordChaos_limit N U D A,hM⟩

open Green17.PrefixHitting
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Green17_green_17_parts_ii_R3_H3_R1.H3 := by
  intro hw ξ hξ
  letI : Fact (∀ (I J : Type) (E : I → Type) [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] (U : Ultrafilter I), U ∈ (wickFilters E J).exists.choose) := ⟨hw⟩
  obtain ⟨N,U,hU,D,A,hD,hA,⟨z,hz,hAz⟩,hξ⟩ := (catalogue_iff ξ).mp hξ
  have hz' : transportGradeFamilies (fun i => Fin (N i) × Fin 2) hz (A z) = 0 := by
    suffices hh : ∀ (d : ℕ) (e : d = 1) (v : GradeFamilies (fun i => Fin (N i) × Fin 2) d),
        (∀ i, (v.val i).val = 0) → transportGradeFamilies _ e v = 0 from hh _ hz _ hAz
    rintro _ rfl v h
    apply Subtype.ext
    funext i
    exact Subtype.ext (h i)
  apply (hittingLaws.exists.choose_spec ξ).mpr
  dsimp only
  intro G B _ _ _ F hF _ T _ f hf Q hQ hpos
  have hP (s : Fin 3) : (fun _ => s) ∈ ternaryPhaseSupport := by simp [ternaryPhaseSupport,ternaryAtomSupport]
  change 0 < ((productTerminalJointLaw F ternaryPhaseSupport ξ).map
    (f ∘ phaseResidualRole F ternaryPhaseSupport 0)) Q at hpos
  rw [Measure.map_apply (hf.comp (measurable_phaseResidualRole F ternaryPhaseSupport 0)) hQ] at hpos
  let Q' := (f ∘ residualCatalogueObserve) ⁻¹' Q
  have hQ' : MeasurableSet Q' := (hf.comp measurable_residualCatalogueObserve) hQ
  exact originalCatalogue_sameSet (fun i => Fin (N i)) U D A F ternaryPhaseSupport
    hU hF hP hD hA z hz hz' ξ hξ Q' hQ' hpos
end
