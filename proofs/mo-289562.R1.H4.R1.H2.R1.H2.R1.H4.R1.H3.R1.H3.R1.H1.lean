import OMAReductions.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1
import Mathlib

open CategoryTheory CategoryTheory.Abelian

-- Credit: @bigdegenenergy

namespace OMA.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1

open OMA.S_mo_289562

open CategoryTheory.Limits

namespace DegreeCompletion

noncomputable section

open PowerSeries

variable {R : Type} [Ring R] (A : ℕ → AddSubgroup R) [GradedRing A]

/-- Series whose coefficient in degree i belongs to the homogeneous group A i. -/
private def completion : Subring (PowerSeries R) where
  carrier := {f | ∀ i : ℕ, coeff i f ∈ A i}
  one_mem' := by
    intro i
    cases i with
    | zero => rw [coeff_zero_one]; exact SetLike.GradedOne.one_mem
    | succ i => simp [coeff_one]
  mul_mem' := by
    intro f g hf hg i
    rw [coeff_mul]
    refine (A i).sum_mem ?_
    intro p hp
    obtain ⟨j, k⟩ := p
    have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    subst i
    exact SetLike.GradedMul.mul_mem (hf j) (hg k)
  zero_mem' := by intro i; simpa using (A i).zero_mem
  add_mem' := by
    intro f g hf hg i
    rw [map_add]
    exact (A i).add_mem (hf i) (hg i)
  neg_mem' := by
    intro f hf i
    rw [map_neg]
    exact (A i).neg_mem (hf i)

private def constant : completion A →+* A 0 :=
  ((PowerSeries.constantCoeff (R := R)).comp (completion A).subtype).codRestrict
    (SetLike.GradeZero.subsemiring A) (fun f ↦ by
      change constantCoeff (f : PowerSeries R) ∈ A 0
      rw [← coeff_zero_eq_constantCoeff_apply]
      exact f.2 0)

lemma constant_surjective : Function.Surjective (constant A) := by
  intro x
  refine ⟨⟨C (x : R), ?_⟩, ?_⟩
  · intro i
    cases i with
    | zero => simpa [coeff_zero_eq_constantCoeff_apply] using x.2
    | succ i => simp
  · apply Subtype.ext
    exact constantCoeff_C (x : R)

private lemma inverse_mem (f : completion A) :
    PowerSeries.invOfUnit (f : PowerSeries R) 1 ∈ completion A := by
  change ∀ i : ℕ, coeff i (invOfUnit (f : PowerSeries R) 1) ∈ A i
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rw [coeff_invOfUnit]
    by_cases hi : i = 0
    · subst i
      simp only [if_true, inv_one, Units.val_one]
      exact SetLike.GradedOne.one_mem
    · simp only [hi, if_false, inv_one, Units.val_one, neg_mul, one_mul]
      apply (A i).neg_mem
      refine (A i).sum_mem ?_
      intro p hp
      obtain ⟨j, k⟩ := p
      have heq := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      by_cases hk : k < i
      · rw [if_pos hk, ← heq]
        exact SetLike.GradedMul.mul_mem (f.2 j) (ih k hk)
      · rw [if_neg hk]
        exact (A i).zero_mem

private lemma isUnit_of_constant_eq_one (f : completion A) (h : constant A f = 1) :
    IsUnit f := by
  have h' : PowerSeries.constantCoeff (f : PowerSeries R) = ↑(1 : Rˣ) :=
    congrArg Subtype.val h
  let g : completion A := ⟨invOfUnit (f : PowerSeries R) 1, inverse_mem A f⟩
  exact ⟨⟨f, g, Subtype.ext (mul_invOfUnit _ _ h'), Subtype.ext (invOfUnit_mul _ _ h')⟩, rfl⟩

lemma ker_constant_le_jacobson : RingHom.ker (constant A) ≤ Ring.jacobson (completion A) := by
  intro f hf
  rw [Ring.jacobson_eq_sInf_isMaximal, Submodule.mem_sInf]
  intro I hI
  by_contra hn
  obtain ⟨r, i, hi, hri⟩ := hI.exists_inv hn
  have he : i = 1 - r * f := by
    have hh := congrArg (fun x => x - r * f) hri
    simpa [add_sub_cancel_left] using hh
  rw [he] at hi
  have hconst : constant A (1 - r * f) = 1 := by
    rw [map_sub, map_mul, RingHom.mem_ker.mp hf, mul_zero, map_one, sub_zero]
  exact hI.ne_top (Ideal.eq_top_of_isUnit_mem I hi (isUnit_of_constant_eq_one A _ hconst))

private def completionResidue : completion A →+* (A 0 ⧸ Ring.jacobson (A 0)) :=
  (Ideal.Quotient.mk (Ring.jacobson (A 0))).comp (constant A)

lemma completionResidue_surjective : Function.Surjective (completionResidue A) :=
  Ideal.Quotient.mk_surjective.comp (constant_surjective A)

lemma ker_completionResidue : RingHom.ker (completionResidue A) =
    Ring.jacobson (completion A) := by
  let _ : RingHomSurjective (constant A) := ⟨constant_surjective A⟩
  change Ideal.comap (constant A) (RingHom.ker (Ideal.Quotient.mk (Ring.jacobson (A 0)))) = _
  rw [Ideal.mk_ker]
  exact Module.comap_jacobson_of_ker_le (f := (constant A).toSemilinearMap)
    (constant_surjective A) (ker_constant_le_jacobson A)

private def completionResidueEquiv :
    (completion A ⧸ Ring.jacobson (completion A)) ≃+* (A 0 ⧸ Ring.jacobson (A 0)) :=
  (Ideal.quotEquivOfEq (ker_completionResidue A).symm).trans
    (RingHom.quotientKerEquivOfSurjective (completionResidue_surjective A))

lemma semilocal_completion [IsSemisimpleRing (A 0 ⧸ Ring.jacobson (A 0))] :
    IsSemisimpleRing (completion A ⧸ Ring.jacobson (completion A)) :=
  (completionResidueEquiv A).symm.isSemisimpleRing


private def homogeneousSeries (i : ℕ) : A i →+ completion A where
  toFun x := ⟨monomial i (x : R), fun j => by
    by_cases h : j = i
    · subst j
      simpa [coeff_monomial_same] using x.2
    · simp [coeff_monomial, h]⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' x y := Subtype.ext (map_add (monomial i) (x : R) (y : R))

private def homogeneousSum : (DirectSum ℕ fun i => ↥(A i)) →+* completion A :=
  DirectSum.toSemiring (homogeneousSeries A)
    (Subtype.ext (by
      apply PowerSeries.ext
      intro n
      change coeff n (monomial 0 (1 : R)) = coeff n 1
      rw [coeff_monomial, coeff_one]))
    (fun a b => Subtype.ext (monomial_mul_monomial _ _ _ _).symm)

private def includeRing : R →+* completion A :=
  (homogeneousSum A).comp (DirectSum.decomposeRingEquiv A).toRingHom

@[simp]
lemma coeff_includeRing (r : R) (i : ℕ) :
    coeff i (includeRing A r : PowerSeries R) = (DirectSum.decompose A r i : R) := by
  refine DirectSum.Decomposition.inductionOn A ?_ ?_ ?_ r
  · simp
  · intro j x
    have he : includeRing A (x : R) =
        homogeneousSum A (DirectSum.of (fun j => ↥(A j)) j x) := by
      change homogeneousSum A (DirectSum.decompose A (x : R)) = _
      rw [DirectSum.decompose_coe]
    rw [he, homogeneousSum, DirectSum.toSemiring_of]
    change coeff i (monomial j (x : R)) = _
    by_cases h : i = j
    · subst i
      simp [coeff_monomial_same, DirectSum.of_eq_same]
    · rw [coeff_monomial, if_neg h, DirectSum.decompose_of_mem_ne A x.2 (Ne.symm h)]
  · intro x y hx hy
    rw [map_add, Subring.coe_add, map_add, hx, hy, DirectSum.decompose_add]
    rfl

lemma includeRing_injective : Function.Injective (includeRing A) := by
  intro x y h
  apply (DirectSum.decompose A).injective
  ext i
  simpa only [coeff_includeRing] using congrArg (fun f : completion A => coeff i (f : PowerSeries R)) h

@[simp]
lemma constant_includeRing (r : R) : constant A (includeRing A r) = GradedRing.projZeroRingHom' A r := by
  apply Subtype.ext
  change constantCoeff (includeRing A r : PowerSeries R) = (DirectSum.decompose A r 0 : R)
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_includeRing]


private abbrev c (f : completion A) (i : ℕ) : R := coeff i (f : PowerSeries R)

private lemma coeff_monomial_mul' (f : PowerSeries R) (a : R) (d k : ℕ) :
    coeff k (monomial d a * f) = if d ≤ k then a * coeff (k - d) f else 0 := by
  classical
  rw [coeff_mul]
  by_cases hd : d ≤ k
  · rw [if_pos hd, Finset.sum_eq_single (d, k - d)]
    · simp [coeff_monomial_same]
    · intro p hp hpne
      have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      have hfst : p.1 ≠ d := fun he => hpne (Prod.ext he (by omega))
      simp [coeff_monomial, hfst]
    · exact fun hh => (hh (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega))).elim
  · rw [if_neg hd]
    apply Finset.sum_eq_zero
    intro p hp
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have hfst : p.1 ≠ d := by omega
    simp [coeff_monomial, hfst]

private def lowestTerms (I : Ideal (completion A)) : Set R :=
  {a | ∃ f ∈ I, ∃ d : ℕ, (∀ k < d, c A f k = 0) ∧ c A f d = a}

private lemma finiteLowestTerms [IsNoetherianRing R] (I : Ideal (completion A)) :
    ∃ (m : ℕ) (f : Fin m → completion A) (d : Fin m → ℕ),
      (∀ i, f i ∈ I) ∧
      (∀ i k, k < d i → c A (f i) k = 0) ∧
      Ideal.span (lowestTerms A I) = Ideal.span (Set.range fun i => c A (f i) (d i)) := by
  classical
  obtain ⟨s, hs⟩ := (isNoetherianRing_iff_ideal_fg R).mp inferInstance (Ideal.span (lowestTerms A I))
  have hs' : (s : Set R) ⊆ Submodule.span R (lowestTerms A I) := by
    change (s : Set R) ⊆ Ideal.span (lowestTerms A I)
    rw [← hs]
    exact Submodule.subset_span
  obtain ⟨t, hts, hst⟩ := Submodule.subset_span_finite_of_subset_span hs'
  let e := (Fintype.equivFin {x : R // x ∈ t}).symm
  have hterm : ∀ j, (e j : R) ∈ lowestTerms A I := fun j => hts (e j).2
  choose f hf d hzero hc using hterm
  refine ⟨_, f, d, hf, hzero, ?_⟩
  have hct : Set.range (fun i => c A (f i) (d i)) = (t : Set R) := by
    ext x
    constructor
    · rintro ⟨j, rfl⟩
      simpa [hc j] using (e j).2
    · intro hx
      refine ⟨e.symm ⟨x, hx⟩, ?_⟩
      dsimp only
      rw [hc, e.apply_symm_apply]
  rw [hct]
  exact le_antisymm (hs ▸ Submodule.span_le.mpr hst) (Ideal.span_mono hts)

private lemma splitCoefficient {m : ℕ} (f : Fin m → completion A) (d : Fin m → ℕ)
    (q : R) (n : ℕ) (hq : q ∈ A n)
    (h : q ∈ Ideal.span (Set.range fun i => c A (f i) (d i))) :
    ∃ a : Fin m → R,
      (∀ i, a i ∈ A (n - d i)) ∧
      (∀ i, n < d i → a i = 0) ∧
      ∑ i, a i * c A (f i) (d i) = q := by
  obtain ⟨b, hb⟩ := Ideal.mem_span_range_iff_exists_fun.mp h
  let a : Fin m → R := fun i => if d i ≤ n then DirectSum.decompose A (b i) (n - d i) else 0
  refine ⟨a, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : d i ≤ n
    · simpa only [a, if_pos hi] using (DirectSum.decompose A (b i) (n - d i)).2
    · simp [a, hi]
  · intro i hi
    simp [a, Nat.not_le.mpr hi]
  · have eqn := congrArg (GradedRing.proj A n) hb
    rw [map_sum, GradedRing.proj_apply, DirectSum.decompose_of_mem_same A hq] at eqn
    rw [← eqn]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [GradedRing.proj_apply, a]
    by_cases hi : d i ≤ n
    · rw [if_pos hi]
      exact (DirectSum.coe_decompose_mul_of_right_mem_of_le A ((f i).2 (d i)) hi).symm
    · rw [if_neg hi, zero_mul]
      exact (DirectSum.coe_decompose_mul_of_right_mem_of_not_le A ((f i).2 (d i)) hi).symm


private lemma partialSeriesCoeff (d n k : ℕ) (a : ℕ → R)
    (hz : ∀ j < d, a j = 0) (hk : k + d < n) :
    coeff k (∑ j ∈ Finset.range n, monomial (j - d) (a j)) = a (k + d) := by
  rw [map_sum, Finset.sum_eq_single (k + d)]
  · rw [show k + d - d = k by omega, coeff_monomial_same]
  · intro j _ hj
    by_cases h : j < d
    · simp [hz j h]
    · have hp : k ≠ j - d := by omega
      simp [coeff_monomial, hp]
  · simp [hk]

private lemma coeff_mul_partial (f : completion A) (d k : ℕ)
    (hf : ∀ j < d, c A f j = 0) (a : ℕ → R) (ha : ∀ j < d, a j = 0) :
    coeff k ((∑ j ∈ Finset.range (k + 1), monomial (j - d) (a j)) * (f : PowerSeries R)) =
      coeff k (PowerSeries.mk (fun j => a (j + d)) * (f : PowerSeries R)) := by
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  by_cases h : p.2 < d
  · simp only [hf p.2 h, mul_zero]
  · rw [partialSeriesCoeff d (k + 1) p.1 a ha (by omega), coeff_mk]

private theorem generatedByLowestTerms {m : ℕ} (I : Ideal (completion A))
    (f : Fin m → completion A) (d : Fin m → ℕ) (hf : ∀ i, f i ∈ I)
    (hzero : ∀ i k, k < d i → c A (f i) k = 0)
    (hspan : Ideal.span (lowestTerms A I) = Ideal.span (Set.range fun i => c A (f i) (d i))) :
    Ideal.span (Set.range f) = I := by
  classical
  refine le_antisymm (Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hf i)) ?_
  intro g hg
  let Low (n : ℕ) := {v : I // ∀ k < n, c A v.1 k = 0}
  have hchoice (n : ℕ) (z : Low n) :
      ∃ a : Fin m → R,
        (∀ i, a i ∈ A (n - d i)) ∧ (∀ i, n < d i → a i = 0) ∧
          ∑ i, a i * c A (f i) (d i) = c A z.1.1 n := by
    apply splitCoefficient A f d _ n (z.1.1.2 n)
    rw [← hspan]
    exact Ideal.subset_span ⟨z.1.1, z.1.2, n, z.2, rfl⟩
  choose a ha haz has using hchoice
  let correction (n : ℕ) (z : Low n) : completion A :=
    ∑ i, homogeneousSeries A (n - d i) ⟨a n z i, ha n z i⟩ * f i
  have corrMem (n : ℕ) (z : Low n) : correction n z ∈ I :=
    I.sum_mem (fun i _ => I.mul_mem_left _ (hf i))
  have corrCoeff (n : ℕ) (z : Low n) (k : ℕ) (hk : k ≤ n) :
      c A (correction n z) k = if k = n then c A z.1.1 n else 0 := by
    change coeff k (((correction n z) : completion A) : PowerSeries R) = _
    unfold correction
    rw [← Subring.coe_subtype, map_sum, map_sum]
    simp only [Subring.coe_subtype, Subring.coe_mul]
    change (∑ i, coeff k (monomial (n - d i) (a n z i) * (f i : PowerSeries R))) = _
    simp only [coeff_monomial_mul']
    by_cases heq : k = n
    · subst k
      rw [if_pos rfl, ← has n z]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [if_pos (by omega : n - d i ≤ n)]
      by_cases hi : d i ≤ n
      · rw [show n - (n - d i) = d i by omega]
      · simp [haz n z i (by omega : n < d i)]
    · rw [if_neg heq]
      refine Finset.sum_eq_zero fun i _ => ?_
      split_ifs with h
      · by_cases hi : d i ≤ n
        · have hkd : k - (n - d i) < d i := by omega
          change a n z i * c A (f i) (k - (n - d i)) = 0
          rw [hzero i _ hkd, mul_zero]
        · simp [haz n z i (by omega : n < d i)]
      · rfl
  let truncStep (n : ℕ) (z : Low n) : Low (n + 1) :=
    ⟨⟨z.1.1 - correction n z, I.sub_mem z.1.2 (corrMem n z)⟩, fun k hk => by
      change c A (z.1.1 - correction n z) k = 0
      have hs : c A (z.1.1 - correction n z) k = c A z.1.1 k - c A (correction n z) k :=
        map_sub (coeff k) (z.1.1 : PowerSeries R) (correction n z : PowerSeries R)
      rw [hs, corrCoeff n z k (by omega : k ≤ n)]
      by_cases he : k = n
      · subst k; simp
      · rw [if_neg he, z.2 k (by omega), sub_zero]⟩
  let residual : ∀ n, Low n := fun n =>
    Nat.rec (motive := Low) ⟨⟨g, hg⟩, fun k hk => (Nat.not_lt_zero k hk).elim⟩ truncStep n
  let b (i : Fin m) : completion A :=
    ⟨PowerSeries.mk (fun j => a (j + d i) (residual (j + d i)) i), fun j => by
      rw [coeff_mk]
      simpa using ha (j + d i) (residual (j + d i)) i⟩
  have telescoping (n : ℕ) :
      g = (residual n).1.1 + ∑ j ∈ Finset.range n, correction j (residual j) := by
    induction n with
    | zero => simp [residual]
    | succ n ih =>
      rw [Finset.sum_range_succ, ← add_assoc, add_right_comm]
      change g = ((residual n).1.1 - correction n (residual n) +
        correction n (residual n)) + ∑ j ∈ Finset.range n, correction j (residual j)
      rw [sub_add_cancel]
      exact ih
  have eq_sum : g = ∑ i, b i * f i := by
    apply Subtype.ext
    apply PowerSeries.ext
    intro k
    have hcoef := congrArg (fun u : completion A => c A u k) (telescoping (k + 1))
    have hres : c A (residual (k + 1)).1.1 k = 0 := (residual (k + 1)).2 k (Nat.lt_succ_self _)
    change c A g k = c A (∑ i, b i * f i) k
    conv_lhs => rw [hcoef]
    have hadd (x y : completion A) : c A (x + y) k = c A x k + c A y k :=
      map_add (coeff k) (x : PowerSeries R) (y : PowerSeries R)
    rw [hadd, hres, zero_add]
    simp only [correction]
    rw [Finset.sum_comm]
    change ((coeff k).toAddMonoidHom.comp (completion A).subtype.toAddMonoidHom) (∑ i, _) =
      ((coeff k).toAddMonoidHom.comp (completion A).subtype.toAddMonoidHom) (∑ i, _)
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change coeff k (((∑ j ∈ Finset.range (k + 1), _) : completion A) : PowerSeries R) = _
    rw [← Subring.coe_subtype, map_sum]
    simp only [Subring.coe_subtype, Subring.coe_mul, ← Finset.sum_mul]
    change coeff k ((∑ j ∈ Finset.range (k + 1),
      monomial (j - d i) (a j (residual j) i)) * (f i : PowerSeries R)) =
        coeff k (PowerSeries.mk (fun j => a (j + d i) (residual (j + d i)) i) *
          (f i : PowerSeries R))
    exact coeff_mul_partial A (f i) (d i) k (hzero i)
      (fun j => a j (residual j) i) (fun j hj => haz j (residual j) i hj)
  exact Ideal.mem_span_range_iff_exists_fun.mpr ⟨b, eq_sum.symm⟩

theorem isNoetherianRing_completion [IsNoetherianRing R] :
    IsNoetherianRing (completion A) := by
  rw [isNoetherianRing_iff_ideal_fg]
  intro I
  obtain ⟨m, f, d, hf, hz, hs⟩ := finiteLowestTerms A I
  exact Submodule.fg_iff_exists_fin_generating_family.mpr
    ⟨m, f, generatedByLowestTerms A I f d hf hz hs⟩


private def oppositeGrade (i : ℕ) : AddSubgroup Rᵐᵒᵖ :=
  (A i).comap (MulOpposite.opAddEquiv : R ≃+ Rᵐᵒᵖ).symm.toAddMonoidHom

private def oppositeGradeEquiv (i : ℕ) : A i ≃+ oppositeGrade A i where
  toFun x := ⟨MulOpposite.op x.1, x.2⟩
  invFun x := ⟨x.1.unop, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

private instance gradedRingOppositeGrade : GradedRing (oppositeGrade A) where
  one_mem := show (1 : R) ∈ A 0 from SetLike.GradedOne.one_mem
  mul_mem {i j} {x y} hx hy := by
    change y.unop * x.unop ∈ A (i + j)
    rw [Nat.add_comm i j]
    exact SetLike.GradedMul.mul_mem (show y.unop ∈ A j from hy) (show x.unop ∈ A i from hx)
  toDecomposition := by
    let e := DirectSum.congrAddEquiv (oppositeGradeEquiv A)
    let f := e.toAddMonoidHom.comp ((DirectSum.decomposeAddEquiv A).toAddMonoidHom.comp
      (MulOpposite.opAddEquiv : R ≃+ Rᵐᵒᵖ).symm.toAddMonoidHom)
    have he : (DirectSum.coeAddMonoidHom (oppositeGrade A)).comp e.toAddMonoidHom =
        (MulOpposite.opAddEquiv : R ≃+ Rᵐᵒᵖ).toAddMonoidHom.comp (DirectSum.coeAddMonoidHom A) := by
      apply DirectSum.addHom_ext
      intro i a
      simp only [AddMonoidHom.comp_apply]
      change DirectSum.coeAddMonoidHom (oppositeGrade A)
          (DirectSum.map (fun j => (oppositeGradeEquiv A j).toAddMonoidHom) (DirectSum.of (fun j => ↥(A j)) i a)) = _
      rw [DirectSum.map_of, DirectSum.coeAddMonoidHom_of, DirectSum.coeAddMonoidHom_of]
      rfl
    have hreal : ∀ x : Rᵐᵒᵖ, DirectSum.coeAddMonoidHom (oppositeGrade A) (f x) = x := by
      intro x
      change ((DirectSum.coeAddMonoidHom (oppositeGrade A)).comp e.toAddMonoidHom)
          (DirectSum.decompose A x.unop) = x
      rw [he]
      exact congrArg MulOpposite.op ((DirectSum.decompose A).left_inv x.unop)
    refine DirectSum.Decomposition.ofAddHom (oppositeGrade A) f (AddMonoidHom.ext hreal) ?_
    apply AddMonoidHom.ext
    intro x
    have hf : Function.Surjective f :=
      (e.surjective.comp (DirectSum.decompose A).surjective).comp MulOpposite.opEquiv.symm.surjective
    obtain ⟨t, rfl⟩ := hf x
    change f (DirectSum.coeAddMonoidHom (oppositeGrade A) (f t)) = f t
    rw [hreal]

@[simp]
lemma proj_oppositeGrade (q : ℕ) (x : R) :
    GradedRing.proj (oppositeGrade A) q (MulOpposite.op x) =
      MulOpposite.op (GradedRing.proj A q x) := by
  refine DirectSum.Decomposition.inductionOn A ?_ ?_ ?_ x
  · simp
  · intro j a
    have ha : MulOpposite.op (a : R) ∈ oppositeGrade A j := a.2
    simp only [GradedRing.proj_apply]
    by_cases h : j = q
    · subst j
      rw [DirectSum.decompose_of_mem_same _ ha, DirectSum.decompose_of_mem_same A a.2]
    · rw [DirectSum.decompose_of_mem_ne _ ha h, DirectSum.decompose_of_mem_ne A a.2 h]
      rfl
  · intro a b ha hb
    rw [MulOpposite.op_add, map_add, ha, hb, map_add, MulOpposite.op_add]

private def oppositeCompletionEquiv : completion (oppositeGrade A) ≃+* (completion A)ᵐᵒᵖ where
  toFun f := MulOpposite.op ⟨PowerSeries.mk (fun i => (c (oppositeGrade A) f i).unop), by
    intro i
    rw [coeff_mk]
    exact f.2 i⟩
  invFun f := ⟨PowerSeries.mk (fun i => MulOpposite.op (c A f.unop i)), by
    intro i
    rw [coeff_mk]
    exact f.unop.2 i⟩
  left_inv f := by
    apply Subtype.ext
    apply PowerSeries.ext
    intro i
    simp only [coeff_mk, c, MulOpposite.unop_op, MulOpposite.op_unop]
  right_inv f := by
    apply MulOpposite.unop_injective
    apply Subtype.ext
    apply PowerSeries.ext
    intro i
    simp only [coeff_mk, c, MulOpposite.unop_op, MulOpposite.op_unop]
  map_add' f g := by
    apply MulOpposite.unop_injective
    apply Subtype.ext
    apply PowerSeries.ext
    intro i
    change coeff i (PowerSeries.mk (fun j => (c (oppositeGrade A) (f + g) j).unop)) =
      coeff i (PowerSeries.mk (fun j => (c (oppositeGrade A) f j).unop) +
        PowerSeries.mk (fun j => (c (oppositeGrade A) g j).unop))
    simp only [coeff_mk, c, Subring.coe_add, map_add, MulOpposite.unop_add]
  map_mul' f g := by
    apply MulOpposite.unop_injective
    apply Subtype.ext
    apply PowerSeries.ext
    intro i
    change coeff i (PowerSeries.mk (fun j => (c (oppositeGrade A) (f * g) j).unop)) =
      coeff i (PowerSeries.mk (fun j => (c (oppositeGrade A) g j).unop) *
        PowerSeries.mk (fun j => (c (oppositeGrade A) f j).unop))
    simp only [coeff_mk, c, Subring.coe_mul, coeff_mul]
    change (MulOpposite.opAddEquiv : R ≃+ Rᵐᵒᵖ).symm (∑ p ∈ Finset.HasAntidiagonal.antidiagonal i, _) = _
    rw [map_sum]
    simp only [MulOpposite.opAddEquiv_symm_apply, MulOpposite.unop_mul]
    exact Finset.Nat.sum_antidiagonal_swap (f := fun p =>
      (c (oppositeGrade A) g p.1).unop * (c (oppositeGrade A) f p.2).unop)

theorem isNoetherianRing_op_completion [IsNoetherianRing Rᵐᵒᵖ] :
    IsNoetherianRing (completion A)ᵐᵒᵖ := by
  letI := isNoetherianRing_completion (oppositeGrade A)
  exact isNoetherianRing_of_ringEquiv _ (oppositeCompletionEquiv A)

end

end DegreeCompletion

private lemma projDim_le_iff (R : Type) [Ring R] (M : ModuleCat.{0} R) (n : ℕ) :
    projDim R M ≤ (n : ℕ∞) ↔ HasProjectiveDimensionLE M n := by
  let _ : HasExt.{0} (ModuleCat.{0} R) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} R)
  rw [HasProjectiveDimensionLE, hasProjectiveDimensionLT_iff]
  unfold projDim
  constructor
  · intro h i hi N e
    by_contra hne
    have hnt : Nontrivial (Ext.{0} M N i) := ⟨e, 0, hne⟩
    have hle : (i : ℕ∞) ≤ (n : ℕ∞) := by
      have h1 : (i : ℕ∞) ≤ ⨆ (_ : Nontrivial (Ext.{0} M N i)), (i : ℕ∞) :=
        le_iSup (fun (_ : Nontrivial (Ext.{0} M N i)) => (i : ℕ∞)) hnt
      have h2 : (⨆ (_ : Nontrivial (Ext.{0} M N i)), (i : ℕ∞)) ≤
          ⨆ (k : ℕ) (_ : Nontrivial (Ext.{0} M N k)), (k : ℕ∞) :=
        le_iSup (fun k : ℕ => ⨆ (_ : Nontrivial (Ext.{0} M N k)), (k : ℕ∞)) i
      have h3 : (⨆ (k : ℕ) (_ : Nontrivial (Ext.{0} M N k)), (k : ℕ∞)) ≤
          ⨆ (N : ModuleCat.{0} R) (k : ℕ) (_ : Nontrivial (Ext.{0} M N k)), (k : ℕ∞) :=
        le_iSup (fun N : ModuleCat.{0} R =>
          ⨆ (k : ℕ) (_ : Nontrivial (Ext.{0} M N k)), (k : ℕ∞)) N
      exact le_trans (le_trans (le_trans h1 h2) h3) h
    have hin : i ≤ n := Nat.cast_le.mp hle
    omega
  · intro h
    refine iSup_le fun N => iSup_le fun k => iSup_le fun hnt => ?_
    by_contra hgt
    have hlt : n < k := by
      rw [Nat.cast_le] at hgt
      omega
    obtain ⟨a, b, hab⟩ := hnt
    have ha : a = 0 := h k hlt a
    have hb : b = 0 := h k hlt b
    exact hab (ha.trans hb.symm)


private theorem finitePiPd (R : Type) [Ring R] {ι : Type} [Fintype ι]
    (F : ι → ModuleCat.{0} R) (n : ℕ) (h : ∀ i, HasProjectiveDimensionLE (F i) n) :
    HasProjectiveDimensionLE (ModuleCat.of R (∀ i, F i)) n := by
  letI : HasExt.{0} (ModuleCat.{0} R) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} R)
  refine @hasProjectiveDimensionLT_of_iso _ _ _ _ _ (ModuleCat.biproductIsoPi F) (n + 1) ?_
  apply HasProjectiveDimensionLT.mk
  intro k hk N e
  let eqv := Ext.biproductAddEquiv (biproduct.isBilimit F) N k
  apply eqv.injective
  rw [map_zero]
  funext i
  letI := h i
  exact (eqv e i).eq_zero_of_hasProjectiveDimensionLT (n + 1) hk

private theorem semisimplePd (R D : Type) [Ring R] [Ring D] [IsSemisimpleRing D]
    (f : R →+* D) (hf : Function.Surjective f) (n : ℕ)
    (h : ∀ (S : Type) [AddCommGroup S] [Module R S] [IsSimpleModule R S],
      projDim R (ModuleCat.of R S) ≤ (n : ℕ∞)) :
    letI : Module R D := Module.compHom D f
    projDim R (ModuleCat.of R D) ≤ (n : ℕ∞) := by
  letI : Module R D := Module.compHom D f
  letI : RingHomSurjective f := ⟨hf⟩
  obtain ⟨m, V, e, hV⟩ := IsSemisimpleModule.exists_linearEquiv_fin_dfinsupp D D
  letI (i : Fin m) : Module R (V i) := Module.compHom (V i) f
  let F (i : Fin m) : ModuleCat.{0} R := ModuleCat.of R (V i)
  have hF (i : Fin m) : HasProjectiveDimensionLE (F i) n := by
    let l : (V i) →ₛₗ[f] (V i) :=
      { toFun := id, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    letI : IsSimpleModule R (V i) :=
      (l.isSimpleModule_iff_of_bijective Function.bijective_id).2 (hV i)
    exact (projDim_le_iff R (F i) n).1 (h (V i))
  let eD : D ≃ₗ[D] (∀ i : Fin m, V i) :=
    e.trans DFinsupp.linearEquivFunOnFintype
  let eR : D ≃ₗ[R] (∀ i : Fin m, V i) :=
    { toAddEquiv := eD.toAddEquiv, map_smul' := fun r x ↦ eD.map_smul (f r) x }
  letI := finitePiPd R F n hF
  exact (projDim_le_iff R _ n).2
    (hasProjectiveDimensionLT_of_iso eR.symm.toModuleIso (n + 1))

/-- The degree-zero semisimple quotient, regarded as a left module over the graded ring. -/
private def residue (R : Type) [Ring R] (A : ℕ → AddSubgroup R) [GradedRing A] : ModuleCat.{0} R :=
  let f := (Ideal.Quotient.mk (Ring.jacobson (A 0))).comp (GradedRing.projZeroRingHom' A)
  letI := Module.compHom (A 0 ⧸ Ring.jacobson (A 0)) f
  ModuleCat.of R (A 0 ⧸ Ring.jacobson (A 0))

/-- A homogeneous right ideal is closed under every homogeneous projection. -/
private def HomogeneousRight {R : Type} [Ring R] (A : ℕ → AddSubgroup R) [GradedRing A]
    (J : Submodule Rᵐᵒᵖ Rᵐᵒᵖ) : Prop :=
  ∀ x ∈ J, ∀ i : ℕ, MulOpposite.op (GradedRing.proj A i x.unop) ∈ J


open DegreeCompletion

/-- Ascent to the completion for the degree-zero semisimple quotient.
Complete a graded finite projective resolution degree by degree. -/
def H1 : Prop :=
  ∀ (R : Type) [Ring R] [IsNoetherianRing R]
    (A : ℕ → AddSubgroup R) [GradedRing A] (n : ℕ),
    ∀ B : Subring (PowerSeries R),
    (∀ f, f ∈ B ↔ ∀ i : ℕ, PowerSeries.coeff i f ∈ A i) →
    IsSemisimpleRing (A 0 ⧸ Ring.jacobson (A 0)) →
    projDim R (residue R A) ≤ (n : ℕ∞) →
    projDim B (ModuleCat.of B (B ⧸ Ring.jacobson B)) ≤ (n : ℕ∞)

/-- Descent from the completion for homogeneous cyclic right modules.
For a finite graded presentation, extract a degree-preserving section from a section
of the completed presentation. -/
def H2 : Prop :=
  ∀ (R : Type) [Ring R] [IsNoetherianRing Rᵐᵒᵖ]
    (A : ℕ → AddSubgroup R) [GradedRing A] (n : ℕ),
    ∀ B : Subring (PowerSeries R),
    (∀ f, f ∈ B ↔ ∀ i : ℕ, PowerSeries.coeff i f ∈ A i) →
    (∀ K : Submodule Bᵐᵒᵖ Bᵐᵒᵖ,
      projDim Bᵐᵒᵖ (ModuleCat.of Bᵐᵒᵖ (Bᵐᵒᵖ ⧸ K)) ≤ (n : ℕ∞)) →
    ∀ J : Submodule Rᵐᵒᵖ Rᵐᵒᵖ, HomogeneousRight A J →
      projDim Rᵐᵒᵖ (ModuleCat.of Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ J)) ≤ (n : ℕ∞)

/-- Over a two-sided Noetherian semilocal ring the left projective dimension of the
semisimple quotient bounds the right projective dimension of each cyclic module. -/
def H3 : Prop :=
  ∀ (B : Type) [Ring B] [IsNoetherianRing B] [IsNoetherianRing Bᵐᵒᵖ] (n : ℕ),
    IsSemisimpleRing (B ⧸ Ring.jacobson B) →
    projDim B (ModuleCat.of B (B ⧸ Ring.jacobson B)) ≤ (n : ℕ∞) →
    ∀ K : Submodule Bᵐᵒᵖ Bᵐᵒᵖ,
      projDim Bᵐᵒᵖ (ModuleCat.of Bᵐᵒᵖ (Bᵐᵒᵖ ⧸ K)) ≤ (n : ℕ∞)

/-- Transfer from homogeneous quotients to all cyclic quotients using the increasing degree
filtration. The ideal of leading components controls the ideal's projective dimension.
Taking its cyclic quotient adds at most one to the bound. -/
def H4 : Prop :=
  ∀ (R : Type) [Ring R] [IsNoetherianRing Rᵐᵒᵖ]
    (A : ℕ → AddSubgroup R) [GradedRing A] (n : ℕ),
    (∀ J : Submodule Rᵐᵒᵖ Rᵐᵒᵖ, HomogeneousRight A J →
      projDim Rᵐᵒᵖ (ModuleCat.of Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ J)) ≤ (n : ℕ∞)) →
    ∀ J : Submodule Rᵐᵒᵖ Rᵐᵒᵖ,
      projDim Rᵐᵒᵖ (ModuleCat.of Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ J)) ≤ (↑(n + 1) : ℕ∞)


theorem main : H1 → H2 → H3 → H4 →
    OMA.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1.H1 := by
  intro h1 h2 h3 h4 R _ _ _ n _ ⟨A, hA, hs⟩ hsimple J
  let f := (Ideal.Quotient.mk (Ring.jacobson (A 0))).comp (GradedRing.projZeroRingHom' A)
  have hf : Function.Surjective f :=
    Ideal.Quotient.mk_surjective.comp (GradedRing.projZeroRingHom'_surjective A)
  have hres : projDim R (residue R A) ≤ (n : ℕ∞) := semisimplePd R _ f hf n hsimple
  let _ := isNoetherianRing_completion A
  let _ := isNoetherianRing_op_completion A
  have hBC (g : PowerSeries R) :
      g ∈ completion A ↔ ∀ i : ℕ, PowerSeries.coeff i g ∈ A i := Iff.rfl
  have hB := h3 (completion A) n (semilocal_completion A)
    (h1 R A n (completion A) hBC hs hres)
  exact (h4 R A n (h2 R A n (completion A) hBC hB) J).trans_lt (ENat.natCast_lt_top (n + 1))

end OMA.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1

namespace Child0

-- Credit: @bigdegenenergy

namespace OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1

open CategoryTheory CategoryTheory.Abelian PowerSeries

noncomputable section

/-! Part 1: Degree completion ring and its Jacobson quotient -/

private def completion {R : Type} [Ring R] (A : ℕ → AddSubgroup R) [GradedRing A] :
    Subring (PowerSeries R) where
  carrier := {f | ∀ i : ℕ, coeff i f ∈ A i}
  one_mem' := by
    intro i
    cases i with
    | zero => rw [coeff_zero_one]; exact SetLike.GradedOne.one_mem
    | succ i => simp [coeff_one]
  mul_mem' := by
    intro f g hf hg i
    rw [coeff_mul]
    refine (A i).sum_mem ?_
    intro p hp
    obtain ⟨j, k⟩ := p
    have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    subst i
    exact SetLike.GradedMul.mul_mem (hf j) (hg k)
  zero_mem' := by intro i; simp
  add_mem' := by
    intro f g hf hg i
    rw [map_add]
    exact (A i).add_mem (hf i) (hg i)
  neg_mem' := by
    intro f hf i
    rw [map_neg]
    exact (A i).neg_mem (hf i)

private def constant {R : Type} [Ring R] (A : ℕ → AddSubgroup R) [GradedRing A] :
    completion A →+* A 0 :=
  ((PowerSeries.constantCoeff (R := R)).comp (completion A).subtype).codRestrict
    (SetLike.GradeZero.subsemiring A) (fun f ↦ by
      change constantCoeff (f : PowerSeries R) ∈ A 0
      rw [← coeff_zero_eq_constantCoeff_apply]
      exact f.2 0)

private lemma constant_surjective {R : Type} [Ring R] (A : ℕ → AddSubgroup R) [GradedRing A] :
    Function.Surjective (constant A) := by
  intro x
  refine ⟨⟨C (x : R), ?_⟩, ?_⟩
  · intro i
    cases i with
    | zero => simp [coeff_zero_eq_constantCoeff_apply]
    | succ i => simp
  · apply Subtype.ext
    exact constantCoeff_C (x : R)

private lemma inverse_mem {R : Type} [Ring R] (A : ℕ → AddSubgroup R) [GradedRing A]
    (f : completion A) : PowerSeries.invOfUnit (f : PowerSeries R) 1 ∈ completion A := by
  change ∀ i : ℕ, coeff i (invOfUnit (f : PowerSeries R) 1) ∈ A i
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rw [coeff_invOfUnit]
    by_cases hi : i = 0
    · subst i
      simp only [if_true, inv_one, Units.val_one]
      exact SetLike.GradedOne.one_mem
    · simp only [hi, if_false, inv_one, Units.val_one, neg_mul, one_mul]
      apply (A i).neg_mem
      refine (A i).sum_mem ?_
      intro p hp
      obtain ⟨j, k⟩ := p
      have heq := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      by_cases hk : k < i
      · rw [if_pos hk, ← heq]
        exact SetLike.GradedMul.mul_mem (f.2 j) (ih k hk)
      · rw [if_neg hk]
        exact (A i).zero_mem

private lemma isUnit_of_constant_eq_one {R : Type} [Ring R] (A : ℕ → AddSubgroup R) [GradedRing A]
    (f : completion A) (h : constant A f = 1) : IsUnit f := by
  have h' : PowerSeries.constantCoeff (f : PowerSeries R) = ↑(1 : Rˣ) :=
    congrArg Subtype.val h
  let g : completion A := ⟨invOfUnit (f : PowerSeries R) 1, inverse_mem A f⟩
  exact ⟨⟨f, g, Subtype.ext (mul_invOfUnit _ _ h'), Subtype.ext (invOfUnit_mul _ _ h')⟩, rfl⟩

private lemma ker_constant_le_jacobson {R : Type} [Ring R] (A : ℕ → AddSubgroup R) [GradedRing A] :
    RingHom.ker (constant A) ≤ Ring.jacobson (completion A) := by
  intro f hf
  rw [Ring.jacobson_eq_sInf_isMaximal, Submodule.mem_sInf]
  intro I hI
  by_contra hn
  obtain ⟨r, i, hi, hri⟩ := hI.exists_inv hn
  have he : i = 1 - r * f := by
    have hh := congrArg (fun x => x - r * f) hri
    simpa [add_sub_cancel_left] using hh
  rw [he] at hi
  have hconst : constant A (1 - r * f) = 1 := by
    rw [map_sub, map_mul, RingHom.mem_ker.mp hf, mul_zero, map_one, sub_zero]
  exact hI.ne_top (Ideal.eq_top_of_isUnit_mem I hi (isUnit_of_constant_eq_one A _ hconst))

private def completionResidue {R : Type} [Ring R] (A : ℕ → AddSubgroup R) [GradedRing A] :
    completion A →+* (A 0 ⧸ Ring.jacobson (A 0)) :=
  (Ideal.Quotient.mk (Ring.jacobson (A 0))).comp (constant A)

private lemma completionResidue_surjective {R : Type} [Ring R] (A : ℕ → AddSubgroup R)
    [GradedRing A] : Function.Surjective (completionResidue A) :=
  Ideal.Quotient.mk_surjective.comp (constant_surjective A)

private lemma ker_completionResidue {R : Type} [Ring R] (A : ℕ → AddSubgroup R) [GradedRing A] :
    RingHom.ker (completionResidue A) = Ring.jacobson (completion A) := by
  let _ : RingHomSurjective (constant A) := ⟨constant_surjective A⟩
  change Ideal.comap (constant A) (RingHom.ker (Ideal.Quotient.mk (Ring.jacobson (A 0)))) = _
  rw [Ideal.mk_ker]
  exact Module.comap_jacobson_of_ker_le (f := (constant A).toSemilinearMap)
    (constant_surjective A) (ker_constant_le_jacobson A)

private def completionResidueEquiv {R : Type} [Ring R] (A : ℕ → AddSubgroup R) [GradedRing A] :
    (completion A ⧸ Ring.jacobson (completion A)) ≃+* (A 0 ⧸ Ring.jacobson (A 0)) :=
  (Ideal.quotEquivOfEq (ker_completionResidue A).symm).trans
    (RingHom.quotientKerEquivOfSurjective (completionResidue_surjective A))

private lemma completionResidueEquiv_mk {R : Type} [Ring R] (A : ℕ → AddSubgroup R) [GradedRing A]
    (b : completion A) :
    completionResidueEquiv A (Ideal.Quotient.mk (Ring.jacobson (completion A)) b) =
      completionResidue A b := by
  rfl

/-! Part 2: N-graded left R-modules and graded sections -/

private structure GradedMod {R : Type} [Ring R] (A : ℕ → AddSubgroup R) [GradedRing A] where
  carrier : Type
  addCommGroup : AddCommGroup carrier
  module : Module R carrier
  piece : ℕ → AddSubgroup carrier
  smul_mem : ∀ {i j : ℕ} {r : R} {x : carrier}, r ∈ A i → x ∈ piece j → r • x ∈ piece (i + j)
  proj : ℕ → carrier →+ carrier
  proj_mem : ∀ i x, proj i x ∈ piece i
  proj_of_mem_same : ∀ {i : ℕ} {x : carrier}, x ∈ piece i → proj i x = x
  proj_of_mem_ne : ∀ {i j : ℕ} {x : carrier}, x ∈ piece i → j ≠ i → proj j x = 0
  sum_proj : ∀ x : carrier, ∃ s : Finset ℕ, (∀ i, i ∉ s → proj i x = 0) ∧ ∑ i ∈ s, proj i x = x

private instance {R : Type} [Ring R] {A : ℕ → AddSubgroup R} [GradedRing A] (M : GradedMod A) :
    AddCommGroup M.carrier := M.addCommGroup

private instance {R : Type} [Ring R] {A : ℕ → AddSubgroup R} [GradedRing A] (M : GradedMod A) :
    Module R M.carrier := M.module

private lemma sum_proj_of_subset {R : Type} [Ring R] {A : ℕ → AddSubgroup R} [GradedRing A]
    (M : GradedMod A) {x : M.carrier} {s : Finset ℕ} (hs : ∀ i, i ∉ s → M.proj i x = 0) :
    ∑ i ∈ s, M.proj i x = x := by
  classical
  obtain ⟨t, ht, hsum⟩ := M.sum_proj x
  have h1 : ∑ i ∈ s, M.proj i x = ∑ i ∈ s ∪ t, M.proj i x :=
    Finset.sum_subset Finset.subset_union_left (fun i _ hi => hs i hi)
  have h2 : ∑ i ∈ t, M.proj i x = ∑ i ∈ s ∪ t, M.proj i x :=
    Finset.sum_subset Finset.subset_union_right (fun i _ hi => ht i hi)
  rw [h1, ← h2, hsum]

private lemma proj_smul_of_mem {R : Type} [Ring R] {A : ℕ → AddSubgroup R} [GradedRing A]
    (M : GradedMod A) {e : ℕ} {r : R} (hr : r ∈ A e) (d : ℕ) (x : M.carrier) :
    M.proj (e + d) (r • x) = r • M.proj d x := by
  classical
  obtain ⟨s, hs, _⟩ := M.sum_proj x
  have hsum : ∑ j ∈ insert d s, M.proj j x = x :=
    sum_proj_of_subset M (fun j hj => hs j (fun hjs => hj (Finset.mem_insert_of_mem hjs)))
  conv_lhs => rw [← hsum]
  rw [Finset.smul_sum, map_sum, Finset.sum_eq_single d]
  · exact M.proj_of_mem_same (M.smul_mem hr (M.proj_mem d x))
  · intro j _ hjd
    exact M.proj_of_mem_ne (M.smul_mem hr (M.proj_mem j x)) (by omega)
  · intro hd
    exact (hd (Finset.mem_insert_self d s)).elim

private lemma hom_comm_proj {R : Type} [Ring R] {A : ℕ → AddSubgroup R} [GradedRing A]
    {M N : GradedMod A} (f : M.carrier →ₗ[R] N.carrier)
    (hf : ∀ i x, x ∈ M.piece i → f x ∈ N.piece i) (k : ℕ) (x : M.carrier) :
    N.proj k (f x) = f (M.proj k x) := by
  classical
  obtain ⟨s, hs, _⟩ := M.sum_proj x
  have hsum : ∑ j ∈ insert k s, M.proj j x = x :=
    sum_proj_of_subset M (fun j hj => hs j (fun hjs => hj (Finset.mem_insert_of_mem hjs)))
  conv_lhs => rw [← hsum]
  rw [map_sum, map_sum, Finset.sum_eq_single k]
  · exact N.proj_of_mem_same (hf k _ (M.proj_mem k x))
  · intro j _ hjk
    exact N.proj_of_mem_ne (hf j _ (M.proj_mem j x)) (Ne.symm hjk)
  · intro hk
    exact (hk (Finset.mem_insert_self k s)).elim

private lemma exists_graded_section {R : Type} [Ring R] {A : ℕ → AddSubgroup R} [GradedRing A]
    {M N : GradedMod A} (p : M.carrier →ₗ[R] N.carrier)
    (hp : ∀ i x, x ∈ M.piece i → p x ∈ N.piece i)
    (s : N.carrier →ₗ[R] M.carrier) (hps : p.comp s = LinearMap.id) :
    ∃ s0 : N.carrier →ₗ[R] M.carrier,
      (∀ i x, x ∈ N.piece i → s0 x ∈ M.piece i) ∧ p.comp s0 = LinearMap.id := by
  let f (x : N.carrier) : M.carrier := ∑ᶠ i : ℕ, M.proj i (s (N.proj i x))
  have hfin (x : N.carrier) :
      (Function.support fun i : ℕ => M.proj i (s (N.proj i x))).Finite := by
    obtain ⟨t, ht, _⟩ := N.sum_proj x
    refine (t.finite_toSet).subset ?_
    intro i hi
    by_contra hit
    apply hi
    simp only [ht i hit, map_zero]
  have hf_mem {d : ℕ} {x : N.carrier} (hx : x ∈ N.piece d) :
      f x = M.proj d (s x) := by
    dsimp only [f]
    rw [finsum_eq_single _ d]
    · rw [N.proj_of_mem_same hx]
    · intro i hi
      rw [N.proj_of_mem_ne hx hi, map_zero, map_zero]
  have hf_add (x y : N.carrier) : f (x + y) = f x + f y := by
    dsimp only [f]
    have heq : (fun i : ℕ => M.proj i (s (N.proj i (x + y)))) =
        fun i : ℕ => M.proj i (s (N.proj i x)) + M.proj i (s (N.proj i y)) := by
      funext i
      simp only [map_add]
    rw [heq, finsum_add_distrib (hfin x) (hfin y)]
  let fAdd : N.carrier →+ M.carrier :=
    { toFun := f
      map_zero' := by simp [f]
      map_add' := hf_add }
  have hf_smul_homog {e d : ℕ} {r : R} {x : N.carrier} (hr : r ∈ A e) (hx : x ∈ N.piece d) :
      f (r • x) = r • f x := by
    rw [hf_mem (N.smul_mem hr hx), hf_mem hx, map_smul, proj_smul_of_mem M hr d (s x)]
  have hf_smul (r : R) (x : N.carrier) : f (r • x) = r • f x := by
    refine DirectSum.Decomposition.inductionOn A ?_ ?_ ?_ r
    · simp [f]
    · intro e a
      obtain ⟨t, _, hsum⟩ := N.sum_proj x
      conv_lhs => rw [← hsum]
      conv_rhs => rw [← hsum]
      rw [Finset.smul_sum]
      change fAdd (∑ d ∈ t, (a : R) • N.proj d x) = (a : R) • fAdd (∑ d ∈ t, N.proj d x)
      rw [map_sum, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      exact hf_smul_homog a.2 (N.proj_mem d x)
    · intro r1 r2 h1 h2
      rw [add_smul, hf_add, h1, h2, add_smul]
  let s0 : N.carrier →ₗ[R] M.carrier :=
    { toFun := f
      map_add' := hf_add
      map_smul' := hf_smul }
  refine ⟨s0, ?_, ?_⟩
  · intro i x hx
    change f x ∈ M.piece i
    rw [hf_mem hx]
    exact M.proj_mem i (s x)
  · ext x
    obtain ⟨t, _, hsum⟩ := N.sum_proj x
    simp only [LinearMap.comp_apply, LinearMap.id_apply]
    conv_lhs => rw [← hsum]
    conv_rhs => rw [← hsum]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    change p (f (N.proj d x)) = N.proj d x
    rw [hf_mem (N.proj_mem d x), ← hom_comm_proj p hp d (s (N.proj d x))]
    have hsec : p (s (N.proj d x)) = N.proj d x := LinearMap.congr_fun hps (N.proj d x)
    rw [hsec, N.proj_of_mem_same (N.proj_mem d x)]

/-! Part 3: Graded free modules, homogeneous submodules, and presentations -/

private def freeMod {R : Type} [Ring R] (A : ℕ → AddSubgroup R) [GradedRing A]
    (m : ℕ) (d : Fin m → ℕ) : GradedMod A where
  carrier := Fin m → R
  addCommGroup := inferInstance
  module := inferInstance
  piece k :=
    { carrier := {v | ∀ j : Fin m, if d j ≤ k then v j ∈ A (k - d j) else v j = 0}
      zero_mem' := fun j => by
        by_cases h : d j ≤ k
        · simp [h]
        · simp [h]
      add_mem' := fun {u v} hu hv j => by
        by_cases h : d j ≤ k
        · simpa [h] using (A (k - d j)).add_mem (by simpa [h] using hu j) (by simpa [h] using hv j)
        · simp [h, show u j = 0 by simpa [h] using hu j, show v j = 0 by simpa [h] using hv j]
      neg_mem' := fun {v} hv j => by
        by_cases h : d j ≤ k
        · simpa [h] using (A (k - d j)).neg_mem (by simpa [h] using hv j)
        · simp [h, show v j = 0 by simpa [h] using hv j] }
  smul_mem := fun {i k r v} hr hv j => by
    by_cases h1 : d j ≤ k
    · have h2 : d j ≤ i + k := by omega
      rw [if_pos h2]
      have hvk : v j ∈ A (k - d j) := by simpa [h1] using hv j
      have hmul : r * v j ∈ A (i + (k - d j)) := SetLike.GradedMul.mul_mem hr hvk
      have heq : i + (k - d j) = i + k - d j := by omega
      rwa [heq] at hmul
    · have hvz : v j = 0 := by simpa [h1] using hv j
      by_cases h2 : d j ≤ i + k
      · simp [h2, hvz]
      · simp [h2, hvz]
  proj k :=
    { toFun := fun v j => if d j ≤ k then GradedRing.proj A (k - d j) (v j) else 0
      map_zero' := by funext j; split_ifs <;> simp
      map_add' := fun u v => by
        funext j
        change (if d j ≤ k then GradedRing.proj A (k - d j) (u j + v j) else 0) =
          (if d j ≤ k then GradedRing.proj A (k - d j) (u j) else 0) +
          (if d j ≤ k then GradedRing.proj A (k - d j) (v j) else 0)
        by_cases h : d j ≤ k <;> simp [h] }
  proj_mem := fun k v j => by
    by_cases h : d j ≤ k
    · simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, if_pos h, GradedRing.proj_apply]
      exact (DirectSum.decompose A (v j) (k - d j)).2
    · simp [h]
  proj_of_mem_same := fun {k v} hv => by
    funext j
    by_cases h : d j ≤ k
    · simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, if_pos h, GradedRing.proj_apply]
      exact DirectSum.decompose_of_mem_same A (by simpa [h] using hv j)
    · simp [h, show v j = 0 by simpa [h] using hv j]
  proj_of_mem_ne := fun {i k v} hv hki => by
    funext j
    by_cases hk : d j ≤ k
    · simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, if_pos hk, GradedRing.proj_apply]
      by_cases hi : d j ≤ i
      · have hne : i - d j ≠ k - d j := by omega
        exact DirectSum.decompose_of_mem_ne A (by simpa [hi] using hv j) hne
      · have hvz : v j = 0 := by simpa [hi] using hv j
        simp [hvz]
    · simp [hk]
  sum_proj := fun v => by
    classical
    let s : Finset ℕ :=
      Finset.univ.biUnion fun j : Fin m => (DirectSum.decompose A (v j)).support.image (· + d j)
    refine ⟨s, ?_, ?_⟩
    · intro i hi
      funext j
      by_cases h : d j ≤ i
      · simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, if_pos h, GradedRing.proj_apply]
        have hnot : i - d j ∉ (DirectSum.decompose A (v j)).support := by
          intro hmem
          apply hi
          rw [Finset.mem_biUnion]
          refine ⟨j, Finset.mem_univ j, Finset.mem_image.mpr ⟨i - d j, hmem, by omega⟩⟩
        rw [DFinsupp.notMem_support_iff.mp hnot]
        rfl
      · simp [h]
    · funext j
      rw [Finset.sum_apply]
      let tj : Finset ℕ := (DirectSum.decompose A (v j)).support.image (· + d j)
      have hsub : tj ⊆ s :=
        Finset.subset_biUnion_of_mem
          (fun j : Fin m => (DirectSum.decompose A (v j)).support.image (· + d j))
          (Finset.mem_univ j)
      have hzero : ∀ i ∈ s, i ∉ tj →
          (if d j ≤ i then GradedRing.proj A (i - d j) (v j) else 0) = 0 := by
        intro i _ hitj
        by_cases h : d j ≤ i
        · rw [if_pos h, GradedRing.proj_apply]
          have hnot : i - d j ∉ (DirectSum.decompose A (v j)).support := fun hm =>
            hitj (Finset.mem_image.mpr ⟨i - d j, hm, by omega⟩)
          rw [DFinsupp.notMem_support_iff.mp hnot]
          rfl
        · rw [if_neg h]
      change ∑ i ∈ s, (if d j ≤ i then GradedRing.proj A (i - d j) (v j) else 0) = v j
      rw [← Finset.sum_subset hsub hzero]
      rw [Finset.sum_image (fun a _ b _ hab => by omega)]
      have hsimp : ∑ l ∈ (DirectSum.decompose A (v j)).support,
          (if d j ≤ l + d j then GradedRing.proj A (l + d j - d j) (v j) else 0) =
          ∑ l ∈ (DirectSum.decompose A (v j)).support, (DirectSum.decompose A (v j) l : R) := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [if_pos (Nat.le_add_left (d j) l), Nat.add_sub_cancel, GradedRing.proj_apply]
      rw [hsimp]
      exact DirectSum.sum_support_decompose A (v j)

private def subMod {R : Type} [Ring R] {A : ℕ → AddSubgroup R} [GradedRing A]
    (M : GradedMod A) (N : Submodule R M.carrier)
    (hN : ∀ x ∈ N, ∀ i : ℕ, M.proj i x ∈ N) : GradedMod A where
  carrier := N
  addCommGroup := inferInstance
  module := inferInstance
  piece i := (M.piece i).comap N.subtype.toAddMonoidHom
  smul_mem := fun {i j r x} hr hx => M.smul_mem hr hx
  proj i :=
    { toFun := fun x => ⟨M.proj i x.1, hN x.1 x.2 i⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun x y => Subtype.ext (map_add _ x.1 y.1) }
  proj_mem := fun i x => M.proj_mem i x.1
  proj_of_mem_same := fun {i x} hx => Subtype.ext (M.proj_of_mem_same hx)
  proj_of_mem_ne := fun {i j x} hx hji => Subtype.ext (M.proj_of_mem_ne hx hji)
  sum_proj := fun x => by
    obtain ⟨s, hs, hsum⟩ := M.sum_proj x.1
    refine ⟨s, fun i hi => Subtype.ext (hs i hi), Subtype.ext ?_⟩
    rw [AddSubmonoidClass.coe_finsetSum]
    exact hsum

private lemma gradedPresentation {R : Type} [Ring R] {A : ℕ → AddSubgroup R} [GradedRing A]
    (M : GradedMod A) [Module.Finite R M.carrier] :
    ∃ (m : ℕ) (d : Fin m → ℕ) (p : (freeMod A m d).carrier →ₗ[R] M.carrier),
      Function.Surjective p ∧ (∀ k v, v ∈ (freeMod A m d).piece k → p v ∈ M.piece k) := by
  classical
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := R) (M := M.carrier)
  choose t _ htsum using fun x : M.carrier => M.sum_proj x
  let T : Finset (ℕ × M.carrier) :=
    S.biUnion fun x => (t x).image fun i => (i, M.proj i x)
  let e : Fin (Fintype.card T) ≃ T := (Fintype.equivFin T).symm
  let m : ℕ := Fintype.card T
  let d : Fin m → ℕ := fun j => (e j).1.1
  let g : Fin m → M.carrier := fun j => (e j).1.2
  have hg_mem : ∀ j : Fin m, g j ∈ M.piece (d j) := by
    intro j
    have hmem : (e j).1 ∈ T := (e j).2
    rw [Finset.mem_biUnion] at hmem
    obtain ⟨x, _, hx⟩ := hmem
    rw [Finset.mem_image] at hx
    obtain ⟨i, _, hi⟩ := hx
    have h1 : d j = i := congrArg Prod.fst hi.symm
    have h2 : g j = M.proj i x := congrArg Prod.snd hi.symm
    rw [h1, h2]
    exact M.proj_mem i x
  let p : (Fin m → R) →ₗ[R] M.carrier :=
    { toFun := fun v => ∑ j : Fin m, v j • g j
      map_add' := fun u v => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r v => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum] }
  refine ⟨m, d, p, ?_, ?_⟩
  · intro y
    have hspan : Submodule.span R (Set.range g) = ⊤ := by
      rw [eq_top_iff, ← hS, Submodule.span_le]
      intro x hx
      rw [← htsum x]
      refine Submodule.sum_mem _ fun i hi => ?_
      apply Submodule.subset_span
      have hpair : (i, M.proj i x) ∈ T := by
        rw [Finset.mem_biUnion]
        exact ⟨x, hx, Finset.mem_image.mpr ⟨i, hi, rfl⟩⟩
      refine ⟨e.symm ⟨(i, M.proj i x), hpair⟩, ?_⟩
      change (e (e.symm ⟨(i, M.proj i x), hpair⟩)).1.2 = M.proj i x
      rw [Equiv.apply_symm_apply]
    have hy : y ∈ Submodule.span R (Set.range g) := by rw [hspan]; trivial
    rw [Submodule.mem_span_range_iff_exists_fun] at hy
    obtain ⟨v, hv⟩ := hy
    exact ⟨v, hv⟩
  · intro k v hv
    change (∑ j : Fin m, v j • g j) ∈ M.piece k
    refine (M.piece k).sum_mem fun j _ => ?_
    by_cases h : d j ≤ k
    · have hvj : v j ∈ A (k - d j) := by simpa [freeMod, h] using hv j
      have hsm : v j • g j ∈ M.piece (k - d j + d j) := M.smul_mem hvj (hg_mem j)
      rwa [Nat.sub_add_cancel h] at hsm
    · have hvz : v j = 0 := by simpa [freeMod, h] using hv j
      rw [hvz, zero_smul]
      exact (M.piece k).zero_mem

/-! Part 4: Degreewise completion functor on graded modules -/

private abbrev Complete {R : Type} [Ring R] (A : ℕ → AddSubgroup R) [GradedRing A]
    (M : GradedMod A) : Type :=
  ∀ i : ℕ, M.piece i

private def completeSmul {R : Type} [Ring R] (A : ℕ → AddSubgroup R) [GradedRing A]
    (M : GradedMod A) (b : completion A) (x : Complete A M) : Complete A M :=
  fun i =>
    ⟨∑ p ∈ Finset.HasAntidiagonal.antidiagonal i, coeff p.1 (b : PowerSeries R) • (x p.2 : M.carrier),
      (M.piece i).sum_mem fun p hp => by
        have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
        rw [← h]
        exact M.smul_mem (b.2 p.1) (x p.2).2⟩

private lemma antidiagonal_triple_sum {α : Type} [AddCommMonoid α] (i : ℕ)
    (f : ℕ → ℕ → ℕ → α) :
    (∑ p ∈ Finset.HasAntidiagonal.antidiagonal i, ∑ q ∈ Finset.HasAntidiagonal.antidiagonal p.1, f q.1 q.2 p.2) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal i, ∑ q ∈ Finset.HasAntidiagonal.antidiagonal p.2, f p.1 q.1 q.2 := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij'
    (fun s => ⟨(s.2.1, s.2.2 + s.1.2), (s.2.2, s.1.2)⟩)
    (fun t => ⟨(t.1.1 + t.2.1, t.2.2), (t.1.1, t.2.1)⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hs
    simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at hs ⊢
    exact ⟨by omega, trivial⟩
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ ht
    simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at ht ⊢
    exact ⟨by omega, trivial⟩
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hs
    simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at hs
    have h : c + d = a := hs.2
    subst h
    rfl
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ ht
    simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at ht
    have h : c + d = b := ht.2
    subst h
    rfl
  · intro s _
    rfl

private instance completeModule {R : Type} [Ring R] (A : ℕ → AddSubgroup R) [GradedRing A]
    (M : GradedMod A) : Module (completion A) (Complete A M) where
  smul := completeSmul A M
  one_smul x := by
    funext i
    apply Subtype.ext
    change (∑ p ∈ Finset.HasAntidiagonal.antidiagonal i, coeff p.1 (1 : PowerSeries R) • (x p.2 : M.carrier)) = _
    rw [Finset.sum_eq_single (0, i)]
    · simp [coeff_one]
    · intro p hp hne
      have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      have hp1 : p.1 ≠ 0 := fun h0 => hne (Prod.ext h0 (by omega))
      simp [coeff_one, hp1]
    · intro h
      exact (h (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add i))).elim
  mul_smul a b x := by
    funext i
    apply Subtype.ext
    change (∑ p ∈ Finset.HasAntidiagonal.antidiagonal i,
        coeff p.1 ((a : PowerSeries R) * (b : PowerSeries R)) • (x p.2 : M.carrier)) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal i,
        coeff p.1 (a : PowerSeries R) •
          (∑ q ∈ Finset.HasAntidiagonal.antidiagonal p.2, coeff q.1 (b : PowerSeries R) • (x q.2 : M.carrier))
    have hlhs :
        (∑ p ∈ Finset.HasAntidiagonal.antidiagonal i,
            coeff p.1 ((a : PowerSeries R) * (b : PowerSeries R)) • (x p.2 : M.carrier)) =
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal i, ∑ q ∈ Finset.HasAntidiagonal.antidiagonal p.1,
            coeff q.1 (a : PowerSeries R) • (coeff q.2 (b : PowerSeries R) • (x p.2 : M.carrier)) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [coeff_mul, Finset.sum_smul]
      refine Finset.sum_congr rfl fun q _ => mul_smul _ _ _
    have hrhs :
        (∑ p ∈ Finset.HasAntidiagonal.antidiagonal i,
            coeff p.1 (a : PowerSeries R) •
              (∑ q ∈ Finset.HasAntidiagonal.antidiagonal p.2, coeff q.1 (b : PowerSeries R) • (x q.2 : M.carrier))) =
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal i, ∑ q ∈ Finset.HasAntidiagonal.antidiagonal p.2,
            coeff p.1 (a : PowerSeries R) • (coeff q.1 (b : PowerSeries R) • (x q.2 : M.carrier)) := by
      refine Finset.sum_congr rfl fun p _ => Finset.smul_sum
    rw [hlhs, hrhs]
    exact antidiagonal_triple_sum i (fun k l j =>
      coeff k (a : PowerSeries R) • (coeff l (b : PowerSeries R) • (x j : M.carrier)))
  smul_zero a := by
    funext i
    apply Subtype.ext
    change (∑ p ∈ Finset.HasAntidiagonal.antidiagonal i, coeff p.1 (a : PowerSeries R) • (0 : M.carrier)) = 0
    simp
  smul_add a x y := by
    funext i
    apply Subtype.ext
    change (∑ p ∈ Finset.HasAntidiagonal.antidiagonal i,
        coeff p.1 (a : PowerSeries R) • ((x p.2 : M.carrier) + (y p.2 : M.carrier))) =
      (∑ p ∈ Finset.HasAntidiagonal.antidiagonal i, coeff p.1 (a : PowerSeries R) • (x p.2 : M.carrier)) +
      (∑ p ∈ Finset.HasAntidiagonal.antidiagonal i, coeff p.1 (a : PowerSeries R) • (y p.2 : M.carrier))
    simp only [smul_add, Finset.sum_add_distrib]
  add_smul a b x := by
    funext i
    apply Subtype.ext
    change (∑ p ∈ Finset.HasAntidiagonal.antidiagonal i,
        coeff p.1 ((a : PowerSeries R) + (b : PowerSeries R)) • (x p.2 : M.carrier)) =
      (∑ p ∈ Finset.HasAntidiagonal.antidiagonal i, coeff p.1 (a : PowerSeries R) • (x p.2 : M.carrier)) +
      (∑ p ∈ Finset.HasAntidiagonal.antidiagonal i, coeff p.1 (b : PowerSeries R) • (x p.2 : M.carrier))
    simp only [map_add, add_smul, Finset.sum_add_distrib]
  zero_smul x := by
    funext i
    apply Subtype.ext
    change (∑ p ∈ Finset.HasAntidiagonal.antidiagonal i, coeff p.1 (0 : PowerSeries R) • (x p.2 : M.carrier)) = 0
    simp

private def completeMap {R : Type} [Ring R] (A : ℕ → AddSubgroup R) [GradedRing A]
    {M N : GradedMod A} (f : M.carrier →ₗ[R] N.carrier)
    (hf : ∀ i x, x ∈ M.piece i → f x ∈ N.piece i) :
    Complete A M →ₗ[completion A] Complete A N where
  toFun x i := ⟨f (x i).1, hf i (x i).1 (x i).2⟩
  map_add' x y := by
    funext i
    apply Subtype.ext
    exact map_add f (x i).1 (y i).1
  map_smul' b x := by
    funext i
    apply Subtype.ext
    change f (∑ p ∈ Finset.HasAntidiagonal.antidiagonal i, coeff p.1 (b : PowerSeries R) • (x p.2 : M.carrier)) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal i, coeff p.1 (b : PowerSeries R) • f (x p.2 : M.carrier)
    rw [map_sum]
    refine Finset.sum_congr rfl fun p _ => map_smul f _ _

private def completeFreeEquiv {R : Type} [Ring R] (A : ℕ → AddSubgroup R) [GradedRing A]
    (m : ℕ) (d : Fin m → ℕ) :
    (Fin m → completion A) ≃ₗ[completion A] Complete A (freeMod A m d) where
  toFun b i :=
    ⟨fun j => if d j ≤ i then coeff (i - d j) (b j : PowerSeries R) else 0,
     fun j => by
       by_cases h : d j ≤ i
       · simp only [if_pos h]
         exact (b j).2 (i - d j)
       · simp [h]⟩
  invFun x j :=
    ⟨PowerSeries.mk fun l => (x (l + d j)).1 j, fun l => by
      rw [coeff_mk]
      have hx := (x (l + d j)).2 j
      have hle : d j ≤ l + d j := Nat.le_add_left (d j) l
      simpa [freeMod, hle] using hx⟩
  left_inv b := by
    funext j
    apply Subtype.ext
    apply PowerSeries.ext
    intro l
    simp only [coeff_mk, Nat.le_add_left, if_true, Nat.add_sub_cancel]
  right_inv x := by
    funext i
    apply Subtype.ext
    funext j
    by_cases h : d j ≤ i
    · have hsub : i - d j + d j = i := Nat.sub_add_cancel h
      simp only [if_pos h, coeff_mk]
      exact congrArg (fun k => (x k).1 j) hsub
    · simp only [if_neg h]
      exact (show (x i).1 j = 0 by simpa [freeMod, h] using (x i).2 j).symm
  map_add' a b := by
    funext i
    apply Subtype.ext
    funext j
    change (if d j ≤ i then coeff (i - d j) ((a j : PowerSeries R) + (b j : PowerSeries R)) else 0) =
      (if d j ≤ i then coeff (i - d j) (a j : PowerSeries R) else 0) +
      (if d j ≤ i then coeff (i - d j) (b j : PowerSeries R) else 0)
    by_cases h : d j ≤ i <;> simp [h]
  map_smul' a b := by
    funext i
    apply Subtype.ext
    funext j
    change (if d j ≤ i then coeff (i - d j) ((a : PowerSeries R) * (b j : PowerSeries R)) else 0) =
      (∑ p ∈ Finset.HasAntidiagonal.antidiagonal i,
        coeff p.1 (a : PowerSeries R) •
          (fun k : Fin m => if d k ≤ p.2 then coeff (p.2 - d k) (b k : PowerSeries R) else 0)) j
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
    by_cases h : d j ≤ i
    · rw [if_pos h, coeff_mul]
      have hsplit :
          (∑ p ∈ Finset.HasAntidiagonal.antidiagonal i,
              coeff p.1 (a : PowerSeries R) *
                (if d j ≤ p.2 then coeff (p.2 - d j) (b j : PowerSeries R) else 0)) =
          ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal i).filter (fun p => d j ≤ p.2),
              coeff p.1 (a : PowerSeries R) * coeff (p.2 - d j) (b j : PowerSeries R) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun p _ => ?_
        split_ifs <;> simp
      rw [hsplit]
      refine Finset.sum_nbij'
        (fun q => (q.1, q.2 + d j))
        (fun p => (p.1, p.2 - d j))
        ?_ ?_ ?_ ?_ ?_
      · intro q hq
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
        rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]
        exact ⟨by omega, Nat.le_add_left (d j) q.2⟩
      · intro p hp
        rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hp
        rw [Finset.HasAntidiagonal.mem_antidiagonal]
        omega
      · intro q _
        exact Prod.ext rfl (Nat.add_sub_cancel q.2 (d j))
      · intro p hp
        rw [Finset.mem_filter] at hp
        exact Prod.ext rfl (Nat.sub_add_cancel hp.2)
      · intro q _
        simp
    · rw [if_neg h]
      symm
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      have hp2 : ¬ d j ≤ p.2 := by omega
      simp [hp2]

/-! Part 5: Projective dimension ascent by induction -/

private lemma projDim_le_iff (R : Type) [Ring R] (M : ModuleCat.{0} R) (n : ℕ) :
    OMA.S_mo_289562.projDim R M ≤ (n : ℕ∞) ↔ HasProjectiveDimensionLE M n := by
  let _ : HasExt.{0} (ModuleCat.{0} R) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} R)
  rw [HasProjectiveDimensionLE, hasProjectiveDimensionLT_iff]
  unfold OMA.S_mo_289562.projDim
  constructor
  · intro h i hi N e
    by_contra hne
    have hnt : Nontrivial (Ext.{0} M N i) := ⟨e, 0, hne⟩
    have hle : (i : ℕ∞) ≤ (n : ℕ∞) := by
      have h1 : (i : ℕ∞) ≤ ⨆ (_ : Nontrivial (Ext.{0} M N i)), (i : ℕ∞) :=
        le_iSup (fun (_ : Nontrivial (Ext.{0} M N i)) => (i : ℕ∞)) hnt
      have h2 : (⨆ (_ : Nontrivial (Ext.{0} M N i)), (i : ℕ∞)) ≤
          ⨆ (k : ℕ) (_ : Nontrivial (Ext.{0} M N k)), (k : ℕ∞) :=
        le_iSup (fun k : ℕ => ⨆ (_ : Nontrivial (Ext.{0} M N k)), (k : ℕ∞)) i
      have h3 : (⨆ (k : ℕ) (_ : Nontrivial (Ext.{0} M N k)), (k : ℕ∞)) ≤
          ⨆ (N : ModuleCat.{0} R) (k : ℕ) (_ : Nontrivial (Ext.{0} M N k)), (k : ℕ∞) :=
        le_iSup (fun N : ModuleCat.{0} R =>
          ⨆ (k : ℕ) (_ : Nontrivial (Ext.{0} M N k)), (k : ℕ∞)) N
      exact le_trans (le_trans (le_trans h1 h2) h3) h
    have hin : i ≤ n := Nat.cast_le.mp hle
    omega
  · intro h
    refine iSup_le fun N => iSup_le fun k => iSup_le fun hnt => ?_
    by_contra hgt
    have hlt : n < k := by
      rw [Nat.cast_le] at hgt
      omega
    obtain ⟨a, b, hab⟩ := hnt
    have ha : a = 0 := h k hlt a
    have hb : b = 0 := h k hlt b
    exact hab (ha.trans hb.symm)

private theorem complete_hasProjectiveDimensionLE
    {R : Type} [Ring R] [IsNoetherianRing R]
    (A : ℕ → AddSubgroup R) [GradedRing A] :
    ∀ (n : ℕ) (M : GradedMod A),
      Module.Finite R M.carrier →
      HasProjectiveDimensionLE (ModuleCat.of R M.carrier) n →
      HasProjectiveDimensionLE (ModuleCat.of (completion A) (Complete A M)) n := by
  intro n
  induction n with
  | zero =>
    intro M hfin hpd
    have hprojCat : Projective (ModuleCat.of R M.carrier) :=
      projective_iff_hasProjectiveDimensionLT_one.mpr hpd
    have hprojMod : Module.Projective R M.carrier :=
      (IsProjective.iff_projective M.carrier).mpr hprojCat
    obtain ⟨m, d, p, hsurj, hdeg⟩ := gradedPresentation M
    have hprojFree : Module.Projective R (freeMod A m d).carrier :=
      Module.Projective.of_basis (Pi.basisFun R (Fin m))
    obtain ⟨s, hs⟩ := (Module.Projective.iff_split_of_projective p hsurj).mp hprojMod
    obtain ⟨s0, hs0deg, hs0sec⟩ := exists_graded_section p hdeg s hs
    have hcomp : (completeMap A p hdeg).comp (completeMap A s0 hs0deg) = LinearMap.id :=
      LinearMap.ext fun x => funext fun i => Subtype.ext (LinearMap.congr_fun hs0sec (x i).1)
    have hsurjB : Function.Surjective (completeMap A p hdeg) := fun y =>
      ⟨completeMap A s0 hs0deg y, LinearMap.congr_fun hcomp y⟩
    have hprojFreeB : Module.Projective (completion A) (Complete A (freeMod A m d)) := by
      have : Module.Projective (completion A) (Fin m → completion A) :=
        Module.Projective.of_basis (Pi.basisFun (completion A) (Fin m))
      exact Module.Projective.of_equiv' (completeFreeEquiv A m d)
    have hprojB : Module.Projective (completion A) (Complete A M) :=
      (Module.Projective.iff_split_of_projective (completeMap A p hdeg) hsurjB).mpr
        ⟨completeMap A s0 hs0deg, hcomp⟩
    exact projective_iff_hasProjectiveDimensionLT_one.mp
      ((IsProjective.iff_projective (Complete A M)).mp hprojB)
  | succ k ih =>
    intro M hfin hpd
    obtain ⟨m, d, p, hsurj, hdeg⟩ := gradedPresentation M
    let K : Submodule R (freeMod A m d).carrier := LinearMap.ker p
    have hKhom : ∀ x ∈ K, ∀ i : ℕ, (freeMod A m d).proj i x ∈ K := by
      intro x hx i
      rw [LinearMap.mem_ker] at hx ⊢
      rw [← hom_comm_proj p hdeg i x, hx, map_zero]
    let Kmod : GradedMod A := subMod (freeMod A m d) K hKhom
    have hKfin : Module.Finite R Kmod.carrier := by
      have : IsNoetherian R (freeMod A m d).carrier := by
        change IsNoetherian R (Fin m → R)
        infer_instance
      have : IsNoetherian R K := isNoetherian_submodule' K
      exact Module.IsNoetherian.finite R K
    have hcompR : p.comp K.subtype = 0 := by
      ext x
      exact x.2
    let SR : ShortComplex (ModuleCat.{0} R) :=
      ModuleCat.shortComplexOfCompEqZero K.subtype p hcompR
    have hSR : SR.ShortExact := by
      refine ModuleCat.shortComplex_shortExact SR ?_ ?_ ?_
      · intro v
        constructor
        · intro hv
          exact ⟨⟨v, hv⟩, rfl⟩
        · rintro ⟨x, rfl⟩
          exact x.2
      · exact K.injective_subtype
      · exact hsurj
    have hprojF : Projective SR.X₂ := by
      have : Module.Projective R (freeMod A m d).carrier :=
        Module.Projective.of_basis (Pi.basisFun R (Fin m))
      exact (IsProjective.iff_projective (freeMod A m d).carrier).mp inferInstance
    have hpdK : HasProjectiveDimensionLE (ModuleCat.of R Kmod.carrier) k :=
      (hSR.hasProjectiveDimensionLT_X₃_iff k hprojF).mp hpd
    have hpdKB : HasProjectiveDimensionLE (ModuleCat.of (completion A) (Complete A Kmod)) k :=
      ih Kmod hKfin hpdK
    have hsubdeg : ∀ i x, x ∈ Kmod.piece i → K.subtype x ∈ (freeMod A m d).piece i :=
      fun _ _ hx => hx
    let iB : Complete A Kmod →ₗ[completion A] Complete A (freeMod A m d) :=
      completeMap A K.subtype hsubdeg
    let pB : Complete A (freeMod A m d) →ₗ[completion A] Complete A M :=
      completeMap A p hdeg
    have hcompB : pB.comp iB = 0 :=
      LinearMap.ext fun x => funext fun i => Subtype.ext (x i).1.2
    let SB : ShortComplex (ModuleCat.{0} (completion A)) :=
      ModuleCat.shortComplexOfCompEqZero iB pB hcompB
    have hSB : SB.ShortExact := by
      refine ModuleCat.shortComplex_shortExact SB ?_ ?_ ?_
      · intro x
        constructor
        · intro hx
          have hxker : ∀ i : ℕ, (x i).1 ∈ K := fun i =>
            congrArg (fun u : Complete A M => (u i).1) hx
          refine ⟨fun i => ⟨⟨(x i).1, hxker i⟩, (x i).2⟩, ?_⟩
          funext i
          apply Subtype.ext
          rfl
        · rintro ⟨y, rfl⟩
          exact LinearMap.congr_fun hcompB y
      · intro x y hxy
        funext i
        apply Subtype.ext
        apply Subtype.ext
        exact congrArg (fun u : Complete A (freeMod A m d) => (u i).1) hxy
      · intro y
        have hlift : ∀ i : ℕ, ∃ w : (freeMod A m d).piece i, p w.1 = (y i).1 := by
          intro i
          obtain ⟨v, hv⟩ := hsurj (y i).1
          refine ⟨⟨(freeMod A m d).proj i v, (freeMod A m d).proj_mem i v⟩, ?_⟩
          rw [← hom_comm_proj p hdeg i v, hv, M.proj_of_mem_same (y i).2]
        choose w hw using hlift
        refine ⟨w, ?_⟩
        funext i
        apply Subtype.ext
        exact hw i
    have hprojFB : Projective SB.X₂ := by
      have : Module.Projective (completion A) (Fin m → completion A) :=
        Module.Projective.of_basis (Pi.basisFun (completion A) (Fin m))
      have : Module.Projective (completion A) (Complete A (freeMod A m d)) :=
        Module.Projective.of_equiv' (completeFreeEquiv A m d)
      exact (IsProjective.iff_projective (Complete A (freeMod A m d))).mp inferInstance
    exact (hSB.hasProjectiveDimensionLT_X₃_iff k hprojFB).mpr hpdKB

/-! Part 6: Residue graded module and its completion -/

private def residueMod {R : Type} [Ring R] (A : ℕ → AddSubgroup R) [GradedRing A] :
    GradedMod A where
  carrier := A 0 ⧸ Ring.jacobson (A 0)
  addCommGroup := inferInstance
  module := Module.compHom (A 0 ⧸ Ring.jacobson (A 0))
    ((Ideal.Quotient.mk (Ring.jacobson (A 0))).comp (GradedRing.projZeroRingHom' A))
  piece i := match i with
    | 0 => ⊤
    | _ + 1 => ⊥
  smul_mem := fun {i j r x} hr hx => by
    cases j with
    | zero =>
      cases i with
      | zero => trivial
      | succ i =>
        change (Ideal.Quotient.mk (Ring.jacobson (A 0)) (GradedRing.projZeroRingHom' A r)) * x = 0
        have hz : GradedRing.projZeroRingHom' A r = 0 := by
          apply Subtype.ext
          change (DirectSum.decompose A r 0 : R) = 0
          exact DirectSum.decompose_of_mem_ne A hr (Nat.zero_ne_add_one i).symm
        rw [hz, map_zero, zero_mul]
    | succ j =>
      have hx0 : x = 0 := hx
      change (Ideal.Quotient.mk (Ring.jacobson (A 0)) (GradedRing.projZeroRingHom' A r)) * x = 0
      rw [hx0, mul_zero]
  proj i := match i with
    | 0 => AddMonoidHom.id _
    | _ + 1 => 0
  proj_mem := fun i x => by
    cases i with
    | zero => trivial
    | succ i => rfl
  proj_of_mem_same := fun {i x} hx => by
    cases i with
    | zero => rfl
    | succ i =>
      have hx0 : x = 0 := hx
      rw [hx0]
      rfl
  proj_of_mem_ne := fun {i j x} hx hji => by
    cases j with
    | zero =>
      cases i with
      | zero => exact (hji rfl).elim
      | succ i => exact hx
    | succ j => rfl
  sum_proj := fun x => ⟨{0}, fun i hi => by
    cases i with
    | zero => exact (hi (Finset.mem_singleton_self 0)).elim
    | succ i => rfl, by simp⟩

private lemma finite_residueMod {R : Type} [Ring R] (A : ℕ → AddSubgroup R) [GradedRing A] :
    Module.Finite R (residueMod A).carrier := by
  let oneR : (residueMod A).carrier := (1 : A 0 ⧸ Ring.jacobson (A 0))
  refine ⟨⟨{oneR}, ?_⟩⟩
  rw [eq_top_iff]
  intro x _
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hsmul : (a : R) • oneR = Ideal.Quotient.mk (Ring.jacobson (A 0)) a := by
    change Ideal.Quotient.mk (Ring.jacobson (A 0)) (GradedRing.projZeroRingHom' A (a : R)) * 1 = _
    rw [mul_one]
    congr 1
    apply Subtype.ext
    exact DirectSum.decompose_of_mem_same A a.2
  rw [← hsmul]
  exact Submodule.smul_mem _ (a : R)
    (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_singleton_self oneR)))

private def completeResidueEquiv {R : Type} [Ring R] (A : ℕ → AddSubgroup R) [GradedRing A] :
    Complete A (residueMod A) ≃ₗ[completion A] (completion A ⧸ Ring.jacobson (completion A)) :=
  { toFun := fun x => (completionResidueEquiv A).symm (x 0).1
    invFun := fun q i => match i with
      | 0 => ⟨completionResidueEquiv A q, trivial⟩
      | _ + 1 => ⟨0, rfl⟩
    left_inv := fun x => by
      funext i
      apply Subtype.ext
      cases i with
      | zero => exact (completionResidueEquiv A).apply_symm_apply (x 0).1
      | succ i => exact ((x (i + 1)).2 : (x (i + 1)).1 = 0).symm
    right_inv := fun q => (completionResidueEquiv A).symm_apply_apply q
    map_add' := fun x y => map_add (completionResidueEquiv A).symm (x 0).1 (y 0).1
    map_smul' := fun b x => by
      apply (completionResidueEquiv A).injective
      let y0 : A 0 ⧸ Ring.jacobson (A 0) := (x 0).1
      let z0 : A 0 ⧸ Ring.jacobson (A 0) := ((b • x) 0).1
      refine ((completionResidueEquiv A).apply_symm_apply z0).trans ?_
      have hlhs : z0 = completionResidue A b * y0 := by
        change (∑ p ∈ Finset.HasAntidiagonal.antidiagonal 0,
            coeff p.1 (b : PowerSeries R) • (x p.2 : (residueMod A).carrier)) = _
        rw [Finset.HasAntidiagonal.antidiagonal_zero, Finset.sum_singleton]
        change Ideal.Quotient.mk (Ring.jacobson (A 0))
            (GradedRing.projZeroRingHom' A (coeff 0 (b : PowerSeries R))) * y0 =
          Ideal.Quotient.mk (Ring.jacobson (A 0)) (constant A b) * y0
        congr 2
        apply Subtype.ext
        change (DirectSum.decompose A (coeff 0 (b : PowerSeries R)) 0 : R) =
          constantCoeff (b : PowerSeries R)
        rw [DirectSum.decompose_of_mem_same A (b.2 0), coeff_zero_eq_constantCoeff_apply]
      have hrhs : completionResidueEquiv A
          ((RingHom.id (completion A)) b • (completionResidueEquiv A).symm y0) =
          completionResidue A b * y0 := by
        change completionResidueEquiv A
            (Ideal.Quotient.mk (Ring.jacobson (completion A)) b *
              (completionResidueEquiv A).symm y0) = _
        rw [map_mul, completionResidueEquiv_mk, (completionResidueEquiv A).apply_symm_apply]
      exact hlhs.trans hrhs.symm }

end

end OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1

theorem result : OMA.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1.H1 := by
  intro R _ _ A _ n B hB _ hpd
  have hBeq : B = OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1.completion A :=
    Subring.ext hB
  subst hBeq
  open OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1 in
  have hpd' : CategoryTheory.HasProjectiveDimensionLE
      (ModuleCat.of R (residueMod A).carrier) n :=
    (projDim_le_iff R (ModuleCat.of R (residueMod A).carrier) n).mp hpd
  open OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1 in
  have : CategoryTheory.HasProjectiveDimensionLE
      (ModuleCat.of (completion A) (Complete A (residueMod A))) n :=
    complete_hasProjectiveDimensionLE A n (residueMod A) (finite_residueMod A) hpd'
  open OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1 in
  exact (projDim_le_iff (completion A)
      (ModuleCat.of (completion A) (completion A ⧸ Ring.jacobson (completion A))) n).mpr
    (CategoryTheory.hasProjectiveDimensionLT_of_iso (completeResidueEquiv A).toModuleIso (n + 1))

end Child0

namespace Child1

-- Credit: @bigdegenenergy

namespace OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits OMA.S_mo_289562

noncomputable section

section Completion

open PowerSeries

variable {R : Type} [Ring R] (A : ℕ → AddSubgroup R) [GradedRing A]

private def completion : Subring (PowerSeries R) where
  carrier := {f | ∀ i : ℕ, coeff i f ∈ A i}
  one_mem' := by
    intro i
    cases i with
    | zero => rw [coeff_zero_one]; exact SetLike.GradedOne.one_mem
    | succ i => simp [coeff_one]
  mul_mem' := by
    intro f g hf hg i
    rw [coeff_mul]
    refine (A i).sum_mem ?_
    intro p hp
    obtain ⟨j, k⟩ := p
    have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    subst i
    exact SetLike.GradedMul.mul_mem (hf j) (hg k)
  zero_mem' := by intro i; simp [(A i).zero_mem]
  add_mem' := by
    intro f g hf hg i
    rw [map_add]
    exact (A i).add_mem (hf i) (hg i)
  neg_mem' := by
    intro f hf i
    rw [map_neg]
    exact (A i).neg_mem (hf i)

private def homogeneousSeries (i : ℕ) : A i →+ completion A where
  toFun x := ⟨monomial i (x : R), fun j => by
    by_cases h : j = i
    · subst j
      simp [coeff_monomial_same, x.2]
    · simp [coeff_monomial, h]⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' x y := Subtype.ext (map_add (monomial i) (x : R) (y : R))

private def homogeneousSum : (DirectSum ℕ fun i => ↥(A i)) →+* completion A :=
  DirectSum.toSemiring (homogeneousSeries A)
    (Subtype.ext (by
      apply PowerSeries.ext
      intro n
      change coeff n (monomial 0 (1 : R)) = coeff n 1
      rw [coeff_monomial, coeff_one]))
    (fun a b => Subtype.ext (monomial_mul_monomial _ _ _ _).symm)

private def includeRing : R →+* completion A :=
  (homogeneousSum A).comp (DirectSum.decomposeRingEquiv A).toRingHom

private lemma coeff_includeRing (r : R) (i : ℕ) :
    coeff i (includeRing A r : PowerSeries R) = (DirectSum.decompose A r i : R) := by
  refine DirectSum.Decomposition.inductionOn A ?_ ?_ ?_ r
  · simp
  · intro j x
    have he : includeRing A (x : R) =
        homogeneousSum A (DirectSum.of (fun j => ↥(A j)) j x) := by
      change homogeneousSum A (DirectSum.decompose A (x : R)) = _
      rw [DirectSum.decompose_coe]
    rw [he, homogeneousSum, DirectSum.toSemiring_of]
    change coeff i (monomial j (x : R)) = _
    by_cases h : i = j
    · subst i
      simp [coeff_monomial_same, DirectSum.of_eq_same]
    · rw [coeff_monomial, if_neg h, DirectSum.decompose_of_mem_ne A x.2 (Ne.symm h)]
  · intro x y hx hy
    rw [map_add, Subring.coe_add, map_add, hx, hy, DirectSum.decompose_add]
    rfl

private lemma includeRing_of_mem {d : ℕ} {x : R} (hx : x ∈ A d) :
    (includeRing A x : PowerSeries R) = monomial d x := by
  apply PowerSeries.ext
  intro i
  rw [coeff_includeRing]
  by_cases h : i = d
  · subst i
    rw [coeff_monomial_same, DirectSum.decompose_of_mem_same A hx]
  · rw [coeff_monomial, if_neg h, DirectSum.decompose_of_mem_ne A hx (Ne.symm h)]

private lemma coeff_monomial_mul (d k : ℕ) (a : R) (f : PowerSeries R) :
    coeff k (monomial d a * f) = if d ≤ k then a * coeff (k - d) f else 0 := by
  classical
  rw [coeff_mul]
  by_cases hd : d ≤ k
  · rw [if_pos hd, Finset.sum_eq_single (d, k - d)]
    · simp [coeff_monomial_same]
    · intro p hp hpne
      have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      have hfst : p.1 ≠ d := fun he => hpne (Prod.ext he (by omega))
      simp [coeff_monomial, hfst]
    · exact fun hh => (hh (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega))).elim
  · rw [if_neg hd]
    apply Finset.sum_eq_zero
    intro p hp
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have hfst : p.1 ≠ d := by omega
    simp [coeff_monomial, hfst]

private lemma coeff_mul_monomial (d k : ℕ) (a : R) (f : PowerSeries R) :
    coeff k (f * monomial d a) = if d ≤ k then coeff (k - d) f * a else 0 := by
  classical
  rw [coeff_mul]
  by_cases hd : d ≤ k
  · rw [if_pos hd, Finset.sum_eq_single (k - d, d)]
    · simp [coeff_monomial_same]
    · intro p hp hpne
      have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      have hsnd : p.2 ≠ d := fun he => hpne (Prod.ext (by omega) he)
      simp [coeff_monomial, hsnd]
    · exact fun hh => (hh (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega))).elim
  · rw [if_neg hd]
    apply Finset.sum_eq_zero
    intro p hp
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have hsnd : p.2 ≠ d := by omega
    simp [coeff_monomial, hsnd]

private abbrev c (f : completion A) (i : ℕ) : R := coeff i (f : PowerSeries R)

private def oppositeGrade (i : ℕ) : AddSubgroup Rᵐᵒᵖ :=
  (A i).comap (MulOpposite.opAddEquiv : R ≃+ Rᵐᵒᵖ).symm.toAddMonoidHom

private def oppositeGradeEquiv (i : ℕ) : A i ≃+ oppositeGrade A i where
  toFun x := ⟨MulOpposite.op x.1, x.2⟩
  invFun x := ⟨x.1.unop, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

private instance gradedRingOppositeGrade : GradedRing (oppositeGrade A) where
  one_mem := show (1 : R) ∈ A 0 from SetLike.GradedOne.one_mem
  mul_mem {i j} {x y} hx hy := by
    change y.unop * x.unop ∈ A (i + j)
    rw [Nat.add_comm i j]
    exact SetLike.GradedMul.mul_mem (show y.unop ∈ A j from hy) (show x.unop ∈ A i from hx)
  toDecomposition := by
    let e := DirectSum.congrAddEquiv (oppositeGradeEquiv A)
    let f := e.toAddMonoidHom.comp ((DirectSum.decomposeAddEquiv A).toAddMonoidHom.comp
      (MulOpposite.opAddEquiv : R ≃+ Rᵐᵒᵖ).symm.toAddMonoidHom)
    have he : (DirectSum.coeAddMonoidHom (oppositeGrade A)).comp e.toAddMonoidHom =
        (MulOpposite.opAddEquiv : R ≃+ Rᵐᵒᵖ).toAddMonoidHom.comp (DirectSum.coeAddMonoidHom A) := by
      apply DirectSum.addHom_ext
      intro i a
      simp only [AddMonoidHom.comp_apply]
      change DirectSum.coeAddMonoidHom (oppositeGrade A)
          (DirectSum.map (fun j => (oppositeGradeEquiv A j).toAddMonoidHom)
            (DirectSum.of (fun j => ↥(A j)) i a)) = _
      rw [DirectSum.map_of, DirectSum.coeAddMonoidHom_of, DirectSum.coeAddMonoidHom_of]
      rfl
    have hreal : ∀ x : Rᵐᵒᵖ, DirectSum.coeAddMonoidHom (oppositeGrade A) (f x) = x := by
      intro x
      change ((DirectSum.coeAddMonoidHom (oppositeGrade A)).comp e.toAddMonoidHom)
          (DirectSum.decompose A x.unop) = x
      rw [he]
      exact congrArg MulOpposite.op ((DirectSum.decompose A).left_inv x.unop)
    refine DirectSum.Decomposition.ofAddHom (oppositeGrade A) f (AddMonoidHom.ext hreal) ?_
    apply AddMonoidHom.ext
    intro x
    have hf : Function.Surjective f :=
      (e.surjective.comp (DirectSum.decompose A).surjective).comp MulOpposite.opEquiv.symm.surjective
    obtain ⟨t, rfl⟩ := hf x
    change f (DirectSum.coeAddMonoidHom (oppositeGrade A) (f t)) = f t
    rw [hreal]

private lemma proj_oppositeGrade (q : ℕ) (x : R) :
    GradedRing.proj (oppositeGrade A) q (MulOpposite.op x) =
      MulOpposite.op (GradedRing.proj A q x) := by
  refine DirectSum.Decomposition.inductionOn A ?_ ?_ ?_ x
  · simp
  · intro j a
    have ha : MulOpposite.op (a : R) ∈ oppositeGrade A j := a.2
    simp only [GradedRing.proj_apply]
    by_cases h : j = q
    · subst j
      rw [DirectSum.decompose_of_mem_same _ ha, DirectSum.decompose_of_mem_same A a.2]
    · rw [DirectSum.decompose_of_mem_ne _ ha h, DirectSum.decompose_of_mem_ne A a.2 h]
      rfl
  · intro a b ha hb
    rw [MulOpposite.op_add, map_add, ha, hb, map_add, MulOpposite.op_add]

private def oppositeCompletionEquiv : completion (oppositeGrade A) ≃+* (completion A)ᵐᵒᵖ where
  toFun f := MulOpposite.op ⟨PowerSeries.mk (fun i => (c (oppositeGrade A) f i).unop), by
    intro i
    rw [coeff_mk]
    exact f.2 i⟩
  invFun f := ⟨PowerSeries.mk (fun i => MulOpposite.op (c A f.unop i)), by
    intro i
    rw [coeff_mk]
    exact f.unop.2 i⟩
  left_inv f := by
    apply Subtype.ext
    apply PowerSeries.ext
    intro i
    simp only [coeff_mk, c, MulOpposite.unop_op, MulOpposite.op_unop]
  right_inv f := by
    apply MulOpposite.unop_injective
    apply Subtype.ext
    apply PowerSeries.ext
    intro i
    simp only [coeff_mk, c, MulOpposite.unop_op]
  map_add' f g := by
    apply MulOpposite.unop_injective
    apply Subtype.ext
    apply PowerSeries.ext
    intro i
    change coeff i (PowerSeries.mk (fun j => (c (oppositeGrade A) (f + g) j).unop)) =
      coeff i (PowerSeries.mk (fun j => (c (oppositeGrade A) f j).unop) +
        PowerSeries.mk (fun j => (c (oppositeGrade A) g j).unop))
    simp only [coeff_mk, c, Subring.coe_add, map_add, MulOpposite.unop_add]
  map_mul' f g := by
    apply MulOpposite.unop_injective
    apply Subtype.ext
    apply PowerSeries.ext
    intro i
    change coeff i (PowerSeries.mk (fun j => (c (oppositeGrade A) (f * g) j).unop)) =
      coeff i (PowerSeries.mk (fun j => (c (oppositeGrade A) g j).unop) *
        PowerSeries.mk (fun j => (c (oppositeGrade A) f j).unop))
    simp only [coeff_mk, c, Subring.coe_mul, coeff_mul]
    change (MulOpposite.opAddEquiv : R ≃+ Rᵐᵒᵖ).symm
        (∑ p ∈ Finset.HasAntidiagonal.antidiagonal i, _) = _
    rw [map_sum]
    simp only [MulOpposite.opAddEquiv_symm_apply, MulOpposite.unop_mul]
    exact Finset.Nat.sum_antidiagonal_swap (f := fun p =>
      (c (oppositeGrade A) g p.1).unop * (c (oppositeGrade A) f p.2).unop)

end Completion

section ProjectiveTransport

private lemma projDim_le_iff (R : Type) [Ring R] (M : ModuleCat.{0} R) (n : ℕ) :
    projDim R M ≤ (n : ℕ∞) ↔ HasProjectiveDimensionLE M n := by
  let _ : HasExt.{0} (ModuleCat.{0} R) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} R)
  rw [HasProjectiveDimensionLE, hasProjectiveDimensionLT_iff]
  unfold projDim
  constructor
  · intro h i hi N e
    by_contra hne
    have hnt : Nontrivial (Ext.{0} M N i) := ⟨e, 0, hne⟩
    have hle : (i : ℕ∞) ≤ (n : ℕ∞) := by
      have h1 : (i : ℕ∞) ≤ ⨆ (_ : Nontrivial (Ext.{0} M N i)), (i : ℕ∞) :=
        le_iSup (fun (_ : Nontrivial (Ext.{0} M N i)) => (i : ℕ∞)) hnt
      have h2 : (⨆ (_ : Nontrivial (Ext.{0} M N i)), (i : ℕ∞)) ≤
          ⨆ (k : ℕ) (_ : Nontrivial (Ext.{0} M N k)), (k : ℕ∞) :=
        le_iSup (fun k : ℕ => ⨆ (_ : Nontrivial (Ext.{0} M N k)), (k : ℕ∞)) i
      have h3 : (⨆ (k : ℕ) (_ : Nontrivial (Ext.{0} M N k)), (k : ℕ∞)) ≤
          ⨆ (N : ModuleCat.{0} R) (k : ℕ) (_ : Nontrivial (Ext.{0} M N k)), (k : ℕ∞) :=
        le_iSup (fun N : ModuleCat.{0} R =>
          ⨆ (k : ℕ) (_ : Nontrivial (Ext.{0} M N k)), (k : ℕ∞)) N
      exact le_trans (le_trans (le_trans h1 h2) h3) h
    have hin : i ≤ n := Nat.cast_le.mp hle
    omega
  · intro h
    refine iSup_le fun N => iSup_le fun k => iSup_le fun hnt => ?_
    by_contra hgt
    have hlt : n < k := by
      rw [Nat.cast_le] at hgt
      omega
    obtain ⟨a, b, hab⟩ := hnt
    have ha : a = 0 := h k hlt a
    have hb : b = 0 := h k hlt b
    exact hab (ha.trans hb.symm)

private lemma projective_compHom_of_ringEquiv {R₁ R₂ : Type} [Ring R₁] [Ring R₂]
    (e : R₁ ≃+* R₂) (M : Type) [AddCommGroup M] [Module R₂ M]
    (hP : Projective (ModuleCat.of R₂ M)) :
    letI : Module R₁ M := Module.compHom M e.toRingHom
    Projective (ModuleCat.of R₁ M) := by
  letI : Module R₁ M := Module.compHom M e.toRingHom
  have hModP : Module.Projective R₂ M := (IsProjective.iff_projective M).mpr hP
  refine (IsProjective.iff_projective M).mp (Module.Projective.of_lifting_property ?_)
  intro A B _ _ _ _ f g hf
  letI : Module R₂ A := Module.compHom A e.symm.toRingHom
  letI : Module R₂ B := Module.compHom B e.symm.toRingHom
  let f' : A →ₗ[R₂] B :=
    { toFun := f
      map_add' := f.map_add
      map_smul' := fun r a => f.map_smul (e.symm r) a }
  let g' : M →ₗ[R₂] B :=
    { toFun := g
      map_add' := g.map_add
      map_smul' := fun r m => by
        change g (r • m) = e.symm r • g m
        have hsm : r • m = e (e.symm r) • m := by simp
        rw [hsm]
        exact g.map_smul (e.symm r) m }
  obtain ⟨h', hh'⟩ := Module.projective_lifting_property f' g' hf
  refine ⟨{
    toFun := h'
    map_add' := h'.map_add
    map_smul' := fun r m => by
      change h' (e r • m) = r • h' m
      have := h'.map_smul (e r) m
      change h' (e r • m) = e.symm (e r) • h' m at this
      simpa using this }, ?_⟩
  apply LinearMap.ext
  intro m
  exact LinearMap.congr_fun hh' m

private lemma hasProjectiveDimensionLE_compHom_of_ringEquiv {R₁ R₂ : Type} [Ring R₁] [Ring R₂]
    (e : R₁ ≃+* R₂) :
    ∀ (n : ℕ) (M : Type) [AddCommGroup M] [Module R₂ M],
      HasProjectiveDimensionLE (ModuleCat.of R₂ M) n →
      letI : Module R₁ M := Module.compHom M e.toRingHom
      HasProjectiveDimensionLE (ModuleCat.of R₁ M) n
  | 0, M, _, _, hM => by
    letI : Module R₁ M := Module.compHom M e.toRingHom
    rw [← projective_iff_hasProjectiveDimensionLE_zero _] at hM ⊢
    exact projective_compHom_of_ringEquiv e M hM
  | n + 1, M, _, _, hM => by
    letI : Module R₁ M := Module.compHom M e.toRingHom
    let p : (M →₀ R₂) →ₗ[R₂] M := Finsupp.linearCombination R₂ id
    have hp : Function.Surjective p := fun m => ⟨Finsupp.single m 1, by simp [p]⟩
    have hFreeProj : Projective (ModuleCat.of R₂ (M →₀ R₂)) :=
      ModuleCat.projective_of_free (Finsupp.basisSingleOne : Module.Basis M R₂ (M →₀ R₂))
    have hKer : HasProjectiveDimensionLE (ModuleCat.of R₂ (LinearMap.ker p)) n :=
      ((LinearMap.shortExact_shortComplexKer hp).hasProjectiveDimensionLT_X₃_iff n hFreeProj).mp hM
    letI : Module R₁ (M →₀ R₂) := Module.compHom (M →₀ R₂) e.toRingHom
    let p₁ : (M →₀ R₂) →ₗ[R₁] M :=
      { toFun := p
        map_add' := p.map_add
        map_smul' := fun r x => p.map_smul (e r) x }
    have hp₁ : Function.Surjective p₁ := hp
    have hFreeProj₁ : Projective (ModuleCat.of R₁ (M →₀ R₂)) :=
      projective_compHom_of_ringEquiv e (M →₀ R₂) hFreeProj
    have hKer₁ : HasProjectiveDimensionLE (ModuleCat.of R₁ (LinearMap.ker p₁)) n := by
      let : Module R₁ (LinearMap.ker p) := Module.compHom (LinearMap.ker p) e.toRingHom
      have : HasProjectiveDimensionLE (ModuleCat.of R₁ (LinearMap.ker p)) n :=
        hasProjectiveDimensionLE_compHom_of_ringEquiv e n (LinearMap.ker p) hKer
      let eIso : ModuleCat.of R₁ (LinearMap.ker p) ≅ ModuleCat.of R₁ (LinearMap.ker p₁) :=
        { hom := ModuleCat.ofHom
            { toFun := fun x => ⟨x.1, x.2⟩
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl }
          inv := ModuleCat.ofHom
            { toFun := fun x => ⟨x.1, x.2⟩
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl }
          hom_inv_id := rfl
          inv_hom_id := rfl }
      exact hasProjectiveDimensionLT_of_iso eIso (n + 1)
    exact ((LinearMap.shortExact_shortComplexKer hp₁).hasProjectiveDimensionLT_X₃_iff
      n hFreeProj₁).mpr hKer₁

private lemma hasProjectiveDimensionLE_quotient_of_ringEquiv {R₁ R₂ : Type} [Ring R₁] [Ring R₂]
    (e : R₁ ≃+* R₂) (n : ℕ)
    (hR₂ : ∀ K' : Submodule R₂ R₂, HasProjectiveDimensionLE (ModuleCat.of R₂ (R₂ ⧸ K')) n)
    (K : Submodule R₁ R₁) :
    HasProjectiveDimensionLE (ModuleCat.of R₁ (R₁ ⧸ K)) n := by
  let K' : Submodule R₂ R₂ :=
    { carrier := {y | e.symm y ∈ K}
      zero_mem' := by
        change e.symm 0 ∈ K
        rw [map_zero]
        exact K.zero_mem
      add_mem' := fun {a b} ha hb => by
        change e.symm (a + b) ∈ K
        rw [map_add]
        exact K.add_mem ha hb
      smul_mem' := fun r y hy => by
        change e.symm (r * y) ∈ K
        rw [map_mul]
        exact K.smul_mem (e.symm r) hy }
  let : Module R₁ (R₂ ⧸ K') := Module.compHom (R₂ ⧸ K') e.toRingHom
  have : HasProjectiveDimensionLE (ModuleCat.of R₁ (R₂ ⧸ K')) n :=
    hasProjectiveDimensionLE_compHom_of_ringEquiv e n (R₂ ⧸ K') (hR₂ K')
  let toF : (R₁ ⧸ K) →ₗ[R₁] (R₂ ⧸ K') :=
    Submodule.liftQ K
      { toFun := fun x => Submodule.Quotient.mk (e x)
        map_add' := fun x y => by simp [map_add]
        map_smul' := fun r x => by
          simp only [RingHom.id_apply, smul_eq_mul, map_mul]
          rfl }
      (fun x hx => by
        change Submodule.Quotient.mk (e x) = 0
        rw [Submodule.Quotient.mk_eq_zero]
        change e.symm (e x) ∈ K
        simpa using hx)
  let : Module R₂ (R₁ ⧸ K) := Module.compHom (R₁ ⧸ K) e.symm.toRingHom
  let invF2 : (R₂ ⧸ K') →ₗ[R₂] (R₁ ⧸ K) :=
    Submodule.liftQ K'
      { toFun := fun y => Submodule.Quotient.mk (e.symm y)
        map_add' := fun x y => by simp [map_add]
        map_smul' := fun r y => by
          simp only [RingHom.id_apply, smul_eq_mul, map_mul]
          rfl }
      (fun y hy => by
        change Submodule.Quotient.mk (e.symm y) = 0
        rw [Submodule.Quotient.mk_eq_zero]
        exact hy)
  let invF : (R₂ ⧸ K') →ₗ[R₁] (R₁ ⧸ K) :=
    { toFun := invF2
      map_add' := invF2.map_add
      map_smul' := fun r y => by
        change invF2 (e r • y) = r • invF2 y
        rw [invF2.map_smul (e r) y]
        change e.symm (e r) • invF2 y = r • invF2 y
        simp }
  let eqv : (R₁ ⧸ K) ≃ₗ[R₁] (R₂ ⧸ K') :=
    LinearEquiv.ofLinearMap toF invF
      (by
        apply LinearMap.ext
        intro y
        obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective K' y
        change Submodule.Quotient.mk (e (e.symm r)) = Submodule.Quotient.mk r
        simp)
      (by
        apply LinearMap.ext
        intro x
        obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective K x
        change Submodule.Quotient.mk (e.symm (e r)) = Submodule.Quotient.mk r
        simp)
  exact hasProjectiveDimensionLT_of_iso eqv.symm.toModuleIso (n + 1)

end ProjectiveTransport

section GradedMatrices

private def matMap {R : Type} [Ring R] {m₁ m₂ : ℕ} (M : Fin m₁ → Fin m₂ → R) :
    (Fin m₁ → R) →ₗ[R] (Fin m₂ → R) where
  toFun v b := ∑ a, v a * M a b
  map_add' u v := by
    funext b
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' r v := by
    funext b
    simp [mul_assoc, Finset.mul_sum]

private lemma matMap_single {R : Type} [Ring R] {m₁ m₂ : ℕ}
    (M : Fin m₁ → Fin m₂ → R) (a : Fin m₁) (b : Fin m₂) :
    matMap M (Pi.single a 1) b = M a b := by
  classical
  simp only [matMap, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single a]
  · simp
  · intro i _ hi
    simp [Pi.single_eq_of_ne hi]
  · simp

private lemma linearMap_eq_matMap {R : Type} [Ring R] {m₁ m₂ : ℕ}
    (f : (Fin m₁ → R) →ₗ[R] (Fin m₂ → R)) :
    f = matMap (fun a b => f (Pi.single a 1) b) := by
  classical
  apply LinearMap.ext
  intro v
  funext b
  have hv : v = ∑ a : Fin m₁, v a • Pi.single a (1 : R) := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rfl

private lemma matMap_comp {R : Type} [Ring R] {m₁ m₂ m₃ : ℕ}
    (M₁ : Fin m₁ → Fin m₂ → R) (M₂ : Fin m₂ → Fin m₃ → R) :
    (matMap M₂).comp (matMap M₁) = matMap (fun a c => ∑ b, M₁ a b * M₂ b c) := by
  apply LinearMap.ext
  intro v
  funext c
  change (∑ b, (∑ a, v a * M₁ a b) * M₂ b c) = ∑ a, v a * ∑ b, M₁ a b * M₂ b c
  simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

private lemma matMap_eq_iff {R : Type} [Ring R] {m₁ m₂ : ℕ}
    (M₁ M₂ : Fin m₁ → Fin m₂ → R) :
    matMap M₁ = matMap M₂ ↔ M₁ = M₂ := by
  constructor
  · intro h
    funext a b
    have := congrArg (fun f : (Fin m₁ → R) →ₗ[R] (Fin m₂ → R) => f (Pi.single a 1) b) h
    simpa only [matMap_single] using this
  · rintro rfl; rfl

private lemma matMap_eq_zero_iff {R : Type} [Ring R] {m₁ m₂ : ℕ}
    (M : Fin m₁ → Fin m₂ → R) :
    matMap M = 0 ↔ ∀ a b, M a b = 0 := by
  constructor
  · intro h a b
    have := congrArg (fun f : (Fin m₁ → R) →ₗ[R] (Fin m₂ → R) => f (Pi.single a 1) b) h
    simpa only [matMap_single, LinearMap.zero_apply, Pi.zero_apply] using this
  · intro h
    apply LinearMap.ext
    intro v
    funext b
    simp [matMap, h]

variable {S : Type} [Ring S] (G : ℕ → AddSubgroup S) [GradedRing G]

private def IsHomogVec {m : ℕ} (d : Fin m → ℕ) (t : ℕ) (v : Fin m → S) : Prop :=
  ∀ a : Fin m, (d a ≤ t → v a ∈ G (t - d a)) ∧ (t < d a → v a = 0)

private def projVec {m : ℕ} (d : Fin m → ℕ) (t : ℕ) (v : Fin m → S) : Fin m → S :=
  fun a => if d a ≤ t then GradedRing.proj G (t - d a) (v a) else 0

private lemma isHomogVec_projVec {m : ℕ} (d : Fin m → ℕ) (t : ℕ) (v : Fin m → S) :
    IsHomogVec G d t (projVec G d t v) := by
  intro a
  constructor
  · intro hle
    simp only [projVec, if_pos hle, GradedRing.proj_apply]
    exact (DirectSum.decompose G (v a) (t - d a)).2
  · intro hlt
    simp only [projVec, if_neg (Nat.not_le.mpr hlt)]

private lemma projVec_of_isHomogVec {m : ℕ} (d : Fin m → ℕ) (t : ℕ) {v : Fin m → S}
    (hv : IsHomogVec G d t v) : projVec G d t v = v := by
  funext a
  by_cases h : d a ≤ t
  · simp only [projVec, if_pos h, GradedRing.proj_apply]
    exact DirectSum.decompose_of_mem_same G ((hv a).1 h)
  · simp only [projVec, if_neg h]
    exact ((hv a).2 (Nat.lt_of_not_ge h)).symm

private lemma exists_sum_projVec {m : ℕ} (d : Fin m → ℕ) (v : Fin m → S) :
    ∃ N : ℕ, v = ∑ t ∈ Finset.range N, projVec G d t v := by
  classical
  let s : Finset ℕ :=
    Finset.univ.biUnion fun a : Fin m =>
      (DirectSum.decompose G (v a)).support.image (fun k => k + d a)
  refine ⟨s.sup id + 1, ?_⟩
  funext a
  rw [Finset.sum_apply]
  have hsum : (∑ k ∈ (DirectSum.decompose G (v a)).support, GradedRing.proj G k (v a)) = v a := by
    simpa [GradedRing.proj_apply] using DirectSum.sum_support_decompose G (v a)
  rw [← hsum]
  symm
  refine Finset.sum_bij_ne_zero (fun t _ _ => t - d a) ?_ ?_ ?_ ?_
  · intro t ht hne
    have hle : d a ≤ t := by
      by_contra hlt
      exact hne (by simp [projVec, hlt])
    simp only [projVec, if_pos hle, GradedRing.proj_apply] at hne
    rw [DFinsupp.mem_support_iff]
    intro h0
    apply hne
    rw [h0]
    rfl
  · intro t₁ _ hne₁ t₂ _ hne₂ heq
    have hle₁ : d a ≤ t₁ := by
      by_contra hlt
      exact hne₁ (by simp [projVec, hlt])
    have hle₂ : d a ≤ t₂ := by
      by_contra hlt
      exact hne₂ (by simp [projVec, hlt])
    omega
  · intro k hk hne
    have hmem : k + d a ∈ s := by
      rw [Finset.mem_biUnion]
      exact ⟨a, Finset.mem_univ a, Finset.mem_image.mpr ⟨k, hk, rfl⟩⟩
    have hlt : k + d a < s.sup id + 1 :=
      Nat.lt_succ_of_le (Finset.le_sup (f := id) hmem)
    refine ⟨k + d a, Finset.mem_range.mpr hlt, ?_, by omega⟩
    have hle : d a ≤ k + d a := by omega
    simpa [projVec, if_pos hle] using hne
  · intro t _ hne
    have hle : d a ≤ t := by
      by_contra hlt
      exact hne (by simp [projVec, hlt])
    simp [projVec, if_pos hle]

private def IsGradedMat {m₁ m₂ : ℕ} (d₁ : Fin m₁ → ℕ) (d₂ : Fin m₂ → ℕ)
    (M : Fin m₁ → Fin m₂ → S) : Prop :=
  ∀ a : Fin m₁, IsHomogVec G d₂ (d₁ a) (M a)

private lemma projVec_matMap {m₁ m₂ : ℕ} {d₁ : Fin m₁ → ℕ} {d₂ : Fin m₂ → ℕ}
    {M : Fin m₁ → Fin m₂ → S} (hM : IsGradedMat G d₁ d₂ M) (t : ℕ) (v : Fin m₁ → S) :
    projVec G d₂ t (matMap M v) = matMap M (projVec G d₁ t v) := by
  funext b
  by_cases htb : d₂ b ≤ t
  · simp only [projVec, if_pos htb, matMap, LinearMap.coe_mk, AddHom.coe_mk]
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hab : d₂ b ≤ d₁ a
    · have hmem : M a b ∈ G (d₁ a - d₂ b) := (hM a b).1 hab
      by_cases hta : d₁ a ≤ t
      · rw [if_pos hta, GradedRing.proj_apply, GradedRing.proj_apply]
        have hle : d₁ a - d₂ b ≤ t - d₂ b := by omega
        rw [DirectSum.coe_decompose_mul_of_right_mem_of_le G hmem hle]
        have hsub : t - d₂ b - (d₁ a - d₂ b) = t - d₁ a := by omega
        rw [hsub]
      · rw [if_neg hta, zero_mul, GradedRing.proj_apply]
        have hnot : ¬ (d₁ a - d₂ b ≤ t - d₂ b) := by omega
        exact DirectSum.coe_decompose_mul_of_right_mem_of_not_le G hmem hnot
    · have h0 : M a b = 0 := (hM a b).2 (Nat.lt_of_not_ge hab)
      simp [h0]
  · simp only [projVec, if_neg htb, matMap, LinearMap.coe_mk, AddHom.coe_mk]
    symm
    refine Finset.sum_eq_zero fun a _ => ?_
    by_cases hta : d₁ a ≤ t
    · have h0 : M a b = 0 := (hM a b).2 (by omega)
      simp [h0]
    · simp [hta]

private lemma exists_graded_cover [IsNoetherianRing S] {m : ℕ} (d : Fin m → ℕ)
    (N : Submodule S (Fin m → S)) (hN : ∀ v ∈ N, ∀ t : ℕ, projVec G d t v ∈ N) :
    ∃ (m' : ℕ) (d' : Fin m' → ℕ) (M : Fin m' → Fin m → S),
      IsGradedMat G d' d M ∧ LinearMap.range (matMap M) = N := by
  classical
  have hfg : N.FG := IsNoetherian.noetherian N
  obtain ⟨s, hs⟩ := hfg
  have hchoice : ∀ x : s, ∃ K : ℕ, (x : Fin m → S) = ∑ t ∈ Finset.range K, projVec G d t x :=
    fun x => exists_sum_projVec G d x.1
  choose K hK using hchoice
  let ι := Σ x : s, Fin (K x)
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let d' : Fin (Fintype.card ι) → ℕ := fun i => (e.symm i).2.1
  let M : Fin (Fintype.card ι) → Fin m → S := fun i => projVec G d (e.symm i).2.1 (e.symm i).1.1
  refine ⟨Fintype.card ι, d', M, fun i => isHomogVec_projVec G d (e.symm i).2.1 (e.symm i).1.1, ?_⟩
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    have hv : matMap M v = ∑ i, v i • M i := by
      funext b
      simp [matMap, Finset.sum_apply]
    rw [hv]
    refine N.sum_mem fun i _ => N.smul_mem (v i) ?_
    have hmem : (e.symm i).1.1 ∈ N := by
      rw [← hs]
      exact Submodule.subset_span (e.symm i).1.2
    exact hN _ hmem _
  · rw [← hs, Submodule.span_le]
    intro x hx
    change x ∈ LinearMap.range (matMap M)
    have hxeq : x = ∑ t ∈ Finset.range (K ⟨x, hx⟩), projVec G d t x := hK ⟨x, hx⟩
    rw [hxeq]
    refine (LinearMap.range (matMap M)).sum_mem fun t ht => ?_
    let idx : Fin (Fintype.card ι) := e ⟨⟨x, hx⟩, ⟨t, Finset.mem_range.mp ht⟩⟩
    refine ⟨Pi.single idx 1, ?_⟩
    funext b
    rw [matMap_single]
    have hidx : e.symm idx = ⟨⟨x, hx⟩, ⟨t, Finset.mem_range.mp ht⟩⟩ := e.symm_apply_apply _
    exact congrArg (fun u : ι => projVec G d u.2.1 u.1.1 b) hidx

end GradedMatrices

section CompletedExact

open PowerSeries

variable {S : Type} [Ring S] (G : ℕ → AddSubgroup S) [GradedRing G]

private def slice {m : ℕ} (d : Fin m → ℕ) (t : ℕ) (v : Fin m → completion G) : Fin m → S :=
  fun a => if d a ≤ t then coeff (t - d a) (v a : PowerSeries S) else 0

private lemma isHomogVec_slice {m : ℕ} (d : Fin m → ℕ) (t : ℕ) (v : Fin m → completion G) :
    IsHomogVec G d t (slice G d t v) := by
  intro a
  constructor
  · intro hle
    simp only [slice, if_pos hle]
    exact (v a).2 (t - d a)
  · intro hlt
    simp only [slice, if_neg (Nat.not_le.mpr hlt)]

private lemma slice_eq_iff {m : ℕ} (d : Fin m → ℕ) (u v : Fin m → completion G) :
    (∀ t : ℕ, slice G d t u = slice G d t v) ↔ u = v := by
  constructor
  · intro h
    funext a
    apply Subtype.ext
    apply PowerSeries.ext
    intro k
    have htk := congrFun (h (k + d a)) a
    have hle : d a ≤ k + d a := by omega
    simpa [slice, if_pos hle] using htk
  · rintro rfl _
    rfl

private lemma slice_matMap {m₁ m₂ : ℕ} {d₁ : Fin m₁ → ℕ} {d₂ : Fin m₂ → ℕ}
    {M : Fin m₁ → Fin m₂ → S} (hM : IsGradedMat G d₁ d₂ M) (t : ℕ)
    (v : Fin m₁ → completion G) :
    slice G d₂ t (matMap (fun a b => includeRing G (M a b)) v) = matMap M (slice G d₁ t v) := by
  funext b
  by_cases htb : d₂ b ≤ t
  · simp only [slice, if_pos htb, matMap, LinearMap.coe_mk, AddHom.coe_mk]
    change coeff (t - d₂ b) (((∑ a, v a * includeRing G (M a b)) : completion G) : PowerSeries S) = _
    rw [← Subring.coe_subtype, map_sum, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Subring.coe_subtype, Subring.coe_mul]
    by_cases hab : d₂ b ≤ d₁ a
    · have hmem : M a b ∈ G (d₁ a - d₂ b) := (hM a b).1 hab
      rw [includeRing_of_mem G hmem, coeff_mul_monomial]
      by_cases hta : d₁ a ≤ t
      · rw [if_pos (by omega : d₁ a - d₂ b ≤ t - d₂ b), if_pos hta]
        have hsub : t - d₂ b - (d₁ a - d₂ b) = t - d₁ a := by omega
        rw [hsub]
      · rw [if_neg (by omega : ¬ (d₁ a - d₂ b ≤ t - d₂ b)), if_neg hta, zero_mul]
    · have h0 : M a b = 0 := (hM a b).2 (Nat.lt_of_not_ge hab)
      simp [h0]
  · simp only [slice, if_neg htb, matMap, LinearMap.coe_mk, AddHom.coe_mk]
    symm
    refine Finset.sum_eq_zero fun a _ => ?_
    by_cases hta : d₁ a ≤ t
    · have h0 : M a b = 0 := (hM a b).2 (by omega)
      simp [h0]
    · simp [hta]

private lemma completed_exact {m₂ m₁ m₀ : ℕ}
    {d₂ : Fin m₂ → ℕ} {d₁ : Fin m₁ → ℕ} {d₀ : Fin m₀ → ℕ}
    {M₂ : Fin m₂ → Fin m₁ → S} {M₁ : Fin m₁ → Fin m₀ → S}
    (hM₂ : IsGradedMat G d₂ d₁ M₂) (hM₁ : IsGradedMat G d₁ d₀ M₁)
    (hex : LinearMap.range (matMap M₂) = LinearMap.ker (matMap M₁)) :
    LinearMap.range (matMap (fun a b => includeRing G (M₂ a b))) =
      LinearMap.ker (matMap (fun a b => includeRing G (M₁ a b))) := by
  apply le_antisymm
  · rintro _ ⟨u, rfl⟩
    rw [LinearMap.mem_ker]
    rw [← slice_eq_iff G d₀]
    intro t
    rw [slice_matMap G hM₁, slice_matMap G hM₂]
    have hmem : matMap M₂ (slice G d₂ t u) ∈ LinearMap.ker (matMap M₁) := by
      rw [← hex]
      exact ⟨slice G d₂ t u, rfl⟩
    rw [LinearMap.mem_ker.mp hmem]
    funext c
    simp [slice]
  · intro v hv
    rw [LinearMap.mem_ker] at hv
    have hstep : ∀ t : ℕ, ∃ u : Fin m₂ → S, IsHomogVec G d₂ t u ∧ matMap M₂ u = slice G d₁ t v := by
      intro t
      have hker : slice G d₁ t v ∈ LinearMap.ker (matMap M₁) := by
        rw [LinearMap.mem_ker, ← slice_matMap G hM₁, hv]
        funext c
        simp [slice]
      rw [← hex] at hker
      obtain ⟨w, hw⟩ := hker
      refine ⟨projVec G d₂ t w, isHomogVec_projVec G d₂ t w, ?_⟩
      rw [← projVec_matMap G hM₂, hw]
      exact projVec_of_isHomogVec G d₁ t (isHomogVec_slice G d₁ t v)
    choose u hu_hom hu_eq using hstep
    let U : Fin m₂ → completion G := fun a =>
      ⟨PowerSeries.mk (fun k => u (k + d₂ a) a), fun k => by
        rw [coeff_mk]
        have hle : d₂ a ≤ k + d₂ a := by omega
        simpa using (hu_hom (k + d₂ a) a).1 hle⟩
    refine ⟨U, ?_⟩
    rw [← slice_eq_iff G d₁]
    intro t
    rw [slice_matMap G hM₂]
    have hU : slice G d₂ t U = u t := by
      funext a
      by_cases hle : d₂ a ≤ t
      · simp only [slice, if_pos hle, U, coeff_mk]
        have hadd : t - d₂ a + d₂ a = t := by omega
        rw [hadd]
      · simp only [slice, if_neg hle]
        exact ((hu_hom t a).2 (Nat.lt_of_not_ge hle)).symm
    rw [hU, hu_eq t]

end CompletedExact

section SplittingAndShift

private lemma projective_fin_fun (R : Type) [Ring R] (m : ℕ) :
    Projective (ModuleCat.of R (Fin m → R)) :=
  ModuleCat.projective_of_free (Pi.basisFun R (Fin m))

private lemma projective_iff_exists_endo {R : Type} [Ring R] {m₁ m₂ : ℕ} {Q : Type}
    [AddCommGroup Q] [Module R Q]
    (p : (Fin m₁ → R) →ₗ[R] Q) (hp : Function.Surjective p)
    (g : (Fin m₂ → R) →ₗ[R] (Fin m₁ → R)) (hker : LinearMap.range g = LinearMap.ker p) :
    Projective (ModuleCat.of R Q) ↔
      ∃ e : (Fin m₁ → R) →ₗ[R] (Fin m₁ → R), e.comp g = 0 ∧ p.comp e = p := by
  constructor
  · intro hP
    have hModP : Module.Projective R Q := (IsProjective.iff_projective Q).mpr hP
    obtain ⟨s, hs⟩ := Module.projective_lifting_property p LinearMap.id hp
    refine ⟨s.comp p, ?_, ?_⟩
    · apply LinearMap.ext
      intro x
      have hx : g x ∈ LinearMap.ker p := by
        rw [← hker]
        exact ⟨x, rfl⟩
      simp [LinearMap.mem_ker.mp hx]
    · apply LinearMap.ext
      intro x
      exact LinearMap.congr_fun hs (p x)
  · rintro ⟨e, heg, hpe⟩
    have hle : LinearMap.ker p ≤ LinearMap.ker e := by
      rw [← hker]
      rintro _ ⟨x, rfl⟩
      exact LinearMap.congr_fun heg x
    let s : Q →ₗ[R] (Fin m₁ → R) :=
      (Submodule.liftQ (LinearMap.ker p) e hle).comp
        (p.quotKerEquivOfSurjective hp).symm.toLinearMap
    have hps : p.comp s = LinearMap.id := by
      apply LinearMap.ext
      intro y
      obtain ⟨x, rfl⟩ := hp y
      change p (Submodule.liftQ (LinearMap.ker p) e hle
        ((p.quotKerEquivOfSurjective hp).symm (p x))) = p x
      rw [LinearMap.quotKerEquivOfSurjective_symm_apply, Submodule.liftQ_apply]
      exact LinearMap.congr_fun hpe x
    have hret : Retract (ModuleCat.of R Q) (ModuleCat.of R (Fin m₁ → R)) :=
      { i := ModuleCat.ofHom s
        r := ModuleCat.ofHom p
        retract := ModuleCat.hom_ext hps }
    have : Projective (ModuleCat.of R (Fin m₁ → R)) := projective_fin_fun R m₁
    exact (projective_iff_hasProjectiveDimensionLE_zero _).mpr (hret.hasProjectiveDimensionLT 1)

private lemma dim_shift_chain {R : Type} [Ring R] (m : ℕ → ℕ)
    (f : ∀ k, (Fin (m (k + 1)) → R) →ₗ[R] (Fin (m k) → R))
    (hex : ∀ k, LinearMap.range (f (k + 1)) = LinearMap.ker (f k)) :
    ∀ (b a c : ℕ), a + b = c →
      (HasProjectiveDimensionLE (ModuleCat.of R (LinearMap.range (f a))) b ↔
        HasProjectiveDimensionLE (ModuleCat.of R (LinearMap.range (f c))) 0)
  | 0, a, c, h => by
    have hac : a = c := by omega
    subst hac
    exact Iff.rfl
  | b + 1, a, c, h => by
    let p := (f a).rangeRestrict
    have hp : Function.Surjective p := LinearMap.surjective_rangeRestrict (f a)
    have hP : Projective (ModuleCat.of R (Fin (m (a + 1)) → R)) := projective_fin_fun R (m (a + 1))
    have hshift := (LinearMap.shortExact_shortComplexKer hp).hasProjectiveDimensionLT_X₃_iff b hP
    have hkerEq : LinearMap.ker p = LinearMap.range (f (a + 1)) := by
      rw [LinearMap.ker_rangeRestrict, hex a]
    let eqv : (LinearMap.ker p) ≃ₗ[R] (LinearMap.range (f (a + 1))) :=
      LinearEquiv.ofEq _ _ hkerEq
    have hiso : HasProjectiveDimensionLE (ModuleCat.of R (LinearMap.ker p)) b ↔
        HasProjectiveDimensionLE (ModuleCat.of R (LinearMap.range (f (a + 1)))) b :=
      ⟨fun _ => hasProjectiveDimensionLT_of_iso eqv.toModuleIso (b + 1),
       fun _ => hasProjectiveDimensionLT_of_iso eqv.symm.toModuleIso (b + 1)⟩
    have hIH := dim_shift_chain m f hex b (a + 1) c (by omega)
    exact (hshift.trans hiso).trans hIH

private def quotMap (R : Type) [Ring R] (I : Submodule R R) :
    (Fin 1 → R) →ₗ[R] (R ⧸ I) :=
  (Submodule.mkQ I).comp (LinearMap.proj (0 : Fin 1))

private lemma quotMap_surjective (R : Type) [Ring R] (I : Submodule R R) :
    Function.Surjective (quotMap R I) := by
  intro y
  obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective I y
  exact ⟨fun _ => r, rfl⟩

private lemma mem_ker_quotMap (R : Type) [Ring R] (I : Submodule R R) (v : Fin 1 → R) :
    v ∈ LinearMap.ker (quotMap R I) ↔ v 0 ∈ I := by
  change Submodule.Quotient.mk (v 0) = (0 : R ⧸ I) ↔ v 0 ∈ I
  exact Submodule.Quotient.mk_eq_zero I

private lemma hasProjectiveDimensionLE_quot_succ_iff {R : Type} [Ring R] (I : Submodule R R)
    (m : ℕ → ℕ) (hm0 : m 0 = 1)
    (f : ∀ k, (Fin (m (k + 1)) → R) →ₗ[R] (Fin (m k) → R))
    (h0 : LinearMap.range (f 0) = LinearMap.ker ((quotMap R I).comp
      (LinearEquiv.funCongrLeft R R (finCongr hm0.symm)).toLinearMap))
    (hex : ∀ k, LinearMap.range (f (k + 1)) = LinearMap.ker (f k)) (b : ℕ) :
    HasProjectiveDimensionLE (ModuleCat.of R (R ⧸ I)) (b + 1) ↔
      ∃ e : (Fin (m (b + 1)) → R) →ₗ[R] (Fin (m (b + 1)) → R),
        e.comp (f (b + 1)) = 0 ∧ (f b).comp e = f b := by
  let q : (Fin (m 0) → R) →ₗ[R] (R ⧸ I) :=
    (quotMap R I).comp (LinearEquiv.funCongrLeft R R (finCongr hm0.symm)).toLinearMap
  have hq : Function.Surjective q :=
    (quotMap_surjective R I).comp (LinearEquiv.funCongrLeft R R (finCongr hm0.symm)).surjective
  have hP0 : Projective (ModuleCat.of R (Fin (m 0) → R)) := projective_fin_fun R (m 0)
  have hshift := (LinearMap.shortExact_shortComplexKer hq).hasProjectiveDimensionLT_X₃_iff b hP0
  let eqv0 : (LinearMap.ker q) ≃ₗ[R] (LinearMap.range (f 0)) :=
    LinearEquiv.ofEq _ _ h0.symm
  have hiso0 : HasProjectiveDimensionLE (ModuleCat.of R (LinearMap.ker q)) b ↔
      HasProjectiveDimensionLE (ModuleCat.of R (LinearMap.range (f 0))) b :=
    ⟨fun _ => hasProjectiveDimensionLT_of_iso eqv0.toModuleIso (b + 1),
     fun _ => hasProjectiveDimensionLT_of_iso eqv0.symm.toModuleIso (b + 1)⟩
  have hchain := dim_shift_chain m f hex b 0 b (Nat.zero_add b)
  have hsplit := projective_iff_exists_endo (f b).rangeRestrict
    (LinearMap.surjective_rangeRestrict (f b)) (f (b + 1))
    (by rw [LinearMap.ker_rangeRestrict, hex b])
  have hcond : (∃ e : (Fin (m (b + 1)) → R) →ₗ[R] (Fin (m (b + 1)) → R),
      e.comp (f (b + 1)) = 0 ∧ (f b).rangeRestrict.comp e = (f b).rangeRestrict) ↔
      (∃ e : (Fin (m (b + 1)) → R) →ₗ[R] (Fin (m (b + 1)) → R),
      e.comp (f (b + 1)) = 0 ∧ (f b).comp e = f b) := by
    constructor
    · rintro ⟨e, h1, h2⟩
      refine ⟨e, h1, ?_⟩
      apply LinearMap.ext
      intro v
      funext c
      exact congrArg (fun y : LinearMap.range (f b) => y.1 c) (LinearMap.congr_fun h2 v)
    · rintro ⟨e, h1, h2⟩
      refine ⟨e, h1, ?_⟩
      apply LinearMap.ext
      intro v
      apply Subtype.ext
      exact LinearMap.congr_fun h2 v
  exact ((hshift.trans hiso0).trans hchain).trans
    ((projective_iff_hasProjectiveDimensionLE_zero _).symm.trans (hsplit.trans hcond))

end SplittingAndShift

section MatrixExtraction

open PowerSeries

variable {S : Type} [Ring S] (G : ℕ → AddSubgroup S) [GradedRing G]

private def extractMat {m : ℕ} (d : Fin m → ℕ) (E : Fin m → Fin m → completion G) :
    Fin m → Fin m → S :=
  fun a b => if d b ≤ d a then coeff (d a - d b) (E a b : PowerSeries S) else 0

private lemma mul_extractMat {m₁ m₂ : ℕ} {d₁ : Fin m₁ → ℕ} {d₂ : Fin m₂ → ℕ}
    {M : Fin m₁ → Fin m₂ → S} (hM : IsGradedMat G d₁ d₂ M)
    (E : Fin m₂ → Fin m₂ → completion G)
    (hzero : ∀ c b, (∑ a, includeRing G (M c a) * E a b) = 0) :
    ∀ c b, (∑ a, M c a * extractMat G d₂ E a b) = 0 := by
  intro c b
  by_cases hcb : d₂ b ≤ d₁ c
  · have hc0 : coeff (d₁ c - d₂ b)
        (((∑ a, includeRing G (M c a) * E a b) : completion G) : PowerSeries S) = 0 := by
      rw [hzero c b]
      simp
    rw [← Subring.coe_subtype, map_sum, map_sum] at hc0
    rw [← hc0]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Subring.coe_subtype, Subring.coe_mul, extractMat]
    by_cases hca : d₂ a ≤ d₁ c
    · have hmem : M c a ∈ G (d₁ c - d₂ a) := (hM c a).1 hca
      rw [includeRing_of_mem G hmem, coeff_monomial_mul]
      by_cases hab : d₂ b ≤ d₂ a
      · rw [if_pos hab, if_pos (by omega : d₁ c - d₂ a ≤ d₁ c - d₂ b)]
        have hsub : d₁ c - d₂ b - (d₁ c - d₂ a) = d₂ a - d₂ b := by omega
        rw [hsub]
      · rw [if_neg hab, if_neg (by omega : ¬ (d₁ c - d₂ a ≤ d₁ c - d₂ b)), mul_zero]
    · have h0 : M c a = 0 := (hM c a).2 (Nat.lt_of_not_ge hca)
      simp [h0]
  · refine Finset.sum_eq_zero fun a _ => ?_
    by_cases hca : d₂ a ≤ d₁ c
    · have hab : ¬ (d₂ b ≤ d₂ a) := by omega
      simp [extractMat, hab]
    · have h0 : M c a = 0 := (hM c a).2 (Nat.lt_of_not_ge hca)
      simp [h0]

private lemma extractMat_mul {m₁ m₂ : ℕ} {d₁ : Fin m₁ → ℕ} {d₂ : Fin m₂ → ℕ}
    {M : Fin m₁ → Fin m₂ → S} (hM : IsGradedMat G d₁ d₂ M)
    (E : Fin m₁ → Fin m₁ → completion G)
    (heq : ∀ a c, (∑ b, E a b * includeRing G (M b c)) = includeRing G (M a c)) :
    ∀ a c, (∑ b, extractMat G d₁ E a b * M b c) = M a c := by
  intro a c
  by_cases hac : d₂ c ≤ d₁ a
  · have hmemA : M a c ∈ G (d₁ a - d₂ c) := (hM a c).1 hac
    have hce : coeff (d₁ a - d₂ c)
        (((∑ b, E a b * includeRing G (M b c)) : completion G) : PowerSeries S) = M a c := by
      rw [heq a c, includeRing_of_mem G hmemA, coeff_monomial_same]
    rw [← Subring.coe_subtype, map_sum, map_sum] at hce
    rw [← hce]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [Subring.coe_subtype, Subring.coe_mul, extractMat]
    by_cases hbc : d₂ c ≤ d₁ b
    · have hmemB : M b c ∈ G (d₁ b - d₂ c) := (hM b c).1 hbc
      rw [includeRing_of_mem G hmemB, coeff_mul_monomial]
      by_cases hab : d₁ b ≤ d₁ a
      · rw [if_pos hab, if_pos (by omega : d₁ b - d₂ c ≤ d₁ a - d₂ c)]
        have hsub : d₁ a - d₂ c - (d₁ b - d₂ c) = d₁ a - d₁ b := by omega
        rw [hsub]
      · rw [if_neg hab, if_neg (by omega : ¬ (d₁ b - d₂ c ≤ d₁ a - d₂ c)), zero_mul]
    · have h0 : M b c = 0 := (hM b c).2 (Nat.lt_of_not_ge hbc)
      simp [h0]
  · have h0A : M a c = 0 := (hM a c).2 (Nat.lt_of_not_ge hac)
    rw [h0A]
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hab : d₁ b ≤ d₁ a
    · have h0B : M b c = 0 := (hM b c).2 (by omega)
      simp [h0B]
    · simp [extractMat, hab]

end MatrixExtraction

section LeftDescent

open PowerSeries

private structure GradedStep (S : Type) [Ring S] (G : ℕ → AddSubgroup S) [GradedRing G] where
  m : ℕ
  d : Fin m → ℕ
  N : Submodule S (Fin m → S)
  hN : ∀ v ∈ N, ∀ t : ℕ, projVec G d t v ∈ N

private lemma left_descent (S : Type) [Ring S] [IsNoetherianRing S]
    (G : ℕ → AddSubgroup S) [GradedRing G] (n : ℕ)
    (hC : ∀ K : Submodule (completion G) (completion G),
      HasProjectiveDimensionLE (ModuleCat.of (completion G) (completion G ⧸ K)) n)
    (J : Submodule S S) (hJ : ∀ x ∈ J, ∀ i : ℕ, GradedRing.proj G i x ∈ J) :
    HasProjectiveDimensionLE (ModuleCat.of S (S ⧸ J)) n := by
  let step0 : GradedStep S G :=
    { m := 1
      d := fun _ => 0
      N := LinearMap.ker (quotMap S J)
      hN := fun v hv t => by
        rw [mem_ker_quotMap] at hv ⊢
        simpa [projVec] using hJ (v 0) hv t }
  have hnext : ∀ st : GradedStep S G,
      ∃ (m' : ℕ) (d' : Fin m' → ℕ) (M : Fin m' → Fin st.m → S),
        IsGradedMat G d' st.d M ∧ LinearMap.range (matMap M) = st.N :=
    fun st => exists_graded_cover G st.d st.N st.hN
  let nextM (st : GradedStep S G) : ℕ := (hnext st).choose
  let nextD (st : GradedStep S G) : Fin (nextM st) → ℕ := (hnext st).choose_spec.choose
  let nextMat (st : GradedStep S G) : Fin (nextM st) → Fin st.m → S :=
    (hnext st).choose_spec.choose_spec.choose
  have hnextGraded (st : GradedStep S G) : IsGradedMat G (nextD st) st.d (nextMat st) :=
    (hnext st).choose_spec.choose_spec.choose_spec.1
  have hnextRange (st : GradedStep S G) : LinearMap.range (matMap (nextMat st)) = st.N :=
    (hnext st).choose_spec.choose_spec.choose_spec.2
  let advance (st : GradedStep S G) : GradedStep S G :=
    { m := nextM st
      d := nextD st
      N := LinearMap.ker (matMap (nextMat st))
      hN := fun v hv t => by
        rw [LinearMap.mem_ker] at hv ⊢
        rw [← projVec_matMap G (hnextGraded st), hv]
        funext b
        simp [projVec] }
  let step : ℕ → GradedStep S G := fun k => Nat.rec step0 (fun _ st => advance st) k
  let m : ℕ → ℕ := fun k => (step k).m
  let d : ∀ k, Fin (m k) → ℕ := fun k => (step k).d
  let M : ∀ k, Fin (m (k + 1)) → Fin (m k) → S := fun k => nextMat (step k)
  have hM_graded : ∀ k, IsGradedMat G (d (k + 1)) (d k) (M k) := fun k => hnextGraded (step k)
  have hM_range0 : LinearMap.range (matMap (M 0)) = LinearMap.ker (quotMap S J) := hnextRange step0
  have hM_exact : ∀ k, LinearMap.range (matMap (M (k + 1))) = LinearMap.ker (matMap (M k)) :=
    fun k => hnextRange (advance (step k))
  let C := completion G
  let Mhat : ∀ k, Fin (m (k + 1)) → Fin (m k) → C :=
    fun k a b => includeRing G (M k a b)
  let K : Submodule C C :=
    LinearMap.range ((LinearMap.proj (0 : Fin 1)).comp (matMap (Mhat 0)))
  have hK_ker : LinearMap.range (matMap (Mhat 0)) = LinearMap.ker (quotMap C K) := by
    ext v
    rw [mem_ker_quotMap]
    constructor
    · rintro ⟨w, hw⟩
      exact ⟨w, congrFun hw 0⟩
    · rintro ⟨w, hw⟩
      refine ⟨w, ?_⟩
      funext i
      fin_cases i
      exact hw
  have hMhat_exact : ∀ k, LinearMap.range (matMap (Mhat (k + 1))) =
      LinearMap.ker (matMap (Mhat k)) :=
    fun k => completed_exact G (hM_graded (k + 1)) (hM_graded k) (hM_exact k)
  cases n with
  | zero =>
    have hPhat : Projective (ModuleCat.of C (C ⧸ K)) :=
      (projective_iff_hasProjectiveDimensionLE_zero _).mpr (hC K)
    obtain ⟨ehat, hehat0, hehatq⟩ :=
      (projective_iff_exists_endo (quotMap C K) (quotMap_surjective C K)
        (matMap (Mhat 0)) hK_ker).mp hPhat
    let uhat : C := ehat (Pi.single 0 1) 0
    let u : S := coeff 0 (uhat : PowerSeries S)
    have hu_ann : ∀ a : Fin (m 1), M 0 a 0 * u = 0 := by
      intro a
      have heq : ehat = matMap (fun i j => ehat (Pi.single i 1) j) := linearMap_eq_matMap ehat
      have h0 : matMap (fun a' c => ∑ b : Fin 1, Mhat 0 a' b * ehat (Pi.single b 1) c) = 0 := by
        rw [← matMap_comp, ← heq]
        exact hehat0
      have h1 : includeRing G (M 0 a 0) * uhat = 0 := by
        have := (matMap_eq_zero_iff _).mp h0 a 0
        simpa [Mhat, uhat] using this
      have hmem : M 0 a 0 ∈ G (d 1 a) := by
        simpa [d, step, step0] using (hM_graded 0 a 0).1 (Nat.zero_le _)
      have hcoeff : coeff (d 1 a)
          (((includeRing G (M 0 a 0) * uhat) : C) : PowerSeries S) = 0 := by
        rw [h1]; simp
      rw [Subring.coe_mul, includeRing_of_mem G hmem, coeff_monomial_mul,
        if_pos le_rfl, Nat.sub_self] at hcoeff
      exact hcoeff
    have hu_one : 1 - u ∈ J := by
      have hq1 : Submodule.Quotient.mk (p := K) uhat = Submodule.Quotient.mk (p := K) (1 : C) := by
        simpa [quotMap, uhat] using LinearMap.congr_fun hehatq (Pi.single (0 : Fin 1) (1 : C))
      have hsub : 1 - uhat ∈ K := (Submodule.Quotient.eq K).mp hq1.symm
      obtain ⟨w, hw⟩ := hsub
      have hsl := congrFun (slice_matMap G (hM_graded 0) 0 w) 0
      have h0d : d 0 0 = 0 := rfl
      have hval : slice G (d 0) 0 (matMap (Mhat 0) w) 0 = 1 - u := by
        simp only [slice, h0d, if_pos le_rfl, Nat.sub_zero]
        have hw' : matMap (Mhat 0) w 0 = 1 - uhat := hw
        rw [hw']
        change coeff 0 ((1 : PowerSeries S) - (uhat : PowerSeries S)) = 1 - u
        rw [map_sub, coeff_zero_one]
      rw [hval] at hsl
      have hmem : matMap (M 0) (slice G (d (0 + 1)) 0 w) ∈ LinearMap.ker (quotMap S J) := by
        rw [← hM_range0]
        exact ⟨slice G (d (0 + 1)) 0 w, rfl⟩
      rw [mem_ker_quotMap, ← hsl] at hmem
      exact hmem
    let e : (Fin 1 → S) →ₗ[S] (Fin 1 → S) := matMap (fun _ _ => u)
    have hP : Projective (ModuleCat.of S (S ⧸ J)) := by
      refine (projective_iff_exists_endo (quotMap S J) (quotMap_surjective S J)
        (matMap (M 0)) hM_range0).mpr ⟨e, ?_, ?_⟩
      · rw [matMap_comp, matMap_eq_zero_iff]
        intro a b
        fin_cases b
        simpa using hu_ann a
      · apply LinearMap.ext
        intro v
        change Submodule.Quotient.mk (p := J) (∑ a : Fin 1, v a * u) =
          Submodule.Quotient.mk (p := J) (v 0)
        simp only [Fin.sum_univ_one]
        rw [Submodule.Quotient.eq]
        have hsub : v 0 * u - v 0 = -(v 0 * (1 - u)) := by
          rw [mul_sub, mul_one, neg_sub]
        rw [hsub]
        exact J.neg_mem (J.smul_mem (v 0) hu_one)
    exact (projective_iff_hasProjectiveDimensionLE_zero _).mp hP
  | succ b =>
    have h0C : LinearMap.range (matMap (Mhat 0)) = LinearMap.ker ((quotMap C K).comp
        (LinearEquiv.funCongrLeft C C (finCongr (rfl : m 0 = 1).symm)).toLinearMap) := by
      simpa using hK_ker
    have h0S : LinearMap.range (matMap (M 0)) = LinearMap.ker ((quotMap S J).comp
        (LinearEquiv.funCongrLeft S S (finCongr (rfl : m 0 = 1).symm)).toLinearMap) := by
      simpa using hM_range0
    obtain ⟨ehat, hehat1, hehat2⟩ :=
      (hasProjectiveDimensionLE_quot_succ_iff K m rfl (fun k => matMap (Mhat k))
        h0C hMhat_exact b).mp (hC K)
    let Ehat : Fin (m (b + 1)) → Fin (m (b + 1)) → C := fun a c => ehat (Pi.single a 1) c
    have hehat_eq : ehat = matMap Ehat := linearMap_eq_matMap ehat
    rw [hehat_eq, matMap_comp, matMap_eq_zero_iff] at hehat1
    rw [hehat_eq, matMap_comp, matMap_eq_iff] at hehat2
    have hzero : ∀ c a', (∑ a, includeRing G (M (b + 1) c a) * Ehat a a') = 0 := hehat1
    have hfix : ∀ a c, (∑ a', Ehat a a' * includeRing G (M b a' c)) = includeRing G (M b a c) :=
      fun a c => congrFun (congrFun hehat2 a) c
    let E : Fin (m (b + 1)) → Fin (m (b + 1)) → S := extractMat G (d (b + 1)) Ehat
    have hE1 : (matMap E).comp (matMap (M (b + 1))) = 0 := by
      rw [matMap_comp, matMap_eq_zero_iff]
      exact mul_extractMat G (hM_graded (b + 1)) Ehat hzero
    have hE2 : (matMap (M b)).comp (matMap E) = matMap (M b) := by
      rw [matMap_comp, matMap_eq_iff]
      funext a c
      exact extractMat_mul G (hM_graded b) Ehat hfix a c
    exact (hasProjectiveDimensionLE_quot_succ_iff J m rfl (fun k => matMap (M k))
      h0S hM_exact b).mpr ⟨matMap E, hE1, hE2⟩

end LeftDescent

end

end OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2

open OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2 in
theorem result : OMA.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1.H2 := by
  intro R _ _ A _ n B hB hK J hJ
  have hBeq : B = completion A := Subring.ext hB
  subst hBeq
  let e : completion (oppositeGrade A) ≃+* (completion A)ᵐᵒᵖ := oppositeCompletionEquiv A
  have hC : ∀ K : Submodule (completion (oppositeGrade A)) (completion (oppositeGrade A)),
      CategoryTheory.HasProjectiveDimensionLE
        (ModuleCat.of (completion (oppositeGrade A)) (completion (oppositeGrade A) ⧸ K)) n :=
    fun K => hasProjectiveDimensionLE_quotient_of_ringEquiv e n
      (fun K' => (projDim_le_iff _ _ n).mp (hK K')) K
  have hJ' : ∀ x ∈ J, ∀ i : ℕ, GradedRing.proj (oppositeGrade A) i x ∈ J := by
    intro x hx i
    have hx' := hJ x hx i
    have hproj := proj_oppositeGrade A i x.unop
    rw [MulOpposite.op_unop] at hproj
    rw [hproj]
    exact hx'
  exact (projDim_le_iff Rᵐᵒᵖ _ n).mpr (left_descent Rᵐᵒᵖ (oppositeGrade A) n hC J hJ')

end Child1

namespace Child2

-- Credit: @bigdegenenergy

namespace OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3

open CategoryTheory CategoryTheory.Abelian OMA.S_mo_289562
private lemma projDim_le_iff {R : Type} [Ring R] (M : ModuleCat.{0} R) (n : ℕ) :
    projDim R M ≤ (n : ℕ∞) ↔ HasProjectiveDimensionLE M n := by
  rw [HasProjectiveDimensionLE, hasProjectiveDimensionLT_iff]
  unfold projDim
  constructor
  · intro h i hi N e
    by_contra hne
    have hnt : Nontrivial (Ext.{0} M N i) := ⟨e, 0, hne⟩
    have hle : (i : ℕ∞) ≤ (n : ℕ∞) := by
      have h1 : (i : ℕ∞) ≤ ⨆ (_ : Nontrivial (Ext.{0} M N i)), (i : ℕ∞) :=
        le_iSup (fun (_ : Nontrivial (Ext.{0} M N i)) => (i : ℕ∞)) hnt
      have h2 : (⨆ (_ : Nontrivial (Ext.{0} M N i)), (i : ℕ∞)) ≤
          ⨆ (k : ℕ) (_ : Nontrivial (Ext.{0} M N k)), (k : ℕ∞) :=
        le_iSup (fun k : ℕ => ⨆ (_ : Nontrivial (Ext.{0} M N k)), (k : ℕ∞)) i
      have h3 : (⨆ (k : ℕ) (_ : Nontrivial (Ext.{0} M N k)), (k : ℕ∞)) ≤
          ⨆ (N : ModuleCat.{0} R) (k : ℕ) (_ : Nontrivial (Ext.{0} M N k)), (k : ℕ∞) :=
        le_iSup (fun N : ModuleCat.{0} R =>
          ⨆ (k : ℕ) (_ : Nontrivial (Ext.{0} M N k)), (k : ℕ∞)) N
      exact le_trans (le_trans (le_trans h1 h2) h3) h
    have hin : i ≤ n := Nat.cast_le.mp hle
    omega
  · intro h
    refine iSup_le fun N => iSup_le fun k => iSup_le fun hnt => ?_
    by_contra hgt
    have hlt : n < k := by
      rw [Nat.cast_le] at hgt
      omega
    obtain ⟨a, b, hab⟩ := hnt
    have ha : a = 0 := h k hlt a
    have hb : b = 0 := h k hlt b
    exact hab (ha.trans hb.symm)

section CharDual

/-- Noncommutative character dual of a left `R`-module `M`, equipped with its canonical
left `Rᵐᵒᵖ`-module structure `(op r • c) m = c (r • m)`. -/
structure CharDual (R : Type) [Ring R] (M : Type) [AddCommGroup M] [Module R M] : Type where
  toChar : CharacterModule M

namespace CharDual

variable {R : Type} [Ring R] {M N P : Type}
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]

lemma ext {c₁ c₂ : CharDual R M} (h : ∀ m, c₁.toChar m = c₂.toChar m) : c₁ = c₂ := by
  cases c₁; cases c₂; congr; exact CharacterModule.ext (A := M) h

instance : AddCommGroup (CharDual R M) where
  add c₁ c₂ := ⟨c₁.toChar + c₂.toChar⟩
  zero := ⟨0⟩
  neg c := ⟨-c.toChar⟩
  nsmul n c := ⟨n • c.toChar⟩
  zsmul n c := ⟨n • c.toChar⟩
  add_assoc a b c := ext fun m => add_assoc _ _ _
  zero_add a := ext fun m => zero_add _
  add_zero a := ext fun m => add_zero _
  nsmul_zero a := ext fun m => by
    change ((0 : ℕ) • a.toChar) m = (0 : CharacterModule M) m
    rw [zero_smul]
  nsmul_succ n a := ext fun m => by
    change ((n + 1) • a.toChar) m = (n • a.toChar) m + a.toChar m
    rw [add_smul, one_smul]; rfl
  zsmul_zero' a := ext fun m => by
    change ((0 : ℤ) • a.toChar) m = (0 : CharacterModule M) m
    rw [zero_smul]
  zsmul_succ' n a := ext fun m => by
    change ((Int.ofNat n.succ) • a.toChar) m = ((Int.ofNat n) • a.toChar) m + a.toChar m
    rw [Int.ofNat_eq_natCast, Nat.cast_succ, add_smul, one_smul]; rfl
  zsmul_neg' n a := ext fun m => by
    change ((Int.negSucc n) • a.toChar) m = -(((Int.ofNat n.succ) • a.toChar) m)
    rw [Int.negSucc_eq, neg_smul, Int.ofNat_eq_natCast, Nat.cast_succ]; rfl
  neg_add_cancel a := ext fun m => neg_add_cancel _
  add_comm a b := ext fun m => add_comm _ _

instance : Module Rᵐᵒᵖ (CharDual R M) where
  smul a c :=
    ⟨{ toFun := fun m => c.toChar (a.unop • m)
       map_zero' := by simp
       map_add' := fun x y => by rw [smul_add, map_add] }⟩
  one_smul c := ext fun m => by
    change c.toChar ((1 : Rᵐᵒᵖ).unop • m) = c.toChar m
    simp
  mul_smul a b c := ext fun m => by
    change c.toChar ((a * b).unop • m) = c.toChar (b.unop • (a.unop • m))
    rw [MulOpposite.unop_mul, mul_smul]
  smul_zero a := ext fun m => rfl
  smul_add a c₁ c₂ := ext fun m => rfl
  add_smul a b c := ext fun m => by
    change c.toChar ((a + b).unop • m) = c.toChar (a.unop • m) + c.toChar (b.unop • m)
    rw [MulOpposite.unop_add, add_smul, map_add]
  zero_smul c := ext fun m => by
    change c.toChar ((0 : Rᵐᵒᵖ).unop • m) = 0
    simp

@[simp] lemma zero_apply (m : M) : (0 : CharDual R M).toChar m = 0 := rfl
@[simp] lemma add_apply (c₁ c₂ : CharDual R M) (m : M) :
    (c₁ + c₂).toChar m = c₁.toChar m + c₂.toChar m := rfl
@[simp] lemma neg_apply (c : CharDual R M) (m : M) : (-c).toChar m = -(c.toChar m) := rfl
@[simp] lemma smul_apply (a : Rᵐᵒᵖ) (c : CharDual R M) (m : M) :
    (a • c).toChar m = c.toChar (a.unop • m) := rfl

lemma finset_sum_apply {ι : Type*} (s : Finset ι) (g : ι → CharDual R M) (m : M) :
    (∑ i ∈ s, g i).toChar m = ∑ i ∈ s, (g i).toChar m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [Finset.sum_insert hi, ih]

def map (f : M →ₗ[R] N) : CharDual R N →ₗ[Rᵐᵒᵖ] CharDual R M where
  toFun c := ⟨c.toChar.comp f.toAddMonoidHom⟩
  map_add' c₁ c₂ := ext fun m => rfl
  map_smul' a c := ext fun m => by
    change c.toChar (a.unop • f m) = c.toChar (f (a.unop • m))
    rw [LinearMap.map_smul]

@[simp] lemma map_apply (f : M →ₗ[R] N) (c : CharDual R N) (m : M) :
    (map f c).toChar m = c.toChar (f m) := rfl

lemma map_comp (f : M →ₗ[R] N) (g : N →ₗ[R] P) :
    map (g.comp f) = (map f).comp (map g) := by
  apply LinearMap.ext
  intro c
  exact ext fun m => rfl

lemma map_injective_of_surjective (f : M →ₗ[R] N) (hf : Function.Surjective f) :
    Function.Injective (map f) := by
  intro c₁ c₂ h
  refine ext fun n => ?_
  obtain ⟨m, rfl⟩ := hf n
  exact congrArg (fun d : CharDual R M => d.toChar m) h

lemma map_surjective_of_injective (f : M →ₗ[R] N) (hf : Function.Injective f) :
    Function.Surjective (map f) := by
  intro c
  obtain ⟨d, hd⟩ := (Module.Baer.of_divisible (AddCircle (1 : ℚ))).extension_property_addMonoidHom
    f.toAddMonoidHom hf c.toChar
  exact ⟨⟨d⟩, ext fun m => congrArg (fun g : M →+ AddCircle (1 : ℚ) => g m) hd⟩

lemma map_exact_of_shortExact (f : M →ₗ[R] N) (g : N →ₗ[R] P)
    (hg : Function.Surjective g) (hex : Function.Exact f g) :
    Function.Exact (map g) (map f) := by
  intro c
  constructor
  · intro hfc
    have hvan : ∀ n, g n = 0 → c.toChar n = 0 := by
      intro n hn
      obtain ⟨m, rfl⟩ := hex n |>.mp hn
      exact congrArg (fun d : CharDual R M => d.toChar m) hfc
    let liftFun : P → AddCircle (1 : ℚ) := fun p => c.toChar (Classical.choose (hg p))
    have hlift : ∀ n, liftFun (g n) = c.toChar n := by
      intro n
      have hspec : g (Classical.choose (hg (g n))) = g n := Classical.choose_spec (hg (g n))
      have hsub : g (Classical.choose (hg (g n)) - n) = 0 := by rw [map_sub, hspec, sub_self]
      have h0 := hvan _ hsub
      rw [map_sub, sub_eq_zero] at h0
      exact h0
    let cP : CharDual R P :=
      ⟨{ toFun := liftFun
         map_zero' := by
           have := hlift 0
           rw [map_zero, map_zero] at this
           exact this
         map_add' := fun p₁ p₂ => by
           obtain ⟨n₁, rfl⟩ := hg p₁
           obtain ⟨n₂, rfl⟩ := hg p₂
           rw [← map_add, hlift, hlift, hlift, map_add] }⟩
    exact ⟨cP, ext fun n => hlift n⟩
  · rintro ⟨d, rfl⟩
    refine ext fun m => ?_
    change d.toChar (g (f m)) = 0
    have h0 : g (f m) = 0 := (hex (f m)).mpr ⟨m, rfl⟩
    rw [h0, map_zero]

def obj (M : ModuleCat.{0} R) : ModuleCat.{0} Rᵐᵒᵖ :=
  ModuleCat.of Rᵐᵒᵖ (CharDual R M)

lemma shortExact_dual (S : ShortComplex (ModuleCat.{0} R)) (hS : S.ShortExact) :
    (ModuleCat.shortComplexOfCompEqZero (map S.g.hom) (map S.f.hom) (by
      rw [← map_comp]
      apply LinearMap.ext
      intro c
      refine ext fun m => ?_
      change c.toChar (S.g (S.f m)) = 0
      rw [S.moduleCat_zero_apply, map_zero])).ShortExact := by
  have hex : Function.Exact S.f.hom S.g.hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mp hS.exact
  have hinj : Function.Injective S.f.hom := hS.moduleCat_injective_f
  have hsurj : Function.Surjective S.g.hom := hS.moduleCat_surjective_g
  exact ModuleCat.shortComplex_shortExact _
    (map_exact_of_shortExact S.f.hom S.g.hom hsurj hex)
    (map_injective_of_surjective S.g.hom hsurj)
    (map_surjective_of_injective S.f.hom hinj)

/-- Helper left `R`-module structure on `CharacterModule Q` for a left `Rᵐᵒᵖ`-module `Q`. -/
structure OpDual (R : Type) [Ring R] (Q : Type) [AddCommGroup Q] [Module Rᵐᵒᵖ Q] : Type where
  toChar : CharacterModule Q

lemma OpDual.ext {Q : Type} [AddCommGroup Q] [Module Rᵐᵒᵖ Q] {c₁ c₂ : OpDual R Q}
    (h : ∀ q, c₁.toChar q = c₂.toChar q) : c₁ = c₂ := by
  cases c₁; cases c₂; congr; exact CharacterModule.ext (A := Q) h

instance {Q : Type} [AddCommGroup Q] [Module Rᵐᵒᵖ Q] : AddCommGroup (OpDual R Q) where
  add c₁ c₂ := ⟨c₁.toChar + c₂.toChar⟩
  zero := ⟨0⟩
  neg c := ⟨-c.toChar⟩
  nsmul n c := ⟨n • c.toChar⟩
  zsmul n c := ⟨n • c.toChar⟩
  add_assoc a b c := OpDual.ext fun q => add_assoc _ _ _
  zero_add a := OpDual.ext fun q => zero_add _
  add_zero a := OpDual.ext fun q => add_zero _
  nsmul_zero a := OpDual.ext fun q => by
    change ((0 : ℕ) • a.toChar) q = (0 : CharacterModule Q) q
    rw [zero_smul]
  nsmul_succ n a := OpDual.ext fun q => by
    change ((n + 1) • a.toChar) q = (n • a.toChar) q + a.toChar q
    rw [add_smul, one_smul]; rfl
  zsmul_zero' a := OpDual.ext fun q => by
    change ((0 : ℤ) • a.toChar) q = (0 : CharacterModule Q) q
    rw [zero_smul]
  zsmul_succ' n a := OpDual.ext fun q => by
    change ((Int.ofNat n.succ) • a.toChar) q = ((Int.ofNat n) • a.toChar) q + a.toChar q
    rw [Int.ofNat_eq_natCast, Nat.cast_succ, add_smul, one_smul]; rfl
  zsmul_neg' n a := OpDual.ext fun q => by
    change ((Int.negSucc n) • a.toChar) q = -(((Int.ofNat n.succ) • a.toChar) q)
    rw [Int.negSucc_eq, neg_smul, Int.ofNat_eq_natCast, Nat.cast_succ]; rfl
  neg_add_cancel a := OpDual.ext fun q => neg_add_cancel _
  add_comm a b := OpDual.ext fun q => add_comm _ _

instance {Q : Type} [AddCommGroup Q] [Module Rᵐᵒᵖ Q] : Module R (OpDual R Q) where
  smul r c :=
    ⟨{ toFun := fun q => c.toChar (MulOpposite.op r • q)
       map_zero' := by simp
       map_add' := fun x y => by rw [smul_add, map_add] }⟩
  one_smul c := OpDual.ext fun q => by
    change c.toChar (MulOpposite.op (1 : R) • q) = c.toChar q
    simp
  mul_smul r₁ r₂ c := OpDual.ext fun q => by
    change c.toChar (MulOpposite.op (r₁ * r₂) • q) =
      c.toChar (MulOpposite.op r₂ • (MulOpposite.op r₁ • q))
    rw [MulOpposite.op_mul, mul_smul]
  smul_zero r := OpDual.ext fun q => rfl
  smul_add r c₁ c₂ := OpDual.ext fun q => rfl
  add_smul r₁ r₂ c := OpDual.ext fun q => by
    change c.toChar (MulOpposite.op (r₁ + r₂) • q) =
      c.toChar (MulOpposite.op r₁ • q) + c.toChar (MulOpposite.op r₂ • q)
    rw [MulOpposite.op_add, add_smul, map_add]
  zero_smul c := OpDual.ext fun q => by
    change c.toChar (MulOpposite.op (0 : R) • q) = 0
    simp

lemma injective_of_projective (P : ModuleCat.{0} R) [Projective P] :
    Injective (obj P) := by
  have hP : Module.Projective R P := inferInstance
  rw [← Module.injective_iff_injective_object]
  refine ⟨fun {Q₁ Q₂} _ _ _ _ ι hι f => ?_⟩
  let fT : P →ₗ[R] OpDual R Q₁ :=
    { toFun := fun p =>
        ⟨{ toFun := fun q => (f q).toChar p
           map_zero' := by rw [map_zero]; rfl
           map_add' := fun x y => by rw [map_add]; rfl }⟩
      map_add' := fun p₁ p₂ => OpDual.ext fun q => by
        change (f q).toChar (p₁ + p₂) = (f q).toChar p₁ + (f q).toChar p₂
        rw [map_add]
      map_smul' := fun r p => OpDual.ext fun q => by
        change (f q).toChar (r • p) = (f (MulOpposite.op r • q)).toChar p
        rw [LinearMap.map_smul]; rfl }
  let ιDual : OpDual R Q₂ →ₗ[R] OpDual R Q₁ :=
    { toFun := fun c => ⟨c.toChar.comp ι.toAddMonoidHom⟩
      map_add' := fun _ _ => OpDual.ext fun _ => rfl
      map_smul' := fun r c => OpDual.ext fun q => by
        change c.toChar (MulOpposite.op r • ι q) = c.toChar (ι (MulOpposite.op r • q))
        rw [LinearMap.map_smul] }
  have hsurj : Function.Surjective ιDual := by
    intro c
    obtain ⟨d, hd⟩ := (Module.Baer.of_divisible (AddCircle (1 : ℚ))).extension_property_addMonoidHom
      ι.toAddMonoidHom hι c.toChar
    exact ⟨⟨d⟩, OpDual.ext fun q => congrArg (fun g : Q₁ →+ AddCircle (1 : ℚ) => g q) hd⟩
  obtain ⟨gT, hgT⟩ := Module.projective_lifting_property ιDual fT hsurj
  refine ⟨{ toFun := fun q₂ =>
              ⟨{ toFun := fun p => (gT p).toChar q₂
                 map_zero' := by
                   change (gT 0).toChar q₂ = 0
                   rw [map_zero]; rfl
                 map_add' := fun p₁ p₂ => by
                   change (gT (p₁ + p₂)).toChar q₂ = (gT p₁).toChar q₂ + (gT p₂).toChar q₂
                   rw [map_add]; rfl }⟩
            map_add' := fun x y => ext fun p => map_add (gT p).toChar x y
            map_smul' := fun a q₂ => ext fun p => by
              change (gT p).toChar (a • q₂) = (gT (a.unop • p)).toChar q₂
              have h1 : gT (a.unop • p) = a.unop • gT p := map_smul gT a.unop p
              rw [h1]
              change (gT p).toChar (a • q₂) = (gT p).toChar (MulOpposite.op a.unop • q₂)
              simp }, ?_⟩
  intro q₁
  refine ext fun p => ?_
  have h1 := LinearMap.congr_fun hgT p
  exact congrArg (fun d : OpDual R Q₁ => d.toChar q₁) h1

lemma hasInjectiveDimensionLE_of_hasProjectiveDimensionLE (M : ModuleCat.{0} R) (n : ℕ)
    [HasProjectiveDimensionLE M n] : HasInjectiveDimensionLE (obj M) n := by
  induction n generalizing M with
  | zero =>
    have hP : Projective M := (projective_iff_hasProjectiveDimensionLE_zero M).mpr ‹_›
    have hI : Injective (obj M) := injective_of_projective M
    exact inferInstance
  | succ n ih =>
    let S := M.projectiveShortComplex
    have hS : S.ShortExact := M.shortExact_projectiveShortComplex
    have hK : HasProjectiveDimensionLE S.X₁ n :=
      (hS.hasProjectiveDimensionLT_X₃_iff n inferInstance).mp ‹_›
    have hIK : HasInjectiveDimensionLE (obj S.X₁) n := ih S.X₁
    have hIP : Injective (obj S.X₂) := injective_of_projective S.X₂
    have hSd := shortExact_dual S hS
    exact (hSd.hasInjectiveDimensionLT_X₃_iff n hIP).mp hIK

end CharDual

end CharDual

private lemma exists_left_inv_of_mem_jacobson {R : Type} [Ring R] {x : R}
    (hx : x ∈ Ring.jacobson R) (r : R) : ∃ u : R, u * (1 - r * x) = 1 := by
  have htop : Submodule.span R ({1 - r * x} : Set R) = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal (Submodule.span R ({1 - r * x} : Set R)) hne
    have h1 : 1 - r * x ∈ m := hle (Submodule.subset_span rfl)
    have h2 : r * x ∈ m := m.smul_mem r (Ring.jacobson_le_of_isMaximal m hx)
    have h3 : (1 : R) ∈ m := by
      have : (1 : R) = (1 - r * x) + r * x := by abel
      rw [this]
      exact m.add_mem h1 h2
    exact hm.ne_top (Ideal.eq_top_of_isUnit_mem m h3 isUnit_one)
  have h1mem : (1 : R) ∈ Submodule.span R ({1 - r * x} : Set R) := by
    rw [htop]; trivial
  obtain ⟨u, hu⟩ := Submodule.mem_span_singleton.mp h1mem
  exact ⟨u, hu⟩

private lemma mem_jacobson_iff_isUnit {R : Type} [Ring R] (x : R) :
    x ∈ Ring.jacobson R ↔ ∀ r : R, IsUnit (1 - r * x) := by
  constructor
  · intro hx r
    obtain ⟨u, hu⟩ := exists_left_inv_of_mem_jacobson hx r
    have hu_eq : 1 - (-(u * r)) * x = u := by
      have h1 : u - u * (r * x) = 1 := by
        simpa [mul_sub, mul_one, mul_assoc] using hu
      have h2 : u * (r * x) = u - 1 := by
        have := congrArg (fun t => u - t) h1
        simpa [sub_sub_cancel] using this
      rw [neg_mul, sub_neg_eq_add, mul_assoc, h2]
      abel
    obtain ⟨v, hv⟩ := exists_left_inv_of_mem_jacobson hx (-(u * r))
    rw [hu_eq] at hv
    have hv_eq : v = 1 - r * x := by
      calc v = v * 1 := (mul_one v).symm
        _ = v * (u * (1 - r * x)) := by rw [hu]
        _ = (v * u) * (1 - r * x) := (mul_assoc v u _).symm
        _ = 1 * (1 - r * x) := by rw [hv]
        _ = 1 - r * x := one_mul _
    rw [hv_eq] at hv
    exact ⟨⟨1 - r * x, u, hv, hu⟩, rfl⟩
  · intro h
    rw [Ring.jacobson_eq_sInf_isMaximal, Submodule.mem_sInf]
    intro m hm
    by_contra hxm
    obtain ⟨r, i, hi, hri⟩ := hm.exists_inv hxm
    have hi_eq : i = 1 - r * x := by
      have := congrArg (fun t => t - r * x) hri
      simpa [add_sub_cancel_left] using this
    rw [hi_eq] at hi
    exact hm.ne_top (Ideal.eq_top_of_isUnit_mem m hi (h r))

private lemma isUnit_one_sub_mul_comm {R : Type} [Ring R] (r x : R) :
    IsUnit (1 - r * x) → IsUnit (1 - x * r) := by
  rintro ⟨⟨a, u, hau, hua⟩, ha⟩
  change a = 1 - r * x at ha
  subst ha
  refine ⟨⟨1 - x * r, 1 + x * u * r, ?_, ?_⟩, rfl⟩
  · calc (1 - x * r) * (1 + x * u * r)
        = (1 - x * r) + (1 - x * r) * (x * u * r) := by rw [mul_add, mul_one]
      _ = 1 - x * r + (x * u * r - x * r * (x * u * r)) := by rw [sub_mul, one_mul]
      _ = 1 - x * r + x * ((1 - r * x) * u) * r := by
          simp only [sub_mul, one_mul, mul_sub, mul_assoc]
      _ = 1 - x * r + x * 1 * r := by rw [hau]
      _ = 1 := by rw [mul_one]; abel
  · calc (1 + x * u * r) * (1 - x * r)
        = (1 - x * r) + (x * u * r) * (1 - x * r) := by rw [add_mul, one_mul]
      _ = 1 - x * r + x * (u * (1 - r * x)) * r := by
          simp only [mul_sub, mul_one, sub_mul, mul_assoc]
      _ = 1 - x * r + x * 1 * r := by rw [hua]
      _ = 1 := by rw [mul_one]; abel

private lemma isUnit_op_iff {R : Type} [Ring R] (a : R) :
    IsUnit (MulOpposite.op a) ↔ IsUnit a := by
  constructor
  · rintro ⟨⟨x, y, hxy, hyx⟩, hx⟩
    change x = MulOpposite.op a at hx
    refine ⟨⟨a, y.unop, ?_, ?_⟩, rfl⟩
    · have := congrArg MulOpposite.unop hyx
      simpa [hx] using this
    · have := congrArg MulOpposite.unop hxy
      simpa [hx] using this
  · rintro ⟨⟨x, y, hxy, hyx⟩, hx⟩
    change x = a at hx
    refine ⟨⟨MulOpposite.op a, MulOpposite.op y, ?_, ?_⟩, rfl⟩
    · rw [← MulOpposite.op_mul, ← hx, hyx, MulOpposite.op_one]
    · rw [← MulOpposite.op_mul, ← hx, hxy, MulOpposite.op_one]

private lemma mem_jacobson_op_iff {R : Type} [Ring R] (x : R) :
    MulOpposite.op x ∈ Ring.jacobson Rᵐᵒᵖ ↔ x ∈ Ring.jacobson R := by
  rw [mem_jacobson_iff_isUnit, mem_jacobson_iff_isUnit]
  constructor
  · intro h r
    have hop : IsUnit (1 - MulOpposite.op r * MulOpposite.op x) := h (MulOpposite.op r)
    have h1 : 1 - MulOpposite.op r * MulOpposite.op x = MulOpposite.op (1 - x * r) := by
      simp [MulOpposite.op_sub, MulOpposite.op_mul]
    rw [h1] at hop
    have hxr : IsUnit (1 - x * r) := (isUnit_op_iff _).mp hop
    exact isUnit_one_sub_mul_comm x r hxr
  · intro h a
    have h1 : 1 - a * MulOpposite.op x = MulOpposite.op (1 - x * a.unop) := by
      simp [MulOpposite.op_sub, MulOpposite.op_mul]
    rw [h1]
    exact (isUnit_op_iff _).mpr (isUnit_one_sub_mul_comm a.unop x (h a.unop))

private noncomputable def quotientJacobsonOpEquiv (R : Type) [Ring R] :
    (Rᵐᵒᵖ ⧸ Ring.jacobson Rᵐᵒᵖ) ≃+* (R ⧸ Ring.jacobson R)ᵐᵒᵖ := by
  let φ : Rᵐᵒᵖ →+* (R ⧸ Ring.jacobson R)ᵐᵒᵖ :=
    { toFun := fun a => MulOpposite.op (Ideal.Quotient.mk (Ring.jacobson R) a.unop)
      map_one' := by simp
      map_mul' := fun a b => by simp [MulOpposite.op_mul]
      map_zero' := by simp
      map_add' := fun a b => by simp [MulOpposite.op_add] }
  have hsurj : Function.Surjective φ := by
    intro y
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective y.unop
    refine ⟨MulOpposite.op r, ?_⟩
    change MulOpposite.op (Ideal.Quotient.mk (Ring.jacobson R) r) = y
    rw [hr, MulOpposite.op_unop]
  have hker : RingHom.ker φ = Ring.jacobson Rᵐᵒᵖ := by
    ext a
    simp only [RingHom.mem_ker]
    change MulOpposite.op (Ideal.Quotient.mk (Ring.jacobson R) a.unop) = 0 ↔
      a ∈ Ring.jacobson Rᵐᵒᵖ
    rw [← MulOpposite.op_zero, MulOpposite.op_inj, Ideal.Quotient.eq_zero_iff_mem]
    have h := mem_jacobson_op_iff a.unop
    simpa [MulOpposite.op_unop] using h.symm
  exact (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)

private lemma isSemisimpleRing_quotient_jacobson_op (R : Type) [Ring R]
    [IsSemisimpleRing (R ⧸ Ring.jacobson R)] :
    IsSemisimpleRing (Rᵐᵒᵖ ⧸ Ring.jacobson Rᵐᵒᵖ) :=
  (quotientJacobsonOpEquiv R).symm.isSemisimpleRing

section SemilocalProjectivity

private abbrev ModJ (R : Type) [Ring R] (X : Type) [AddCommGroup X] [Module Rᵐᵒᵖ X] : Type :=
  X ⧸ (Ring.jacobson Rᵐᵒᵖ • (⊤ : Submodule Rᵐᵒᵖ X))

private lemma smul_mem_jacobson_top {R : Type} [Ring R] {X : Type} [AddCommGroup X]
    [Module Rᵐᵒᵖ X] {a : Rᵐᵒᵖ} (ha : a ∈ Ring.jacobson Rᵐᵒᵖ) (x : X) :
    a • x ∈ Ring.jacobson Rᵐᵒᵖ • (⊤ : Submodule Rᵐᵒᵖ X) :=
  Submodule.smul_mem_smul ha Submodule.mem_top

private def modJModuleQuot (R : Type) [Ring R] (X : Type) [AddCommGroup X] [Module Rᵐᵒᵖ X] :
    Module (Rᵐᵒᵖ ⧸ Ring.jacobson Rᵐᵒᵖ) (ModJ R X) := by
  let Jop := Ring.jacobson Rᵐᵒᵖ
  let S : Submodule Rᵐᵒᵖ X := Jop • (⊤ : Submodule Rᵐᵒᵖ X)
  let smulFun : (Rᵐᵒᵖ ⧸ Jop) → (X ⧸ S) → (X ⧸ S) :=
    Quotient.lift₂ (fun a x => Submodule.Quotient.mk (a • x)) (by
      intro a₁ x₁ a₂ x₂ ha hx
      change Submodule.Quotient.mk (a₁ • x₁) = Submodule.Quotient.mk (a₂ • x₂)
      rw [Submodule.Quotient.eq]
      have ha' : a₁ - a₂ ∈ Jop := by
        have := (Submodule.Quotient.eq Jop).mp (Quotient.sound ha)
        simpa using this
      have hx' : x₁ - x₂ ∈ S := by
        have := (Submodule.Quotient.eq S).mp (Quotient.sound hx)
        simpa using this
      have hdecomp : a₁ • x₁ - a₂ • x₂ = (a₁ - a₂) • x₁ + a₂ • (x₁ - x₂) := by
        rw [sub_smul, smul_sub]; abel
      rw [hdecomp]
      exact S.add_mem (smul_mem_jacobson_top ha' x₁) (S.smul_mem a₂ hx'))
  refine
    { smul := smulFun
      one_smul := fun y => Quotient.inductionOn y fun x => by
        change Submodule.Quotient.mk ((1 : Rᵐᵒᵖ) • x) = Submodule.Quotient.mk x
        rw [one_smul]
      mul_smul := fun q₁ q₂ y => Quotient.inductionOn₃ q₁ q₂ y fun a b x => by
        change Submodule.Quotient.mk ((a * b) • x) = Submodule.Quotient.mk (a • (b • x))
        rw [mul_smul]
      smul_zero := fun q => Quotient.inductionOn q fun a => by
        change Submodule.Quotient.mk (a • (0 : X)) = Submodule.Quotient.mk 0
        rw [smul_zero]
      smul_add := fun q y₁ y₂ => Quotient.inductionOn₃ q y₁ y₂ fun a x₁ x₂ => by
        change Submodule.Quotient.mk (a • (x₁ + x₂)) =
          Submodule.Quotient.mk (a • x₁) + Submodule.Quotient.mk (a • x₂)
        rw [smul_add]; rfl
      add_smul := fun q₁ q₂ y => Quotient.inductionOn₃ q₁ q₂ y fun a b x => by
        change Submodule.Quotient.mk ((a + b) • x) =
          Submodule.Quotient.mk (a • x) + Submodule.Quotient.mk (b • x)
        rw [add_smul]; rfl
      zero_smul := fun y => Quotient.inductionOn y fun x => by
        change Submodule.Quotient.mk ((0 : Rᵐᵒᵖ) • x) = Submodule.Quotient.mk 0
        rw [zero_smul] }

private lemma modJModuleQuot_mk_smul {R : Type} [Ring R] {X : Type} [AddCommGroup X]
    [Module Rᵐᵒᵖ X] (a : Rᵐᵒᵖ) (y : ModJ R X) :
    letI := modJModuleQuot R X
    Ideal.Quotient.mk (Ring.jacobson Rᵐᵒᵖ) a • y = a • y :=
  Quotient.inductionOn y fun _ => rfl

private def toCharModJ {R : Type} [Ring R] {X : Type} [AddCommGroup X] [Module Rᵐᵒᵖ X]
    (f : X →ₗ[Rᵐᵒᵖ] CharDual R (R ⧸ Ring.jacobson R)) :
    CharacterModule (ModJ R X) := by
  let J := Ring.jacobson R
  let Jop := Ring.jacobson Rᵐᵒᵖ
  let S : Submodule Rᵐᵒᵖ X := Jop • (⊤ : Submodule Rᵐᵒᵖ X)
  let g : X →+ AddCircle (1 : ℚ) :=
    { toFun := fun x => (f x).toChar (Ideal.Quotient.mk J 1)
      map_zero' := by simp
      map_add' := fun x₁ x₂ => by simp }
  refine QuotientAddGroup.lift S.toAddSubgroup g ?_
  intro x hx
  change (f x).toChar (Ideal.Quotient.mk J 1) = 0
  refine Submodule.smul_induction_on hx ?_ ?_
  · intro a ha y _
    have hsmul : (f (a • y)).toChar (Ideal.Quotient.mk J 1) =
        (f y).toChar (a.unop • Ideal.Quotient.mk J 1) := by
      rw [LinearMap.map_smul]; rfl
    rw [hsmul]
    have hmem : a.unop ∈ J := by
      have h := mem_jacobson_op_iff a.unop
      rw [MulOpposite.op_unop] at h
      exact h.mp ha
    have h0 : a.unop • Ideal.Quotient.mk J (1 : R) = 0 := by
      change Ideal.Quotient.mk J (a.unop * 1) = 0
      rw [mul_one, Ideal.Quotient.eq_zero_iff_mem]
      exact hmem
    rw [h0, map_zero]
  · intro y₁ y₂ hy₁ hy₂
    rw [map_add, CharDual.add_apply, hy₁, hy₂, add_zero]

private def ofCharModJ {R : Type} [Ring R] {X : Type} [AddCommGroup X] [Module Rᵐᵒᵖ X]
    (χ : CharacterModule (ModJ R X)) :
    X →ₗ[Rᵐᵒᵖ] CharDual R (R ⧸ Ring.jacobson R) where
  toFun x :=
    let J := Ring.jacobson R
    let g : R →+ AddCircle (1 : ℚ) :=
      { toFun := fun r => χ (Submodule.Quotient.mk (MulOpposite.op r • x))
        map_zero' := by simp
        map_add' := fun r₁ r₂ => by
          rw [MulOpposite.op_add, add_smul, Submodule.Quotient.mk_add, map_add] }
    ⟨QuotientAddGroup.lift J.toAddSubgroup g (by
      intro r hr
      change χ (Submodule.Quotient.mk (MulOpposite.op r • x)) = 0
      have hmem : MulOpposite.op r • x ∈ Ring.jacobson Rᵐᵒᵖ • (⊤ : Submodule Rᵐᵒᵖ X) :=
        smul_mem_jacobson_top ((mem_jacobson_op_iff r).mpr hr) x
      have h0 : (Submodule.Quotient.mk (MulOpposite.op r • x) : ModJ R X) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr hmem
      rw [h0, map_zero])⟩
  map_add' x₁ x₂ := CharDual.ext fun q => Quotient.inductionOn q fun r => by
    change χ (Submodule.Quotient.mk (MulOpposite.op r • (x₁ + x₂))) =
      χ (Submodule.Quotient.mk (MulOpposite.op r • x₁)) +
      χ (Submodule.Quotient.mk (MulOpposite.op r • x₂))
    rw [smul_add, Submodule.Quotient.mk_add, map_add]
  map_smul' a x := CharDual.ext fun q => Quotient.inductionOn q fun r => by
    change χ (Submodule.Quotient.mk (MulOpposite.op r • (a • x))) =
      χ (Submodule.Quotient.mk (MulOpposite.op (a.unop * r) • x))
    rw [MulOpposite.op_mul, MulOpposite.op_unop, mul_smul]

private lemma toCharModJ_ofCharModJ {R : Type} [Ring R] {X : Type} [AddCommGroup X]
    [Module Rᵐᵒᵖ X] (χ : CharacterModule (ModJ R X)) (y : ModJ R X) :
    toCharModJ (ofCharModJ χ) y = χ y :=
  Quotient.inductionOn y fun x => by
    change χ (Submodule.Quotient.mk (MulOpposite.op (1 : R) • x)) = χ (Submodule.Quotient.mk x)
    simp

private def mapModJ {R : Type} [Ring R] {L F : Type} [AddCommGroup L] [Module Rᵐᵒᵖ L]
    [AddCommGroup F] [Module Rᵐᵒᵖ F] (ι : L →ₗ[Rᵐᵒᵖ] F) :
    letI := modJModuleQuot R L
    letI := modJModuleQuot R F
    ModJ R L →ₗ[Rᵐᵒᵖ ⧸ Ring.jacobson Rᵐᵒᵖ] ModJ R F := by
  letI := modJModuleQuot R L
  letI := modJModuleQuot R F
  let S_L : Submodule Rᵐᵒᵖ L := Ring.jacobson Rᵐᵒᵖ • ⊤
  let S_F : Submodule Rᵐᵒᵖ F := Ring.jacobson Rᵐᵒᵖ • ⊤
  let base : ModJ R L →ₗ[Rᵐᵒᵖ] ModJ R F :=
    Submodule.mapQ S_L S_F ι (by
      intro x hx
      refine Submodule.smul_induction_on hx ?_ ?_
      · intro a ha y _
        change ι (a • y) ∈ S_F
        rw [LinearMap.map_smul]
        exact smul_mem_jacobson_top ha (ι y)
      · intro y₁ y₂ hy₁ hy₂
        exact (Submodule.comap ι S_F).add_mem hy₁ hy₂)
  exact
    { toFun := base
      map_add' := base.map_add
      map_smul' := fun q y => Quotient.inductionOn q fun a => by
        change base (Ideal.Quotient.mk (Ring.jacobson Rᵐᵒᵖ) a • y) =
          Ideal.Quotient.mk (Ring.jacobson Rᵐᵒᵖ) a • base y
        rw [modJModuleQuot_mk_smul, modJModuleQuot_mk_smul, base.map_smul] }

private lemma mapModJ_mk {R : Type} [Ring R] {L F : Type} [AddCommGroup L] [Module Rᵐᵒᵖ L]
    [AddCommGroup F] [Module Rᵐᵒᵖ F] (ι : L →ₗ[Rᵐᵒᵖ] F) (x : L) :
    mapModJ ι (Submodule.Quotient.mk x) = Submodule.Quotient.mk (ι x) := rfl

private lemma toCharModJ_comp {R : Type} [Ring R] {L F : Type} [AddCommGroup L] [Module Rᵐᵒᵖ L]
    [AddCommGroup F] [Module Rᵐᵒᵖ F] (ι : L →ₗ[Rᵐᵒᵖ] F)
    (g : F →ₗ[Rᵐᵒᵖ] CharDual R (R ⧸ Ring.jacobson R)) (y : ModJ R L) :
    toCharModJ (g.comp ι) y = toCharModJ g (mapModJ ι y) :=
  Quotient.inductionOn y fun _ => rfl

private lemma oransky_injective_of_surjective {A L : Type} [Ring A] [AddCommGroup L]
    [Module A L] [IsNoetherian A L] (g : L →ₗ[A] L) (hg : Function.Surjective g) :
    Function.Injective g := by
  have hwf : WellFoundedGT (Submodule A L) := (isNoetherian_iff' (R := A) (M := L)).mp inferInstance
  let seq : ℕ → Submodule A L := fun k => LinearMap.ker (g ^ k)
  have hmono : Monotone seq := by
    intro i j hij
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
    intro x hx
    change (g ^ (i + d)) x = 0
    rw [add_comm, pow_add, Module.End.mul_apply, hx, map_zero]
  obtain ⟨N, hN⟩ := WellFoundedGT.monotone_chain_condition ⟨seq, hmono⟩
  have hker_eq : LinearMap.ker (g ^ (N + 1)) = LinearMap.ker (g ^ N) :=
    (hN (N + 1) (Nat.le_succ N)).symm
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  have hpow_surj : Function.Surjective (g ^ N) := by
    have : ∀ k : ℕ, Function.Surjective (g ^ k) := by
      intro k
      induction k with
      | zero => exact Function.surjective_id
      | succ k ih =>
        rw [pow_succ']
        exact hg.comp ih
    exact this N
  obtain ⟨y, hy⟩ := hpow_surj x
  have hy_mem : y ∈ LinearMap.ker (g ^ (N + 1)) := by
    change (g ^ (N + 1)) y = 0
    rw [pow_succ', Module.End.mul_apply, hy]
    exact hx
  rw [hker_eq] at hy_mem
  rw [← hy]
  exact hy_mem

private lemma projective_of_ext1_charDual_jacobson {R : Type} [Ring R]
    [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ]
    [IsSemisimpleRing (R ⧸ Ring.jacobson R)]
    (M : ModuleCat.{0} Rᵐᵒᵖ) [Module.Finite Rᵐᵒᵖ M]
    (hExt1 : letI : HasExt.{0} (ModuleCat.{0} Rᵐᵒᵖ) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} Rᵐᵒᵖ)
      Subsingleton (Ext.{0} M (CharDual.obj (ModuleCat.of R (R ⧸ Ring.jacobson R))) 1)) :
    CategoryTheory.Projective M := by
  let _ : HasExt.{0} (ModuleCat.{0} Rᵐᵒᵖ) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} Rᵐᵒᵖ)
  let Y : ModuleCat.{0} Rᵐᵒᵖ := CharDual.obj (ModuleCat.of R (R ⧸ Ring.jacobson R))
  obtain ⟨m, f, hf⟩ := Module.Finite.exists_fin' Rᵐᵒᵖ M
  let L := LinearMap.ker f
  let F := Fin m → Rᵐᵒᵖ
  let ι : L →ₗ[Rᵐᵒᵖ] F := L.subtype
  let S := f.shortComplexKer
  have hS : S.ShortExact := LinearMap.shortExact_shortComplexKer hf
  have hsurj_hom : ∀ φ : L →ₗ[Rᵐᵒᵖ] CharDual R (R ⧸ Ring.jacobson R),
      ∃ ψ : F →ₗ[Rᵐᵒᵖ] CharDual R (R ⧸ Ring.jacobson R), ψ.comp ι = φ := by
    intro φ
    let φM : S.X₁ ⟶ Y := ModuleCat.ofHom φ
    let x₁ : Ext.{0} S.X₁ Y 0 := Ext.mk₀ φM
    have hx₁ : hS.extClass.comp x₁ (add_zero 1) = 0 := Subsingleton.elim _ 0
    obtain ⟨x₂, hx₂⟩ := Ext.contravariant_sequence_exact₁ hS Y x₁ (add_zero 1) hx₁
    let ψM : S.X₂ ⟶ Y := Ext.homEquiv₀ x₂
    refine ⟨ψM.hom, ?_⟩
    have hcomp : S.f ≫ ψM = φM := by
      apply Ext.homEquiv₀.symm.injective
      have h1 : Ext.homEquiv₀.symm (S.f ≫ ψM) =
          (Ext.mk₀ S.f).comp (Ext.mk₀ ψM) (zero_add 0) := by
        rw [Ext.mk₀_comp_mk₀]; rfl
      rw [h1, Ext.mk₀_homEquiv₀_apply, hx₂]
      rfl
    exact ModuleCat.hom_ext_iff.mp hcomp
  let _ : Module (Rᵐᵒᵖ ⧸ Ring.jacobson Rᵐᵒᵖ) (ModJ R L) := modJModuleQuot R L
  let _ : Module (Rᵐᵒᵖ ⧸ Ring.jacobson Rᵐᵒᵖ) (ModJ R F) := modJModuleQuot R F
  have hbar_inj : Function.Injective (mapModJ ι) := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    by_contra hyne
    obtain ⟨χ, hχ⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero hyne
    obtain ⟨ψ, hψ⟩ := hsurj_hom (ofCharModJ χ)
    have h0 : χ y = 0 := by
      calc χ y = toCharModJ (ofCharModJ χ) y := (toCharModJ_ofCharModJ χ y).symm
        _ = toCharModJ (ψ.comp ι) y := by rw [hψ]
        _ = toCharModJ ψ (mapModJ ι y) := toCharModJ_comp ι ψ y
        _ = toCharModJ ψ 0 := by rw [hy]
        _ = 0 := map_zero _
    exact hχ h0
  have : IsSemisimpleRing (Rᵐᵒᵖ ⧸ Ring.jacobson Rᵐᵒᵖ) := isSemisimpleRing_quotient_jacobson_op R
  have : IsSemisimpleModule (Rᵐᵒᵖ ⧸ Ring.jacobson Rᵐᵒᵖ) (ModJ R F) := inferInstance
  obtain ⟨C, hC⟩ := exists_isCompl (LinearMap.range (mapModJ ι))
  let rbar : ModJ R F →ₗ[Rᵐᵒᵖ ⧸ Ring.jacobson Rᵐᵒᵖ] ModJ R L :=
    LinearMap.linearProjOfIsCompl C (mapModJ ι) hbar_inj hC
  have hrbar_left : ∀ y : ModJ R L, rbar (mapModJ ι y) = y :=
    LinearMap.linearProjOfIsCompl_apply_left C (mapModJ ι) hbar_inj hC
  have hpick : ∀ j : Fin m, ∃ l : L,
      (Submodule.Quotient.mk l : ModJ R L) = rbar (Submodule.Quotient.mk (Pi.single j (1 : Rᵐᵒᵖ))) := by
    intro j
    exact Submodule.Quotient.mk_surjective _ _
  choose lvec hlvec using hpick
  let s : F →ₗ[Rᵐᵒᵖ] L :=
    { toFun := fun v => ∑ j : Fin m, v j • lvec j
      map_add' := fun v w => by
        change (∑ j : Fin m, (v j + w j) • lvec j) =
          (∑ j : Fin m, v j • lvec j) + (∑ j : Fin m, w j • lvec j)
        simp only [add_smul, Finset.sum_add_distrib]
      map_smul' := fun a v => by
        simp only [RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        change (a * v j) • lvec j = a • (v j • lvec j)
        rw [mul_smul] }
  let qL : L →ₗ[Rᵐᵒᵖ] ModJ R L := (Ring.jacobson Rᵐᵒᵖ • (⊤ : Submodule Rᵐᵒᵖ L)).mkQ
  let qF : F →ₗ[Rᵐᵒᵖ] ModJ R F := (Ring.jacobson Rᵐᵒᵖ • (⊤ : Submodule Rᵐᵒᵖ F)).mkQ
  have hs_mod : ∀ v : F, qL (s v) = rbar (qF v) := by
    intro v
    have hv : v = ∑ j : Fin m, v j • Pi.single j (1 : Rᵐᵒᵖ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    have hsmul_rbar : ∀ (a : Rᵐᵒᵖ) (z : ModJ R F), rbar (a • z) = a • rbar z := by
      intro a z
      rw [← modJModuleQuot_mk_smul a z, rbar.map_smul, modJModuleQuot_mk_smul]
    calc qL (s v)
        = ∑ j : Fin m, v j • qL (lvec j) := by
            change qL (∑ j : Fin m, v j • lvec j) = _
            rw [map_sum]
            refine Finset.sum_congr rfl fun j _ => qL.map_smul (v j) (lvec j)
      _ = ∑ j : Fin m, v j • rbar (qF (Pi.single j (1 : Rᵐᵒᵖ))) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [show qL (lvec j) = rbar (qF (Pi.single j (1 : Rᵐᵒᵖ))) from hlvec j]
      _ = ∑ j : Fin m, rbar (v j • qF (Pi.single j (1 : Rᵐᵒᵖ))) := by
            refine Finset.sum_congr rfl fun j _ => (hsmul_rbar _ _).symm
      _ = rbar (∑ j : Fin m, qF (v j • Pi.single j (1 : Rᵐᵒᵖ))) := by
            rw [map_sum]
            refine Finset.sum_congr rfl fun j _ => congrArg rbar (qF.map_smul _ _).symm
      _ = rbar (qF v) := by
            congr 1
            rw [← map_sum, ← hv]
  let g : L →ₗ[Rᵐᵒᵖ] L := s.comp ι
  have hg_mod : ∀ x : L, x - g x ∈ Ring.jacobson Rᵐᵒᵖ • (⊤ : Submodule Rᵐᵒᵖ L) := by
    intro x
    rw [← Submodule.Quotient.eq]
    change qL x = qL (s (ι x))
    rw [hs_mod (ι x)]
    exact (hrbar_left (qL x)).symm
  have hg_surj : Function.Surjective g := by
    rw [← LinearMap.range_eq_top]
    let Q := L ⧸ LinearMap.range g
    have hQfg : (⊤ : Submodule Rᵐᵒᵖ Q).FG := Module.Finite.fg_top
    have hQle : (⊤ : Submodule Rᵐᵒᵖ Q) ≤ Ring.jacobson Rᵐᵒᵖ • (⊤ : Submodule Rᵐᵒᵖ Q) := by
      intro q _
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      have hmem : x - g x ∈ Ring.jacobson Rᵐᵒᵖ • (⊤ : Submodule Rᵐᵒᵖ L) := hg_mod x
      have hmap : Submodule.map (LinearMap.range g).mkQ (Ring.jacobson Rᵐᵒᵖ • (⊤ : Submodule Rᵐᵒᵖ L)) ≤
          Ring.jacobson Rᵐᵒᵖ • (⊤ : Submodule Rᵐᵒᵖ Q) := by
        rintro _ ⟨y, hy, rfl⟩
        refine Submodule.smul_induction_on hy ?_ ?_
        · intro a ha z _
          rw [map_smul]
          exact Submodule.smul_mem_smul ha Submodule.mem_top
        · intro z₁ z₂ hz₁ hz₂
          rw [map_add]
          exact Submodule.add_mem _ hz₁ hz₂
      have hsub_eq : (LinearMap.range g).mkQ (x - g x) = (LinearMap.range g).mkQ x := by
        rw [map_sub]
        have hg0 : (LinearMap.range g).mkQ (g x) = 0 :=
          (Submodule.Quotient.mk_eq_zero (LinearMap.range g)).mpr (LinearMap.mem_range_self g x)
        rw [hg0, sub_zero]
      change (LinearMap.range g).mkQ x ∈ Ring.jacobson Rᵐᵒᵖ • (⊤ : Submodule Rᵐᵒᵖ Q)
      rw [← hsub_eq]
      exact hmap ⟨x - g x, hmem, rfl⟩
    have hQbot : (⊤ : Submodule Rᵐᵒᵖ Q) = ⊥ := hQfg.eq_bot_of_le_jacobson_smul hQle
    ext x
    simp only [Submodule.mem_top, iff_true]
    have h0 : (LinearMap.range g).mkQ x = 0 := by
      have : (LinearMap.range g).mkQ x ∈ (⊥ : Submodule Rᵐᵒᵖ Q) := by
        rw [← hQbot]; trivial
      exact this
    exact (Submodule.Quotient.mk_eq_zero _).mp h0
  have hg_inj : Function.Injective g := oransky_injective_of_surjective g hg_surj
  let e : L ≃ₗ[Rᵐᵒᵖ] L := LinearEquiv.ofBijective g ⟨hg_inj, hg_surj⟩
  let ret : F →ₗ[Rᵐᵒᵖ] L := e.symm.toLinearMap.comp s
  have hret : ∀ x : L, ret (ι x) = x := by
    intro x
    change e.symm (g x) = x
    exact e.symm_apply_apply x
  let p : F →ₗ[Rᵐᵒᵖ] F := LinearMap.id - ι.comp ret
  have hp_ker : L ≤ LinearMap.ker p := by
    intro v hv
    change v - ι (ret v) = 0
    have h1 : ret v = ⟨v, hv⟩ := hret ⟨v, hv⟩
    rw [h1]
    exact sub_self v
  let σ : M →ₗ[Rᵐᵒᵖ] F :=
    (L.liftQ p hp_ker).comp (LinearMap.quotKerEquivOfSurjective f hf).symm.toLinearMap
  have hsec : f.comp σ = LinearMap.id := by
    ext y
    obtain ⟨v, rfl⟩ := hf y
    have h1 : (LinearMap.quotKerEquivOfSurjective f hf).symm (f v) = Submodule.Quotient.mk v := by
      apply (LinearMap.quotKerEquivOfSurjective f hf).injective
      simp [LinearMap.quotKerEquivOfSurjective]
    change f (L.liftQ p hp_ker ((LinearMap.quotKerEquivOfSurjective f hf).symm (f v))) = f v
    rw [h1, Submodule.liftQ_apply]
    change f (v - (ret v).1) = f v
    rw [map_sub, (ret v).2, sub_zero]
  have hModProj : Module.Projective Rᵐᵒᵖ M := Module.Projective.of_split σ f hsec
  exact ModuleCat.projective_of_categoryTheory_projective M

private lemma hasProjectiveDimensionLE_of_ext_charDual_jacobson {R : Type} [Ring R]
    [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ]
    [IsSemisimpleRing (R ⧸ Ring.jacobson R)]
    (n : ℕ) (M : ModuleCat.{0} Rᵐᵒᵖ) [Module.Finite Rᵐᵒᵖ M]
    (hExt : ∀ k : ℕ, n < k →
      letI : HasExt.{0} (ModuleCat.{0} Rᵐᵒᵖ) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} Rᵐᵒᵖ)
      Subsingleton (Ext.{0} M (CharDual.obj (ModuleCat.of R (R ⧸ Ring.jacobson R))) k)) :
    HasProjectiveDimensionLE M n := by
  induction n generalizing M with
  | zero =>
    have hP : CategoryTheory.Projective M :=
      projective_of_ext1_charDual_jacobson M (hExt 1 Nat.zero_lt_one)
    exact (projective_iff_hasProjectiveDimensionLE_zero M).mp hP
  | succ n ih =>
    let _ : HasExt.{0} (ModuleCat.{0} Rᵐᵒᵖ) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} Rᵐᵒᵖ)
    obtain ⟨m, f, hf⟩ := Module.Finite.exists_fin' Rᵐᵒᵖ M
    let S := f.shortComplexKer
    have hS : S.ShortExact := LinearMap.shortExact_shortComplexKer hf
    have hKfin : Module.Finite Rᵐᵒᵖ S.X₁ := inferInstance
    have hP2 : CategoryTheory.Projective S.X₂ := ModuleCat.projective_of_categoryTheory_projective S.X₂
    have hKExt : ∀ k : ℕ, n < k →
        Subsingleton (Ext.{0} S.X₁ (CharDual.obj (ModuleCat.of R (R ⧸ Ring.jacobson R))) k) := by
      intro k hk
      cases k with
      | zero => omega
      | succ k₀ =>
        refine subsingleton_of_forall_eq 0 fun x => ?_
        have hsub3 : Subsingleton
            (Ext.{0} S.X₃ (CharDual.obj (ModuleCat.of R (R ⧸ Ring.jacobson R))) (k₀ + 2)) :=
          hExt (k₀ + 2) (Nat.succ_lt_succ hk)
        obtain ⟨x₂, hx₂⟩ := Ext.contravariant_sequence_exact₁ hS
          (CharDual.obj (ModuleCat.of R (R ⧸ Ring.jacobson R))) x (add_comm 1 (k₀ + 1))
          (Subsingleton.elim _ _)
        have hx₂0 : x₂ = 0 := Ext.eq_zero_of_projective x₂
        rw [← hx₂, hx₂0, Ext.comp_zero]
    have hKpd : HasProjectiveDimensionLE S.X₁ n := ih S.X₁ hKExt
    exact (hS.hasProjectiveDimensionLT_X₃_iff n hP2).mpr hKpd

end SemilocalProjectivity

private theorem semilocalPd (B : Type) [Ring B] [IsNoetherianRing B] [IsNoetherianRing Bᵐᵒᵖ]
    (n : ℕ) [IsSemisimpleRing (B ⧸ Ring.jacobson B)]
    (h : projDim B (ModuleCat.of B (B ⧸ Ring.jacobson B)) ≤ (n : ℕ∞))
    (K : Submodule Bᵐᵒᵖ Bᵐᵒᵖ) :
    projDim Bᵐᵒᵖ (ModuleCat.of Bᵐᵒᵖ (Bᵐᵒᵖ ⧸ K)) ≤ (n : ℕ∞) := by
  let F := ModuleCat.of B (B ⧸ Ring.jacobson B)
  letI : HasProjectiveDimensionLE F n := (projDim_le_iff F n).mp h
  letI : HasInjectiveDimensionLE (CharDual.obj F) n :=
    CharDual.hasInjectiveDimensionLE_of_hasProjectiveDimensionLE F n
  apply (projDim_le_iff _ n).mpr
  refine hasProjectiveDimensionLE_of_ext_charDual_jacobson n _ (fun k hk => ?_)
  let _ : HasExt.{0} (ModuleCat.{0} Bᵐᵒᵖ) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} Bᵐᵒᵖ)
  exact HasInjectiveDimensionLT.subsingleton (CharDual.obj F) (n + 1) k hk _

theorem h3 : OMA.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1.H3 := by
  intro B _ _ _ n hsemi h K
  exact semilocalPd B n h K

end OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3

theorem result : OMA.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1.H3 :=
  OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3.h3

end Child2

namespace Child3

-- Credit: @bigdegenenergy

namespace OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4

open OMA.S_mo_289562

/-!
The top homogeneous components of a submodule form its associated graded submodule
inside a weighted finite free module. Lifting homogeneous generators gives a strict
filtered presentation and identifies the associated graded kernel. A graded splitting
at the projective syzygy gives an idempotent on the presenting free module. The
filtered presentation restricts to an isomorphism on the range of that idempotent.
-/

section OppositeGrading

variable {R : Type} [Ring R] (A : ℕ → AddSubgroup R) [GradedRing A]

private def oppositeGrade (i : ℕ) : AddSubgroup Rᵐᵒᵖ :=
  (A i).comap (MulOpposite.opAddEquiv : R ≃+ Rᵐᵒᵖ).symm.toAddMonoidHom

private def oppositeGradeEquiv (i : ℕ) : A i ≃+ oppositeGrade A i where
  toFun x := ⟨MulOpposite.op x.1, x.2⟩
  invFun x := ⟨x.1.unop, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

private instance gradedRingOppositeGrade : GradedRing (oppositeGrade A) where
  one_mem := show (1 : R) ∈ A 0 from SetLike.GradedOne.one_mem
  mul_mem {i j} {x y} hx hy := by
    change y.unop * x.unop ∈ A (i + j)
    rw [Nat.add_comm i j]
    exact SetLike.GradedMul.mul_mem (show y.unop ∈ A j from hy) (show x.unop ∈ A i from hx)
  toDecomposition := by
    let e := DirectSum.congrAddEquiv (oppositeGradeEquiv A)
    let f := e.toAddMonoidHom.comp ((DirectSum.decomposeAddEquiv A).toAddMonoidHom.comp
      (MulOpposite.opAddEquiv : R ≃+ Rᵐᵒᵖ).symm.toAddMonoidHom)
    have he : (DirectSum.coeAddMonoidHom (oppositeGrade A)).comp e.toAddMonoidHom =
        (MulOpposite.opAddEquiv : R ≃+ Rᵐᵒᵖ).toAddMonoidHom.comp (DirectSum.coeAddMonoidHom A) := by
      apply DirectSum.addHom_ext
      intro i a
      simp only [AddMonoidHom.comp_apply]
      change DirectSum.coeAddMonoidHom (oppositeGrade A)
          (DirectSum.map (fun j => (oppositeGradeEquiv A j).toAddMonoidHom) (DirectSum.of (fun j => ↥(A j)) i a)) = _
      rw [DirectSum.map_of, DirectSum.coeAddMonoidHom_of, DirectSum.coeAddMonoidHom_of]
      rfl
    have hreal : ∀ x : Rᵐᵒᵖ, DirectSum.coeAddMonoidHom (oppositeGrade A) (f x) = x := by
      intro x
      change ((DirectSum.coeAddMonoidHom (oppositeGrade A)).comp e.toAddMonoidHom)
          (DirectSum.decompose A x.unop) = x
      rw [he]
      exact congrArg MulOpposite.op ((DirectSum.decompose A).left_inv x.unop)
    refine DirectSum.Decomposition.ofAddHom (oppositeGrade A) f (AddMonoidHom.ext hreal) ?_
    apply AddMonoidHom.ext
    intro x
    have hf : Function.Surjective f :=
      (e.surjective.comp (DirectSum.decompose A).surjective).comp MulOpposite.opEquiv.symm.surjective
    obtain ⟨t, rfl⟩ := hf x
    change f (DirectSum.coeAddMonoidHom (oppositeGrade A) (f t)) = f t
    rw [hreal]

@[simp]
private lemma proj_oppositeGrade (q : ℕ) (x : R) :
    GradedRing.proj (oppositeGrade A) q (MulOpposite.op x) =
      MulOpposite.op (GradedRing.proj A q x) := by
  refine DirectSum.Decomposition.inductionOn A ?_ ?_ ?_ x
  · simp
  · intro j a
    have ha : MulOpposite.op (a : R) ∈ oppositeGrade A j := a.2
    simp only [GradedRing.proj_apply]
    by_cases h : j = q
    · subst j
      rw [DirectSum.decompose_of_mem_same _ ha, DirectSum.decompose_of_mem_same A a.2]
    · rw [DirectSum.decompose_of_mem_ne _ ha h, DirectSum.decompose_of_mem_ne A a.2 h]
      rfl
  · intro a b ha hb
    rw [MulOpposite.op_add, map_add, ha, hb, map_add, MulOpposite.op_add]

end OppositeGrading

namespace DegreeFiltration

open DirectSum

variable {R : Type} [Ring R] (A : ℕ → AddSubgroup R) [GradedRing A]
variable {m : ℕ} (w : Fin m → ℕ)

abbrev Free (R : Type) (m : ℕ) := Fin m → R

def piece (q : ℕ) : Free R m →+ Free R m where
  toFun x i := if w i ≤ q then GradedRing.proj A (q - w i) (x i) else 0
  map_zero' := by ext i; split_ifs <;> simp
  map_add' x y := by ext i; by_cases h : w i ≤ q <;> simp [h]

def Below (q : ℕ) (x : Free R m) : Prop :=
  ∀ n ≥ q, piece A w n x = 0

def Pure (q : ℕ) (x : Free R m) : Prop :=
  piece A w q x = x

lemma proj_proj (j k : ℕ) (x : R) :
    GradedRing.proj A j (GradedRing.proj A k x) =
      if j = k then GradedRing.proj A k x else 0 := by
  have hmem : GradedRing.proj A k x ∈ A k := (decompose A x k).2
  by_cases h : j = k
  · subst j
    rw [if_pos rfl, GradedRing.proj_apply, decompose_of_mem_same A hmem]
  · rw [if_neg h, GradedRing.proj_apply, decompose_of_mem_ne A hmem (Ne.symm h)]

lemma piece_piece (q r : ℕ) (x : Free R m) :
    piece A w q (piece A w r x) = if q = r then piece A w r x else 0 := by
  ext i
  have eqn (n : ℕ) (v : Free R m) : piece A w n v i =
      if w i ≤ n then GradedRing.proj A (n - w i) (v i) else 0 := rfl
  rw [eqn q, eqn r]
  by_cases h : q = r
  · subst q
    simp only [if_true, eqn r]
    by_cases hr : w i ≤ r
    · simp only [if_pos hr, proj_proj, if_true]
    · simp [hr]
  · rw [if_neg h]
    change _ = (0 : R)
    by_cases hq : w i ≤ q <;> by_cases hr : w i ≤ r
    · simp only [if_pos hq, if_pos hr, proj_proj]
      exact if_neg (by omega)
    · simp [hq, hr]
    · simp [hq]
    · simp [hq]

lemma piece_smul (a : R) {s : ℕ} (ha : a ∈ A s) (q : ℕ) (x : Free R m) :
    piece A w q (a • x) = if s ≤ q then a • piece A w (q - s) x else 0 := by
  ext i
  by_cases hq : w i ≤ q
  · by_cases hs : s ≤ q
    · by_cases ht : w i ≤ q - s
      · have heq : q - w i - s = q - s - w i := by omega
        have hsq : s ≤ q - w i := by omega
        simp only [piece, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hq, if_pos, hs, ht,
          Pi.smul_apply, smul_eq_mul, GradedRing.proj_apply]
        rw [coe_decompose_mul_of_left_mem_of_le A ha hsq, heq]
      · have hsq : ¬ s ≤ q - w i := by omega
        simp only [piece, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hq, if_pos, hs, ht, if_false,
          Pi.smul_apply, smul_eq_mul, mul_zero, GradedRing.proj_apply]
        exact coe_decompose_mul_of_left_mem_of_not_le A ha hsq
    · have hsq : ¬ s ≤ q - w i := by omega
      simp only [piece, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hq, if_pos, hs, if_false,
        Pi.smul_apply, smul_eq_mul, Pi.zero_apply, GradedRing.proj_apply]
      exact coe_decompose_mul_of_left_mem_of_not_le A ha hsq
  · by_cases hs : s ≤ q
    · have ht : ¬ w i ≤ q - s := by omega
      simp [piece, hq, hs, ht]
    · simp [piece, hq, hs]

def initial (K : Submodule R (Free R m)) : Submodule R (Free R m) where
  carrier := {x | ∀ q, ∃ y ∈ K, Below A w (q + 1) y ∧ piece A w q y = piece A w q x}
  zero_mem' := fun q => ⟨0, K.zero_mem, fun _ _ => map_zero _, rfl⟩
  add_mem' := by
    intro x x' hx hx' q
    obtain ⟨y, hy, hby, hpy⟩ := hx q
    obtain ⟨y', hy', hby', hpy'⟩ := hx' q
    refine ⟨y + y', K.add_mem hy hy', ?_, ?_⟩
    · intro n hn
      rw [map_add, hby n hn, hby' n hn, add_zero]
    · rw [map_add, map_add, hpy, hpy']
  smul_mem' := by
    intro a x hx
    refine DirectSum.Decomposition.inductionOn A ?_ ?_ ?_ a
    · intro q
      exact ⟨0, K.zero_mem, fun _ _ => map_zero _, by simp⟩
    · intro s a q
      by_cases hsq : s ≤ q
      · obtain ⟨y, hy, hby, hpy⟩ := hx (q - s)
        refine ⟨(a : R) • y, K.smul_mem _ hy, ?_, ?_⟩
        · intro n hn
          rw [piece_smul A w a a.2, if_pos (by omega : s ≤ n),
            hby (n - s) (by omega), smul_zero]
        · rw [piece_smul A w a a.2, piece_smul A w a a.2, if_pos hsq, hpy, if_pos hsq]
      · refine ⟨0, K.zero_mem, (fun _ _ => map_zero _), ?_⟩
        rw [map_zero, piece_smul A w a a.2, if_neg hsq]
    · intro a b ha hb q
      obtain ⟨y, hy, hby, hpy⟩ := ha q
      obtain ⟨z, hz, hbz, hpz⟩ := hb q
      refine ⟨y + z, K.add_mem hy hz, ?_, ?_⟩
      · intro n hn
        rw [map_add, hby n hn, hbz n hn, add_zero]
      · rw [add_smul, map_add, map_add, hpy, hpz]

lemma piece_mem_initial {K : Submodule R (Free R m)} {x : Free R m}
    (hx : x ∈ initial A w K) (q : ℕ) : piece A w q x ∈ initial A w K := by
  intro r
  rw [piece_piece]
  split_ifs with h
  · subst r; exact hx q
  · exact ⟨0, K.zero_mem, fun _ _ => map_zero _, map_zero _⟩

lemma below_exists (x : Free R m) : ∃ q, Below A w q x := by
  classical
  have h (i : Fin m) : ∃ q : ℕ, ∀ d ≥ q, decompose A (x i) d = 0 := by
    refine ⟨((decompose A (x i)).support.sup id) + 1, ?_⟩
    intro d hd
    rw [← DFinsupp.notMem_support_iff]
    intro hm
    have hle := Finset.le_sup (f := id) hm
    change d ≤ _ at hle
    omega
  choose N hN using h
  refine ⟨(Finset.univ.sup fun i => N i + w i), ?_⟩
  intro q hq
  ext i
  have hi : N i + w i ≤ q := (Finset.le_sup (f := fun i => N i + w i) (Finset.mem_univ i)).trans hq
  change (if w i ≤ q then GradedRing.proj A (q - w i) (x i) else 0) = 0
  rw [if_pos (by omega), GradedRing.proj_apply, hN i _ (by omega)]
  rfl


lemma sum_pieces {q : ℕ} {x : Free R m} (hx : Below A w q x) :
    (∑ j ∈ Finset.range q, piece A w j x) = x := by
  classical
  ext i
  let e : ℕ ↪ ℕ := ⟨fun j => j + w i, fun _ _ h => Nat.add_right_cancel h⟩
  let T := (decompose A (x i)).support.map e
  have hT : T ⊆ Finset.range q := by
    intro j hj
    obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hj
    apply Finset.mem_range.mpr
    by_contra h
    have hle : q ≤ k + w i := Nat.le_of_not_gt h
    have hp := congrFun (hx (k + w i) hle) i
    change (if w i ≤ k + w i then GradedRing.proj A (k + w i - w i) (x i) else 0) = 0 at hp
    rw [if_pos (by omega), Nat.add_sub_cancel, GradedRing.proj_apply] at hp
    exact DFinsupp.mem_support_iff.mp hk (Subtype.ext hp)
  rw [Finset.sum_apply, ← Finset.sum_subset hT]
  · rw [Finset.sum_map]
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (DirectSum.sum_support_decompose A (x i))
    change (if w i ≤ j + w i then GradedRing.proj A (j + w i - w i) (x i) else 0) = _
    rw [if_pos (by omega), Nat.add_sub_cancel, GradedRing.proj_apply]
  · intro j _ hj
    change (if w i ≤ j then GradedRing.proj A (j - w i) (x i) else 0) = 0
    by_cases hi : w i ≤ j
    · rw [if_pos hi, GradedRing.proj_apply]
      have hn : j - w i ∉ (decompose A (x i)).support := by
        intro h
        exact hj (Finset.mem_map.mpr ⟨j - w i, h, by change j - w i + w i = j; omega⟩)
      rw [DFinsupp.notMem_support_iff.mp hn]
      rfl
    · rw [if_neg hi]

lemma initial_generated_by_pure (K : Submodule R (Free R m)) :
    Submodule.span R {x | x ∈ initial A w K ∧ ∃ q, Pure A w q x} = initial A w K := by
  refine le_antisymm (Submodule.span_le.mpr fun _ h => h.1) ?_
  intro x hx
  obtain ⟨q, hq⟩ := below_exists A w x
  rw [← sum_pieces A w hq]
  apply Submodule.sum_mem
  intro j _
  exact Submodule.subset_span ⟨piece_mem_initial A w hx j, j, by
    simp [Pure, piece_piece]⟩

lemma exists_initial_generators [IsNoetherianRing R] (K : Submodule R (Free R m)) :
    ∃ (l : ℕ) (deg : Fin l → ℕ) (v : Fin l → Free R m),
      (∀ i, v i ∈ K) ∧ (∀ i, Below A w (deg i + 1) (v i)) ∧
      Submodule.span R (Set.range fun i => piece A w (deg i) (v i)) = initial A w K := by
  classical
  let G := {x | x ∈ initial A w K ∧ ∃ q, Pure A w q x}
  have eqG : Submodule.span R G = initial A w K := initial_generated_by_pure A w K
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian (initial A w K)
  have hsG : (s : Set (Free R m)) ⊆ Submodule.span R G := by
    rw [eqG, ← hs]
    exact Submodule.subset_span
  obtain ⟨t, htG, hst⟩ := Submodule.subset_span_finite_of_subset_span hsG
  let e := (Fintype.equivFin {x : Free R m // x ∈ t}).symm
  have h (i : Fin (Fintype.card {x : Free R m // x ∈ t})) :
      ∃ (q : ℕ) (v : Free R m), v ∈ K ∧ Below A w (q + 1) v ∧ piece A w q v = (e i : Free R m) := by
    obtain ⟨hi, q, hpure⟩ := htG (e i).2
    obtain ⟨v, hv, hbelow, hpiece⟩ := hi q
    exact ⟨q, v, hv, hbelow, hpiece.trans hpure⟩
  choose deg v hv hb hp using h
  refine ⟨_, deg, v, hv, hb, ?_⟩
  have eqt : Set.range (fun i => piece A w (deg i) (v i)) = (t : Set (Free R m)) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      change piece A w (deg i) (v i) ∈ (t : Set (Free R m))
      rw [hp]
      exact (e i).2
    · intro hx
      refine ⟨e.symm ⟨x, hx⟩, ?_⟩
      simp only [hp, e.apply_symm_apply]
  rw [eqt]
  exact le_antisymm (eqG ▸ Submodule.span_mono htG) (hs ▸ Submodule.span_le.mpr hst)


def matrixMap {l : ℕ} (v : Fin l → Free R m) : Free R l →ₗ[R] Free R m where
  toFun x := ∑ i, x i • v i
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a x := by simp [Finset.smul_sum, mul_smul]

lemma matrix_mem {l : ℕ} (v : Fin l → Free R m) (K : Submodule R (Free R m))
    (hv : ∀ i, v i ∈ K) (x : Free R l) : matrixMap v x ∈ K := by
  change ∑ i, x i • v i ∈ K
  exact K.sum_mem fun i _ => K.smul_mem _ (hv i)

lemma below_mono {p q : ℕ} (hpq : p ≤ q) {x : Free R m} (hx : Below A w p x) :
    Below A w q x := fun j hj => hx j (hpq.trans hj)

lemma below_smul {s t : ℕ} {a : R} (ha : a ∈ A s) {v : Free R m}
    (hv : Below A w (t + 1) v) : Below A w (s + t + 1) (a • v) := by
  intro d hd
  rw [piece_smul A w a ha, if_pos (by omega), hv (d - s) (by omega), smul_zero]

lemma matrix_piece_below {l : ℕ} (deg : Fin l → ℕ) (v : Fin l → Free R m)
    (hv : ∀ i, Below A w (deg i + 1) (v i)) (q : ℕ) (x : Free R l) :
    Below A w (q + 1) (matrixMap v (piece A deg q x)) := by
  intro j hj
  change piece A w j (∑ i, piece A deg q x i • v i) = 0
  rw [map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : deg i ≤ q
  · have ha : piece A deg q x i ∈ A (q - deg i) := by
      change (if deg i ≤ q then GradedRing.proj A (q - deg i) (x i) else 0) ∈ _
      rw [if_pos hi]
      exact (decompose A (x i) (q - deg i)).2
    exact below_smul A w ha (hv i) j (by omega)
  · have hz : piece A deg q x i = 0 := if_neg hi
    rw [hz, zero_smul, map_zero]

lemma matrix_piece_lead {l : ℕ} (deg : Fin l → ℕ) (v : Fin l → Free R m)
    (q : ℕ) (x : Free R l) :
    piece A w q (matrixMap v (piece A deg q x)) =
      matrixMap (fun i => piece A w (deg i) (v i)) (piece A deg q x) := by
  change piece A w q (∑ i, piece A deg q x i • v i) =
    ∑ i, piece A deg q x i • piece A w (deg i) (v i)
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : deg i ≤ q
  · have ha : piece A deg q x i ∈ A (q - deg i) := by
      change (if deg i ≤ q then GradedRing.proj A (q - deg i) (x i) else 0) ∈ _
      rw [if_pos hi]
      exact (decompose A (x i) (q - deg i)).2
    rw [piece_smul A w _ ha, if_pos (by omega), show q - (q - deg i) = deg i by omega]
  · have hz : piece A deg q x i = 0 := if_neg hi
    rw [hz, zero_smul, zero_smul, map_zero]

lemma matrix_below {l : ℕ} (deg : Fin l → ℕ) (v : Fin l → Free R m)
    (hv : ∀ i, Below A w (deg i + 1) (v i)) {q : ℕ} {x : Free R l}
    (hx : Below A deg q x) : Below A w q (matrixMap v x) := by
  intro j hj
  rw [← sum_pieces A deg hx, map_sum, map_sum]
  apply Finset.sum_eq_zero
  intro k hk
  exact matrix_piece_below A w deg v hv k x j (by have := Finset.mem_range.mp hk; omega)

lemma matrix_top_piece {l : ℕ} (deg : Fin l → ℕ) (v : Fin l → Free R m)
    (hv : ∀ i, Below A w (deg i + 1) (v i)) {q : ℕ} {x : Free R l}
    (hx : Below A deg (q + 1) x) :
    piece A w q (matrixMap v x) =
      matrixMap (fun i => piece A w (deg i) (v i)) (piece A deg q x) := by
  conv_lhs => rw [← sum_pieces A deg hx, Finset.sum_range_succ, map_add, map_add]
  have hlower : piece A w q (matrixMap v (∑ j ∈ Finset.range q, piece A deg j x)) = 0 := by
    rw [map_sum, map_sum]
    refine Finset.sum_eq_zero fun j hj => ?_
    exact matrix_piece_below A w deg v hv j x q (Finset.mem_range.mp hj)
  rw [hlower, zero_add, matrix_piece_lead]

lemma pure_below {q : ℕ} {x : Free R m} (hx : Pure A w q x) : Below A w (q + 1) x := by
  intro j hj
  conv_lhs => rw [← hx, piece_piece, if_neg (by omega : j ≠ q)]

lemma matrix_pure {l : ℕ} (deg : Fin l → ℕ) (v : Fin l → Free R m)
    (hv : ∀ i, Pure A w (deg i) (v i)) (q : ℕ) (x : Free R l) :
    piece A w q (matrixMap v x) = matrixMap v (piece A deg q x) := by
  change piece A w q (∑ i, x i • v i) = ∑ i, piece A deg q x i • v i
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hmul (a : R) :
      piece A w q (a • v i) =
        (if deg i ≤ q then GradedRing.proj A (q - deg i) a else 0) • v i := by
    refine DirectSum.Decomposition.inductionOn A ?_ ?_ ?_ a
    · by_cases h : deg i ≤ q <;> simp [h]
    · intro s a
      rw [piece_smul A w a a.2]
      by_cases h : q = s + deg i
      · subst q
        rw [if_pos (by omega), show s + deg i - s = deg i by omega, hv i,
          if_pos (by omega), Nat.add_sub_cancel, GradedRing.proj_apply,
          decompose_of_mem_same A a.2]
      · have hz (j : ℕ) (hj : j ≠ deg i) : piece A w j (v i) = 0 := by
          conv_lhs => rw [← hv i, piece_piece, if_neg hj]
        have hleft : (if s ≤ q then (a : R) • piece A w (q - s) (v i) else 0) = 0 := by
          split_ifs with hs
          · rw [hz _ (by omega), smul_zero]
          · rfl
        rw [hleft]
        by_cases hd : deg i ≤ q
        · rw [if_pos hd, GradedRing.proj_apply, decompose_of_mem_ne A a.2 (by omega)]
          exact (zero_smul R (v i)).symm
        · rw [if_neg hd, zero_smul]
    · intro a b ha hb
      rw [add_smul, map_add, ha, hb]
      by_cases h : deg i ≤ q <;> simp [h, add_smul]
  exact hmul (x i)


lemma leading_mem_initial {K : Submodule R (Free R m)} {x : Free R m} {q : ℕ}
    (hx : x ∈ K) (hbelow : Below A w (q + 1) x) :
    piece A w q x ∈ initial A w K := by
  intro j
  rw [piece_piece]
  split_ifs with hj
  · subst j
    exact ⟨x, hx, hbelow, rfl⟩
  · exact ⟨0, K.zero_mem, (fun j _ => map_zero _), map_zero _⟩

lemma liftBelow {l : ℕ} (K : Submodule R (Free R m)) (deg : Fin l → ℕ)
    (v : Fin l → Free R m) (hv : ∀ i, v i ∈ K) (hb : ∀ i, Below A w (deg i + 1) (v i))
    (hgen : Submodule.span R (Set.range fun i => piece A w (deg i) (v i)) = initial A w K)
    (q : ℕ) (x : Free R m) (hx : x ∈ K) (hxb : Below A w q x) :
    ∃ y : Free R l, Below A deg q y ∧ matrixMap v y = x := by
  induction q generalizing x with
  | zero =>
    have hx0 : x = 0 := by simpa using (sum_pieces A w hxb).symm
    subst x
    exact ⟨0, fun _ _ => map_zero _, map_zero _⟩
  | succ q ih =>
    let vg := fun i => piece A w (deg i) (v i)
    have htop : piece A w q x ∈ Submodule.span R (Set.range vg) :=
      hgen ▸ leading_mem_initial A w hx hxb
    obtain ⟨y, hy⟩ := Submodule.mem_span_range_iff_exists_fun R |>.mp htop
    change matrixMap vg y = piece A w q x at hy
    let yq := piece A deg q y
    have hyq : Below A deg (q + 1) yq :=
      pure_below A deg (show Pure A deg q yq by simp [Pure, yq, piece_piece])
    have hytop : piece A w q (matrixMap v yq) = piece A w q x := by
      rw [matrix_top_piece A w deg v hb hyq, show piece A deg q yq = yq by
        simp [yq, piece_piece], ← matrix_pure A w deg vg
        (fun i => by simp [Pure, vg, piece_piece]), hy, piece_piece, if_pos rfl]
    have hdiff : x - matrixMap v yq ∈ K :=
      K.sub_mem hx (matrix_mem v K hv yq)
    have hdb : Below A w q (x - matrixMap v yq) := by
      intro j hj
      rw [map_sub]
      by_cases he : j = q
      · subst j
        rw [hytop, sub_self]
      · have hj' : q + 1 ≤ j := by omega
        rw [hxb j hj', matrix_below A w deg v hb hyq j hj', sub_zero]
    obtain ⟨y', hy', he⟩ := ih _ hdiff hdb
    refine ⟨y' + yq, ?_, by rw [map_add, he, sub_add_cancel]⟩
    intro j hj
    rw [map_add, hy' j (by omega), hyq j hj, add_zero]

lemma matrix_range {l : ℕ} (K : Submodule R (Free R m)) (deg : Fin l → ℕ)
    (v : Fin l → Free R m) (hv : ∀ i, v i ∈ K) (hb : ∀ i, Below A w (deg i + 1) (v i))
    (hgen : Submodule.span R (Set.range fun i => piece A w (deg i) (v i)) = initial A w K) :
    LinearMap.range (matrixMap v) = K := by
  apply le_antisymm
  · rintro _ ⟨y, rfl⟩
    exact matrix_mem v K hv y
  · intro x hx
    obtain ⟨q, hq⟩ := below_exists A w x
    obtain ⟨y, _, hy⟩ := liftBelow A w K deg v hv hb hgen q x hx hq
    exact ⟨y, hy⟩

lemma initial_ker_matrix {l : ℕ} (K : Submodule R (Free R m)) (deg : Fin l → ℕ)
    (v : Fin l → Free R m) (hv : ∀ i, v i ∈ K) (hb : ∀ i, Below A w (deg i + 1) (v i))
    (hgen : Submodule.span R (Set.range fun i => piece A w (deg i) (v i)) = initial A w K) :
    initial A deg (LinearMap.ker (matrixMap v)) =
      LinearMap.ker (matrixMap fun i => piece A w (deg i) (v i)) := by
  let vg := fun i => piece A w (deg i) (v i)
  have hvg (i : Fin l) : Pure A w (deg i) (vg i) := by simp [Pure, vg, piece_piece]
  ext x
  constructor
  · intro hx
    apply LinearMap.mem_ker.mpr
    obtain ⟨q, hq⟩ := below_exists A deg x
    rw [← sum_pieces A deg hq, map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    obtain ⟨y, hy, hyb, hp⟩ := hx j
    rw [← hp, ← matrix_top_piece A w deg v hb hyb, LinearMap.mem_ker.mp hy, map_zero]
  · intro hx q
    let u := piece A deg q x
    have hub : Below A deg (q + 1) u :=
      pure_below A deg (by simp [Pure, u, piece_piece])
    have hmu : matrixMap v u ∈ K := matrix_mem v K hv u
    have hmtop : piece A w q (matrixMap v u) = 0 := by
      rw [matrix_top_piece A w deg v hb hub, show piece A deg q u = u by
        simp [u, piece_piece], ← matrix_pure A w deg vg hvg, LinearMap.mem_ker.mp hx, map_zero]
    have hmb : Below A w q (matrixMap v u) := by
      intro j hj
      by_cases he : j = q
      · simpa [he] using hmtop
      · exact matrix_below A w deg v hb hub j (by omega)
    obtain ⟨y, hyb, hy⟩ := liftBelow A w K deg v hv hb hgen q _ hmu hmb
    refine ⟨u - y, LinearMap.mem_ker.mpr (by rw [map_sub, hy, sub_self]), ?_, ?_⟩
    · intro j hj
      rw [map_sub, hub j hj, hyb j (by omega), sub_zero]
    · rw [map_sub, hyb q le_rfl, sub_zero]
      simp [u, piece_piece]


lemma matrixMap_columns {l : ℕ} (t : Free R l →ₗ[R] Free R m) (x : Free R l) :
    matrixMap (fun i => t (Pi.single i (1 : R))) x = t x := by
  classical
  have hx : x = ∑ i : Fin l, x i • Pi.single i (1 : R) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  calc
    matrixMap (fun i => t (Pi.single i (1 : R))) x =
        ∑ i, t (x i • Pi.single i (1 : R)) := by
      change (∑ i, x i • t (Pi.single i (1 : R))) = ∑ i, t (x i • Pi.single i (1 : R))
      simp only [map_smul]
    _ = t x := by rw [← map_sum, ← hx]

set_option maxHeartbeats 1500000 in
lemma projective_of_initial [IsNoetherianRing R] (K : Submodule R (Free R m))
    [Module.Projective R (initial A w K)] : Module.Projective R K := by
  classical
  obtain ⟨l, deg, v, hv, hb, hgen⟩ := exists_initial_generators A w K
  let vg := fun i => piece A w (deg i) (v i)
  have hvg (i : Fin l) : Pure A w (deg i) (vg i) := by simp [Pure, vg, piece_piece]
  let g : Free R l →ₗ[R] initial A w K := (matrixMap vg).codRestrict _ (fun x => by
    change ∑ i, x i • vg i ∈ initial A w K
    rw [← hgen]
    exact Submodule.mem_span_range_iff_exists_fun R |>.mpr ⟨x, rfl⟩)
  have hg : Function.Surjective g := by
    intro x
    have hx : (x : Free R m) ∈ Submodule.span R (Set.range vg) := by
      rw [hgen]
      exact x.2
    obtain ⟨y, hy⟩ := Submodule.mem_span_range_iff_exists_fun R |>.mp hx
    exact ⟨y, Subtype.ext hy⟩
  obtain ⟨s, hs⟩ := Module.projective_lifting_property g LinearMap.id hg
  let t := s.comp g
  have hgt (x : Free R l) : matrixMap vg (t x) = matrixMap vg x := by
    have h := LinearMap.congr_fun hs (g x)
    exact congrArg Subtype.val h
  have htk (x : Free R l) (h : matrixMap vg x = 0) : t x = 0 := by
    have hx : g x = 0 := Subtype.ext h
    change s (g x) = 0
    rw [hx, map_zero]
  let tg (i : Fin l) := t (Pi.single i (1 : R))
  have ht (x : Free R l) : matrixMap tg x = t x := matrixMap_columns t x
  let ev (i : Fin l) := piece A deg (deg i) (tg i)
  let e := matrixMap ev
  have hev (i : Fin l) : Pure A deg (deg i) (ev i) := by simp [Pure, ev, piece_piece]
  have hecomm (q : ℕ) (x : Free R l) : piece A deg q (e x) = e (piece A deg q x) :=
    matrix_pure A deg deg ev hev q x
  have hepiece (q : ℕ) (x : Free R l) : e (piece A deg q x) = piece A deg q (t (piece A deg q x)) := by
    rw [← ht, matrix_piece_lead A deg deg tg q x]
  have hge (x : Free R l) : matrixMap vg (e x) = matrixMap vg x := by
    obtain ⟨q, hq⟩ := below_exists A deg x
    rw [← sum_pieces A deg hq, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hepiece, ← matrix_pure A w deg vg hvg, hgt, matrix_pure A w deg vg hvg, piece_piece, if_pos rfl]
  have hek (x : Free R l) (hx : matrixMap vg x = 0) : e x = 0 := by
    obtain ⟨q, hq⟩ := below_exists A deg x
    conv_lhs => rw [← sum_pieces A deg hq, map_sum]
    apply Finset.sum_eq_zero
    intro j _
    rw [hepiece, htk, map_zero]
    rw [← matrix_pure A w deg vg hvg, hx, map_zero]
  have hee (x : Free R l) : e (e x) = e x := by
    have h : matrixMap vg (e x - x) = 0 := by rw [map_sub, hge, sub_self]
    exact sub_eq_zero.mp (by simpa only [map_sub] using hek (e x - x) h)
  let E := LinearMap.range e
  have hes (x : Free R l) (hx : x ∈ E) : e x = x := by
    obtain ⟨y, rfl⟩ := hx
    exact hee y
  letI : Module.Projective R E :=
    Module.Projective.of_split E.subtype e.rangeRestrict
      (LinearMap.ext fun y => Subtype.ext (hes y.1 y.2))
  let f : E →ₗ[R] K := ((matrixMap v).comp E.subtype).codRestrict _ (fun x =>
    matrix_mem v K hv x.1)
  have hinj (x : Free R l) (hx : x ∈ E) (hz : matrixMap v x = 0) (q : ℕ)
      (hbelow : Below A deg q x) : x = 0 := by
    induction q with
    | zero => simpa using (sum_pieces A deg hbelow).symm
    | succ q ih =>
      have h0 : matrixMap vg (piece A deg q x) = 0 := by
        rw [← matrix_top_piece A w deg v hb hbelow, hz, map_zero]
      have hf : piece A deg q x = 0 := by
        calc
          piece A deg q x = piece A deg q (e x) := congrArg (piece A deg q) (hes x hx).symm
          _ = e (piece A deg q x) := hecomm q x
          _ = 0 := hek _ h0
      apply ih
      intro j hj
      by_cases hjq : j = q
      · simpa [hjq] using hf
      · exact hbelow j (by omega)
  have hf_inj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨q, hq⟩ := below_exists A deg (x : Free R l)
    exact Subtype.ext (hinj x x.2 (congrArg Subtype.val hx) q hq)
  have hsurj (q : ℕ) (x : Free R m) (hx : x ∈ K) (hq : Below A w q x) :
      ∃ y ∈ E, matrixMap v y = x := by
    induction q generalizing x with
    | zero =>
      have hz : x = 0 := by simpa using (sum_pieces A w hq).symm
      exact ⟨0, E.zero_mem, by simp [hz]⟩
    | succ q ih =>
      obtain ⟨y, hyb, hy⟩ := liftBelow A w K deg v hv hb hgen (q + 1) x hx hq
      have heyb : Below A deg (q + 1) (e y) := by
        intro j hj
        rw [hecomm, hyb j hj, map_zero]
      have hpt : piece A w q (matrixMap v (e y)) = piece A w q x := by
        rw [matrix_top_piece A w deg v hb heyb, hecomm, hge,
          ← matrix_top_piece A w deg v hb hyb, hy]
      have hyK : matrixMap v (e y) ∈ K := matrix_mem v K hv _
      have hlow : Below A w q (x - matrixMap v (e y)) := by
        intro j hj
        rw [map_sub]
        by_cases hjq : j = q
        · subst j
          rw [hpt, sub_self]
        · rw [hq j (by omega), matrix_below A w deg v hb heyb j (by omega), sub_zero]
      obtain ⟨z, hz, hze⟩ := ih _ (K.sub_mem hx hyK) hlow
      exact ⟨z + e y, E.add_mem hz ⟨y, rfl⟩, by rw [map_add, hze, sub_add_cancel]⟩
  have hf_surj : Function.Surjective f := by
    intro x
    obtain ⟨q, hq⟩ := below_exists A w (x : Free R m)
    obtain ⟨y, hy, h⟩ := hsurj q x x.2 hq
    exact ⟨⟨y, hy⟩, Subtype.ext h⟩
  exact Module.Projective.of_equiv' (LinearEquiv.ofBijective f ⟨hf_inj, hf_surj⟩)


open CategoryTheory CategoryTheory.Abelian

set_option maxHeartbeats 1200000 in
lemma pd_of_initial [IsNoetherianRing R] (d : ℕ) (K : Submodule R (Free R m))
    (h : HasProjectiveDimensionLE (ModuleCat.of R (initial A w K)) d) :
    HasProjectiveDimensionLE (ModuleCat.of R K) d := by
  induction d generalizing m with
  | zero =>
    letI : Projective (ModuleCat.of R (initial A w K)) :=
      (projective_iff_hasProjectiveDimensionLE_zero _).mpr h
    letI : Module.Projective R (initial A w K) :=
      (ModuleCat.of R (initial A w K)).projective_of_module_projective
    letI : Module.Projective R K := projective_of_initial A w K
    exact (projective_iff_hasProjectiveDimensionLE_zero _).mp inferInstance
  | succ d ih =>
    obtain ⟨l, deg, v, hv, hb, hgen⟩ := exists_initial_generators A w K
    let vg := fun i => piece A w (deg i) (v i)
    let f : Free R l →ₗ[R] K := (matrixMap v).codRestrict _ (matrix_mem v K hv)
    let g : Free R l →ₗ[R] initial A w K := (matrixMap vg).codRestrict _ (fun x => by
      change ∑ i, x i • vg i ∈ initial A w K
      rw [← hgen]
      exact (Submodule.mem_span_range_iff_exists_fun R).mpr ⟨x, rfl⟩)
    have hf : Function.Surjective f := by
      intro x
      have hx : (x : Free R m) ∈ LinearMap.range (matrixMap v) := by
        rw [matrix_range A w K deg v hv hb hgen]
        exact x.2
      obtain ⟨y, hy⟩ := hx
      exact ⟨y, Subtype.ext hy⟩
    have hg : Function.Surjective g := by
      intro x
      have hx : (x : Free R m) ∈ Submodule.span R (Set.range vg) := by
        rw [hgen]
        exact x.2
      obtain ⟨y, hy⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp hx
      exact ⟨y, Subtype.ext hy⟩
    have hfex := LinearMap.shortExact_shortComplexKer hf
    have hgex := LinearMap.shortExact_shortComplexKer hg
    have hgK : HasProjectiveDimensionLE (ModuleCat.of R (LinearMap.ker g)) d :=
      (hgex.hasProjectiveDimensionLT_X₃_iff d inferInstance).mp h
    have hfK : HasProjectiveDimensionLE (ModuleCat.of R (LinearMap.ker f)) d := by
      apply ih deg
      have hkerf : LinearMap.ker f = LinearMap.ker (matrixMap v) := LinearMap.ker_codRestrict ..
      have hkerg : LinearMap.ker g = LinearMap.ker (matrixMap vg) := LinearMap.ker_codRestrict ..
      rw [hkerf, initial_ker_matrix A w K deg v hv hb hgen, ← hkerg]
      exact hgK
    exact (hfex.hasProjectiveDimensionLT_X₃_iff d inferInstance).mpr hfK

def freeOne : R ≃ₗ[R] Free R 1 where
  toFun r := fun _ => r
  invFun v := v 0
  left_inv _ := rfl
  right_inv v := by ext i; rw [show i = 0 from Subsingleton.elim _ _]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma pd_cyclic_of_homogeneous [IsNoetherianRing R] (n : ℕ)
    (h : ∀ I : Submodule R R, (∀ x ∈ I, ∀ q, GradedRing.proj A q x ∈ I) →
      HasProjectiveDimensionLE (ModuleCat.of R (R ⧸ I)) n) (I : Submodule R R) :
    HasProjectiveDimensionLE (ModuleCat.of R (R ⧸ I)) (n + 1) := by
  let e : R ≃ₗ[R] Free R 1 := freeOne
  let K := I.map e.toLinearMap
  let w : Fin 1 → ℕ := fun _ => 0
  let J := (initial A w K).comap e.toLinearMap
  have hJ : ∀ x ∈ J, ∀ q, GradedRing.proj A q x ∈ J := by
    intro x hx q
    change e (GradedRing.proj A q x) ∈ initial A w K
    have hp : e (GradedRing.proj A q x) = piece A w q (e x) := by
      ext i
      change GradedRing.proj A q x = if 0 ≤ q then GradedRing.proj A (q - 0) x else 0
      simp
    rw [hp]
    exact piece_mem_initial A w hx q
  let eqK : I ≃ₗ[R] K := Submodule.equivMapOfInjective _ e.injective I
  let jmap : J →ₗ[R] initial A w K :=
    (e.toLinearMap.comp J.subtype).codRestrict _ (fun x => x.2)
  let eqJ : J ≃ₗ[R] initial A w K := LinearEquiv.ofBijective jmap
    ⟨fun x y hh => Subtype.ext (e.injective (congrArg Subtype.val hh)),
      fun x => ⟨⟨e.symm x, by change e (e.symm x) ∈ initial A w K; rw [e.apply_symm_apply]; exact x.2⟩,
        Subtype.ext (e.apply_symm_apply x.1)⟩⟩
  have hJex := LinearMap.shortExact_shortComplexKer J.mkQ_surjective
  have hIex := LinearMap.shortExact_shortComplexKer I.mkQ_surjective
  have hJq : HasProjectiveDimensionLT (ModuleCat.of R (R ⧸ J)) (n + 2) :=
    letI := h J hJ
    hasProjectiveDimensionLT_of_ge _ (n + 1) _ (by omega)
  have hJpd : HasProjectiveDimensionLE (ModuleCat.of R J) n := by
    have hker := (hJex.hasProjectiveDimensionLT_X₃_iff n inferInstance).mp hJq
    change HasProjectiveDimensionLE (ModuleCat.of R (LinearMap.ker J.mkQ)) n at hker
    rwa [Submodule.ker_mkQ] at hker
  have hinit : HasProjectiveDimensionLE (ModuleCat.of R (initial A w K)) n :=
    letI := hJpd
    hasProjectiveDimensionLT_of_iso eqJ.toModuleIso (n + 1)
  have hK := pd_of_initial A w n K hinit
  have hI : HasProjectiveDimensionLE (ModuleCat.of R I) n :=
    letI := hK
    hasProjectiveDimensionLT_of_iso eqK.symm.toModuleIso (n + 1)
  apply (hIex.hasProjectiveDimensionLT_X₃_iff n inferInstance).mpr
  change HasProjectiveDimensionLE (ModuleCat.of R (LinearMap.ker I.mkQ)) n
  rwa [Submodule.ker_mkQ]

end DegreeFiltration

open CategoryTheory CategoryTheory.Abelian DegreeFiltration

private lemma projDim_le_iff {R : Type} [Ring R] (M : ModuleCat.{0} R) (n : ℕ) :
    projDim R M ≤ (n : ℕ∞) ↔ HasProjectiveDimensionLE M n := by
  rw [HasProjectiveDimensionLE, hasProjectiveDimensionLT_iff]
  unfold projDim
  constructor
  · intro h i hi N e
    by_contra hne
    have hnt : Nontrivial (Ext.{0} M N i) := ⟨e, 0, hne⟩
    have hle : (i : ℕ∞) ≤ (n : ℕ∞) := by
      have h1 : (i : ℕ∞) ≤ ⨆ (_ : Nontrivial (Ext.{0} M N i)), (i : ℕ∞) :=
        le_iSup (fun (_ : Nontrivial (Ext.{0} M N i)) => (i : ℕ∞)) hnt
      have h2 : (⨆ (_ : Nontrivial (Ext.{0} M N i)), (i : ℕ∞)) ≤
          ⨆ (k : ℕ) (_ : Nontrivial (Ext.{0} M N k)), (k : ℕ∞) :=
        le_iSup (fun k : ℕ => ⨆ (_ : Nontrivial (Ext.{0} M N k)), (k : ℕ∞)) i
      have h3 : (⨆ (k : ℕ) (_ : Nontrivial (Ext.{0} M N k)), (k : ℕ∞)) ≤
          ⨆ (N : ModuleCat.{0} R) (k : ℕ) (_ : Nontrivial (Ext.{0} M N k)), (k : ℕ∞) :=
        le_iSup (fun N : ModuleCat.{0} R =>
          ⨆ (k : ℕ) (_ : Nontrivial (Ext.{0} M N k)), (k : ℕ∞)) N
      exact le_trans (le_trans (le_trans h1 h2) h3) h
    have hin : i ≤ n := Nat.cast_le.mp hle
    omega
  · intro h
    refine iSup_le fun N => iSup_le fun k => iSup_le fun hnt => ?_
    by_contra hgt
    have hlt : n < k := by
      rw [Nat.cast_le] at hgt
      omega
    obtain ⟨a, b, hab⟩ := hnt
    have ha : a = 0 := h k hlt a
    have hb : b = 0 := h k hlt b
    exact hab (ha.trans hb.symm)


theorem h4 : OMA.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1.H4 := by
  intro R _ _ A _ n h I
  let B := oppositeGrade A
  have hleft : ∀ J : Submodule Rᵐᵒᵖ Rᵐᵒᵖ,
      (∀ x ∈ J, ∀ q, GradedRing.proj B q x ∈ J) →
      HasProjectiveDimensionLE (ModuleCat.of Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ J)) n := by
    intro J hJ
    apply (projDim_le_iff _ n).mp
    apply h J
    intro x hx q
    have hz := hJ (MulOpposite.op x.unop) (by simpa only [MulOpposite.op_unop] using hx) q
    change GradedRing.proj (oppositeGrade A) q (MulOpposite.op x.unop) ∈ J at hz
    rwa [proj_oppositeGrade] at hz
  exact (projDim_le_iff _ (n + 1)).mpr (pd_cyclic_of_homogeneous B n hleft I)

end OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4

theorem result : OMA.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1.H4 :=
  OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4.h4

end Child3

theorem OMA.solution : OMA.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1.H1 :=
  OMA.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1.main Child0.result Child1.result Child2.result Child3.result
