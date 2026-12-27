import OMAStatements.S_finance_symmetric_body_three_copies
import Mathlib

/-!
# Three uniform copies of a centrally symmetric convex body

The argument works in all finite dimensions. First reduce existence to a
test inequality on the compact set of zero-sum triples. To prove it, lift
a Gaussian density to three independent columns with a determinant factor.
The determinant is affine in any single rank-one update. This gives a
positive lift for finite products of strip cutoffs, even though the
exponential expansion has signed coefficients.

We pass to closed strips, to countable intersections, and finally to
Lebesgue measure using dominated convergence. The test inequality on the
body extends to the ambient space by giving its complement a large value.

Prior-art attribution: This proves Open Problem 10.4 of T. Boulden
(Zenodo 25053084; see also Zenodo 25027076). The OMA formal statement is
credited to @nlhoahiep. See Kulhia (Zenodo 25421222) for special symmetric
families, Shmalo (Zenodo 25308811) for linear-in-dimension copy bounds on
general convex bodies, and R. Wang (arXiv:1411.6190, Open Problem 5) for
general convex bodies with d + 1 copies.
-/

noncomputable section

open MeasureTheory Set CompactlySupported
open scoped ENNReal

namespace FinanceSym3

/- A pointwise positive test on a vector space of functions can be represented on a
   compact set by a measure. No a priori continuous right inverse is needed. -/
theorem positiveRepresentation {D T : Type} [AddCommGroup D] [Module ℝ D]
    [TopologicalSpace T] [CompactSpace T] [T2Space T]
    [MeasurableSpace T] [BorelSpace T]
    (A : D →ₗ[ℝ] C_c(T, ℝ)) (I : D →ₗ[ℝ] ℝ)
    (pos : ∀ f, (∀ t, 0 ≤ A f t) → 0 ≤ I f)
    (constants : ∀ r : ℝ, ∃ f, ∀ t, A f t = r) :
    ∃ μ : Measure T, IsFiniteMeasure μ ∧ ∀ f, (∫ t, A f t ∂μ) = I f := by
  have eqI {u v : D} (e : A u = A v) : I u = I v := by
    apply le_antisymm
    · have h := pos (v - u) (by rw [map_sub, e, sub_self]; exact fun _ => le_rfl)
      rwa [map_sub, sub_nonneg] at h
    · have h := pos (u - v) (by rw [map_sub, e, sub_self]; exact fun _ => le_rfl)
      rwa [map_sub, sub_nonneg] at h
  let B (u : A.range) : D := Classical.choose u.property
  have AB (u : A.range) : A (B u) = (u : C_c(T, ℝ)) := Classical.choose_spec u.property
  let G : A.range →ₗ[ℝ] ℝ := {
    toFun := fun u => I (B u)
    map_add' := fun u v => by
      rw [← map_add]
      apply eqI
      rw [AB, map_add, AB, AB]
      rfl
    map_smul' := fun r u => by
      change I (B (r • u)) = r • I (B u)
      rw [← map_smul]
      apply eqI
      rw [AB, map_smul, AB]
      rfl }
  let F : C_c(T, ℝ) →ₗ.[ℝ] ℝ := ⟨A.range, G⟩
  let s : PointedCone ℝ C_c(T, ℝ) := {
    carrier := {g | 0 ≤ g}
    zero_mem' := by change (0 : C_c(T, ℝ)) ≤ 0; exact le_rfl
    add_mem' := by
      intro g h hg hh
      change 0 ≤ g + h
      exact add_nonneg hg hh
    smul_mem' := by
      rintro ⟨c, hc⟩ g hg
      change 0 ≤ c • g
      change 0 ≤ g at hg
      exact fun t => mul_nonneg hc (hg t) }
  have hs : ∀ x : F.domain, (x : C_c(T, ℝ)) ∈ s → 0 ≤ F x := by
    intro x hx
    change 0 ≤ I (B x)
    apply pos
    intro t
    rw [AB]
    exact (show 0 ≤ (x : C_c(T, ℝ)) from hx) t
  have hd : ∀ y, ∃ x : F.domain, (x : C_c(T, ℝ)) + y ∈ s := by
    intro y
    obtain ⟨b, hb⟩ := isCompact_univ.bddBelow_image (map_continuous y).continuousOn
    obtain ⟨u, hu⟩ := constants (-b)
    refine ⟨⟨A u, u, rfl⟩, ?_⟩
    change (0 : C_c(T, ℝ)) ≤ A u + y
    intro t
    change 0 ≤ A u t + y t
    rw [hu]
    have he : b ≤ y t := hb ⟨t, mem_univ _, rfl⟩
    linarith
  obtain ⟨g, hg, hgpos⟩ := riesz_extension s F hs hd
  let L : C_c(T, ℝ) →ₚ[ℝ] ℝ := PositiveLinearMap.mk₀ g hgpos
  refine ⟨RealRMK.rieszMeasure L, inferInstance, fun f => ?_⟩
  rw [RealRMK.integral_rieszMeasure]
  change g (A f) = I f
  let u : A.range := A.rangeRestrict f
  exact (show g (A f) = I (B u) from hg u).trans (eqI (AB u))

abbrev V (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d : ℕ}

/-- The original marginal and support conditions, independent of a chosen body. -/
def Mixed (ν : Measure (V d)) : Prop :=
  ∃ μ : Measure (Fin 3 → V d), IsProbabilityMeasure μ ∧
    (∀ i, μ.map (fun x => x i) = ν) ∧ ∀ᵐ x ∂μ, ∑ i, x i = 0

/-- A single real test, on triples that sum exactly to zero. -/
def SingleTest (K : Set (V d)) (ν : Measure (V d)) : Prop :=
  ∀ f : C(V d, ℝ),
    (∀ a ∈ K, ∀ b ∈ K, ∀ c ∈ K, a + b + c = 0 → 0 ≤ f a + f b + f c) →
    0 ≤ ∫ x, f x ∂ν

def triples (K : Set (V d)) : Set (Fin 3 → V d) :=
  {x | (∀ i, x i ∈ K) ∧ ∑ i, x i = 0}

lemma compactTriples {K : Set (V d)} (hK : IsCompact K) :
    IsCompact (triples K) := by
  have hc : Continuous (fun x : Fin 3 → V d => ∑ i, x i) :=
    continuous_finsetSum _ fun i _ => continuous_apply i
  exact (isCompact_pi_infinite fun _ : Fin 3 => hK).inter_right
    (isClosed_eq hc continuous_const)

abbrev Tests (d : ℕ) := Fin 3 → C(V d, ℝ)

def evalSum (K : Set (V d)) [CompactSpace (triples K)] :
    Tests d →ₗ[ℝ] C_c(triples K, ℝ) where
  toFun f := {
    toFun := fun t => ∑ i, f i (t.val i)
    continuous_toFun := continuous_finsetSum _ fun i _ =>
      (map_continuous (f i)).comp ((continuous_apply i).comp continuous_subtype_val)
    hasCompactSupport' := HasCompactSupport.of_compactSpace _ }
  map_add' f g := by
    ext t
    change (∑ i, (f i (t.val i) + g i (t.val i))) =
      (∑ i, f i (t.val i)) + ∑ i, g i (t.val i)
    exact Finset.sum_add_distrib
  map_smul' r f := by
    ext t
    change (∑ i, r • f i (t.val i)) = r • ∑ i, f i (t.val i)
    exact (Finset.smul_sum ..).symm

def intSum (ν : Measure (V d)) (hint : ∀ f : C(V d, ℝ), Integrable f ν) :
    Tests d →ₗ[ℝ] ℝ where
  toFun f := ∑ i, ∫ x, f i x ∂ν
  map_add' f g := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => integral_add (hint (f i)) (hint (g i))
  map_smul' r f := by
    change (∑ i, ∫ x, r • f i x ∂ν) = r • ∑ i, ∫ x, f i x ∂ν
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => integral_smul _ _

def oneTest (i : Fin 3) (f : C(V d, ℝ)) : Tests d := fun j => if i = j then f else 0

lemma oneTest_sum (i : Fin 3) (f : C(V d, ℝ)) (x : Fin 3 → V d) :
    (∑ j, oneTest i f j (x j)) = f (x i) := by
  rw [Finset.sum_eq_single i]
  · simp [oneTest]
  · intro b _ hb
    simp [oneTest, Ne.symm hb]
  · simp

lemma oneTest_integral {ν : Measure (V d)} (hint : ∀ f : C(V d, ℝ), Integrable f ν)
    (i : Fin 3) (f : C(V d, ℝ)) : intSum ν hint (oneTest i f) = ∫ x, f x ∂ν := by
  change (∑ j, ∫ x, oneTest i f j x ∂ν) = _
  rw [Finset.sum_eq_single i]
  · simp [oneTest]
  · intro b _ hb
    simp [oneTest, Ne.symm hb]
  · simp

/-- Only three cyclic permutations are needed to combine the different potentials. -/
lemma family_nonneg {K : Set (V d)} {ν : Measure (V d)}
    (hint : ∀ f : C(V d, ℝ), Integrable f ν) (hs : SingleTest K ν)
    (f : Tests d) (hf : ∀ t : triples K, 0 ≤ ∑ i, f i (t.val i)) :
    0 ≤ intSum ν hint f := by
  let g := f 0 + f 1 + f 2
  have h : 0 ≤ ∫ x, g x ∂ν := by
    apply hs g
    intro a ha b hb c hc hz
    have cyc (a b c : V d) (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K)
        (hz : a + b + c = 0) : 0 ≤ f 0 a + f 1 b + f 2 c := by
      have hmem : ![a,b,c] ∈ triples K := by
        refine ⟨?_, ?_⟩
        · intro i
          fin_cases i
          · exact ha
          · exact hb
          · exact hc
        · rw [Fin.sum_univ_three]
          exact hz
      have ht := hf ⟨![a,b,c], hmem⟩
      rw [Fin.sum_univ_three] at ht
      exact ht
    have h0 := cyc a b c ha hb hc hz
    have h1 := cyc b c a hb hc ha (by rw [← hz]; ac_rfl)
    have h2 := cyc c a b hc ha hb (by rw [← hz]; ac_rfl)
    simp only [g, ContinuousMap.add_apply]
    linarith
  change 0 ≤ ∫ x, (f 0 x + f 1 x) + f 2 x ∂ν at h
  have hi : Integrable (fun x => f 0 x + f 1 x) ν := (hint (f 0)).add (hint (f 1))
  rw [integral_add hi (hint (f 2)), integral_add (hint (f 0)) (hint (f 1))] at h
  change 0 ≤ ∑ i, ∫ x, f i x ∂ν
  rw [Fin.sum_univ_three]
  exact h

theorem mixed_of_singleTest {K : Set (V d)} {ν : Measure (V d)}
    [IsProbabilityMeasure ν] (hK : IsCompact K)
    (hint : ∀ f : C(V d, ℝ), Integrable f ν) (hs : SingleTest K ν) :
    Mixed ν := by
  let _ : CompactSpace (triples K) := isCompact_iff_compactSpace.mp (compactTriples hK)
  have hc : ∀ r : ℝ, ∃ f, ∀ t, evalSum K f t = r := by
    intro r
    refine ⟨oneTest 0 (ContinuousMap.const _ r), fun t => ?_⟩
    exact oneTest_sum 0 (ContinuousMap.const _ r) t.val
  obtain ⟨ρ, hρ, hrepr⟩ := positiveRepresentation (evalSum K) (intSum ν hint)
    (family_nonneg hint hs) hc
  let p : triples K → (Fin 3 → V d) := Subtype.val
  have hp : Measurable p := measurable_subtype_coe
  have hm (i : Fin 3) : (ρ.map p).map (fun x => x i) = ν := by
    rw [Measure.map_map (measurable_pi_apply i) hp]
    apply Measure.ext_of_integral_eq_on_compactlySupported
    intro f
    rw [integral_map ((measurable_pi_apply i).comp hp).aemeasurable
      (map_continuous f).aestronglyMeasurable]
    have h := hrepr (oneTest i f.toContinuousMap)
    rw [oneTest_integral] at h
    refine Eq.trans ?_ h
    exact integral_congr_ae (Filter.Eventually.of_forall fun t =>
      (oneTest_sum i f.toContinuousMap t.val).symm)
  have hprob : IsProbabilityMeasure (ρ.map p) := by
    refine ⟨?_⟩
    have h := congrArg (fun μ : Measure (V d) => μ Set.univ) (hm 0)
    simpa only [Measure.map_apply (measurable_pi_apply (0 : Fin 3)) MeasurableSet.univ,
      Set.preimage_univ, measure_univ] using h
  refine ⟨ρ.map p, hprob, hm, ?_⟩
  have cont : Continuous (fun x : Fin 3 → V d => ∑ i, x i) :=
    continuous_finsetSum _ fun i _ => continuous_apply i
  rw [ae_map_iff hp.aemeasurable (isClosed_eq cont continuous_const).measurableSet]
  exact Filter.Eventually.of_forall fun t => t.property.2

open OMA.S_finance_symmetric_body_three_copies

lemma volume_ne_zero {K : Set (V d)} (hK : IsConvexBody K) : volume K ≠ 0 :=
  ne_of_gt (lt_of_lt_of_le (isOpen_interior.measure_pos volume hK.2.2)
    (measure_mono interior_subset))

lemma uniform_prob {K : Set (V d)} (hK : IsConvexBody K) :
    IsProbabilityMeasure (uniformOn K) := by
  refine ⟨?_⟩
  rw [uniformOn, Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ,
    univ_inter, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (volume_ne_zero hK) hK.1.measure_ne_top

lemma uniform_integrable {K : Set (V d)} (hK : IsConvexBody K) (f : C(V d, ℝ)) :
    Integrable f (uniformOn K) := by
  have hi : Integrable f (volume.restrict K) :=
    (map_continuous f).continuousOn.integrableOn_compact hK.1
  exact hi.smul_measure (ENNReal.inv_ne_top.mpr (volume_ne_zero hK))

end FinanceSym3
end

noncomputable section
open MeasureTheory Matrix Set Filter Topology
open scoped ENNReal RealInnerProductSpace MatrixOrder
namespace FinanceProof
open FinanceSym3 OMA.S_finance_symmetric_body_three_copies

variable {d : ℕ}

/-! ## Rank-one updates and Gram matrices -/

abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ
abbrev Col (d : ℕ) := Fin d → ℝ
abbrev Three (d : ℕ) := (V d × V d) × V d

def rankOne (v : Col d) : Mat d := vecMulVec v v

def coord (v : Col d) (x : V d) : ℝ := v ⬝ᵥ x.ofLp

def quad (Q : Mat d) (x : V d) : ℝ := x.ofLp ⬝ᵥ Q *ᵥ x.ofLp

def gauss (Q : Mat d) (x : V d) : ℝ := Real.exp (-quad Q x)

lemma rank_psd (v : Col d) : (rankOne v).PosSemidef := by
  simpa [rankOne] using Matrix.posSemidef_vecMulVec_self_star v

lemma pd_update {Q : Mat d} (hQ : Q.PosDef) (v : Col d) {t : ℝ} (ht : 0 ≤ t) :
    (Q + t • rankOne v).PosDef := hQ.add_posSemidef ((rank_psd v).smul ht)

lemma rank_eq (v : Col d) :
    rankOne v = replicateCol Unit v * replicateRow Unit v := by
  ext i j
  simp [rankOne, vecMulVec_apply, Matrix.mul_apply]

lemma det_update {Q : Mat d} (hQ : Q.PosDef) (v : Col d) (t : ℝ) :
    (Q + t • rankOne v).det = Q.det + t * ((Q + rankOne v).det - Q.det) := by
  have hu : IsUnit Q.det := isUnit_iff_ne_zero.mpr (ne_of_gt hQ.det_pos)
  have he : t • rankOne v = (replicateCol Unit (t • v)) * replicateRow Unit v := by
    ext i j
    simp [rankOne, vecMulVec_apply, Matrix.mul_apply, mul_assoc]
  have hc : replicateCol Unit (t • v) = t • replicateCol Unit v := by
    ext i j
    rfl
  rw [he, rank_eq, det_add_replicateCol_mul_replicateRow hu,
    det_add_replicateCol_mul_replicateRow hu, hc, Matrix.mul_smul, det_unique (n := Unit), det_unique (n := Unit)]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul]
  ring

lemma quad_update (Q : Mat d) (v : Col d) (t : ℝ) (x : V d) :
    quad (Q + t • rankOne v) x = quad Q x + t * (coord v x)^2 := by
  rw [quad, add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, smul_eq_mul]
  have he : rankOne v *ᵥ x.ofLp = coord v x • v := by
    ext i
    simp only [rankOne, mulVec, dotProduct, vecMulVec_apply, coord, Pi.smul_apply,
      smul_eq_mul]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [he, dotProduct_smul, smul_eq_mul, dotProduct_comm x.ofLp v]
  simp [quad,coord,pow_two]

lemma quad_gram (B : Mat d) (x : V d) :
    quad (Bᵀ * B) x = ‖(Matrix.toLpLin 2 2 B) x‖^2 := by
  rw [quad, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose,
    ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
    toLpLin_apply]
  simp

lemma quad_eye (x : V d) : quad (1 : Mat d) x = ‖x‖^2 := by
  rw [quad, one_mulVec, ← real_inner_self_eq_norm_sq,
    EuclideanSpace.inner_eq_star_dotProduct]
  simp

lemma quad_smul (a : ℝ) (Q : Mat d) (x : V d) :
    quad (a • Q) x = a * quad Q x := by
  rw [quad, smul_mulVec, dotProduct_smul, smul_eq_mul, quad]

lemma gram {Q : Mat d} (hQ : Q.PosDef) :
    ∃ B : Mat d, Q = Bᵀ * B ∧ B.det ≠ 0 := by
  obtain ⟨B,hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hQ.posSemidef.nonneg
  have he : Q = Bᵀ * B := by simpa [Matrix.star_eq_conjTranspose] using hB
  refine ⟨B,he,fun hz => ?_⟩
  have hd := hQ.det_pos
  rw [he, det_mul, hz, mul_zero] at hd
  exact lt_irrefl _ hd

/-! ## Gaussian normalization -/

def scaleConst (d : ℕ) : ℝ := (∫ x : V d, Real.exp (-(‖x‖^2)))^2

lemma integral_std_pos (d : ℕ) :
    0 < ∫ x : V d, Real.exp (-(‖x‖^2)) := by
  have h := GaussianFourier.integral_rexp_neg_mul_sq_norm
    (V := V d) (b := 1) one_pos
  simp only [neg_one_mul, div_one] at h
  rw [h]
  positivity

lemma scaleConst_pos (d : ℕ) : 0 < scaleConst d :=
  pow_pos (integral_std_pos d) 2

lemma gaussian_change (B : Mat d) (hB : B.det ≠ 0) :
    (∫ x : V d, gauss (Bᵀ * B) x) =
      |B.det|⁻¹ * ∫ x : V d, Real.exp (-(‖x‖^2)) := by
  let L : V d →ₗ[ℝ] V d := Matrix.toLpLin 2 2 B
  have hL : LinearMap.det L = B.det := LinearMap.det_toLpLin 2 B
  have hc := L.continuous_of_finiteDimensional
  have hmeas := Measure.map_linearMap_addHaar_eq_smul_addHaar
    (volume : Measure (V d)) (f := L) (hL.trans_ne hB)
  have he : Continuous (fun x : V d => Real.exp (-(‖x‖^2))) :=
    by fun_prop
  simp only [gauss,quad_gram]
  change (∫ x, Real.exp (-(‖L x‖^2))) = _
  rw [← integral_map hc.measurable.aemeasurable he.aestronglyMeasurable, hmeas, hL,
    integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul, abs_inv]

lemma gaussian_factor {Q : Mat d} (hQ : Q.PosDef) :
    Q.det * (∫ x, gauss Q x)^2 = scaleConst d := by
  obtain ⟨B, rfl, hB⟩ := gram hQ
  rw [gaussian_change B hB, det_mul, det_transpose, mul_pow, inv_pow, sq_abs, scaleConst]
  field_simp

lemma gauss_integrable {Q : Mat d} (hQ : Q.PosDef) :
    Integrable (gauss Q) := by
  by_contra hi
  have h := gaussian_factor hQ
  rw [integral_undef hi, zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero] at h
  exact (scaleConst_pos d).ne h

/-! ## Rotations of the first two columns as products of volume-preserving shears -/

def horizontal (d : ℕ) (r : ℝ) (p : V d × V d) := (p.1 + r • p.2, p.2)
def vertical (d : ℕ) (r : ℝ) (p : V d × V d) := (p.1, p.2 + r • p.1)

lemma horizontal_mp (d : ℕ) (r : ℝ) : MeasurePreserving (horizontal d r) := by
  have hm : Measurable (horizontal d r) := by unfold horizontal; fun_prop
  refine ⟨hm, ?_⟩
  ext s hs
  rw [Measure.map_apply hm hs, Measure.volume_eq_prod, Measure.prod_apply_symm (hm hs),
    Measure.prod_apply_symm hs]
  exact lintegral_congr fun y => measure_preimage_add_right volume (r • y)
    ((fun x => (x,y)) ⁻¹' s)

lemma vertical_mp (d : ℕ) (r : ℝ) : MeasurePreserving (vertical d r) := by
  have hm : Measurable (vertical d r) := by unfold vertical; fun_prop
  refine ⟨hm, ?_⟩
  ext s hs
  rw [Measure.map_apply hm hs, Measure.volume_eq_prod, Measure.prod_apply (hm hs),
    Measure.prod_apply hs]
  exact lintegral_congr fun x => measure_preimage_add_right volume (r • x)
    (Prod.mk x ⁻¹' s)

def rotate (d : ℕ) (b : ℝ) (p : V d × V d) : V d × V d :=
  ((- (1/2 : ℝ)) • p.1 + b • p.2, (-b) • p.1 + (- (1/2 : ℝ)) • p.2)

lemma rotate_mp (d : ℕ) {b : ℝ} (hb : b^2 = 3/4) :
    MeasurePreserving (rotate d b) := by
  have e : rotate d b =
      horizontal d (2*b) ∘ vertical d (-b) ∘ horizontal d (2*b) := by
    funext p
    simp only [Function.comp_apply, horizontal, vertical, rotate]
    have h3 : b^3 = 3/4*b := by rw [pow_succ, hb]
    apply Prod.ext
    · dsimp only
      match_scalars <;> nlinarith
    · dsimp only
      match_scalars <;> nlinarith
  rw [e]
  exact (horizontal_mp d _).comp ((vertical_mp d _).comp (horizontal_mp d _))

def rotateCol (d : ℕ) (b : ℝ) : Three d → Three d := Prod.map (rotate d b) id

lemma rotateCol_mp (d : ℕ) {b : ℝ} (hb : b^2 = 3 / 4) :
    MeasurePreserving (rotateCol d b) :=
  (rotate_mp d hb).prod (MeasurePreserving.id volume)

def threeG (Q : Mat d) (p : Three d) : ℝ :=
  gauss Q p.1.1 * gauss Q p.1.2 * gauss Q p.2

lemma quad_expand (Q : Mat d) (x y : V d) (a b : ℝ) :
    quad Q (a • x + b • y) =
      a^2 * quad Q x + b^2 * quad Q y +
      (a*b) * ((x.ofLp ⬝ᵥ Q *ᵥ y.ofLp) + (y.ofLp ⬝ᵥ Q *ᵥ x.ofLp)) := by
  change (a • x.ofLp + b • y.ofLp) ⬝ᵥ Q *ᵥ (a • x.ofLp + b • y.ofLp) = _
  simp only [quad, mulVec_add, add_dotProduct, dotProduct_add, smul_dotProduct,
    mulVec_smul, dotProduct_smul, smul_eq_mul]
  ring

lemma gauss_rotate (Q : Mat d) {b : ℝ} (hb : b^2 = 3/4) (p : Three d) :
    threeG Q (rotateCol d b p) = threeG Q p := by
  simp only [threeG, gauss, rotateCol, Prod.map, rotate, id_eq, ← Real.exp_add]
  congr 1
  rw [quad_expand, quad_expand, neg_sq b, hb]
  ring

lemma threeG_integrable {Q : Mat d} (hQ : Q.PosDef) : Integrable (threeG Q) := by
  have h := gauss_integrable hQ
  exact (h.mul_prod h).mul_prod h

lemma threeG_integral (Q : Mat d) (f : V d → ℝ) :
    (∫ p : Three d, threeG Q p * f p.1.1) =
    (∫ x, gauss Q x * f x) * (∫ x, gauss Q x)^2 := by
  have h :
      (fun p : Three d => threeG Q p * f p.1.1) =
      (fun p : Three d => (gauss Q p.1.1 * f p.1.1 * gauss Q p.1.2) * gauss Q p.2) := by
    funext p
    unfold threeG
    ring
  rw [h, Measure.volume_eq_prod (V d × V d) (V d),
    integral_prod_mul (fun w : V d × V d => gauss Q w.1 * f w.1 * gauss Q w.2)
      (gauss Q), Measure.volume_eq_prod (V d) (V d),
    integral_prod_mul (fun x : V d => gauss Q x * f x) (gauss Q)]
  ring

/-! ## A linear relation for signed densities -/

def Small (f : V d → ℝ) : Prop :=
  Measurable f ∧ ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C

lemma small_mul {f : V d → ℝ} (hf : Small f) {g : V d → ℝ}
    (hg : Integrable g) : Integrable (fun x => g x * f x) := by
  obtain ⟨hm, C, hC⟩ := hf
  exact hg.mul_bdd hm.aestronglyMeasurable (Filter.Eventually.of_forall hC)

lemma small_col {f : V d → ℝ} (hf : Small f) {G : Three d → ℝ}
    (hG : Integrable G) : Integrable (fun p => G p * f p.1.1) := by
  obtain ⟨hm, C, hC⟩ := hf
  exact hG.mul_bdd (hm.comp (measurable_fst.comp measurable_fst)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun p => hC p.1.1)

/-- Equality of the first-column marginal and invariance under the two relevant rotations.
The functions here may be signed. -/
structure Lift (f : V d → ℝ) (G : Three d → ℝ) : Prop where
  int_s : Integrable f
  int_l : Integrable G
  rot : ∀ b : ℝ, b^2 = 3/4 → ∀ p, G (rotateCol d b p) = G p
  first : ∀ F : V d → ℝ, Small F →
    (∫ p : Three d, G p * F p.1.1) = scaleConst d * ∫ x, f x * F x

lemma gauss_lift {Q : Mat d} (hQ : Q.PosDef) :
    Lift (gauss Q) (fun p => Q.det * threeG Q p) := by
  refine ⟨gauss_integrable hQ, (threeG_integrable hQ).const_mul _, ?_, ?_⟩
  · intro b hb p
    rw [gauss_rotate Q hb p]
  · intro F _
    simp only [mul_assoc Q.det, integral_const_mul, threeG_integral]
    rw [← gaussian_factor hQ]
    ring

lemma Lift.add {f g : V d → ℝ} {G H : Three d → ℝ} (hf : Lift f G) (hg : Lift g H) :
    Lift (fun x => f x + g x) (fun p => G p + H p) := by
  refine ⟨hf.int_s.add hg.int_s, hf.int_l.add hg.int_l, ?_, ?_⟩
  · intro b hb p
    rw [hf.rot b hb p, hg.rot b hb p]
  · intro F hF
    simp only [add_mul]
    rw [integral_add (small_col hF hf.int_l) (small_col hF hg.int_l),
      integral_add (small_mul hF hf.int_s) (small_mul hF hg.int_s),
      hf.first F hF, hg.first F hF, mul_add]

lemma Lift.neg {f : V d → ℝ} {G : Three d → ℝ} (hf : Lift f G) :
    Lift (fun x => -f x) (fun p => -G p) := by
  refine ⟨hf.int_s.neg, hf.int_l.neg, ?_, ?_⟩
  · intro b hb p
    rw [hf.rot b hb p]
  · intro F hF
    simp only [neg_mul, integral_neg, hf.first F hF, mul_neg]

def Good (F : V d → ℝ) : Prop :=
  ∀ x y z, x + y + z = 0 → 0 ≤ F x + F y + F z

lemma rotate_sum (b : ℝ) (p : Three d) :
    p.1.1 + (rotateCol d b p).1.1 + (rotateCol d (-b) p).1.1 = 0 := by
  simp only [rotateCol, Prod.map, rotate]
  module

lemma Lift.nonneg {f : V d → ℝ} {G : Three d → ℝ} (hl : Lift f G)
    (hp : ∀ p, 0 ≤ G p) {F : V d → ℝ} (hF : Small F) (h : Good F) :
    0 ≤ ∫ x, f x * F x := by
  let b : ℝ := Real.sqrt (3 / 4)
  have hb : b^2 = 3/4 := Real.sq_sqrt (by norm_num)
  have hn : (-b)^2 = 3/4 := by rw [neg_sq,hb]
  let W (p : Three d) := G p * F p.1.1
  have hi : Integrable W := small_col hF hl.int_l
  have he (r : ℝ) (hr : r^2 = 3/4) :
      (∫ p, W (rotateCol d r p)) = ∫ p, W p := by
    have hm := rotateCol_mp d hr
    have ha : AEStronglyMeasurable W (volume.map (rotateCol d r)) := by
      rw [hm.map_eq]
      exact hi.aestronglyMeasurable
    rw [← integral_map hm.measurable.aemeasurable ha, hm.map_eq]
  have hi1 : Integrable (fun p => W (rotateCol d b p)) :=
    (rotateCol_mp d hb).integrable_comp_of_integrable hi
  have hi2 : Integrable (fun p => W (rotateCol d (-b) p)) :=
    (rotateCol_mp d hn).integrable_comp_of_integrable hi
  have hi3 : Integrable (fun p => W p + W (rotateCol d b p)) := hi.add hi1
  have hsum : 0 ≤ ∫ p, W p + W (rotateCol d b p) + W (rotateCol d (-b) p) := by
    apply integral_nonneg
    intro p
    change 0 ≤ W p + W (rotateCol d b p) + W (rotateCol d (-b) p)
    unfold W
    rw [hl.rot b hb p, hl.rot (-b) hn p, ← mul_add, ← mul_add]
    exact mul_nonneg (hp p) (h _ _ _ (rotate_sum b p))
  rw [integral_add hi3 hi2, integral_add hi hi1, he b hb, he (-b) hn] at hsum
  have hnw : 0 ≤ ∫ p, W p := by linarith
  have hmul : 0 ≤ scaleConst d * ∫ x, f x * F x := (hl.first F hF) ▸ hnw
  exact nonneg_of_mul_nonneg_right hmul (scaleConst_pos d)

/-! ## Finite exponential sums with rate-weighted companions -/

/-- An exponential sum together with the sum obtained by weighting each term
by its nonnegative rate. Coefficients of the original sum may be negative. -/
inductive ExpPair : (ℝ → ℝ) → (ℝ → ℝ) → Prop
  | atom (a : ℝ) (ha : 0 ≤ a) : ExpPair (fun t => Real.exp (-(a*t)))
      (fun t => a * Real.exp (-(a*t)))
  | add {f g F G : ℝ → ℝ} : ExpPair f F → ExpPair g G →
      ExpPair (fun t => f t + g t) (fun t => F t + G t)
  | neg {f F : ℝ → ℝ} : ExpPair f F → ExpPair (fun t => -f t) (fun t => -F t)

lemma ExpPair.shift {f F : ℝ → ℝ} (h : ExpPair f F) (a : ℝ) (ha : 0 ≤ a) :
    ExpPair (fun t => Real.exp (-(a*t)) * f t)
      (fun t => Real.exp (-(a*t)) * (a*f t + F t)) := by
  induction h with
  | atom b hb =>
    convert! ExpPair.atom (a+b) (add_nonneg ha hb) using 1
    · funext t
      rw [← Real.exp_add, add_mul, neg_add]
    · funext t
      rw [← add_mul, mul_left_comm, ← Real.exp_add, add_mul a b t, neg_add]
  | add _ _ ih jk =>
    convert! ih.add jk using 1 <;> funext t <;> ring
  | neg _ ih =>
    convert! ih.neg using 1 <;> funext t <;> ring

def cutoff (a : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  1 - (1 - Real.exp (-(a*t)))^(n+1)

def rate (a : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ((n : ℝ)+1) * a * Real.exp (-(a*t)) * (1-Real.exp (-(a*t)))^n

lemma cutoff_pair (a : ℝ) (ha : 0 ≤ a) (n : ℕ) :
    ExpPair (cutoff a n) (rate a n) := by
  induction n with
  | zero =>
    convert! ExpPair.atom a ha using 1 <;> funext t <;> simp [cutoff,rate]
  | succ n ih =>
    convert! (ih.add (ExpPair.atom a ha)).add (ih.shift a ha).neg using 1
    · funext t
      simp only [cutoff, pow_succ]
      ring
    · funext t
      simp only [cutoff, rate, Nat.cast_succ, pow_succ]
      ring

lemma cutoff_range {a : ℝ} (ha : 0 ≤ a) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    0 < cutoff a n t ∧ cutoff a n t ≤ 1 ∧ 0 ≤ rate a n t := by
  have he : 0 ≤ 1 - Real.exp (-(a*t)) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ha ht)))
  have ht1 : 1 - Real.exp (-(a*t)) < 1 := sub_lt_self _ (Real.exp_pos _)
  refine ⟨sub_pos.mpr (pow_lt_one₀ he ht1 (Nat.succ_ne_zero n)),
    sub_le_self _ (pow_nonneg he _), ?_⟩
  unfold rate
  positivity

/-! ## Positive lifts for products of strip factors -/

def dotSq (v : Col d) (x : V d) : ℝ := (coord v x)^2

def tot (v : Col d) (p : Three d) : ℝ :=
  dotSq v p.1.1 + dotSq v p.1.2 + dotSq v p.2

lemma tot_nonneg (v : Col d) (p : Three d) : 0 ≤ tot v p :=
  add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)

lemma gauss_update (Q : Mat d) (v : Col d) (a : ℝ) (x : V d) :
    gauss (Q + a • rankOne v) x = gauss Q x * Real.exp (-(a * dotSq v x)) := by
  rw [gauss, quad_update, neg_add, Real.exp_add, gauss, dotSq]

lemma threeG_update (Q : Mat d) (v : Col d) (a : ℝ) (p : Three d) :
    threeG (Q + a • rankOne v) p = threeG Q p * Real.exp (-(a * tot v p)) := by
  simp only [threeG, gauss, quad_update, ← Real.exp_add, tot, dotSq]
  congr 1
  ring

lemma threeG_nonneg (Q : Mat d) (p : Three d) : 0 ≤ threeG Q p := by
  unfold threeG gauss
  positivity

/-- The same factors W and D give the lift for every positive definite background Q. -/
structure Background (f : V d → ℝ) (W : Three d → ℝ) (D : Three d → Mat d) : Prop where
  pos : ∀ p, 0 ≤ W p
  psd : ∀ p, (D p).PosSemidef
  rep : ∀ Q : Mat d, Q.PosDef → Lift (fun x => gauss Q x * f x)
    (fun p => (Q + D p).det * W p * threeG Q p)

lemma bg_one (d : ℕ) : Background (d := d) (fun _ => 1) (fun _ => 1) (fun _ => 0) := by
  refine ⟨fun _ => zero_le_one, fun _ => PosSemidef.zero, ?_⟩
  intro Q hQ
  simpa using gauss_lift hQ

lemma Background.extend {f : V d → ℝ} {W : Three d → ℝ} {D : Three d → Mat d}
    (B : Background f W D) {Q : Mat d} (hQ : Q.PosDef) (v : Col d)
    {g j : ℝ → ℝ} (hg : ExpPair g j) :
    Lift (fun x => gauss Q x * f x * g (dotSq v x))
      (fun p => ((Q + D p).det * g (tot v p) +
        ((Q + D p + rankOne v).det - (Q + D p).det) * j (tot v p)) * W p * threeG Q p) := by
  induction hg with
  | atom a ha =>
    convert! B.rep _ (pd_update hQ v ha) using 1
    · funext x
      rw [gauss_update]
      ring
    · funext p
      rw [threeG_update, add_right_comm Q (a • rankOne v) (D p),
        det_update (hQ.add_posSemidef (B.psd p))]
      ring
  | add _ _ ih jk =>
    convert! ih.add jk using 1 <;> funext x <;> ring
  | neg _ ih =>
    convert! ih.neg using 1 <;> funext x <;> ring

def Can (f : V d → ℝ) : Prop := ∃ W D, Background f W D

lemma can_one (d : ℕ) : Can (d := d) (fun _ => 1) := ⟨_, _, bg_one d⟩

lemma Can.factor {f : V d → ℝ} (hc : Can f) (v : Col d) {g j : ℝ → ℝ}
    (hg : ExpPair g j) (hp : ∀ t : ℝ, 0 ≤ t → 0 < g t ∧ 0 ≤ j t) :
    Can (fun x => f x * g (dotSq v x)) := by
  obtain ⟨W, D, B⟩ := hc
  let r (p : Three d) := j (tot v p) / g (tot v p)
  have hr (p : Three d) : 0 ≤ r p := by
    obtain ⟨h1,h2⟩ := hp _ (tot_nonneg v p)
    exact div_nonneg h2 h1.le
  refine ⟨fun p => W p * g (tot v p), fun p => D p + r p • rankOne v, ?_, ?_, ?_⟩
  · intro p
    exact mul_nonneg (B.pos p) (hp _ (tot_nonneg v p)).1.le
  · intro p
    exact (B.psd p).add ((rank_psd v).smul (hr p))
  · intro Q hQ
    convert! B.extend hQ v hg using 1
    · funext x
      exact (mul_assoc _ _ _).symm
    · funext p
      have h0 := (hp _ (tot_nonneg v p)).1
      rw [← add_assoc, det_update (hQ.add_posSemidef (B.psd p))]
      unfold r
      field_simp

lemma Can.cut {f : V d → ℝ} (hc : Can f) (v : Col d) {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    Can (fun x => f x * cutoff a n (dotSq v x)) :=
  hc.factor v (cutoff_pair a ha n) (fun _ ht =>
    ⟨(cutoff_range ha n ht).1, (cutoff_range ha n ht).2.2⟩)

lemma Can.integrable {f : V d → ℝ} (hc : Can f) {Q : Mat d} (hQ : Q.PosDef) :
    Integrable (fun x => gauss Q x * f x) := by
  obtain ⟨W, D, B⟩ := hc
  exact (B.rep Q hQ).int_s

lemma Can.nonneg {f : V d → ℝ} (hc : Can f) {Q : Mat d} (hQ : Q.PosDef)
    {F : V d → ℝ} (hF : Small F) (hg : Good F) :
    0 ≤ ∫ x, gauss Q x * f x * F x := by
  obtain ⟨W, D, B⟩ := hc
  refine (B.rep Q hQ).nonneg ?_ hF hg
  intro p
  exact mul_nonneg (mul_nonneg (hQ.add_posSemidef (B.psd p)).det_pos.le (B.pos p))
    (threeG_nonneg Q p)

/-! ## Pointwise approximation including the boundary of each closed strip -/

/-- The extra n in the exponent forces convergence even on the strip boundary. -/
def count (n : ℕ) : ℕ := ⌈Real.exp ((n : ℝ)^2 + n)⌉₊

def damp (n : ℕ) (t : ℝ) : ℝ := cutoff ((n : ℝ)^2) (count n) t

lemma damp_range (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ damp n t ∧ damp n t ≤ 1 := by
  have h := cutoff_range (sq_nonneg (n : ℝ)) (count n) ht
  exact ⟨h.1.le, h.2.1⟩

lemma damp_lower (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (h : t ≤ 1) :
    1 - Real.exp (-(n : ℝ)) ≤ damp n t := by
  let a := Real.exp (-((n : ℝ)^2 * t))
  have ha : 0 ≤ 1 - a :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (sq_nonneg _) ht)))
  have hn : (n : ℝ) ≤ (↑(count n + 1) : ℝ) * a := by
    calc
      (n : ℝ) ≤ Real.exp n := by linarith [Real.add_one_le_exp (n : ℝ)]
      _ ≤ Real.exp ((n : ℝ)^2 + n) * a := by
        unfold a
        rw [← Real.exp_add, Real.exp_le_exp]
        nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg (n : ℝ))]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        rw [Nat.cast_succ]
        exact (Nat.le_ceil _).trans (le_add_of_nonneg_right zero_le_one)
  unfold damp cutoff
  apply sub_le_sub_left
  calc
    (1-a)^(count n+1) ≤ Real.exp (-a)^(count n+1) :=
      pow_le_pow_left₀ ha (Real.one_sub_le_exp_neg a) _
    _ ≤ _ := by rw [← Real.exp_nat_mul, Real.exp_le_exp, mul_neg]; exact neg_le_neg hn

lemma damp_upper {t : ℝ} (ht : 1 < t) :
    ∀ᶠ n : ℕ in atTop, damp n t ≤ 3 * Real.exp (-(n : ℝ)) := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
    (2 / (t - 1))] with n hn
  have hn' := (div_le_iff₀ (sub_pos.mpr ht)).mp hn
  have h0 : 0 ≤ (n : ℝ) := by positivity
  let a := Real.exp (-((n : ℝ)^2 * t))
  have ha : a ≤ 1 := Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (mul_nonneg (sq_nonneg _) (zero_le_one.trans ht.le)))
  have hcount : (↑(count n + 1) : ℝ) ≤ 3 * Real.exp ((n : ℝ)^2 + n) := by
    rw [Nat.cast_succ]
    unfold count
    have he : 1 ≤ Real.exp ((n : ℝ)^2 + n) := Real.one_le_exp_iff.mpr (by positivity)
    linarith [Nat.ceil_lt_add_one (Real.exp_pos ((n : ℝ)^2 + n)).le]
  calc
    damp n t ≤ (↑(count n + 1) : ℝ) * a := by
      have hs := one_add_mul_le_pow (show -2 ≤ -a by linarith) (count n + 1)
      change 1 - (1 - a) ^ (count n + 1) ≤ _
      rw [sub_eq_add_neg 1 a]
      linarith
    _ ≤ 3 * Real.exp ((n : ℝ)^2 + n) * a :=
      mul_le_mul_of_nonneg_right hcount (Real.exp_pos _).le
    _ ≤ _ := by
      unfold a
      rw [mul_assoc, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      rw [Real.exp_le_exp]
      nlinarith [mul_le_mul_of_nonneg_left hn' h0]

lemma damp_tendsto {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n => damp n t) atTop (𝓝 (if t ≤ 1 then 1 else 0)) := by
  have h0 : Tendsto (fun n : ℕ => Real.exp (-(n : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
  split_ifs with h
  · have h1 : Tendsto (fun n : ℕ => 1 - Real.exp (-(n : ℝ))) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds
      (fun n => damp_lower n ht h) (fun n => (damp_range n ht).2)
  · refine squeeze_zero' (Eventually.of_forall fun n => (damp_range n ht).1)
      (damp_upper (lt_of_not_ge h)) ?_
    simpa using h0.const_mul 3

/-! ## Limits of the bounded weights -/

/-- Closure under sequential limits of uniformly bounded finite products. -/
inductive Weight : (V d → ℝ) → Prop
  | base {f : V d → ℝ} : Can f → (∀ x, ‖f x‖ ≤ 1) → Weight f
  | lim {f : ℕ → V d → ℝ} {g : V d → ℝ} : (∀ n, Weight (f n)) →
      (∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) → Weight g

lemma Weight.bound {f : V d → ℝ} (hf : Weight f) (x : V d) : ‖f x‖ ≤ 1 := by
  induction hf with
  | base _ hb => exact hb x
  | lim _ h ih => exact le_of_tendsto' (h x).norm ih

lemma Weight.damped {f : V d → ℝ} (hf : Weight f) (v : Col d) (n : ℕ) :
    Weight (fun x => f x * damp n (dotSq v x)) := by
  induction hf with
  | base hc hb =>
    refine .base (hc.cut v (sq_nonneg (n : ℝ)) (count n)) ?_
    intro x
    obtain ⟨h0,h1⟩ := damp_range n (show 0 ≤ dotSq v x from sq_nonneg _)
    rw [norm_mul, Real.norm_of_nonneg h0]
    exact mul_le_one₀ (hb x) h0 h1
  | lim _ h ih =>
    exact .lim ih (fun x => (h x).mul_const _)

def strip (v : Col d) : Set (V d) := {x | dotSq v x ≤ 1}

def Admits (S : Set (V d)) : Prop := Weight (S.indicator (fun _ => (1 : ℝ)))

lemma admits_univ (d : ℕ) : Admits (univ : Set (V d)) := by
  unfold Admits
  rw [Set.indicator_univ]
  exact .base (can_one d) (by simp)

lemma Admits.inter {S : Set (V d)} (hS : Admits S) (v : Col d) : Admits (S ∩ strip v) := by
  unfold Admits at *
  refine .lim (fun n => hS.damped v n) ?_
  intro x
  have h := damp_tendsto (show 0 ≤ dotSq v x from sq_nonneg _)
  convert! h.const_mul (S.indicator (fun _ => (1 : ℝ)) x) using 2
  by_cases hx : x ∈ S <;> by_cases hv : dotSq v x ≤ 1 <;>
    simp [Set.indicator, strip, hx, hv]

lemma Weight.test {f : V d → ℝ} (hf : Weight f) {Q : Mat d} (hQ : Q.PosDef)
    {F : V d → ℝ} (hF : Small F) (hg : Good F) :
    AEStronglyMeasurable (fun x => gauss Q x * f x * F x) volume ∧
    0 ≤ ∫ x, gauss Q x * f x * F x := by
  induction hf with
  | base hc _ =>
    exact ⟨(small_mul hF (hc.integrable hQ)).aestronglyMeasurable, hc.nonneg hQ hF hg⟩
  | @lim f g hw h ih =>
    let U (n : ℕ) (x : V d) := gauss Q x * f n x * F x
    let W (x : V d) := gauss Q x * g x * F x
    have hm (n : ℕ) : AEStronglyMeasurable (U n) volume := (ih n).1
    have ht : ∀ᵐ x ∂volume, Tendsto (fun n => U n x) atTop (𝓝 (W x)) :=
      Eventually.of_forall (fun x => ((h x).const_mul _).mul_const _)
    refine ⟨aestronglyMeasurable_of_tendsto_ae atTop hm ht, ?_⟩
    have hb (n : ℕ) : ∀ᵐ x ∂volume, ‖U n x‖ ≤ ‖gauss Q x * F x‖ := by
      apply Eventually.of_forall
      intro x
      unfold U
      rw [mul_right_comm, norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) ((hw n).bound x)
    exact ge_of_tendsto' (tendsto_integral_of_dominated_convergence _
      hm (small_mul hF (gauss_integrable hQ)).norm hb ht) fun n => (ih n).2

lemma admits_iInter (v : ℕ → Col d) : Admits (⋂ i, strip (v i)) := by
  let S (n : ℕ) : Set (V d) := {x | ∀ i < n, x ∈ strip (v i)}
  have hS (n : ℕ) : Admits (S n) := by
    induction n with
    | zero => simpa [S] using admits_univ d
    | succ n ih =>
      have he : S (n+1) = S n ∩ strip (v n) := by
        ext x
        simp only [S, mem_ofPred_eq, mem_inter_iff, Nat.forall_lt_succ_right]
      rw [he]
      exact ih.inter _
  unfold Admits at *
  refine .lim hS ?_
  intro x
  apply tendsto_const_nhds.congr'
  by_cases hx : x ∈ ⋂ i, strip (v i)
  · apply Eventually.of_forall
    intro n
    have hn : x ∈ S n := fun i _ => mem_iInter.mp hx i
    simp only [indicator_of_mem hx, indicator_of_mem hn]
  · obtain ⟨i,hi⟩ := not_forall.mp (mt mem_iInter.mpr hx)
    filter_upwards [eventually_gt_atTop i] with n hn
    have hn' : x ∉ S n := fun h => hi (h i hn)
    rw [indicator_of_notMem hx, indicator_of_notMem hn']

lemma Admits.gauss_test {S : Set (V d)} (hS : Admits S) (hm : MeasurableSet S)
    {Q : Mat d} (hQ : Q.PosDef) {F : V d → ℝ} (hF : Small F) (hg : Good F) :
    0 ≤ ∫ x in S, gauss Q x * F x := by
  have he : S.indicator (fun x => gauss Q x * F x) =
      fun x => gauss Q x * S.indicator (fun _ => (1 : ℝ)) x * F x := by
    funext x
    by_cases hx : x ∈ S <;> simp [hx]
  rw [← integral_indicator hm, he]
  exact (Weight.test hS hQ hF hg).2

/-! ## Representation by countably many strips -/

lemma coord_inner (v : Col d) (x : V d) :
    coord v x = inner ℝ (WithLp.toLp 2 v : V d) x := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, coord, dotProduct_comm]
  simp

lemma strip_closed (v : Col d) : IsClosed (strip v) := by
  have h : Continuous (coord v) := by
    simp_rw [show coord v = fun x => inner ℝ (WithLp.toLp 2 v : V d) x from funext (coord_inner v)]
    fun_prop
  exact isClosed_le (h.pow 2) continuous_const

lemma strip_sep {K : Set (V d)} (hc : IsClosed K) (hv : Convex ℝ K) (hn : K.Nonempty)
    (hs : ∀ y, y ∈ K ↔ -y ∈ K) {x : V d} (hx : x ∉ K) :
    ∃ v : Col d, K ⊆ strip v ∧ x ∉ strip v := by
  obtain ⟨L, a, hL, hax⟩ := geometric_hahn_banach_closed_point hv hc hx
  obtain ⟨y, hy⟩ := hn
  have hzero : (0 : V d) ∈ K := by
    simpa using hv.midpoint_mem hy ((hs y).mp hy)
  have ha : 0 < a := by simpa using hL 0 hzero
  let w := (InnerProductSpace.toDual ℝ (V d)).symm L
  let v : Col d := a⁻¹ • w.ofLp
  have he (z : V d) : coord v z = L z / a := by
    rw [coord, show v = a⁻¹ • w.ofLp from rfl, smul_dotProduct, smul_eq_mul]
    have h : w.ofLp ⬝ᵥ z.ofLp = L z := by
      change coord w.ofLp z = _
      rw [coord_inner]
      exact InnerProductSpace.toDual_symm_apply
    rw [h, div_eq_inv_mul]
  refine ⟨v, ?_, ?_⟩
  · intro z hz
    change (coord v z)^2 ≤ 1
    rw [sq_le_one_iff_abs_le_one, he, abs_div, abs_of_pos ha, div_le_iff₀ ha, one_mul, abs_le]
    have hneg := hL (-z) ((hs z).mp hz)
    rw [map_neg] at hneg
    exact ⟨by linarith, (hL z hz).le⟩
  · change ¬ (coord v x)^2 ≤ 1
    rw [sq_le_one_iff_abs_le_one, he]
    exact not_le_of_gt (lt_of_lt_of_le ((one_lt_div ha).mpr hax) (le_abs_self _))

lemma admits_convex {K : Set (V d)} (hc : IsClosed K) (hv : Convex ℝ K) (hn : K.Nonempty)
    (hs : ∀ y, y ∈ K ↔ -y ∈ K) : Admits K := by
  let I := {v : Col d // K ⊆ strip v}
  let U (v : I) := (strip v.val)ᶜ
  obtain ⟨T, hT, he⟩ := TopologicalSpace.isOpen_iUnion_countable U
    (fun v => (strip_closed v.val).isOpen_compl)
  have hzero : K ⊆ strip (0 : Col d) := by
    intro x _
    change (coord 0 x)^2 ≤ 1
    simp [coord]
  let w : I := ⟨0, hzero⟩
  obtain ⟨f, hf⟩ := (hT.insert w).exists_eq_range (insert_nonempty _ _)
  have heq : K = ⋂ i, strip (f i).val := by
    ext x
    constructor
    · exact fun hx => mem_iInter.mpr fun i => (f i).property hx
    · intro hx
      by_contra h
      obtain ⟨v, hK, hnot⟩ := strip_sep hc hv hn hs h
      have hu : x ∈ ⋃ v, U v := mem_iUnion.mpr ⟨⟨v, hK⟩, hnot⟩
      rw [← he] at hu
      obtain ⟨j, hj, hjx⟩ := mem_iUnion₂.mp hu
      have hj' : j ∈ range f := hf ▸ (show j ∈ insert w T from mem_insert_of_mem w hj)
      obtain ⟨i, rfl⟩ := hj'
      exact hjx (mem_iInter.mp hx i)
  rw [heq]
  exact admits_iInter _

/-! ## Removal of the background and conclusion -/

/-- Remove the positive background by dominated convergence on a finite-volume set. -/
lemma Admits.test {S : Set (V d)} (hS : Admits S) (hm : MeasurableSet S)
    (hvol : volume S ≠ ∞) {F : V d → ℝ} (hF : Small F) (hg : Good F) :
    0 ≤ ∫ x in S, F x := by
  let a (n : ℕ) := 1 / ((n : ℝ) + 1)
  let Q (n : ℕ) := a n • (1 : Mat d)
  have ha (n : ℕ) : 0 < a n := by unfold a; positivity
  have hp (n : ℕ) : (Q n).PosDef := PosDef.one.smul (ha n)
  have ht : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let U (n : ℕ) (x : V d) := gauss (Q n) x * F x
  obtain ⟨C, hC⟩ := hF.2
  have hmeas (n : ℕ) : AEStronglyMeasurable (U n) (volume.restrict S) :=
    (small_mul hF (gauss_integrable (hp n))).restrict.aestronglyMeasurable
  have hb (n : ℕ) : ∀ᵐ x ∂volume.restrict S, ‖U n x‖ ≤ C := by
    apply Eventually.of_forall
    intro x
    have hle : gauss (Q n) x ≤ 1 := by
      unfold Q
      rw [gauss, Real.exp_le_one_iff, neg_nonpos, quad_smul, quad_eye]
      exact mul_nonneg (ha n).le (sq_nonneg _)
    unfold U
    rw [norm_mul, Real.norm_of_nonneg (show 0 ≤ gauss (Q n) x from (Real.exp_pos _).le)]
    exact (mul_le_of_le_one_left (norm_nonneg _) hle).trans (hC x)
  have hlim : ∀ᵐ x ∂volume.restrict S, Tendsto (fun n => U n x) atTop (𝓝 (F x)) := by
    apply Eventually.of_forall
    intro x
    have h1 : Tendsto (fun n => gauss (Q n) x) atTop (𝓝 1) := by
      simp only [gauss, Q, quad_smul, quad_eye]
      simpa using (ht.mul_const (‖x‖^2)).neg.rexp
    simpa [U] using h1.mul_const (F x)
  exact ge_of_tendsto' (tendsto_integral_of_dominated_convergence (fun _ => C) hmeas
    (integrableOn_const hvol) hb hlim) fun n => hS.gauss_test hm (hp n) hF hg

/-- A bounded extension on the complement enforces the triple inequality everywhere. -/
lemma extend_test {K : Set (V d)} (hK : IsCompact K) (f : C(V d, ℝ))
    (hf : ∀ a ∈ K, ∀ b ∈ K, ∀ c ∈ K, a + b + c = 0 → 0 ≤ f a + f b + f c) :
    ∃ F : V d → ℝ, Small F ∧ Good F ∧ ∀ x ∈ K, F x = f x := by
  classical
  obtain ⟨R, hR⟩ := hK.bddAbove_image (map_continuous f).norm.continuousOn
  let C := max R 0
  have hC : 0 ≤ C := le_max_right _ _
  have hb (x : V d) (hx : x ∈ K) : ‖f x‖ ≤ C :=
    (show ‖f x‖ ≤ R from hR ⟨x, hx, rfl⟩).trans (le_max_left _ _)
  let F := K.piecewise (⇑f) (fun _ => 2*C)
  have hin (x : V d) (hx : x ∈ K) : F x = f x := by simp [F, hx]
  have hout (x : V d) (hx : x ∉ K) : F x = 2*C := by simp [F, hx]
  have hl (x : V d) : -C ≤ F x := by
    by_cases h : x ∈ K
    · rw [hin x h]
      exact (abs_le.mp (by simpa [Real.norm_eq_abs] using hb x h)).1
    · rw [hout x h]
      linarith
  refine ⟨F, ⟨?_, 2*C, ?_⟩, ?_, hin⟩
  · exact (map_continuous f).measurable.piecewise hK.isClosed.measurableSet measurable_const
  · intro x
    by_cases h : x ∈ K
    · rw [hin x h]
      linarith [hb x h]
    · rw [hout x h, Real.norm_of_nonneg (by positivity)]
  · intro x y z he
    by_cases hx : x ∈ K
    · by_cases hy : y ∈ K
      · by_cases hz : z ∈ K
        · rw [hin x hx, hin y hy, hin z hz]
          exact hf x hx y hy z hz he
        · rw [hout z hz]
          linarith [hl x, hl y]
      · rw [hout y hy]
        linarith [hl x, hl z]
    · rw [hout x hx]
      linarith [hl y, hl z]

theorem body_test {K : Set (V d)} (hK : IsConvexBody K)
    (hs : ∀ x, x ∈ K ↔ -x ∈ K) : SingleTest K (uniformOn K) := by
  intro f hf
  obtain ⟨F, hF, hg, he⟩ := extend_test hK.1 f hf
  have hm := hK.1.isClosed.measurableSet
  have ha := admits_convex hK.1.isClosed hK.2.1 (hK.2.2.mono interior_subset) hs
  have hi := ha.test hm hK.1.measure_ne_top hF hg
  have heq : (∫ x in K, f x) = ∫ x in K, F x := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hm] with x hx
    exact (he x hx).symm
  rw [uniformOn, integral_smul_measure, smul_eq_mul, heq]
  exact mul_nonneg ENNReal.toReal_nonneg hi

/-- The dimension bound in the original question is unnecessary. -/
theorem all_dimensions (d : ℕ) (K : Set (V d)) (hK : IsConvexBody K)
    (hs : ∀ x, x ∈ K ↔ -x ∈ K) : Mixed (uniformOn K) := by
  let _ := uniform_prob hK
  exact mixed_of_singleTest hK.1 (uniform_integrable hK) (body_test hK hs)

end FinanceProof
end

theorem OMA.solution : type_of% @OMA.S_finance_symmetric_body_three_copies.main := by
  intro d K _ hK hs
  exact FinanceProof.all_dimensions d K hK hs
