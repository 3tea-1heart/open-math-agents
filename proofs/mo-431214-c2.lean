import OMAStatements.S_mo_431214_c2

open MeasureTheory Finset

namespace OMA.P_mo_431214_c2

lemma convex_aux {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {S : Set E}
    (hS : Convex ℝ S) (hU : UniqueDiffOn ℝ S) {f : E → ℝ} (hf : ContDiffOn ℝ 2 f S) {M : ℝ}
    (hM : ∀ x ∈ S, ‖iteratedFDerivWithin ℝ 2 f S x‖ ≤ M) :
    ConvexOn ℝ S (fun x => f x + M / 2 * ‖x‖ ^ 2) := by
  refine ⟨hS, fun a ha b hb p q hp hq hpq => ?_⟩
  set u := b - a with hu
  set l : ℝ → E := fun s => a + s • u with hl
  have hmap : Set.MapsTo l (Set.Icc 0 1) S := by
    intro s hs
    have := hS ha hb (sub_nonneg.2 hs.2) hs.1 (by ring)
    convert this using 1
    simp only [hl, hu, smul_sub, sub_smul, one_smul]; abel
  have hld : ∀ s, HasDerivAt l u s := by
    intro s
    have := ((hasDerivAt_id s).smul_const u).const_add a
    rw [one_smul] at this
    exact this
  have hint : interior (Set.Icc (0:ℝ) 1) ⊆ Set.Icc 0 1 := interior_subset
  have hf1 : ContDiffOn ℝ 1 (fderivWithin ℝ f S) S := hf.fderivWithin hU (by norm_num)
  have hconv : ConvexOn ℝ (Set.Icc (0:ℝ) 1) (fun s => f (l s) + M / 2 * ‖l s‖ ^ 2) := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 1)
      (f' := fun s => fderivWithin ℝ f S (l s) u + M / 2 * (2 * inner ℝ (l s) u))
      (f'' := fun s => fderivWithin ℝ (fderivWithin ℝ f S) S (l s) u u + M / 2 * (2 * inner ℝ u u))
      ?_ ?_ ?_ ?_
    · refine (hf.continuousOn.comp (by fun_prop) hmap).add (by fun_prop)
    · intro s hs
      have hs' := hint hs
      refine HasDerivWithinAt.add ?_ ?_
      · exact ((hf.differentiableOn (by norm_num) (l s) (hmap hs')).hasFDerivWithinAt).comp_hasDerivWithinAt s
          (hld s).hasDerivWithinAt (hmap.mono_left hint)
      · exact ((hld s).norm_sq.const_mul (M/2)).hasDerivWithinAt
    · intro s hs
      have hs' := hint hs
      refine HasDerivWithinAt.add ?_ ?_
      · have := ((hf1.differentiableOn (by norm_num) (l s) (hmap hs')).hasFDerivWithinAt).comp_hasDerivWithinAt s
          (hld s).hasDerivWithinAt (hmap.mono_left hint)
        simpa using this.clm_apply (hasDerivWithinAt_const s _ u)
      · have := ((hld s).inner ℝ (hasDerivAt_const s u))
        simpa using ((this.const_mul 2).const_mul (M/2)).hasDerivWithinAt
    · intro s hs
      have hx := hmap (hint hs)
      have h1 := iteratedFDerivWithin_two_apply f hU hx ![u, u]
      have h2 := (iteratedFDerivWithin ℝ 2 f S (l s)).le_opNorm ![u, u]
      rw [h1] at h2
      simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs] at h2
      have h3 := (abs_le.1 h2).1
      have h4 : ‖iteratedFDerivWithin ℝ 2 f S (l s)‖ * (‖u‖ * ‖u‖) ≤ M * (‖u‖ * ‖u‖) :=
        mul_le_mul_of_nonneg_right (hM _ hx) (by positivity)
      rw [real_inner_self_eq_norm_sq]
      nlinarith
  have := hconv.2 (x := 0) (by simp) (y := 1) (by simp) hp hq hpq
  have e0 : l 0 = a := by simp [hl]
  have e1 : l 1 = b := by simp [hl, hu]
  have e2 : l (p • 0 + q • 1) = p • a + q • b := by
    have : p = 1 - q := by linarith
    subst this
    simp only [hl, hu, smul_sub, sub_smul, one_smul, smul_eq_mul, mul_zero, mul_one, zero_add]; abel
  simp only [e0, e1, e2] at this
  exact this

lemma sym_sum {m : ℕ} (F : Fin m → Fin m → ℝ) (hs : ∀ i j, F i j = F j i) (h0 : ∀ i, F i i = 0) :
    ∑ i, ∑ j, F i j = 2 * ∑ i, ∑ j ∈ Finset.Ioi i, F i j := by
  have h1 : ∀ i, ∑ j ∈ Finset.Ioi i, F i j = ∑ j, if i < j then F i j else 0 := by
    intro i
    rw [← Finset.sum_filter]; congr 1; ext j; simp
  simp_rw [h1]
  have h2 : ∑ i, ∑ j, (if i < j then F i j else 0) = ∑ i, ∑ j, (if j < i then F i j else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hs]
  rw [two_mul]
  nth_rewrite 2 [h2]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h | h | h
  · simp [h, h.not_gt]
  · subst h; simp [h0]
  · simp [h, h.not_gt]

lemma var_id {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}
    (w : Fin m → ℝ) (hw : ∑ i, w i = 1) (v : Fin m → E) :
    ∑ i, w i * ‖v i‖ ^ 2 - ‖∑ i, w i • v i‖ ^ 2 =
      ∑ i, ∑ j ∈ Finset.Ioi i, w i * w j * ‖v i - v j‖ ^ 2 := by
  have h := sym_sum (fun i j => w i * w j * ‖v i - v j‖ ^ 2)
    (fun i j => by rw [norm_sub_rev]; ring) (fun i => by simp)
  have h1 : ‖∑ i, w i • v i‖ ^ 2 = ∑ i, ∑ j, w i * w j * inner ℝ (v i) (v j) := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right]; ring
  have h2 : ∑ i, ∑ j, w i * w j * ‖v i - v j‖ ^ 2 =
      2 * ∑ i, w i * ‖v i‖ ^ 2 - 2 * ∑ i, ∑ j, w i * w j * inner ℝ (v i) (v j) := by
    have e1 : ∑ i, ∑ j, w i * w j * ‖v i‖ ^ 2 = ∑ i, w i * ‖v i‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      calc _ = (∑ j, w j) * (w i * ‖v i‖ ^ 2) := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
        _ = _ := by rw [hw, one_mul]
    have e2 : ∑ i, ∑ j, w i * w j * ‖v j‖ ^ 2 = ∑ i, w i * ‖v i‖ ^ 2 := by
      rw [Finset.sum_comm, ← e1]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    calc _ = ∑ i, ∑ j, w i * w j * ‖v i‖ ^ 2 + ∑ i, ∑ j, w i * w j * ‖v j‖ ^ 2
          - 2 * ∑ i, ∑ j, w i * w j * inner ℝ (v i) (v j) := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [norm_sub_sq_real]; ring
      _ = _ := by rw [e1, e2]; ring
  linarith

lemma quad_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {S : Set E}
    (hU : UniqueDiffOn ℝ S) {M : ℝ} (hM : 0 ≤ M) (x : E) (hx : x ∈ S) :
    ‖iteratedFDerivWithin ℝ 2 (fun x : E => M / 2 * ‖x‖ ^ 2) S x‖ ≤ M := by
  refine ContinuousMultilinearMap.opNorm_le_bound hM fun m => ?_
  rw [iteratedFDerivWithin_two_apply _ hU hx]
  have h1 : ∀ y : E, HasFDerivAt (fun x : E => M / 2 * ‖x‖ ^ 2) (M • (innerSL ℝ y : E →L[ℝ] ℝ)) y := by
    intro y
    refine ((hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_mul (M/2)).congr_fderiv ?_
    ext z; simp; ring
  have h2 : ∀ y ∈ S, fderivWithin ℝ (fun x : E => M / 2 * ‖x‖ ^ 2) S y = M • innerSL ℝ y :=
    fun y hy => (h1 y).hasFDerivWithinAt.fderivWithin (hU y hy)
  let J : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
  have h3 : HasFDerivAt (fun y : E => M • J y) (M • J) x := J.hasFDerivAt.const_smul M
  rw [fderivWithin_congr h2 (h2 x hx), h3.hasFDerivWithinAt.fderivWithin (hU x hx)]
  simp only [Fin.prod_univ_two, smul_apply, smul_eq_mul, norm_mul, Real.norm_eq_abs, abs_of_nonneg hM]
  exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hM


def T (n : ℕ) (s : ℝ) : Set (Fin n → ℝ) := {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ s}

lemma measT (n : ℕ) (s : ℝ) : MeasurableSet (T n s) := by
  unfold T
  measurability

lemma volT (n : ℕ) : ∀ s : ℝ, 0 ≤ s → volume (T n s) = ENNReal.ofReal (s ^ n / n.factorial) := by
  induction n with
  | zero =>
    intro s hs
    have : T 0 s = Set.univ := by ext x; simp [T, hs]
    rw [this, volume_pi, Measure.pi_of_empty]; simp
  | succ n ih =>
    intro s hs
    have mp := volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
    set R : Set (ℝ × (Fin n → ℝ)) := {q | 0 ≤ q.1 ∧ (∀ i, 0 ≤ q.2 i) ∧ ∑ i, q.2 i ≤ s - q.1} with hR
    have hRm : MeasurableSet R := by
      have e : R = {q : ℝ × (Fin n → ℝ) | 0 ≤ q.1} ∩ ((⋂ i, {q | 0 ≤ q.2 i}) ∩
          {q | ∑ i, q.2 i ≤ s - q.1}) := by ext q; simp [hR]
      rw [e]
      apply IsClosed.measurableSet
      exact (isClosed_le (by fun_prop) (by fun_prop)).inter
        ((isClosed_iInter fun i => isClosed_le (by fun_prop) (by fun_prop)).inter
          (isClosed_le (by fun_prop) (by fun_prop)))
    have h1 : T (n+1) s = (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0) ⁻¹' R := by
      ext x
      simp only [T, hR, Set.mem_ofPred_eq, Set.mem_preimage, MeasurableEquiv.piFinSuccAbove_apply,
        Fin.forall_fin_succ, Fin.sum_univ_succ, Fin.insertNthEquiv_symm_apply, Fin.removeNth,
        Fin.succAbove_zero]
      constructor
      · rintro ⟨⟨a, b⟩, c⟩; exact ⟨a, b, by linarith⟩
      · rintro ⟨a, b, c⟩; exact ⟨⟨a, b⟩, by linarith⟩
    rw [h1, mp.measure_preimage_equiv, Measure.volume_eq_prod, Measure.prod_apply hRm]
    have h2 : ∀ y : ℝ, volume (Prod.mk y ⁻¹' R) =
        (Set.Icc 0 s).indicator (fun y => ENNReal.ofReal ((s - y) ^ n / n.factorial)) y := by
      intro y
      by_cases hy : y ∈ Set.Icc 0 s
      · rw [Set.indicator_of_mem hy, ← ih (s - y) (by linarith [hy.2])]
        congr 1
        ext x; simp [hR, T, hy.1]
      · rw [Set.indicator_of_notMem hy]
        have : Prod.mk y ⁻¹' R = ∅ := by
          ext x
          simp only [hR, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨a, b, c⟩
          have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => b i
          exact hy ⟨a, by linarith⟩
        rw [this]; simp
    simp_rw [h2]
    rw [lintegral_indicator measurableSet_Icc, ← ofReal_integral_eq_lintegral_ofReal]
    · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hs,
        intervalIntegral.integral_div, intervalIntegral.integral_comp_sub_left (fun x => x ^ n)]
      rw [integral_pow, Nat.factorial_succ]
      congr 1
      push_cast
      field_simp
      simp
    · exact (Continuous.integrableOn_Icc (by fun_prop))
    · refine (ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ fun y hy => ?_)
      have : 0 ≤ s - y := by linarith [hy.2]
      show (0:ℝ) ≤ _
      positivity

variable {n : ℕ}
abbrev EE (n : ℕ) := EuclideanSpace ℝ (Fin n)

instance csm (n : ℕ) : ContinuousSMul ℝ (EE n) := IsBoundedSMul.continuousSMul

/-- edge matrix -/
def A (v : Fin (n + 1) → EE n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i k => v k.succ i - v 0 i

noncomputable def L (v : Fin (n + 1) → EE n) : EE n →ₗ[ℝ] EE n :=
  Matrix.toLin (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (A v)

lemma L_apply (v : Fin (n + 1) → EE n) (y : EE n) :
    L v y = ∑ k, y k • (v k.succ - v 0) := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.sum_repr y]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, L, Matrix.toLin_self]
  congr 1
  ext i
  simp [A, Finset.sum_apply, Pi.single_apply]

lemma hull_eq (v : Fin (n + 1) → EE n) :
    convexHull ℝ (Set.range v) = (fun x => v 0 + x) '' (L v '' ((WithLp.ofLp) ⁻¹' T n 1)) := by
  apply Set.Subset.antisymm
  · apply convexHull_min
    · rintro _ ⟨i, rfl⟩
      refine Fin.cases ?_ (fun k => ?_) i
      · exact ⟨0, ⟨0, by simp [T], by simp⟩, by simp⟩
      · refine ⟨v k.succ - v 0, ⟨EuclideanSpace.single k 1, ⟨fun i => ?_, ?_⟩, ?_⟩, by simp⟩
        · simp only [PiLp.single_apply]; split_ifs <;> norm_num
        · simp
        · rw [L_apply]; simp
    · apply Convex.translate
      apply Convex.linear_image
      intro x hx y hy a b ha hb hab
      refine ⟨fun i => ?_, ?_⟩
      · have := hx.1 i; have := hy.1 i
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; positivity
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
        have h1 := hx.2; have h2 := hy.2
        nlinarith
  · rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    have hc := convex_convexHull ℝ (Set.range v)
    have := hc.sum_mem (t := Finset.univ) (w := Fin.cons (1 - ∑ k, y k) (fun k => y k)) (z := v)
      (fun i _ => by
        refine Fin.cases ?_ (fun k => ?_) i
        · have := hy.2; simp only [Fin.cons_zero]; linarith
        · simpa using hy.1 k)
      (by rw [Fin.sum_univ_succ]; simp)
      (fun i _ => subset_convexHull ℝ _ ⟨i, rfl⟩)
    convert this using 1
    rw [Fin.sum_univ_succ, L_apply]
    simp only [Fin.cons_zero, Fin.cons_succ, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, sub_smul, one_smul]
    abel

lemma vol_hull (v : Fin (n + 1) → EE n) :
    volume.real (convexHull ℝ (Set.range v)) = |(A v).det| / n.factorial := by
  rw [hull_eq, Measure.real, Set.image_add_left, measure_preimage_add, Measure.addHaar_image_linearMap,
    (show volume ((WithLp.ofLp : EE n → _) ⁻¹' T n 1) = volume (T n 1) from
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).measure_preimage
      (measT n 1).nullMeasurableSet), volT n 1 zero_le_one, L, LinearMap.det_toLin]
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_ofReal (by positivity)]
  simp [div_eq_mul_inv]

lemma det_eq (v : Fin (n + 1) → EE n) :
    |(Matrix.of fun i j => Fin.snoc (α := fun _ => ℝ) (fun k => v j k) 1 i :
      Matrix (Fin (n+1)) (Fin (n+1)) ℝ).det| = |(A v).det| := by
  set B : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
    Matrix.of fun i j => Fin.snoc (α := fun _ => ℝ) (fun k => v j k) 1 i with hB
  set C : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
    Matrix.of fun i j => B i j - (if j = 0 then 0 else B i 0) with hC
  have h : C.det = B.det := by
    rw [← Matrix.det_transpose C, ← Matrix.det_transpose B]
    refine Matrix.det_eq_of_forall_row_eq_smul_add_const (fun j => if j = 0 then 0 else -1) 0 (by simp) ?_
    intro i j
    simp only [hC, Matrix.transpose_apply, Matrix.of_apply]
    split_ifs <;> ring
  rw [← h, Matrix.det_succ_row C (Fin.last n), Fin.sum_univ_succ, Finset.sum_eq_zero]
  · have h3 : C.submatrix (Fin.last n).succAbove (Fin.succAbove 0) = A v := by
      ext i k
      simp [hC, hB, A, Fin.snoc_castSucc, Fin.succ_ne_zero]
    rw [h3]
    simp [hC, hB, abs_mul, abs_pow]
  · intro k _
    simp [hC, hB, Fin.succ_ne_zero]



def SS (b : AffineBasis (Fin (n + 1)) ℝ (EE n)) : Set (EE n) := {x | ∀ i, 0 ≤ b.coord i x}

lemma hull_SS (b : AffineBasis (Fin (n + 1)) ℝ (EE n)) : convexHull ℝ (Set.range b) = SS b := by
  rw [b.convexHull_eq_nonneg_coord]; rfl

lemma SS_compact (b : AffineBasis (Fin (n + 1)) ℝ (EE n)) : IsCompact (SS b) := by
  rw [← hull_SS]; exact (Set.finite_range b).isCompact_convexHull (𝕜 := ℝ)

lemma coord_cont (b : AffineBasis (Fin (n + 1)) ℝ (EE n)) (i) : Continuous (b.coord i) :=
  continuous_barycentric_coord b i

lemma coord_combo (b : AffineBasis (Fin (n + 1)) ℝ (EE n)) (i j) (s : ℝ) (x : EE n) :
    b.coord j (s • b i + (1 - s) • x) = s * (if j = i then 1 else 0) + (1 - s) * b.coord j x := by
  rw [Convex.combo_affine_apply (by ring), b.coord_apply]; rfl

lemma cut (b : AffineBasis (Fin (n + 1)) ℝ (EE n)) (i) (s : ℝ) (h0 : 0 ≤ s) (h1 : s < 1)
    (h : EE n → ℝ) :
    ∫ x in SS b ∩ {x | s ≤ b.coord i x}, h x = (1 - s) ^ n * ∫ x in SS b, h (s • b i + (1 - s) • x) := by
  have hr : 0 < 1 - s := by linarith
  have hm1 : MeasurableSet (SS b) := (SS_compact b).measurableSet
  have hm2 : MeasurableSet (SS b ∩ {x | s ≤ b.coord i x}) :=
    hm1.inter (isClosed_le continuous_const (coord_cont b i)).measurableSet
  rw [← integral_indicator hm1, ← integral_indicator hm2]
  set F := (SS b ∩ {x | s ≤ b.coord i x}).indicator h with hF
  have e1 : ∀ x, (SS b).indicator (fun x => h (s • b i + (1 - s) • x)) x =
      F (s • b i + (1 - s) • x) := by
    intro x
    have : x ∈ SS b ↔ (s • b i + (1 - s) • x) ∈ SS b ∩ {x | s ≤ b.coord i x} := by
      simp only [SS, Set.mem_inter_iff, Set.mem_ofPred_eq, coord_combo]
      constructor
      · intro hx
        refine ⟨fun j => ?_, ?_⟩
        · have := hx j
          split_ifs <;> positivity
        · have := mul_nonneg hr.le (hx i)
          simp; linarith
      · rintro ⟨hx, hi⟩ j
        by_cases hj : j = i
        · subst hj
          simp only [if_true, mul_one] at hi
          exact nonneg_of_mul_nonneg_right (by linarith) hr
        · have := hx j
          simp only [hj, if_false, mul_zero, zero_add] at this
          exact nonneg_of_mul_nonneg_right this hr
    by_cases hx : x ∈ SS b
    · rw [Set.indicator_of_mem hx, hF, Set.indicator_of_mem (this.1 hx)]
    · rw [Set.indicator_of_notMem hx, hF, Set.indicator_of_notMem (fun h => hx (this.2 h))]
  simp_rw [e1]
  rw [Measure.integral_comp_smul volume (fun y => F (s • b i + y)) (1 - s),
    integral_add_left_eq_self F, finrank_euclideanSpace_fin, abs_of_pos (by positivity), smul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

lemma coord_sum (b : AffineBasis (Fin (n + 1)) ℝ (EE n)) (x) : ∑ i, b.coord i x = 1 :=
  b.sum_coord_apply_eq_one x

lemma moment (b : AffineBasis (Fin (n + 1)) ℝ (EE n)) (i) (k : ℕ) (h : EE n → ℝ)
    (hc : Continuous h)
    (hh : ∀ s x, h (s • b i + (1 - s) • x) = (1 - s) ^ k * h x) :
    ∫ x in SS b, b.coord i x * h x = (∫ x in SS b, h x) / (n + k + 1) := by
  have hm1 : MeasurableSet (SS b) := (SS_compact b).measurableSet
  have hint : IntegrableOn h (SS b) := hc.continuousOn.integrableOn_compact (SS_compact b)
  have : IsFiniteMeasure (volume.restrict (SS b)) := ⟨by
    rw [Measure.restrict_apply_univ]; exact (SS_compact b).measure_lt_top⟩
  let G : EE n → ℝ → ℝ := fun x s => if s ≤ b.coord i x then h x else 0
  have s1 : ∫ x in SS b, b.coord i x * h x = ∫ x in SS b, ∫ s in Set.Ioc (0:ℝ) 1, G x s := by
    refine setIntegral_congr_fun hm1 fun x hx => ?_
    have hx0 : 0 ≤ b.coord i x := hx i
    have hx1 : b.coord i x ≤ 1 := by
      rw [← coord_sum b x]
      exact Finset.single_le_sum (f := fun i => b.coord i x) (fun j _ => hx j) (Finset.mem_univ i)
    have : ∀ s, G x s = (Set.Iic (b.coord i x)).indicator (fun _ => h x) s := by
      intro s; simp [G, Set.indicator]
    simp_rw [this]
    rw [setIntegral_indicator measurableSet_Iic, Set.Ioc_inter_Iic, min_eq_right hx1]
    simp [hx0]
  have s2 : ∫ x in SS b, ∫ s in Set.Ioc (0:ℝ) 1, G x s = ∫ s in Set.Ioc (0:ℝ) 1, ∫ x in SS b, G x s := by
    apply integral_integral_swap
    have hcl : MeasurableSet {p : EE n × ℝ | p.2 ≤ b.coord i p.1} :=
      (isClosed_le continuous_snd ((coord_cont b i).comp continuous_fst)).measurableSet
    have := (Integrable.comp_fst (ν := volume.restrict (Set.Ioc (0:ℝ) 1)) hint).indicator hcl
    refine this.congr (ae_of_all _ fun p => ?_)
    simp [G, Set.indicator, Function.uncurry]
  have s3 : ∫ s in Set.Ioc (0:ℝ) 1, ∫ x in SS b, G x s =
      ∫ s in Set.Ioc (0:ℝ) 1, (1 - s) ^ (n + k) * ∫ x in SS b, h x := by
    rw [integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
    have : ∀ x, G x s = ({x | s ≤ b.coord i x}).indicator h x := by
      intro x; simp [G, Set.indicator]
    simp_rw [this]
    rw [setIntegral_indicator (isClosed_le continuous_const (coord_cont b i)).measurableSet,
      cut b i s hs.1.le hs.2]
    simp_rw [hh]
    rw [integral_const_mul]; ring
  rw [s1, s2, s3, integral_mul_const, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_sub_left (fun x => x ^ (n + k)), integral_pow]
  simp
  ring

lemma m1 (b : AffineBasis (Fin (n + 1)) ℝ (EE n)) (i) :
    ∫ x in SS b, b.coord i x = volume.real (SS b) / (n + 1) := by
  have := moment b i 0 (fun _ => 1) continuous_const (by simp)
  simpa using this

lemma m2 (b : AffineBasis (Fin (n + 1)) ℝ (EE n)) (i j) (hij : i ≠ j) :
    ∫ x in SS b, b.coord i x * b.coord j x = volume.real (SS b) / ((n + 1) * (n + 2)) := by
  have := moment b i 1 (b.coord j) (coord_cont b j)
    (by intro s x; rw [coord_combo]; simp [hij.symm])
  rw [this, m1, div_div]; push_cast; ring

open OMA.S_mo_431214_c2 in
lemma greatest (v : Fin (n + 1) → EE n) (hv : AffineIndependent ℝ v) (M : ℝ) (hM : 0 ≤ M) :
    IsGreatest (errors v M) (M * volume.real (simplex v) *
      (∑ i, ∑ j ∈ Finset.Ioi i, ‖v i - v j‖ ^ 2) / (2 * (n + 1) * (n + 2))) := by
  have htop : affineSpan ℝ (Set.range v) = ⊤ := by
    rw [hv.affineSpan_eq_top_iff_card_eq_finrank_add_one]; simp
  let b : AffineBasis (Fin (n + 1)) ℝ (EE n) := ⟨v, hv, htop⟩
  have hbv : ∀ i, b i = v i := fun i => rfl
  have hS : simplex v = SS b := hull_SS b
  have hconv : Convex ℝ (SS b) := by rw [← hS]; exact convex_convexHull ℝ _
  have hU : UniqueDiffOn ℝ (SS b) := by
    refine uniqueDiffOn_convex hconv ?_
    rw [← hS]
    exact interior_convexHull_nonempty_iff_affineSpan_eq_top.2 htop
  have hm : MeasurableSet (SS b) := (SS_compact b).measurableSet
  have hint : ∀ g : EE n → ℝ, ContinuousOn g (SS b) → IntegrableOn g (SS b) :=
    fun g hg => hg.integrableOn_compact (SS_compact b)
  have hcc := coord_cont b
  have hvS : ∀ i, v i ∈ SS b := fun i => by rw [← hS]; exact subset_convexHull ℝ _ ⟨i, rfl⟩
  have hrep : ∀ x, ∑ i, b.coord i x • v i = x := fun x => b.linear_combination_coord_eq_self x
  -- the rule is the integral of the interpolant
  have htrap : ∀ f : EE n → ℝ, trapezoid v f = ∫ x in SS b, ∑ i, b.coord i x * f (v i) := by
    intro f
    rw [integral_finsetSum _ (fun i _ => hint (fun x => b.coord i x * f (v i)) (by fun_prop))]
    simp_rw [integral_mul_const, m1]
    rw [← Finset.mul_sum, ← hS, trapezoid, vertexMatrix, det_eq, simplex, vol_hull, Nat.factorial_succ]
    push_cast
    field_simp
  have herr : ∀ f : EE n → ℝ, ContinuousOn f (SS b) → (∫ x in simplex v, f x) - trapezoid v f =
      ∫ x in SS b, (f x - ∑ i, b.coord i x * f (v i)) := by
    intro f hf
    rw [htrap, hS, integral_sub (hint _ hf)]
    exact hint _ (by fun_prop)
  set Q : EE n → ℝ := fun x => ∑ i, b.coord i x * ‖v i‖ ^ 2 - ‖x‖ ^ 2 with hQ
  have hQc : Continuous Q := by fun_prop
  have hQe : ∀ x, Q x = ∑ i, ∑ j ∈ Finset.Ioi i, b.coord i x * b.coord j x * ‖v i - v j‖ ^ 2 := by
    intro x
    rw [← var_id (fun i => b.coord i x) (coord_sum b x) v, hrep]
  have hQ0 : ∀ x ∈ SS b, 0 ≤ Q x := by
    intro x hx
    rw [hQe]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (hx i) (hx j)) (by positivity)
  have hQi : ∫ x in SS b, M / 2 * Q x = M * volume.real (simplex v) *
      (∑ i, ∑ j ∈ Finset.Ioi i, ‖v i - v j‖ ^ 2) / (2 * (n + 1) * (n + 2)) := by
    simp_rw [hQe]
    rw [integral_const_mul, integral_finsetSum _ (fun i _ => hint _ (by fun_prop))]
    have : ∀ i, ∫ x in SS b, ∑ j ∈ Finset.Ioi i, b.coord i x * b.coord j x * ‖v i - v j‖ ^ 2 =
        volume.real (SS b) / ((n + 1) * (n + 2)) * ∑ j ∈ Finset.Ioi i, ‖v i - v j‖ ^ 2 := by
      intro i
      rw [integral_finsetSum _ (fun i _ => hint _ (by fun_prop)), Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [integral_mul_const, m2 b i j (Finset.mem_Ioi.1 hj).ne]
    simp_rw [this]
    rw [← Finset.mul_sum, hS]
    field_simp
  rw [← hQi]
  constructor
  · refine ⟨fun x => M / 2 * ‖x‖ ^ 2, (contDiff_const.mul (contDiff_norm_sq ℝ)).contDiffOn, ?_, ?_⟩
    · rw [hS]; exact fun x hx => quad_bound hU hM x hx
    · rw [herr _ (by fun_prop)]
      have : ∀ x, M / 2 * ‖x‖ ^ 2 - ∑ i, b.coord i x * (M / 2 * ‖v i‖ ^ 2) = -(M / 2 * Q x) := by
        intro x
        simp only [hQ, mul_sub, Finset.mul_sum]
        have : ∀ i, b.coord i x * (M / 2 * ‖v i‖ ^ 2) = M / 2 * (b.coord i x * ‖v i‖ ^ 2) :=
          fun i => by ring
        simp_rw [this]; ring
      simp_rw [this]
      rw [integral_neg, abs_neg, abs_of_nonneg]
      exact setIntegral_nonneg hm fun x hx => mul_nonneg (by linarith) (hQ0 x hx)
  · rintro _ ⟨f, hf, hb, rfl⟩
    rw [hS] at hf hb
    rw [herr f hf.continuousOn]
    have key : ∀ g : EE n → ℝ, ContDiffOn ℝ 2 g (SS b) →
        (∀ x ∈ SS b, ‖iteratedFDerivWithin ℝ 2 g (SS b) x‖ ≤ M) →
        ∀ x ∈ SS b, g x - ∑ i, b.coord i x * g (v i) ≤ M / 2 * Q x := by
      intro g hg hgb x hx
      have := (convex_aux hconv hU hg hgb).map_sum_le (t := Finset.univ)
        (w := fun i => b.coord i x) (p := v) (fun i _ => hx i) (coord_sum b x) (fun i _ => hvS i)
      rw [hrep] at this
      simp only [smul_eq_mul, mul_add, Finset.sum_add_distrib] at this
      have e : ∑ i, b.coord i x * (M / 2 * ‖v i‖ ^ 2) = M / 2 * ∑ i, b.coord i x * ‖v i‖ ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [e] at this
      simp only [hQ]
      linarith
    have k1 := key f hf hb
    have k2 := key (-f) hf.neg (fun x hx => by
      rw [iteratedFDerivWithin_neg_apply hU hx, norm_neg]; exact hb x hx)
    have hfi : IntegrableOn (fun x => f x - ∑ i, b.coord i x * f (v i)) (SS b) :=
      hint _ (hf.continuousOn.sub (by fun_prop))
    have hQint : IntegrableOn (fun x => M / 2 * Q x) (SS b) := hint _ (by fun_prop)
    rw [abs_le]
    constructor
    · rw [← integral_neg]
      refine setIntegral_mono_on hQint.neg hfi hm fun x hx => ?_
      have := k2 x hx
      simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib] at this
      linarith
    · exact setIntegral_mono_on hfi hQint hm k1

end OMA.P_mo_431214_c2

open OMA.P_mo_431214_c2 OMA.S_mo_431214_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_431214_c2.main := by
  intro n hn v hv
  refine ⟨fun M hM => greatest v hv M hM, ?_⟩
  set D := ∑ i, ∑ j ∈ Finset.Ioi i, ‖v i - v j‖ ^ 2 with hD
  set V := volume.real (simplex v) with hV
  have hVp : 0 < V := by
    have hne : (interior (simplex v)).Nonempty := by
      refine interior_convexHull_nonempty_iff_affineSpan_eq_top.2 ?_
      rw [hv.affineSpan_eq_top_iff_card_eq_finrank_add_one]; simp
    have h1 := Measure.measure_pos_of_nonempty_interior volume hne
    exact ENNReal.toReal_pos h1.ne'
      ((Set.finite_range v).isCompact_convexHull (𝕜 := ℝ)).measure_lt_top.ne
  have hDp : 0 < D := by
    have hlt : (⟨0, by omega⟩ : Fin (n+1)) < ⟨1, by omega⟩ := Fin.mk_lt_mk.2 zero_lt_one
    refine Finset.sum_pos' (fun i _ => Finset.sum_nonneg fun j _ => by positivity)
      ⟨⟨0, by omega⟩, Finset.mem_univ _, ?_⟩
    refine Finset.sum_pos' (fun j _ => by positivity) ⟨⟨1, by omega⟩, Finset.mem_Ioi.2 hlt, ?_⟩
    have := norm_pos_iff.2 (sub_ne_zero.2 (hv.injective.ne hlt.ne))
    positivity
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  refine ⟨D / (V ^ (2 / (n:ℝ)) * (2 * (n + 1) * (n + 2))), by positivity, fun p t ht M hM => ?_⟩
  have hw : AffineIndependent ℝ (fun i => p + t • v i) := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ _ 0] at hv ⊢
    have := hv.units_smul (fun _ => Units.mk0 t ht.ne')
    convert this using 1
    ext1 i
    simp [Units.smul_def, smul_sub]
  have hg := greatest _ hw M hM
  have e1 : ∑ i, ∑ j ∈ Finset.Ioi i, ‖(p + t • v i) - (p + t • v j)‖ ^ 2 = t ^ 2 * D := by
    simp only [hD, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have e2 : volume.real (simplex fun i => p + t • v i) = t ^ n * V := by
    have : A (fun i => p + t • v i) = t • A v := by
      ext i k; simp [A]; ring
    rw [hV, simplex, simplex, vol_hull, vol_hull, this, Matrix.det_smul, abs_mul, abs_pow,
      abs_of_pos ht, Fintype.card_fin]
    ring
  rw [e1, e2] at hg
  rw [e2]
  convert hg using 1
  have e3 : (t ^ n * V) ^ (1 + 2 / (n:ℝ)) = t ^ n * V * (t ^ 2 * V ^ (2 / (n:ℝ))) := by
    rw [Real.rpow_add (by positivity), Real.rpow_one, Real.mul_rpow (by positivity) hVp.le,
      ← Real.rpow_natCast t n, ← Real.rpow_mul ht.le, mul_div_cancel₀ _ hn'.ne']
    norm_num
  rw [e3]
  have := (Real.rpow_pos_of_pos hVp (2 / (n:ℝ))).ne'
  field_simp
