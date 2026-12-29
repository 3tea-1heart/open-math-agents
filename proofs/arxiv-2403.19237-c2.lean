import OMAStatements.S_arxiv_2403_19237_c2
import Mathlib

open MeasureTheory ProbabilityTheory Set
open OMA.S_arxiv_2403_19237_c2

namespace OMA.P_arxiv_2403_19237_c2

/-- the uniform law on `[a, a + 1]` -/
noncomputable def U (a : ℝ) : Measure ℝ := volume.restrict (Icc a (a + 1))

instance (a : ℝ) : IsProbabilityMeasure (U a) := ⟨by simp [U]⟩
instance (a : ℝ) : NullSingletonClass (U a) := by unfold U; infer_instance

noncomputable def T (a b c : ℝ) : ℝ := ((U a).prod ((U b).prod (U c))).real nearestNeighbour

lemma meas_nn : MeasurableSet nearestNeighbour :=
  measurableSet_lt (by fun_prop) (by fun_prop)

lemma ae_box (a b c : ℝ) : ∀ᵐ t ∂((U a).prod ((U b).prod (U c))),
    t.1 ∈ Icc a (a + 1) ∧ t.2.1 ∈ Icc b (b + 1) ∧ t.2.2 ∈ Icc c (c + 1) := by
  unfold U
  rw [Measure.prod_restrict, Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc))]
    with t ht
  exact ⟨ht.1, ht.2.1, ht.2.2⟩

lemma T_one (a b c : ℝ) (h : |a - b| + 2 < |c - b|) : T a b c = 1 := by
  have : ((U a).prod ((U b).prod (U c))) nearestNeighbour = 1 := by
    rw [← mem_ae_iff_prob_eq_one meas_nn]
    filter_upwards [ae_box a b c] with t ht
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩ := ht
    change |t.1 - t.2.1| < |t.2.2 - t.2.1|
    have k1 : |t.1 - t.2.1| ≤ |a - b| + 1 := by
      rcases abs_cases (a - b) with e | e <;> rcases abs_cases (t.1 - t.2.1) with e' | e' <;> linarith
    have k2 : |c - b| ≤ |t.2.2 - t.2.1| + 1 := by
      rcases abs_cases (c - b) with e | e <;> rcases abs_cases (t.2.2 - t.2.1) with e' | e' <;> linarith
    linarith
  rw [T, measureReal_def, this]; rfl

lemma T_zero (a b c : ℝ) (h : |c - b| + 2 < |a - b|) : T a b c = 0 := by
  have : ((U a).prod ((U b).prod (U c))) nearestNeighbour = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [ae_box a b c] with t ht
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩ := ht
    change ¬ |t.1 - t.2.1| < |t.2.2 - t.2.1|
    have k1 : |a - b| ≤ |t.1 - t.2.1| + 1 := by
      rcases abs_cases (a - b) with e | e <;> rcases abs_cases (t.1 - t.2.1) with e' | e' <;> linarith
    have k2 : |t.2.2 - t.2.1| ≤ |c - b| + 1 := by
      rcases abs_cases (c - b) with e | e <;> rcases abs_cases (t.2.2 - t.2.1) with e' | e' <;> linarith
    linarith
  rw [T, measureReal_def, this]; rfl

lemma tie_null (a b c : ℝ) : ((U a).prod ((U b).prod (U c)))
    {t : ℝ × ℝ × ℝ | |t.1 - t.2.1| = |t.2.2 - t.2.1|} = 0 := by
  have hm : MeasurableSet {t : ℝ × ℝ × ℝ | |t.1 - t.2.1| = |t.2.2 - t.2.1|} :=
    measurableSet_eq_fun (by fun_prop) (by fun_prop)
  rw [Measure.measure_prod_null hm]
  refine Filter.Eventually.of_forall fun x => ?_
  have hm2 := measurable_prodMk_left (x := x) hm
  change ((U b).prod (U c)) _ = 0
  rw [Measure.measure_prod_null hm2]
  refine Filter.Eventually.of_forall fun y => ?_
  change (U c) _ = 0
  refine measure_mono_null (t := {x, 2 * y - x}) ?_ ((Set.toFinite _).measure_zero _)
  intro z hz
  simp only [mem_preimage, mem_ofPred_eq] at hz
  rcases abs_eq_abs.1 hz with h | h
  · left; linarith
  · right; simp only [mem_singleton_iff]; linarith

lemma T_half (a b : ℝ) : T a b a = 1 / 2 := by
  let σ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun t => (t.2.2, t.2.1, t.1)
  have hσm : Measurable σ := by fun_prop
  have hσ : MeasurePreserving σ ((U a).prod ((U b).prod (U a))) ((U a).prod ((U b).prod (U a))) := by
    have h1 : MeasurePreserving (Prod.swap : ℝ × ℝ × ℝ → _) ((U a).prod ((U b).prod (U a)))
        (((U b).prod (U a)).prod (U a)) := Measure.measurePreserving_swap
    have h2 : MeasurePreserving (Prod.map (Prod.swap : ℝ × ℝ → _) (id : ℝ → ℝ))
        (((U b).prod (U a)).prod (U a)) (((U a).prod (U b)).prod (U a)) :=
      Measure.measurePreserving_swap.prod (MeasurePreserving.id (U a))
    exact (measurePreserving_prodAssoc (U a) (U b) (U a)).comp (h2.comp h1)
  have e1 : T a b a = ((U a).prod ((U b).prod (U a))).real (σ ⁻¹' nearestNeighbour) := by
    rw [T, measureReal_def, measureReal_def, hσ.measure_preimage meas_nn.nullMeasurableSet]
  have hm : MeasurableSet {t : ℝ × ℝ × ℝ | |t.1 - t.2.1| = |t.2.2 - t.2.1|} :=
    measurableSet_eq_fun (by fun_prop) (by fun_prop)
  have e2 : ((U a).prod ((U b).prod (U a))).real
      (nearestNeighbour ∪ σ ⁻¹' nearestNeighbour) = 1 := by
    have h1 := probReal_compl_eq_one_sub (μ := (U a).prod ((U b).prod (U a))) hm
    rw [measureReal_def (s := {t : ℝ × ℝ × ℝ | |t.1 - t.2.1| = |t.2.2 - t.2.1|}), tie_null] at h1
    simp only [ENNReal.toReal_zero, sub_zero] at h1
    rw [← h1]
    congr 1
    ext ⟨x, y, z⟩
    simp only [nearestNeighbour, σ, mem_union, mem_preimage, mem_ofPred_eq, mem_compl_iff]
    exact lt_or_lt_iff_ne
  rw [measureReal_union _ (hσm meas_nn), ← e1] at e2
  · change T a b a + T a b a = 1 at e2
    linarith
  · rw [Set.disjoint_left]
    rintro ⟨x, y, z⟩ h1 h2
    simp only [nearestNeighbour, σ, mem_preimage, mem_ofPred_eq] at h1 h2
    linarith

/-- a block of height `c` on `[a, a + 1]` -/
noncomputable def blk (c a : ℝ) : ℝ → ℝ := (Icc a (a + 1)).indicator fun _ => c

lemma blk_meas (c a : ℝ) : Measurable (blk c a) := measurable_const.indicator measurableSet_Icc
lemma blk_nonneg (c a : ℝ) (hc : 0 ≤ c) (t : ℝ) : 0 ≤ blk c a t :=
  indicator_nonneg (fun _ _ => hc) t

lemma law_blk (c a : ℝ) : law (blk c a) = ENNReal.ofReal c • U a := by
  have : (fun t => ENNReal.ofReal (blk c a t)) = (Icc a (a + 1)).indicator fun _ => ENNReal.ofReal c := by
    ext t
    by_cases h : t ∈ Icc a (a + 1) <;> simp [blk, h]
  rw [law, this, withDensity_indicator measurableSet_Icc, withDensity_const]
  rfl

lemma law_add (f g : ℝ → ℝ) (hf : Measurable f) (h1 : ∀ t, 0 ≤ f t) (h2 : ∀ t, 0 ≤ g t) :
    law (fun t => f t + g t) = law f + law g := by
  unfold law
  rw [← withDensity_add_left hf.ennreal_ofReal]
  congr 1
  ext t
  exact ENNReal.ofReal_add (h1 t) (h2 t)

noncomputable def f0 : ℝ → ℝ := fun t => blk (4/5) 0 t + (blk (1/10) 40 t + blk (1/10) 100 t)
noncomputable def g0 : ℝ → ℝ := fun t => blk (4/5) 0 t + blk (1/5) 60 t

lemma law_f0 : law f0 = ENNReal.ofReal (4/5) • U 0 + (ENNReal.ofReal (1/10) • U 40
    + ENNReal.ofReal (1/10) • U 100) := by
  unfold f0
  rw [law_add _ _ (blk_meas _ _) (blk_nonneg _ _ (by norm_num))
    (fun t => add_nonneg (blk_nonneg _ _ (by norm_num) t) (blk_nonneg _ _ (by norm_num) t)),
    law_add _ _ (blk_meas _ _) (blk_nonneg _ _ (by norm_num)) (blk_nonneg _ _ (by norm_num)),
    law_blk, law_blk, law_blk]

lemma law_g0 : law g0 = ENNReal.ofReal (4/5) • U 0 + ENNReal.ofReal (1/5) • U 60 := by
  unfold g0
  rw [law_add _ _ (blk_meas _ _) (blk_nonneg _ _ (by norm_num)) (blk_nonneg _ _ (by norm_num)),
    law_blk, law_blk]

lemma dens_of (f : ℝ → ℝ) (h1 : Measurable f) (h2 : ∀ t, 0 ≤ f t) (h3 : law f univ = 1) :
    IsDensity f := by
  refine ⟨h1, h2, ?_⟩
  rw [law, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h3
  exact h3

lemma dens_f0 : IsDensity f0 := by
  refine dens_of _ ((blk_meas _ _).add ((blk_meas _ _).add (blk_meas _ _))) (fun t => ?_) ?_
  · exact add_nonneg (blk_nonneg _ _ (by norm_num) t)
      (add_nonneg (blk_nonneg _ _ (by norm_num) t) (blk_nonneg _ _ (by norm_num) t))
  · rw [law_f0]
    simp only [Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num

lemma dens_g0 : IsDensity g0 := by
  refine dens_of _ ((blk_meas _ _).add (blk_meas _ _)) (fun t => ?_) ?_
  · exact add_nonneg (blk_nonneg _ _ (by norm_num) t) (blk_nonneg _ _ (by norm_num) t)
  · rw [law_g0]
    simp only [Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num

lemma blk_int (c a : ℝ) : Integrable (blk c a) := by
  unfold blk
  rw [integrable_indicator_iff measurableSet_Icc]
  exact integrableOn_const (by simp)

lemma differ : 0 < ∫ w, |f0 w - g0 w| := by
  have hint : Integrable (fun w => |f0 w - g0 w|) :=
    (((blk_int _ _).add ((blk_int _ _).add (blk_int _ _))).sub ((blk_int _ _).add (blk_int _ _))).abs
  have h2 : ∫ w, blk (1/5) 60 w = 1/5 := by
    unfold blk
    rw [integral_indicator measurableSet_Icc]
    simp
  have h3 : ∫ w, blk (1/5) 60 w ≤ ∫ w, |f0 w - g0 w| := by
    refine integral_mono (blk_int _ _) hint fun w => ?_
    by_cases h : w ∈ Icc (60:ℝ) (60 + 1)
    · have a1 : w ∉ Icc (0:ℝ) (0 + 1) := fun h' => by linarith [h.1, h'.2]
      have a2 : w ∉ Icc (40:ℝ) (40 + 1) := fun h' => by linarith [h.1, h'.2]
      have a3 : w ∉ Icc (100:ℝ) (100 + 1) := fun h' => by linarith [h.2, h'.1]
      simp only [f0, g0, blk, indicator_of_mem h, indicator_of_notMem a1, indicator_of_notMem a2,
        indicator_of_notMem a3]
      norm_num
    · simp only [blk, indicator_of_notMem h]
      exact abs_nonneg _
  linarith

instance fin_smul (c : ℝ) (A : Measure ℝ) [IsFiniteMeasure A] :
    IsFiniteMeasure (ENNReal.ofReal c • A) := Measure.smul_finite A ENNReal.ofReal_ne_top

noncomputable def G (A B C : Measure ℝ) : ℝ := (A.prod (B.prod C)).real nearestNeighbour

lemma G_add1 (A A' B C : Measure ℝ) [IsFiniteMeasure A] [IsFiniteMeasure A'] [IsFiniteMeasure B]
    [IsFiniteMeasure C] : G (A + A') B C = G A B C + G A' B C := by
  unfold G
  rw [Measure.add_prod, measureReal_add_apply (by finiteness) (by finiteness)]

lemma G_add2 (A B B' C : Measure ℝ) [IsFiniteMeasure A] [IsFiniteMeasure B] [IsFiniteMeasure B']
    [IsFiniteMeasure C] : G A (B + B') C = G A B C + G A B' C := by
  unfold G
  rw [Measure.add_prod, Measure.prod_add, measureReal_add_apply (by finiteness) (by finiteness)]

lemma G_add3 (A B C C' : Measure ℝ) [IsFiniteMeasure A] [IsFiniteMeasure B] [IsFiniteMeasure C]
    [IsFiniteMeasure C'] : G A B (C + C') = G A B C + G A B C' := by
  unfold G
  rw [Measure.prod_add, Measure.prod_add, measureReal_add_apply (by finiteness) (by finiteness)]

lemma G_smul1 (c : ℝ) (hc : 0 ≤ c) (A B C : Measure ℝ) [IsFiniteMeasure A] [IsFiniteMeasure B]
    [IsFiniteMeasure C] : G (ENNReal.ofReal c • A) B C = c * G A B C := by
  unfold G
  rw [Measure.prod_smul_left, measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal hc]

lemma G_smul2 (c : ℝ) (hc : 0 ≤ c) (A B C : Measure ℝ) [IsFiniteMeasure A] [IsFiniteMeasure B]
    [IsFiniteMeasure C] : G A (ENNReal.ofReal c • B) C = c * G A B C := by
  unfold G
  rw [Measure.prod_smul_left, Measure.prod_smul_right, measureReal_ennreal_smul_apply,
    ENNReal.toReal_ofReal hc]

lemma G_smul3 (c : ℝ) (hc : 0 ≤ c) (A B C : Measure ℝ) [IsFiniteMeasure A] [IsFiniteMeasure B]
    [IsFiniteMeasure C] : G A B (ENNReal.ofReal c • C) = c * G A B C := by
  unfold G
  rw [Measure.prod_smul_right, Measure.prod_smul_right, measureReal_ennreal_smul_apply,
    ENNReal.toReal_ofReal hc]

lemma acc_lt : accuracy (law f0) (law g0) nearestNeighbour < 1 / 2 := by
  have p1 : IsProbabilityMeasure (law f0) := ⟨by
    have := dens_f0.2.2; rwa [law, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]⟩
  have p2 : IsProbabilityMeasure (law g0) := ⟨by
    have := dens_g0.2.2; rwa [law, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]⟩
  unfold accuracy
  rw [probReal_compl_eq_one_sub meas_nn]
  change 1 / 2 * G (law f0) (law f0) (law g0) + 1 / 2 * (1 - G (law f0) (law g0) (law g0)) < 1 / 2
  rw [law_f0, law_g0]
  have q1 : (0:ℝ) ≤ 4 / 5 := by norm_num
  have q2 : (0:ℝ) ≤ 1 / 10 := by norm_num
  have q3 : (0:ℝ) ≤ 1 / 5 := by norm_num
  simp only [G_add1, G_add2, G_add3, G_smul1 _ q1, G_smul1 _ q2, G_smul2 _ q1,
    G_smul2 _ q2, G_smul2 _ q3, G_smul3 _ q1, G_smul3 _ q3]
  have e : ∀ a b c, G (U a) (U b) (U c) = T a b c := fun _ _ _ => rfl
  simp only [e, T_half]
  have o : ∀ a b c : ℝ, |a - b| + 2 < |c - b| → T a b c = 1 := T_one
  have z : ∀ a b c : ℝ, |c - b| + 2 < |a - b| → T a b c = 0 := T_zero
  have v1 : T 0 0 60 = 1 := o _ _ _ (by norm_num [abs_of_pos, abs_of_neg])
  have v2 : T 0 40 60 = 0 := z _ _ _ (by norm_num [abs_of_pos, abs_of_neg])
  have v3 : T 0 100 60 = 0 := z _ _ _ (by norm_num [abs_of_pos, abs_of_neg])
  have v4 : T 0 60 60 = 0 := z _ _ _ (by norm_num [abs_of_pos, abs_of_neg])
  have w1 : T 40 0 0 = 0 := z _ _ _ (by norm_num [abs_of_pos, abs_of_neg])
  have w2 : T 40 40 0 = 1 := o _ _ _ (by norm_num [abs_of_pos, abs_of_neg])
  have w3 : T 40 100 0 = 1 := o _ _ _ (by norm_num [abs_of_pos, abs_of_neg])
  have w4 : T 40 60 0 = 1 := o _ _ _ (by norm_num [abs_of_pos, abs_of_neg])
  have w5 : T 40 0 60 = 1 := o _ _ _ (by norm_num [abs_of_pos, abs_of_neg])
  have w6 : T 40 40 60 = 1 := o _ _ _ (by norm_num [abs_of_pos, abs_of_neg])
  have w7 : T 40 100 60 = 0 := z _ _ _ (by norm_num [abs_of_pos, abs_of_neg])
  have w8 : T 40 60 60 = 0 := z _ _ _ (by norm_num [abs_of_pos, abs_of_neg])
  have x1 : T 100 0 0 = 0 := z _ _ _ (by norm_num [abs_of_pos, abs_of_neg])
  have x2 : T 100 40 0 = 0 := z _ _ _ (by norm_num [abs_of_pos, abs_of_neg])
  have x3 : T 100 100 0 = 1 := o _ _ _ (by norm_num [abs_of_pos, abs_of_neg])
  have x4 : T 100 60 0 = 1 := o _ _ _ (by norm_num [abs_of_pos, abs_of_neg])
  have x5 : T 100 0 60 = 0 := z _ _ _ (by norm_num [abs_of_pos, abs_of_neg])
  have x6 : T 100 40 60 = 0 := z _ _ _ (by norm_num [abs_of_pos, abs_of_neg])
  have x7 : T 100 100 60 = 1 := o _ _ _ (by norm_num [abs_of_pos, abs_of_neg])
  have x8 : T 100 60 60 = 0 := z _ _ _ (by norm_num [abs_of_pos, abs_of_neg])
  rw [v1, v2, v3, v4, w1, w2, w3, w4, w5, w6, w7, w8, x1, x2, x3, x4, x5, x6, x7, x8]
  norm_num

/-- The order rule. -/
def ord : Set (ℝ × ℝ × ℝ) :=
  {t | (t.1 < t.2.2 ∧ t.2.1 ≤ t.1) ∨ (t.2.2 < t.1 ∧ t.2.2 < t.2.1)}

lemma meas_ord : MeasurableSet ord := by
  have a1 : MeasurableSet {t : ℝ × ℝ × ℝ | t.1 < t.2.2} := measurableSet_lt (by fun_prop) (by fun_prop)
  have a2 : MeasurableSet {t : ℝ × ℝ × ℝ | t.2.1 ≤ t.1} := measurableSet_le (by fun_prop) (by fun_prop)
  have a3 : MeasurableSet {t : ℝ × ℝ × ℝ | t.2.2 < t.1} := measurableSet_lt (by fun_prop) (by fun_prop)
  have a4 : MeasurableSet {t : ℝ × ℝ × ℝ | t.2.2 < t.2.1} := measurableSet_lt (by fun_prop) (by fun_prop)
  exact (a1.inter a2).union (a3.inter a4)

/-- the value of a measurable set under a product of three laws, target of the third variable outermost -/
lemma triple (A B C : Measure ℝ) [IsProbabilityMeasure A] [IsProbabilityMeasure B]
    [IsProbabilityMeasure C] (S : Set (ℝ × ℝ × ℝ)) (hS : MeasurableSet S) :
    (A.prod (B.prod C)).real S = ∫ z, (A.prod B).real {p | (p.1, p.2, z) ∈ S} ∂C := by
  have h1 : (A.prod (B.prod C)) S = ∫⁻ z, (A.prod B) {p | (p.1, p.2, z) ∈ S} ∂C := by
    rw [← (measurePreserving_prodAssoc A B C).measure_preimage hS.nullMeasurableSet,
      Measure.prod_apply_symm (MeasurableEquiv.prodAssoc.measurable hS)]
    rfl
  have hm : Measurable fun z => (A.prod B) {p | (p.1, p.2, z) ∈ S} :=
    measurable_measure_prodMk_right (μ := A.prod B) (MeasurableEquiv.prodAssoc.measurable hS)
  rw [measureReal_def, h1, ← integral_toReal hm.aemeasurable]
  · rfl
  · exact Filter.Eventually.of_forall fun z => measure_lt_top _ _

lemma triple_int (A B C : Measure ℝ) [IsProbabilityMeasure A] [IsProbabilityMeasure B]
    [IsProbabilityMeasure C] (S : Set (ℝ × ℝ × ℝ)) (hS : MeasurableSet S) :
    Integrable (fun z => (A.prod B).real {p | (p.1, p.2, z) ∈ S}) C := by
  have hm : Measurable fun z => (A.prod B) {p | (p.1, p.2, z) ∈ S} :=
    measurable_measure_prodMk_right (μ := A.prod B) (MeasurableEquiv.prodAssoc.measurable hS)
  refine Integrable.of_bound (C := 1) hm.ennreal_toReal.aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun z => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
  exact measureReal_le_one

/-- the ties -/
def dg (z : ℝ) : Set (ℝ × ℝ) := {p | p.1 = p.2 ∧ p.1 < z}

lemma meas_dg (z : ℝ) : MeasurableSet (dg z) :=
  (measurableSet_eq_fun measurable_fst measurable_snd).inter
    (measurableSet_lt measurable_fst measurable_const)

lemma swap_real (A B : Measure ℝ) [IsProbabilityMeasure A] [IsProbabilityMeasure B]
    (S : Set (ℝ × ℝ)) (hS : MeasurableSet S) :
    (B.prod A).real S = (A.prod B).real (Prod.swap ⁻¹' S) := by
  rw [measureReal_def, measureReal_def,
    (Measure.measurePreserving_swap (μ := A) (ν := B)).measure_preimage hS.nullMeasurableSet]

lemma fib_sym (A B : Measure ℝ) [IsProbabilityMeasure A] [IsProbabilityMeasure B] (z : ℝ) :
    (A.prod B).real {p | (p.1, p.2, z) ∈ ord} + (B.prod A).real {p | (p.1, p.2, z) ∈ ord}
      = 2 * (A.real (Ioi z) * B.real (Ioi z)) + A.real (Iio z) * B.real (Iio z)
        + (A.prod B).real (dg z) := by
  have mL : ∀ z : ℝ, MeasurableSet {p : ℝ × ℝ | p.1 < z ∧ p.2 ≤ p.1} := fun z =>
    (measurableSet_lt measurable_fst measurable_const).inter (measurableSet_le measurable_snd measurable_fst)
  have mL' : ∀ z : ℝ, MeasurableSet {p : ℝ × ℝ | p.2 < z ∧ p.1 ≤ p.2} := fun z =>
    (measurableSet_lt measurable_snd measurable_const).inter (measurableSet_le measurable_fst measurable_snd)
  have key : ∀ (A B : Measure ℝ) [IsProbabilityMeasure A] [IsProbabilityMeasure B],
      (A.prod B).real {p | (p.1, p.2, z) ∈ ord}
        = (A.prod B).real {p : ℝ × ℝ | p.1 < z ∧ p.2 ≤ p.1} + A.real (Ioi z) * B.real (Ioi z) := by
    intro A B _ _
    rw [← measureReal_prod_prod, ← measureReal_union _ (measurableSet_Ioi.prod measurableSet_Ioi)]
    · rfl
    · rw [Set.disjoint_left]
      rintro ⟨a, b⟩ h1 h2
      simp only [mem_ofPred_eq, mem_prod, mem_Ioi] at h1 h2
      linarith [h1.1, h2.1]
  rw [key A B, key B A, swap_real A B _ (mL z)]
  have h := measureReal_union_add_inter (μ := A.prod B)
    (s := {p : ℝ × ℝ | p.1 < z ∧ p.2 ≤ p.1}) (t := {p : ℝ × ℝ | p.2 < z ∧ p.1 ≤ p.2}) (mL' z)
  have e1 : {p : ℝ × ℝ | p.1 < z ∧ p.2 ≤ p.1} ∪ {p : ℝ × ℝ | p.2 < z ∧ p.1 ≤ p.2}
      = Iio z ×ˢ Iio z := by
    ext ⟨a, b⟩
    simp only [mem_union, mem_ofPred_eq, mem_prod, mem_Iio]
    constructor
    · rintro (h | h) <;> constructor <;> linarith [h.1, h.2]
    · rintro ⟨h1, h2⟩
      rcases le_total a b with h | h
      · exact Or.inr ⟨h2, h⟩
      · exact Or.inl ⟨h1, h⟩
  have e2 : {p : ℝ × ℝ | p.1 < z ∧ p.2 ≤ p.1} ∩ {p : ℝ × ℝ | p.2 < z ∧ p.1 ≤ p.2} = dg z := by
    ext ⟨a, b⟩
    simp only [mem_inter_iff, mem_ofPred_eq, dg]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨le_antisymm h2.2 h1.2, h1.1⟩
    · rintro ⟨h1, h2⟩; subst h1; exact ⟨⟨h2, le_rfl⟩, h2, le_rfl⟩
  rw [e1, e2, measureReal_prod_prod] at h
  have e3 : (Prod.swap ⁻¹' {p : ℝ × ℝ | p.1 < z ∧ p.2 ≤ p.1}) = {p : ℝ × ℝ | p.2 < z ∧ p.1 ≤ p.2} := rfl
  rw [e3]
  nlinarith [h]

lemma tie_sum (A B : Measure ℝ) [IsProbabilityMeasure A] [IsProbabilityMeasure B] (z : ℝ)
    (C : Set ℝ) (hC : C.Countable) (hB : ∀ x, x ∉ C → B {x} = 0) :
    (A.prod B) (dg z) = ∑' c : (Iio z ∩ C : Set ℝ), B {(c : ℝ)} * A {(c : ℝ)} := by
  have hc : (Iio z ∩ C).Countable := hC.mono inter_subset_right
  rw [Measure.prod_apply (meas_dg z), ← lintegral_countable (μ := A) (fun x => B {x}) hc,
    ← lintegral_indicator hc.measurableSet]
  congr 1
  ext x
  by_cases hx : x ∈ Iio z ∩ C
  · rw [indicator_of_mem hx]
    congr 1
    ext y
    simp only [dg, mem_preimage, mem_ofPred_eq, mem_singleton_iff]
    exact ⟨fun h => h.1.symm, fun h => ⟨h.symm, hx.1⟩⟩
  · rw [indicator_of_notMem hx]
    by_cases h1 : x < z
    · have h2 : x ∉ C := fun h => hx ⟨h1, h⟩
      refine measure_mono_null ?_ (hB x h2)
      intro y hy
      exact hy.1.symm
    · convert measure_empty (μ := B)
      ext y
      simp only [dg, mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      exact fun h => h1 h.2

lemma tie_nonneg (P Q : Measure ℝ) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (z : ℝ) :
    2 * (P.prod Q).real (dg z) ≤ (P.prod P).real (dg z) + (Q.prod Q).real (dg z) := by
  let C : Set ℝ := {x | 0 < (P + Q) {x}}
  have hC : C.Countable := Measure.countable_meas_pos_of_disjoint_iUnion (μ := P + Q)
    (As := fun x : ℝ => ({x} : Set ℝ)) (fun x => measurableSet_singleton x)
    (fun a b h => by simpa using h)
  have h0 : ∀ x, x ∉ C → P {x} = 0 ∧ Q {x} = 0 := by
    intro x hx
    have : (P + Q) {x} = 0 := by simpa [C] using hx
    simpa [Measure.add_apply] using this
  have h1 := tie_sum P Q z C hC (fun x hx => (h0 x hx).2)
  have h2 := tie_sum P P z C hC (fun x hx => (h0 x hx).1)
  have h3 := tie_sum Q Q z C hC (fun x hx => (h0 x hx).2)
  have h : 2 * (P.prod Q) (dg z) ≤ (P.prod P) (dg z) + (Q.prod Q) (dg z) := by
    rw [h1, h2, h3, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun c => ?_
    have hp : P {(c : ℝ)} ≠ ⊤ := measure_ne_top _ _
    have hq : Q {(c : ℝ)} ≠ ⊤ := measure_ne_top _ _
    generalize P {(c : ℝ)} = p at *
    generalize Q {(c : ℝ)} = q at *
    lift p to NNReal using hp
    lift q to NNReal using hq
    norm_cast
    rw [← NNReal.coe_le_coe]
    push_cast
    nlinarith [sq_nonneg ((p : ℝ) - q)]
  have := ENNReal.toReal_mono (by finiteness) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_add (by finiteness) (by finiteness)] at this
  simpa [measureReal_def] using this

/-- exchange of the two samples -/
lemma exch (A B C : Measure ℝ) [IsProbabilityMeasure A] [IsProbabilityMeasure B]
    [IsProbabilityMeasure C] :
    (A.prod (B.prod C)).real ord + (C.prod (B.prod A)).real ord
      = 1 - (A.prod C).real {p | p.1 = p.2} := by
  have hD : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} := measurableSet_eq_fun measurable_fst measurable_snd
  let σ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun t => (t.2.2, t.2.1, t.1)
  have hσm : Measurable σ := by fun_prop
  have hσ : MeasurePreserving σ (A.prod (B.prod C)) (C.prod (B.prod A)) := by
    have h1 : MeasurePreserving (Prod.swap : ℝ × ℝ × ℝ → _) (A.prod (B.prod C)) ((B.prod C).prod A) :=
      Measure.measurePreserving_swap
    have h2 : MeasurePreserving (Prod.map (Prod.swap : ℝ × ℝ → _) (id : ℝ → ℝ))
        ((B.prod C).prod A) ((C.prod B).prod A) :=
      Measure.measurePreserving_swap.prod (MeasurePreserving.id A)
    have h3 := measurePreserving_prodAssoc C B A
    exact h3.comp (h2.comp h1)
  let π : ℝ × ℝ × ℝ → ℝ × ℝ := fun t => (t.1, t.2.2)
  have hπ : MeasurePreserving π (A.prod (B.prod C)) (A.prod C) :=
    (MeasurePreserving.id A).prod measurePreserving_snd
  have e1 : (C.prod (B.prod A)).real ord = (A.prod (B.prod C)).real (σ ⁻¹' ord) := by
    rw [measureReal_def, measureReal_def, hσ.measure_preimage meas_ord.nullMeasurableSet]
  have e2 : (A.prod C).real {p | p.1 = p.2} = (A.prod (B.prod C)).real (π ⁻¹' {p | p.1 = p.2}) := by
    rw [measureReal_def, measureReal_def, hπ.measure_preimage hD.nullMeasurableSet]
  rw [e1, e2, ← probReal_compl_eq_one_sub (hπ.measurable hD), ← measureReal_union _ (hσm meas_ord)]
  · congr 1
    ext ⟨a, b, c⟩
    simp only [ord, σ, π, mem_union, mem_preimage, mem_ofPred_eq, mem_compl_iff]
    constructor
    · rintro ((h | h) | (h | h)) <;> intro e <;> linarith [h.1]
    · intro h
      rcases lt_or_gt_of_ne h with h | h
      · rcases le_or_gt b a with h' | h'
        · exact Or.inl (Or.inl ⟨h, h'⟩)
        · exact Or.inr (Or.inr ⟨h, h'⟩)
      · rcases le_or_gt b c with h' | h'
        · exact Or.inr (Or.inl ⟨h, h'⟩)
        · exact Or.inl (Or.inr ⟨h, h'⟩)
  · rw [Set.disjoint_left]
    rintro ⟨a, b, c⟩ h1 h2
    simp only [ord, σ, mem_preimage, mem_ofPred_eq] at h1 h2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- the advantage of the order rule -/
noncomputable def adv (P Q : Measure ℝ) : ℝ :=
  (P.prod (P.prod Q)).real ord - (P.prod (Q.prod Q)).real ord

lemma adv_symm (P Q : Measure ℝ) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    adv Q P = adv P Q := by
  have h1 := exch P P Q
  have h2 := exch P Q Q
  unfold adv
  linarith

lemma tail_int (P Q : Measure ℝ) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    Integrable (fun z => (P.real (Ioi z) - Q.real (Ioi z)) ^ 2) Q := by
  have hm : ∀ A : Measure ℝ, [IsProbabilityMeasure A] → Measurable fun z => A.real (Ioi z) := by
    intro A _
    have : Antitone fun z => A.real (Ioi z) := fun a b h => measureReal_mono (Ioi_subset_Ioi h)
    exact this.measurable
  refine Integrable.of_bound (C := 1) (((hm P).sub (hm Q)).pow_const 2).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun z => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have a1 : 0 ≤ P.real (Ioi z) := measureReal_nonneg
  have a2 : P.real (Ioi z) ≤ 1 := measureReal_le_one
  have a3 : 0 ≤ Q.real (Ioi z) := measureReal_nonneg
  have a4 : Q.real (Ioi z) ≤ 1 := measureReal_le_one
  nlinarith

lemma comb {Q : Measure ℝ} (a b c d : ℝ → ℝ) (i1 : Integrable a Q) (i2 : Integrable b Q)
    (i3 : Integrable c Q) (i4 : Integrable d Q) :
    ∫ z, a z ∂Q - ∫ z, b z ∂Q - ∫ z, c z ∂Q + ∫ z, d z ∂Q = ∫ z, (a z - b z - c z + d z) ∂Q := by
  have i5 : Integrable (fun z => a z - b z) Q := i1.sub i2
  have i6 : Integrable (fun z => a z - b z - c z) Q := i5.sub i3
  rw [integral_add i6 i4, integral_sub i5 i3, integral_sub i1 i2]

lemma adv_ge (P Q : Measure ℝ) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    ∫ z, (P.real (Ioi z) - Q.real (Ioi z)) ^ 2 ∂Q ≤ adv P Q := by
  have h1 := exch Q P Q
  have h2 := exch Q Q Q
  have h : adv P Q = (P.prod (P.prod Q)).real ord - (P.prod (Q.prod Q)).real ord
      - (Q.prod (P.prod Q)).real ord + (Q.prod (Q.prod Q)).real ord := by
    unfold adv; linarith
  rw [h, triple P P Q ord meas_ord, triple P Q Q ord meas_ord, triple Q P Q ord meas_ord,
    triple Q Q Q ord meas_ord]
  have i1 := triple_int P P Q ord meas_ord
  have i2 := triple_int P Q Q ord meas_ord
  have i3 := triple_int Q P Q ord meas_ord
  have i4 := triple_int Q Q Q ord meas_ord
  rw [comb _ _ _ _ i1 i2 i3 i4]
  refine integral_mono (tail_int P Q) (((i1.sub i2).sub i3).add i4) fun z => ?_
  have a1 := fib_sym P P z
  have a2 := fib_sym P Q z
  have a3 := fib_sym Q Q z
  have a4 := tie_nonneg P Q z
  simp only
  nlinarith [sq_nonneg (P.real (Iio z) - Q.real (Iio z))]

lemma cont_tail (A : Measure ℝ) [IsProbabilityMeasure A] (s : ℝ) (h : A {s} = 0) :
    ContinuousAt (fun z => A.real (Ioi z)) s := by
  have e : (fun z => A.real (Ioi z)) = fun z => 1 - cdf A z := by
    ext z
    rw [cdf_eq_real, ← probReal_compl_eq_one_sub measurableSet_Iic, compl_Iic]
  rw [e]
  refine continuousAt_const.sub ?_
  rw [(monotone_cdf A).continuousAt_iff_leftLim_eq_rightLim, StieltjesFunction.rightLim_eq]
  have h2 := (cdf A).measure_singleton s
  rw [measure_cdf, h] at h2
  have h3 := ENNReal.ofReal_eq_zero.1 h2.symm
  exact le_antisymm ((monotone_cdf A).leftLim_le le_rfl) (by linarith)

lemma eq_of_tail (P Q : Measure ℝ) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : ∀ᵐ z ∂P, P.real (Ioi z) - Q.real (Ioi z) = 0)
    (hQ : ∀ᵐ z ∂Q, P.real (Ioi z) - Q.real (Ioi z) = 0) : P = Q := by
  set φ : ℝ → ℝ := fun z => P.real (Ioi z) - Q.real (Ioi z) with hφ
  have null : ∀ S : Set ℝ, (∀ u ∈ S, φ u ≠ 0) → P S = 0 ∧ Q S = 0 := fun S hS =>
    ⟨measure_mono_null (fun u hu => hS u hu) hP, measure_mono_null (fun u hu => hS u hu) hQ⟩
  have main : ∀ t, φ t = 0 := by
    intro t
    by_contra ht
    let B : Set ℝ := {u | u ≤ t ∧ φ u = 0}
    have hbdd : BddAbove B := ⟨t, fun u hu => hu.1⟩
    by_cases hB : B.Nonempty
    · set s := sSup B with hs
      have hst : s ≤ t := csSup_le hB fun u hu => hu.1
      have hn := null (Ioc s t) (fun u hu h0 => absurd (le_csSup hbdd ⟨hu.2, h0⟩) (not_le.2 hu.1))
      have ee : ∀ A : Measure ℝ, [IsProbabilityMeasure A] → A (Ioc s t) = 0 →
          A.real (Ioi s) = A.real (Ioi t) := by
        intro A _ hA
        rw [← Ioc_union_Ioi_eq_Ioi hst, measureReal_union _ measurableSet_Ioi, measureReal_def, hA]
        · simp
        · exact Set.disjoint_left.2 fun u h1 h2 => absurd h1.2 (not_le.2 h2)
      have hs0 : φ s ≠ 0 := by
        have : φ s = φ t := by simp only [hφ]; rw [ee P hn.1, ee Q hn.2]
        rwa [this]
      have h1 := null {s} (fun u hu => by rw [mem_singleton_iff.1 hu]; exact hs0)
      have hc : ContinuousAt φ s := (cont_tail P s h1.1).sub (cont_tail Q s h1.2)
      have h2 := hc.continuousWithinAt.mem_closure_image (csSup_mem_closure hB hbdd)
      have h3 : closure (φ '' B) ⊆ {0} := by
        apply closure_minimal _ isClosed_singleton
        rintro _ ⟨u, hu, rfl⟩
        exact hu.2
      exact hs0 (h3 h2)
    · have hn := null (Iic t) (fun u hu h0 => hB ⟨u, hu, h0⟩)
      apply ht
      simp only [hφ]
      rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic,
        probReal_compl_eq_one_sub measurableSet_Iic, measureReal_def, measureReal_def, hn.1, hn.2]
      simp
  apply Measure.ext_of_Iic
  intro t
  have h := main t
  simp only [hφ] at h
  rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic,
    probReal_compl_eq_one_sub measurableSet_Iic] at h
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)]
  simp only [measureReal_def] at h
  linarith

lemma adv_pos (P Q : Measure ℝ) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hne : P ≠ Q) :
    0 < adv P Q := by
  by_contra hcon
  have h1 := adv_ge P Q
  have h2 := adv_ge Q P
  rw [adv_symm] at h2
  have n1 : 0 ≤ ∫ z, (P.real (Ioi z) - Q.real (Ioi z)) ^ 2 ∂Q := integral_nonneg fun z => sq_nonneg _
  have n2 : 0 ≤ ∫ z, (Q.real (Ioi z) - P.real (Ioi z)) ^ 2 ∂P := integral_nonneg fun z => sq_nonneg _
  have z1 := (integral_eq_zero_iff_of_nonneg (fun z => sq_nonneg _) (tail_int P Q)).1 (by linarith)
  have z2 := (integral_eq_zero_iff_of_nonneg (fun z => sq_nonneg _) (tail_int Q P)).1 (by linarith)
  apply hne
  apply eq_of_tail
  · filter_upwards [z2] with z hz
    have := pow_eq_zero_iff (two_ne_zero) |>.1 hz
    linarith
  · filter_upwards [z1] with z hz
    exact pow_eq_zero_iff (two_ne_zero) |>.1 hz

end OMA.P_arxiv_2403_19237_c2

open OMA.P_arxiv_2403_19237_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2403_19237_c2.main := by
  refine ⟨⟨f0, g0, dens_f0, dens_g0, differ, acc_lt⟩, ord, meas_ord, ?_⟩
  intro P Q hP hQ hne
  have h := adv_pos P Q hne
  unfold accuracy
  rw [probReal_compl_eq_one_sub meas_ord]
  unfold adv at h
  linarith
