import OMAReductions.R_finance_skewed_cauchy_diversification_order_R1

-- Proof of finance-skewed-cauchy-diversification-order.R1.H1
-- (Distribution-free majorization step via T-transforms, Fubini, and sorting)
-- Credit: @andreafulcheri

open Filter Finset MeasureTheory Set Topology
open scoped ENNReal

private lemma mono_nonneg {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hmono : ∀ s : ℝ, 0 < s → MonotoneOn
      (fun p : ℝ => (μ.prod μ).real {x | p * |x.1| + (1 - p) * |x.2| ≤ s})
      (Set.Icc (1 / 2 : ℝ) 1)) :
    ∀ s : ℝ, 0 ≤ s → ∀ p₁ p₂ : ℝ,
      p₁ ∈ Set.Icc (1 / 2 : ℝ) 1 → p₂ ∈ Set.Icc (1 / 2 : ℝ) 1 → p₁ ≤ p₂ →
      (μ.prod μ) {x | p₁ * |x.1| + (1 - p₁) * |x.2| ≤ s} ≤
      (μ.prod μ) {x | p₂ * |x.1| + (1 - p₂) * |x.2| ≤ s} := by
  have hpos : ∀ s : ℝ, 0 < s → ∀ p₁ p₂ : ℝ,
      p₁ ∈ Set.Icc (1 / 2 : ℝ) 1 → p₂ ∈ Set.Icc (1 / 2 : ℝ) 1 → p₁ ≤ p₂ →
      (μ.prod μ) {x | p₁ * |x.1| + (1 - p₁) * |x.2| ≤ s} ≤
      (μ.prod μ) {x | p₂ * |x.1| + (1 - p₂) * |x.2| ≤ s} := by
    intro s hs p₁ p₂ hp₁ hp₂ hle
    have hreal := hmono s hs hp₁ hp₂ hle
    dsimp only at hreal
    rw [Measure.real_def, Measure.real_def] at hreal
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp hreal
  intro s hs p₁ p₂ hp₁ hp₂ hle
  rcases hs.lt_or_eq with hs_pos | rfl
  · exact hpos s hs_pos p₁ p₂ hp₁ hp₂ hle
  · let A (p : ℝ) (k : ℕ) : Set (ℝ × ℝ) :=
      {x | p * |x.1| + (1 - p) * |x.2| ≤ 1 / ((k : ℝ) + 1)}
    have hmeas : ∀ p k, NullMeasurableSet (A p k) (μ.prod μ) := fun p k => by
      refine (isClosed_le ?_ continuous_const).measurableSet.nullMeasurableSet
      exact (continuous_const.mul continuous_fst.abs).add
        (continuous_const.mul continuous_snd.abs)
    have hanti : ∀ p, Antitone (A p) := by
      intro p i j hij x hx
      have h1 : 1 / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) := by
        apply one_div_le_one_div_of_le (by positivity)
        exact_mod_cast Nat.add_le_add_right hij 1
      exact hx.trans h1
    have hinter : ∀ p, (⋂ k : ℕ, A p k) = {x | p * |x.1| + (1 - p) * |x.2| ≤ 0} := by
      intro p; ext x
      simp only [Set.mem_iInter, Set.mem_setOf_eq, A]
      constructor
      · intro h
        by_contra hgt
        push Not at hgt
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt hgt
        linarith [h k]
      · intro hx k
        exact hx.trans (by positivity)
    have ht1 : Tendsto (fun k => (μ.prod μ) (A p₁ k)) atTop
        (𝓝 ((μ.prod μ) {x | p₁ * |x.1| + (1 - p₁) * |x.2| ≤ 0})) := by
      rw [← hinter p₁]
      exact tendsto_measure_iInter_atTop (hmeas p₁) (hanti p₁) ⟨0, measure_ne_top _ _⟩
    have ht2 : Tendsto (fun k => (μ.prod μ) (A p₂ k)) atTop
        (𝓝 ((μ.prod μ) {x | p₂ * |x.1| + (1 - p₂) * |x.2| ≤ 0})) := by
      rw [← hinter p₂]
      exact tendsto_measure_iInter_atTop (hmeas p₂) (hanti p₂) ⟨0, measure_ne_top _ _⟩
    exact le_of_tendsto_of_tendsto ht1 ht2
      (Eventually.of_forall fun k => hpos _ (by positivity) p₁ p₂ hp₁ hp₂ hle)

private lemma t_transform_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hmono_nn : ∀ s : ℝ, 0 ≤ s → ∀ p₁ p₂ : ℝ,
      p₁ ∈ Set.Icc (1 / 2 : ℝ) 1 → p₂ ∈ Set.Icc (1 / 2 : ℝ) 1 → p₁ ≤ p₂ →
      (μ.prod μ) {x | p₁ * |x.1| + (1 - p₁) * |x.2| ≤ s} ≤
      (μ.prod μ) {x | p₂ * |x.1| + (1 - p₂) * |x.2| ≤ s})
    {n : ℕ} {i j : Fin n} (hij : i ≠ j) {a a' : Fin n → ℝ}
    (ha_nn : ∀ k, 0 ≤ a k) (ha'_nn : ∀ k, 0 ≤ a' k)
    (heq_out : ∀ k, k ≠ i → k ≠ j → a' k = a k)
    (hsum : a' i + a' j = a i + a j)
    (hord : a j ≤ a' j ∧ a' j ≤ a' i ∧ a' i ≤ a i)
    (hS : 0 < a i + a j) (s : ℝ) :
    Measure.pi (fun _ : Fin n => μ) {x | ∑ k, a' k * |x k| ≤ s} ≤
    Measure.pi (fun _ : Fin n => μ) {x | ∑ k, a k * |x k| ≤ s} := by
  classical
  let P (k : Fin n) : Prop := k = i ∨ k = j
  let e1 : (Fin n → ℝ) ≃ᵐ (({k : Fin n // P k} → ℝ) × ({k : Fin n // ¬ P k} → ℝ)) :=
    MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n => ℝ) P
  have hm1 : MeasurePreserving e1 (Measure.pi fun _ : Fin n => μ)
      ((Measure.pi fun _ : {k : Fin n // P k} => μ).prod
        (Measure.pi fun _ : {k : Fin n // ¬ P k} => μ)) :=
    measurePreserving_piEquivPiSubtypeProd (fun _ : Fin n => μ) P
  let eFin : Fin 2 ≃ {k : Fin n // P k} :=
    { toFun := fun b => if b = 0 then ⟨i, Or.inl rfl⟩ else ⟨j, Or.inr rfl⟩
      invFun := fun k => if k.1 = i then 0 else 1
      left_inv := fun b => by fin_cases b <;> simp [hij.symm]
      right_inv := fun ⟨k, hk⟩ => by
        rcases hk with rfl | rfl <;> simp [hij.symm] }
  let e2a : ({k : Fin n // P k} → ℝ) ≃ᵐ (Fin 2 → ℝ) :=
    (MeasurableEquiv.piCongrLeft (fun _ => ℝ) eFin).symm
  have hm2a : MeasurePreserving e2a
      (Measure.pi fun _ : {k : Fin n // P k} => μ)
      (Measure.pi fun _ : Fin 2 => μ) :=
    (measurePreserving_piCongrLeft (fun _ => μ) eFin).symm
  let e2b : (Fin 2 → ℝ) ≃ᵐ (ℝ × ℝ) := MeasurableEquiv.piFinTwo (fun _ => ℝ)
  have hm2b : MeasurePreserving e2b (Measure.pi fun _ : Fin 2 => μ) (μ.prod μ) :=
    measurePreserving_piFinTwo (fun _ => μ)
  let e2 : ({k : Fin n // P k} → ℝ) ≃ᵐ (ℝ × ℝ) := e2a.trans e2b
  have hm2 : MeasurePreserving e2 (Measure.pi fun _ : {k : Fin n // P k} => μ) (μ.prod μ) :=
    hm2b.comp hm2a
  let e : (Fin n → ℝ) ≃ᵐ ((ℝ × ℝ) × ({k : Fin n // ¬ P k} → ℝ)) :=
    e1.trans (e2.prodCongr (MeasurableEquiv.refl _))
  let ν : Measure ({k : Fin n // ¬ P k} → ℝ) := Measure.pi fun _ => μ
  have hm : MeasurePreserving e (Measure.pi fun _ : Fin n => μ) ((μ.prod μ).prod ν) :=
    (hm2.prod (MeasurePreserving.id ν)).comp hm1
  have hsum_split : ∀ (w : Fin n → ℝ) (x : Fin n → ℝ),
      ∑ k : Fin n, w k * |x k| =
        w i * |(e x).1.1| + w j * |(e x).1.2| +
        ∑ k : {k : Fin n // ¬ P k}, w k.1 * |(e x).2 k| := by
    intro w x
    have hsplit : ∑ k : Fin n, w k * |x k| =
        (∑ k ∈ univ.filter P, w k * |x k|) + (∑ k ∈ univ.filter (fun k => ¬ P k), w k * |x k|) :=
      (sum_filter_add_sum_filter_not univ P _).symm
    have hpair : univ.filter P = {i, j} := by
      ext k; simp [P]
    have h1 : ∑ k ∈ univ.filter P, w k * |x k| = w i * |x i| + w j * |x j| := by
      rw [hpair, sum_pair hij]
    have h2 : ∑ k ∈ univ.filter (fun k => ¬ P k), w k * |x k| =
        ∑ k : {k : Fin n // ¬ P k}, w k.1 * |x k.1| := by
      exact (sum_subtype (univ.filter fun k => ¬ P k)
        (fun k => Finset.mem_filter.trans (and_iff_right (Finset.mem_univ k)))
        (fun k => w k * |x k|))
    have he1 : (e x).1.1 = x i := by
      change (e2b (e2a (e1 x).1)).1 = x i
      rw [show (e2b (e2a (e1 x).1)).1 = e2a (e1 x).1 0 from rfl]
      change (e1 x).1 (eFin 0) = x i
      simp [e1, eFin, MeasurableEquiv.piEquivPiSubtypeProd]
    have he2 : (e x).1.2 = x j := by
      change (e2b (e2a (e1 x).1)).2 = x j
      rw [show (e2b (e2a (e1 x).1)).2 = e2a (e1 x).1 1 from rfl]
      change (e1 x).1 (eFin 1) = x j
      simp [e1, eFin, MeasurableEquiv.piEquivPiSubtypeProd]
    have he3 : ∀ k : {k : Fin n // ¬ P k}, (e x).2 k = x k.1 := fun k => rfl
    rw [hsplit, h1, h2, he1, he2]
    simp_rw [he3]
  let setOf (w : Fin n → ℝ) : Set ((ℝ × ℝ) × ({k : Fin n // ¬ P k} → ℝ)) :=
    {q | w i * |q.1.1| + w j * |q.1.2| + ∑ k : {k : Fin n // ¬ P k}, w k.1 * |q.2 k| ≤ s}
  have hmeas_set : ∀ w : Fin n → ℝ, MeasurableSet (setOf w) := fun w => by
    refine isClosed_le ?_ continuous_const |>.measurableSet
    refine ((continuous_const.mul (continuous_fst.comp continuous_fst).abs).add
      (continuous_const.mul (continuous_snd.comp continuous_fst).abs)).add ?_
    exact continuous_finsetSum univ fun k _ =>
      continuous_const.mul ((continuous_apply k).comp continuous_snd).abs
  have hpre : ∀ w : Fin n → ℝ,
      e ⁻¹' (setOf w) = {x | ∑ k : Fin n, w k * |x k| ≤ s} := fun w => by
    ext x
    simp only [Set.mem_preimage, Set.mem_setOf_eq, setOf]
    rw [← hsum_split w x]
  rw [← hpre a', ← hpre a,
    hm.measure_preimage (hmeas_set a').nullMeasurableSet,
    hm.measure_preimage (hmeas_set a).nullMeasurableSet]
  rw [Measure.prod_apply_symm (hmeas_set a'), Measure.prod_apply_symm (hmeas_set a)]
  refine lintegral_mono fun y => ?_
  let S : ℝ := a i + a j
  let R : ℝ := s - ∑ k : {k : Fin n // ¬ P k}, a k.1 * |y k|
  have hsum_y : ∑ k : {k : Fin n // ¬ P k}, a' k.1 * |y k| =
      ∑ k : {k : Fin n // ¬ P k}, a k.1 * |y k| := by
    refine sum_congr rfl fun k _ => ?_
    have hk := k.2
    rw [heq_out k.1 (fun h => hk (Or.inl h)) (fun h => hk (Or.inr h))]
  have hslice_eq : ∀ (w : Fin n → ℝ),
      ∑ k : {k : Fin n // ¬ P k}, w k.1 * |y k| = ∑ k : {k : Fin n // ¬ P k}, a k.1 * |y k| →
      (fun z : ℝ × ℝ => (z, y)) ⁻¹' setOf w = {z : ℝ × ℝ | w i * |z.1| + w j * |z.2| ≤ R} := by
    intro w hw; ext z
    simp only [Set.mem_preimage, Set.mem_setOf_eq, setOf, R, hw]
    constructor <;> intro h <;> linarith
  rw [hslice_eq a' hsum_y, hslice_eq a rfl]
  by_cases hR : R < 0
  · have hempty : {z : ℝ × ℝ | a' i * |z.1| + a' j * |z.2| ≤ R} = ∅ := by
      ext z; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_le]
      have : 0 ≤ a' i * |z.1| + a' j * |z.2| := by
        exact add_nonneg (mul_nonneg (ha'_nn i) (abs_nonneg _)) (mul_nonneg (ha'_nn j) (abs_nonneg _))
      linarith
    rw [hempty, measure_empty]; exact bot_le
  · push Not at hR
    let p₁ : ℝ := a' i / S
    let p₂ : ℝ := a i / S
    have hp₁_sub : 1 - p₁ = a' j / S := by
      dsimp only [p₁, S]; field_simp; linarith
    have hp₂_sub : 1 - p₂ = a j / S := by
      dsimp only [p₂, S]; field_simp; linarith
    have hp₁_mem : p₁ ∈ Set.Icc (1 / 2 : ℝ) 1 := by
      refine ⟨?_, ?_⟩
      · dsimp only [p₁, S]; rw [div_le_div_iff₀ (by norm_num) hS]; linarith
      · dsimp only [p₁, S]; rw [div_le_one hS]; linarith [ha'_nn j]
    have hp₂_mem : p₂ ∈ Set.Icc (1 / 2 : ℝ) 1 := by
      refine ⟨?_, ?_⟩
      · dsimp only [p₂, S]; rw [div_le_div_iff₀ (by norm_num) hS]; linarith
      · dsimp only [p₂, S]; rw [div_le_one hS]; linarith [ha_nn j]
    have hp_le : p₁ ≤ p₂ := div_le_div_of_nonneg_right hord.2.2 hS.le
    have hrewrite : ∀ (w : Fin n → ℝ) (p : ℝ), p = w i / S → 1 - p = w j / S →
        {z : ℝ × ℝ | w i * |z.1| + w j * |z.2| ≤ R} =
        {z : ℝ × ℝ | p * |z.1| + (1 - p) * |z.2| ≤ R / S} := by
      intro w p hp h1p; ext z
      change w i * |z.1| + w j * |z.2| ≤ R ↔ p * |z.1| + (1 - p) * |z.2| ≤ R / S
      rw [h1p, hp]
      constructor
      · intro h
        have hd := div_le_div_of_nonneg_right h hS.le
        rw [add_div, mul_div_right_comm, mul_div_right_comm] at hd
        exact hd
      · intro h
        have hm := mul_le_mul_of_nonneg_right h hS.le
        have hS' : S ≠ 0 := hS.ne'
        have hl : (w i / S * |z.1| + w j / S * |z.2|) * S = w i * |z.1| + w j * |z.2| := by
          field_simp
        have hr : R / S * S = R := by field_simp
        rw [hl, hr] at hm
        exact hm
    rw [hrewrite a' p₁ rfl hp₁_sub, hrewrite a p₂ rfl hp₂_sub]
    exact hmono_nn (R / S) (div_nonneg hR hS.le) p₁ p₂ hp₁_mem hp₂_mem hp_le

private lemma measure_perm_eq {μ : Measure ℝ} [IsProbabilityMeasure μ] {n : ℕ}
    (a : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (s : ℝ) :
    Measure.pi (fun _ : Fin n => μ) {x | ∑ i, a (σ i) * |x i| ≤ s} =
    Measure.pi (fun _ : Fin n => μ) {x | ∑ i, a i * |x i| ≤ s} := by
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) σ
  have hm : MeasurePreserving e (Measure.pi fun _ : Fin n => μ) (Measure.pi fun _ : Fin n => μ) :=
    measurePreserving_piCongrLeft (fun _ : Fin n => μ) σ
  have hmeas : MeasurableSet {x : Fin n → ℝ | ∑ i, a i * |x i| ≤ s} :=
    (isClosed_le (continuous_finsetSum univ fun i _ =>
      continuous_const.mul (continuous_apply i).abs) continuous_const).measurableSet
  have hpre : e ⁻¹' {x | ∑ i, a i * |x i| ≤ s} = {x | ∑ i, a (σ i) * |x i| ≤ s} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_setOf_eq]
    have : ∑ i : Fin n, a i * |(e x) i| = ∑ i : Fin n, a (σ i) * |x i| := by
      have hc := Equiv.sum_comp σ (fun i : Fin n => a i * |(e x) i|)
      rw [← hc]
      refine sum_congr rfl fun i _ => ?_
      simp [e, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
    rw [this]
  rw [← hpre, hm.measure_preimage hmeas.nullMeasurableSet]

private lemma antitone_prefix_of_majorizes {n : ℕ} {a b : Fin n → ℝ}
    (ha : Antitone a) (hmaj : OMA.S_finance_skewed_cauchy_diversification_order.Majorizes a b) :
    ∀ k : ℕ, ∑ r ∈ univ.filter (fun r : Fin n => r.val < k), b r ≤
      ∑ r ∈ univ.filter (fun r : Fin n => r.val < k), a r := by
  intro k
  let T : Finset (Fin n) := univ.filter (fun r : Fin n => r.val < k)
  obtain ⟨S, hcard, hsum⟩ := hmaj.2 T
  have hcard_eq : (S \ T).card = (T \ S).card := by
    have h1 : (S \ T).card + (S ∩ T).card = S.card := card_sdiff_add_card_inter S T
    have h2 : (T \ S).card + (T ∩ S).card = T.card := card_sdiff_add_card_inter T S
    rw [Finset.inter_comm] at h2
    omega
  have hST : ∑ r ∈ S, a r ≤ ∑ r ∈ T, a r := by
    have h1 : ∑ r ∈ S \ T, a r + ∑ r ∈ S ∩ T, a r = ∑ r ∈ S, a r := by
      have := Finset.sum_sdiff (s₁ := S ∩ T) (s₂ := S) Finset.inter_subset_left (f := a)
      simpa [Finset.sdiff_inter_self_left] using this
    have h2 : ∑ r ∈ T \ S, a r + ∑ r ∈ T ∩ S, a r = ∑ r ∈ T, a r := by
      have := Finset.sum_sdiff (s₁ := T ∩ S) (s₂ := T) Finset.inter_subset_left (f := a)
      simpa [Finset.sdiff_inter_self_left] using this
    rw [Finset.inter_comm] at h2
    have hcmp : ∑ r ∈ S \ T, a r ≤ ∑ r ∈ T \ S, a r := by
      rcases (T \ S).eq_empty_or_nonempty with hE | hNE
      · have hE' : S \ T = ∅ := Finset.card_eq_zero.mp (by rw [hcard_eq, hE, Finset.card_empty])
        rw [hE, hE']
      · let u : Fin n := (T \ S).max' hNE
        have hu_T : u ∈ T := (mem_sdiff.mp (max'_mem _ hNE)).1
        have hu_lt : u.val < k := (mem_filter.mp hu_T).2
        have hlo : ∀ v ∈ S \ T, a v ≤ a u := fun v hv => by
          have hv_notT : v ∉ T := (mem_sdiff.mp hv).2
          have hv_ge : k ≤ v.val := by
            by_contra hlt; push Not at hlt
            exact hv_notT (mem_filter.mpr ⟨mem_univ _, hlt⟩)
          exact ha (Fin.mk_le_mk.mpr (le_trans hu_lt.le hv_ge))
        have hhi : ∀ w ∈ T \ S, a u ≤ a w := fun w hw => ha (le_max' _ w hw)
        calc ∑ v ∈ S \ T, a v ≤ ∑ _v ∈ S \ T, a u := sum_le_sum hlo
          _ = ((S \ T).card : ℝ) * a u := by simp
          _ = ((T \ S).card : ℝ) * a u := by rw [hcard_eq]
          _ = ∑ _w ∈ T \ S, a u := by simp
          _ ≤ ∑ w ∈ T \ S, a w := sum_le_sum hhi
    linarith
  exact hsum.trans hST

private lemma majorization_induction {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hmono_nn : ∀ s : ℝ, 0 ≤ s → ∀ p₁ p₂ : ℝ,
      p₁ ∈ Set.Icc (1 / 2 : ℝ) 1 → p₂ ∈ Set.Icc (1 / 2 : ℝ) 1 → p₁ ≤ p₂ →
      (μ.prod μ) {x | p₁ * |x.1| + (1 - p₁) * |x.2| ≤ s} ≤
      (μ.prod μ) {x | p₂ * |x.1| + (1 - p₂) * |x.2| ≤ s})
    {n : ℕ} (s : ℝ) :
    ∀ (m : ℕ) (a b : Fin n → ℝ),
      (univ.filter fun k : Fin n => a k ≠ b k).card ≤ m →
      (∀ k, 0 ≤ a k) → (∀ k, 0 ≤ b k) →
      Antitone a → Antitone b →
      ∑ k, a k = ∑ k, b k →
      (∀ k : ℕ, ∑ r ∈ univ.filter (fun r : Fin n => r.val < k), b r ≤
        ∑ r ∈ univ.filter (fun r : Fin n => r.val < k), a r) →
      Measure.pi (fun _ : Fin n => μ) {x | ∑ k, b k * |x k| ≤ s} ≤
      Measure.pi (fun _ : Fin n => μ) {x | ∑ k, a k * |x k| ≤ s} := by
  classical
  intro m
  induction m with
  | zero =>
    intro a b hm _ _ _ _ _ _
    have heq : a = b := by
      funext k
      by_contra hne
      have : 0 < (univ.filter fun r : Fin n => a r ≠ b r).card :=
        card_pos.mpr ⟨k, mem_filter.mpr ⟨mem_univ _, hne⟩⟩
      omega
    rw [heq]
  | succ m ih =>
    intro a b hm ha_nn hb_nn ha_anti hb_anti hsum hpref
    by_cases heq : a = b
    · rw [heq]
    have hpos_ne : (univ.filter fun r : Fin n => b r < a r).Nonempty := by
      by_contra hE
      have hle : ∀ r : Fin n, a r ≤ b r := fun r => by
        by_contra hlt; push Not at hlt
        exact hE ⟨r, mem_filter.mpr ⟨mem_univ _, hlt⟩⟩
      have hall : ∀ r : Fin n, a r = b r := fun r => by
        by_contra hne
        have hlt : a r < b r := lt_of_le_of_ne (hle r) hne
        have := sum_lt_sum (fun x _ => hle x) ⟨r, mem_univ _, hlt⟩
        linarith
      exact heq (funext hall)
    let i : Fin n := (univ.filter fun r : Fin n => b r < a r).max' hpos_ne
    have hbi_lt : b i < a i := (mem_filter.mp (max'_mem _ hpos_ne)).2
    have hmax_i : ∀ r : Fin n, i < r → a r ≤ b r := fun r hr => by
      by_contra hlt; push Not at hlt
      have := le_max' (univ.filter fun r : Fin n => b r < a r) r (mem_filter.mpr ⟨mem_univ _, hlt⟩)
      exact hr.not_ge this
    have hneg_gt_ne : (univ.filter fun r : Fin n => i < r ∧ a r < b r).Nonempty := by
      by_contra hE
      have htail : ∀ r : Fin n, i < r → a r = b r := fun r hr => by
        refine le_antisymm (hmax_i r hr) ?_
        by_contra hlt; push Not at hlt
        exact hE ⟨r, mem_filter.mpr ⟨mem_univ _, hr, hlt⟩⟩
      have hpi := hpref i.val
      have hsplit_a : ∑ r : Fin n, a r =
          (∑ r ∈ univ.filter (fun r : Fin n => r.val < i.val), a r) + a i +
          (∑ r ∈ univ.filter (fun r : Fin n => i < r), a r) := by
        have h1 := (sum_filter_add_sum_filter_not univ (fun r : Fin n => r.val < i.val) a).symm
        have h2 : univ.filter (fun r : Fin n => ¬ r.val < i.val) =
            insert i (univ.filter fun r : Fin n => i < r) := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.lt_def, Fin.ext_iff]
          omega
        rw [h1, h2, sum_insert (by simp)]
        ring
      have hsplit_b : ∑ r : Fin n, b r =
          (∑ r ∈ univ.filter (fun r : Fin n => r.val < i.val), b r) + b i +
          (∑ r ∈ univ.filter (fun r : Fin n => i < r), b r) := by
        have h1 := (sum_filter_add_sum_filter_not univ (fun r : Fin n => r.val < i.val) b).symm
        have h2 : univ.filter (fun r : Fin n => ¬ r.val < i.val) =
            insert i (univ.filter fun r : Fin n => i < r) := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.lt_def, Fin.ext_iff]
          omega
        rw [h1, h2, sum_insert (by simp)]
        ring
      have htail_sum : ∑ r ∈ univ.filter (fun r : Fin n => i < r), a r =
          ∑ r ∈ univ.filter (fun r : Fin n => i < r), b r :=
        sum_congr rfl fun r hr => htail r (mem_filter.mp hr).2
      linarith
    let j : Fin n := (univ.filter fun r : Fin n => i < r ∧ a r < b r).min' hneg_gt_ne
    have hij_lt : i < j := (mem_filter.mp (min'_mem _ hneg_gt_ne)).2.1
    have hij : i ≠ j := hij_lt.ne
    have haj_lt : a j < b j := (mem_filter.mp (min'_mem _ hneg_gt_ne)).2.2
    have hmid : ∀ r : Fin n, i < r → r < j → a r = b r := fun r h1 h2 => by
      refine le_antisymm (hmax_i r h1) ?_
      by_contra hlt; push Not at hlt
      have := min'_le (univ.filter fun r : Fin n => i < r ∧ a r < b r) r
        (mem_filter.mpr ⟨mem_univ _, h1, hlt⟩)
      exact h2.not_ge this
    have hbj_le_bi : b j ≤ b i := hb_anti hij_lt.le
    let δ : ℝ := min (a i - b i) (b j - a j)
    have hδ_pos : 0 < δ := lt_min (sub_pos.mpr hbi_lt) (sub_pos.mpr haj_lt)
    have hδ_i : δ ≤ a i - b i := min_le_left _ _
    have hδ_j : δ ≤ b j - a j := min_le_right _ _
    let a' : Fin n → ℝ := Function.update (Function.update a i (a i - δ)) j (a j + δ)
    have ha'_i : a' i = a i - δ := by simp [a', hij]
    have ha'_j : a' j = a j + δ := by simp [a']
    have ha'_out : ∀ r : Fin n, r ≠ i → r ≠ j → a' r = a r := fun r hri hrj => by
      simp [a', hri, hrj]
    have ha'_nn : ∀ r : Fin n, 0 ≤ a' r := fun r => by
      by_cases hri : r = i
      · subst hri; rw [ha'_i]; linarith [hb_nn i]
      · by_cases hrj : r = j
        · subst hrj; rw [ha'_j]; linarith [ha_nn j]
        · rw [ha'_out r hri hrj]; exact ha_nn r
    have ha'_anti : Antitone a' := by
      intro u v huv
      rcases huv.eq_or_lt with rfl | hlt
      · exact le_rfl
      by_cases hu_i : u = i
      · subst hu_i; rw [ha'_i]
        by_cases hv_j : v = j
        · subst hv_j; rw [ha'_j]; linarith
        · rw [ha'_out v hlt.ne' hv_j]
          rcases lt_or_gt_of_ne hv_j with hv_lt_j | hv_gt_j
          · rw [hmid v hlt hv_lt_j]; linarith [hb_anti hlt.le]
          · linarith [ha_anti hv_gt_j.le]
      · by_cases hu_j : u = j
        · subst hu_j; rw [ha'_j]
          have hv_i : v ≠ i := by intro h; subst h; exact (hij_lt.trans hlt).false
          rw [ha'_out v hv_i hlt.ne']
          linarith [ha_anti hlt.le]
        · rw [ha'_out u hu_i hu_j]
          by_cases hv_i : v = i
          · subst hv_i; rw [ha'_i]; linarith [ha_anti hlt.le]
          · by_cases hv_j : v = j
            · subst hv_j; rw [ha'_j]
              rcases lt_or_gt_of_ne hu_i with hu_lt_i | hu_gt_i
              · linarith [ha_anti hu_lt_i.le, hbi_lt, hbj_le_bi, hδ_j]
              · rw [hmid u hu_gt_i hlt]; linarith [hb_anti hlt.le]
            · rw [ha'_out v hv_i hv_j]; exact ha_anti hlt.le
    have hsum_a' : ∑ r : Fin n, a' r = ∑ r : Fin n, b r := by
      have ha_eq : ∑ r : Fin n, a' r = ∑ r : Fin n, a r := by
        have h1 := (sum_erase_add univ a' (mem_univ i)).symm
        have h2 := (sum_erase_add univ a (mem_univ i)).symm
        have h1' := (sum_erase_add (univ.erase i) a' (mem_erase.mpr ⟨hij.symm, mem_univ j⟩)).symm
        have h2' := (sum_erase_add (univ.erase i) a (mem_erase.mpr ⟨hij.symm, mem_univ j⟩)).symm
        have he : ∑ r ∈ (univ.erase i).erase j, a' r = ∑ r ∈ (univ.erase i).erase j, a r :=
          sum_congr rfl fun r hr =>
            ha'_out r (mem_erase.mp (mem_erase.mp hr).2).1 (mem_erase.mp hr).1
        rw [ha'_i] at h1
        rw [ha'_j] at h1'
        linarith
      linarith
    have hpref_a' : ∀ k : ℕ,
        ∑ r ∈ univ.filter (fun r : Fin n => r.val < k), b r ≤
        ∑ r ∈ univ.filter (fun r : Fin n => r.val < k), a' r := by
      intro k
      by_cases hk1 : k ≤ i.val
      · have heq_s : ∑ r ∈ univ.filter (fun r : Fin n => r.val < k), a' r =
            ∑ r ∈ univ.filter (fun r : Fin n => r.val < k), a r :=
          sum_congr rfl fun r hr => by
            have hlt : r.val < k := (mem_filter.mp hr).2
            exact ha'_out r (by intro h; subst h; omega) (by intro h; subst h; have := hij_lt; omega)
        rw [heq_s]; exact hpref k
      · by_cases hk2 : j.val < k
        · have heq_s : ∑ r ∈ univ.filter (fun r : Fin n => r.val < k), a' r =
              ∑ r ∈ univ.filter (fun r : Fin n => r.val < k), a r := by
            let P := univ.filter (fun r : Fin n => r.val < k)
            have hiP : i ∈ P := mem_filter.mpr ⟨mem_univ _, by omega⟩
            have hjP : j ∈ P.erase i := mem_erase.mpr ⟨hij.symm, mem_filter.mpr ⟨mem_univ _, hk2⟩⟩
            have h1 := (sum_erase_add P a' hiP).symm
            have h2 := (sum_erase_add P a hiP).symm
            have h1' := (sum_erase_add (P.erase i) a' hjP).symm
            have h2' := (sum_erase_add (P.erase i) a hjP).symm
            have he : ∑ r ∈ (P.erase i).erase j, a' r = ∑ r ∈ (P.erase i).erase j, a r :=
              sum_congr rfl fun r hr =>
                ha'_out r (mem_erase.mp (mem_erase.mp hr).2).1 (mem_erase.mp hr).1
            rw [ha'_i] at h1
            rw [ha'_j] at h1'
            linarith
          rw [heq_s]; exact hpref k
        · push Not at hk1 hk2
          have hsub : ∑ r ∈ univ.filter (fun r : Fin n => r.val < k), b r ≤
              ∑ r ∈ univ.filter (fun r : Fin n => r.val < k), a' r := by
            have hsp_b : ∑ r ∈ univ.filter (fun r : Fin n => r.val < k), b r =
                (∑ r ∈ univ.filter (fun r : Fin n => r.val < i.val), b r) + b i +
                (∑ r ∈ univ.filter (fun r : Fin n => i.val < r.val ∧ r.val < k), b r) := by
              have h1 := (sum_filter_add_sum_filter_not (univ.filter fun r : Fin n => r.val < k)
                (fun r : Fin n => r.val < i.val) b).symm
              have hf1 : (univ.filter fun r : Fin n => r.val < k).filter (fun r : Fin n => r.val < i.val) =
                  univ.filter (fun r : Fin n => r.val < i.val) := by
                ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
              have hf2 : (univ.filter fun r : Fin n => r.val < k).filter (fun r : Fin n => ¬ r.val < i.val) =
                  insert i (univ.filter fun r : Fin n => i.val < r.val ∧ r.val < k) := by
                ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
              rw [h1, hf1, hf2, sum_insert (by simp)]
              ring
            have hsp_a' : ∑ r ∈ univ.filter (fun r : Fin n => r.val < k), a' r =
                (∑ r ∈ univ.filter (fun r : Fin n => r.val < i.val), a' r) + a' i +
                (∑ r ∈ univ.filter (fun r : Fin n => i.val < r.val ∧ r.val < k), a' r) := by
              have h1 := (sum_filter_add_sum_filter_not (univ.filter fun r : Fin n => r.val < k)
                (fun r : Fin n => r.val < i.val) a').symm
              have hf1 : (univ.filter fun r : Fin n => r.val < k).filter (fun r : Fin n => r.val < i.val) =
                  univ.filter (fun r : Fin n => r.val < i.val) := by
                ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
              have hf2 : (univ.filter fun r : Fin n => r.val < k).filter (fun r : Fin n => ¬ r.val < i.val) =
                  insert i (univ.filter fun r : Fin n => i.val < r.val ∧ r.val < k) := by
                ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
              rw [h1, hf1, hf2, sum_insert (by simp)]
              ring
            have hl1 : ∑ r ∈ univ.filter (fun r : Fin n => r.val < i.val), a' r =
                ∑ r ∈ univ.filter (fun r : Fin n => r.val < i.val), a r :=
              sum_congr rfl fun r hr => by
                have hlt : r.val < i.val := (mem_filter.mp hr).2
                exact ha'_out r (by intro h; subst h; omega) (by intro h; subst h; have := hij_lt; omega)
            have hl2 : ∑ r ∈ univ.filter (fun r : Fin n => i.val < r.val ∧ r.val < k), a' r =
                ∑ r ∈ univ.filter (fun r : Fin n => i.val < r.val ∧ r.val < k), b r :=
              sum_congr rfl fun r hr => by
                obtain ⟨h1r, h2r⟩ := (mem_filter.mp hr).2
                have hri : r ≠ i := by intro h; subst h; omega
                have hrj : r ≠ j := by intro h; subst h; omega
                rw [ha'_out r hri hrj]
                exact hmid r (Fin.mk_lt_mk.mpr h1r) (Fin.mk_lt_mk.mpr (lt_of_lt_of_le h2r hk2))
            rw [hsp_b, hsp_a', hl1, hl2, ha'_i]
            linarith [hpref i.val]
          exact hsub
    have hcard_lt : (univ.filter fun r : Fin n => a' r ≠ b r).card <
        (univ.filter fun r : Fin n => a r ≠ b r).card := by
      have hsub : (univ.filter fun r : Fin n => a' r ≠ b r) ⊆
          (univ.filter fun r : Fin n => a r ≠ b r) := by
        intro r hr
        have hne' := (mem_filter.mp hr).2
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        by_cases hri : r = i
        · subst hri; exact hbi_lt.ne'
        · by_cases hrj : r = j
          · subst hrj; exact haj_lt.ne
          · rwa [ha'_out r hri hrj] at hne'
      refine card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, ?_⟩)
      intro heqs
      rcases min_choice (a i - b i) (b j - a j) with hci | hcj
      · have hi_out : i ∉ univ.filter (fun r : Fin n => a' r ≠ b r) := by
          simp [ha'_i, δ, hci]
        have hi_in : i ∈ univ.filter (fun r : Fin n => a r ≠ b r) :=
          mem_filter.mpr ⟨mem_univ _, hbi_lt.ne'⟩
        exact hi_out (heqs ▸ hi_in)
      · have hj_out : j ∉ univ.filter (fun r : Fin n => a' r ≠ b r) := by
          simp [ha'_j, δ, hcj]
        have hj_in : j ∈ univ.filter (fun r : Fin n => a r ≠ b r) :=
          mem_filter.mpr ⟨mem_univ _, haj_lt.ne⟩
        exact hj_out (heqs ▸ hj_in)
    have hstep1 := ih a' b (by omega) ha'_nn hb_nn ha'_anti hb_anti hsum_a' hpref_a'
    have hstep2 := t_transform_le hmono_nn hij ha_nn ha'_nn ha'_out
      (by rw [ha'_i, ha'_j]; ring)
      (by rw [ha'_i, ha'_j]; refine ⟨by linarith, by linarith, by linarith⟩)
      (by linarith [ha_nn j]) s
    exact hstep1.trans hstep2

theorem OMA.solution : OMA.R_finance_skewed_cauchy_diversification_order_R1.H1 := by
  intro μ _ hmono n _ a b ha_nn hb_nn hmaj s
  have hmono_nn := mono_nonneg hmono
  let σ : Equiv.Perm (Fin n) := Tuple.sort (fun i => -a i)
  let τ : Equiv.Perm (Fin n) := Tuple.sort (fun i => -b i)
  let a' : Fin n → ℝ := a ∘ σ
  let b' : Fin n → ℝ := b ∘ τ
  have ha'_anti : Antitone a' := fun i j hij =>
    neg_le_neg_iff.mp (Tuple.monotone_sort (fun i => -a i) hij)
  have hb'_anti : Antitone b' := fun i j hij =>
    neg_le_neg_iff.mp (Tuple.monotone_sort (fun i => -b i) hij)
  have hmaj' : OMA.S_finance_skewed_cauchy_diversification_order.Majorizes a' b' := by
    refine ⟨?_, ?_⟩
    · have h1 : ∑ i : Fin n, a' i = ∑ i : Fin n, a i := Equiv.sum_comp σ a
      have h2 : ∑ i : Fin n, b' i = ∑ i : Fin n, b i := Equiv.sum_comp τ b
      linarith [hmaj.1]
    · intro T
      obtain ⟨S, hSc, hSs⟩ := hmaj.2 (T.image τ)
      refine ⟨S.image σ.symm, ?_, ?_⟩
      · rw [card_image_of_injective _ σ.symm.injective, hSc, card_image_of_injective _ τ.injective]
      · have hb_eq : ∑ i ∈ T, b' i = ∑ j ∈ T.image τ, b j :=
          (sum_image (fun _ _ _ _ h => τ.injective h)).symm
        have ha_eq : ∑ i ∈ S.image σ.symm, a' i = ∑ j ∈ S, a j := by
          rw [sum_image (fun _ _ _ _ h => σ.symm.injective h)]
          refine sum_congr rfl fun j _ => by simp [a']
        rw [hb_eq, ha_eq]
        exact hSs
  rw [← measure_perm_eq a σ s, ← measure_perm_eq b τ s]
  exact majorization_induction hmono_nn s
    (univ.filter fun k : Fin n => a' k ≠ b' k).card a' b' le_rfl
    (fun k => ha_nn (σ k)) (fun k => hb_nn (τ k))
    ha'_anti hb'_anti hmaj'.1 (antitone_prefix_of_majorizes ha'_anti hmaj')
