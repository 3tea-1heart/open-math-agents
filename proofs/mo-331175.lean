import OMAStatements.S_mo_331175

section

open MeasureTheory ProbabilityTheory Set Filter
open OMA.S_mo_331175

namespace OMA.S_mo_331175

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → ℝ} {a : ℝ}

private lemma exp_positive (ha : 0 < a) : ∀ᵐ x ∂expMeasure a, 0 < x := by
  let := isProbabilityMeasure_expMeasure ha
  simp only [ae_iff, not_lt]
  exact (ofReal_cdf (expMeasure a) 0).symm.trans (by simp [cdf_expMeasure_eq ha])

private lemma exp_nonpos (ha : 0 < a) {x : ℝ} (hx : x ≤ 0) : expMeasure a (Ici x) = 1 := by
  let := isProbabilityMeasure_expMeasure ha
  exact (mem_ae_iff_prob_eq_one measurableSet_Ici).1 <|
    (exp_positive ha).mono fun _ h => hx.trans h.le

-- The memoryless property of the exponential law.
private lemma exp_Ici_add (ha : 0 < a) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    expMeasure a (Ici (x + y)) = expMeasure a (Ici x) * expMeasure a (Ici y) := by
  let := isProbabilityMeasure_expMeasure ha
  have : NullSingletonClass (expMeasure a) := nullSingletonClass_withDensity _
  have h {z : ℝ} (hz : 0 ≤ z) : expMeasure a (Ici z) = .ofReal (Real.exp (-(a * z))) := by
    rw [← ofReal_measureReal, ← compl_Iio, probReal_compl_eq_one_sub measurableSet_Iio,
      measureReal_congr Iio_ae_eq_Iic, ← cdf_eq_real, cdf_expMeasure_eq ha, if_pos hz,
      sub_sub_cancel]
  rw [h hx, h hy, h (add_nonneg hx hy), ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add,
    mul_add, neg_add]

private lemma ae_positive (ha : 0 < a) (hm : ∀ n, Measurable (X n))
    (hlaw : ∀ n, μ.map (X n) = expMeasure a) :
    ∀ᵐ ω ∂μ, ∀ n, 0 < X n ω :=
  ae_all_iff.2 fun n => ae_of_ae_map (hm n).aemeasurable (hlaw n ▸ exp_positive ha)

private lemma arrival_mono {ω : Ω} (hω : ∀ n, 0 < X n ω) {i j : ℕ} (h : i ≤ j) :
    arrivalTime X i ω ≤ arrivalTime X j ω :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 h) fun k _ _ => (hω k).le

private lemma crossing_exists
    (hu : ∀ ω : Ω, ∀ r : ℝ, ∃ n, r < arrivalTime X n ω) (s : ℝ) (ω : Ω) :
    ∃ n, s ≤ arrivalTime X (n + 1) ω := by
  obtain ⟨_ | n, hn⟩ := hu ω (max s 0)
  · simp [arrivalTime] at hn
  · exact ⟨n, (le_max_left s 0).trans hn.le⟩

private lemma index_eq_find {s : ℝ} {ω : Ω} (h : ∃ n, s ≤ arrivalTime X (n + 1) ω) :
    arrivalIndex X s ω = Nat.find h :=
  dif_pos h

private lemma index_crosses {s : ℝ} {ω : Ω} (h : ∃ n, s ≤ arrivalTime X (n + 1) ω) :
    s ≤ arrivalTime X (arrivalIndex X s ω + 1) ω :=
  index_eq_find h ▸ Nat.find_spec h

private lemma index_le {s : ℝ} {ω : Ω} {n : ℕ} (hn : s ≤ arrivalTime X (n + 1) ω) :
    arrivalIndex X s ω ≤ n :=
  (index_eq_find ⟨n, hn⟩).trans_le (Nat.find_min' _ hn)

private lemma arrival_measurable (hm : ∀ n, Measurable (X n)) (n : ℕ) :
    Measurable (arrivalTime X n) :=
  Finset.measurable_sum _ fun k _ => hm k

private lemma index_measurable (hm : ∀ n, Measurable (X n)) (s : ℝ)
    (hu : ∀ ω : Ω, ∀ r : ℝ, ∃ n, r < arrivalTime X n ω) :
    Measurable (arrivalIndex X s) := by
  rw [show arrivalIndex X s = _ from funext fun ω => index_eq_find (crossing_exists hu s ω)]
  exact measurable_find _ fun n => measurableSet_le measurable_const (arrival_measurable hm _)

private lemma selected_arrival_measurable (hm : ∀ n, Measurable (X n)) {i : Ω → ℕ}
    (hi : Measurable i) : Measurable (fun ω => arrivalTime X (i ω) ω) :=
  (measurable_from_prod_countable_right (f := fun p : ℕ × Ω => arrivalTime X p.1 p.2)
    (arrival_measurable hm)).comp (hi.prodMk measurable_id)

private lemma residual_measurable (hm : ∀ n, Measurable (X n)) (s : ℝ)
    (hu : ∀ ω : Ω, ∀ r : ℝ, ∃ n, r < arrivalTime X n ω) :
    Measurable (residual X s) :=
  (selected_arrival_measurable hm ((index_measurable hm s hu).add_const 1)).sub_const s

private lemma selected_arrival_le {s : ℝ} (hs : 0 ≤ s) {ω : Ω} :
    arrivalTime X (arrivalIndex X s ω) ω ≤ s := by
  cases hi : arrivalIndex X s ω with
  | zero => simpa [arrivalTime] using hs
  | succ n => exact le_of_not_ge fun h => n.not_succ_le_self (hi.ge.trans (index_le h))

private lemma event_iff {s z : ℝ} {ω : Ω} (h : ∃ n, s ≤ arrivalTime X (n + 1) ω)
    (hω : ∀ n, 0 < X n ω) (hs : 0 ≤ s) (hz : 0 ≤ z) (n : ℕ) :
    arrivalIndex X s ω = n ∧ z ≤ residual X s ω ↔
      (arrivalTime X n ω ≤ s ∧ (n = 0 ∨ arrivalTime X n ω < s)) ∧
        s + z ≤ arrivalTime X n ω + X n ω := by
  have e : arrivalTime X n ω + X n ω = arrivalTime X (n + 1) ω := (Finset.sum_range_succ _ _).symm
  rw [e]
  constructor
  · rintro ⟨rfl, hr⟩
    unfold residual at hr
    refine ⟨⟨selected_arrival_le hs, ?_⟩, by linarith⟩
    cases hi : arrivalIndex X s ω with
    | zero => exact .inl rfl
    | succ k => exact .inr (lt_of_not_ge fun h => k.not_succ_le_self (hi.ge.trans (index_le h)))
  · rintro ⟨⟨-, hb⟩, hr⟩
    have hi : arrivalIndex X s ω = n := by
      refine (index_le (by linarith)).antisymm (not_lt.1 fun hlt => ?_)
      have := arrival_mono hω (Nat.succ_le_of_lt hlt)
      obtain rfl | hb := hb
      · omega
      · linarith [index_crosses h]
    rw [residual, hi]
    exact ⟨rfl, by linarith⟩

private lemma residual_tail_nonpos {t y : ℝ} (hy : y ≤ 0)
    (hu : ∀ ω : Ω, ∀ r : ℝ, ∃ n, r < arrivalTime X n ω) :
    residual X t ⁻¹' Ici y = univ :=
  eq_univ_of_forall fun ω => hy.trans (sub_nonneg.2 (index_crosses (crossing_exists hu t ω)))

private lemma residual_tail (ha : 0 < a) (hm : ∀ n, Measurable (X n))
    (hind : iIndepFun X μ) (hlaw : ∀ n, μ.map (X n) = expMeasure a)
    (hu : ∀ ω : Ω, ∀ r : ℝ, ∃ n, r < arrivalTime X n ω)
    {s y : ℝ} (hs : 0 ≤ s) (hy : 0 ≤ y) :
    μ (residual X s ⁻¹' Ici y) = expMeasure a (Ici y) := by
  let := isProbabilityMeasure_expMeasure ha
  let E (z : ℝ) (n : ℕ) := arrivalIndex X s ⁻¹' {n} ∩ residual X s ⁻¹' Ici z
  have hsum (z : ℝ) : μ (residual X s ⁻¹' Ici z) = ∑' n, μ (E z n) := by
    rw [← measure_iUnion]
    · congr 1
      ext
      simp [E]
    · exact (pairwise_disjoint_fiber _).mono fun _ _ h => h.mono inter_subset_left inter_subset_left
    · exact fun n => (index_measurable hm s hu (measurableSet_singleton n)).inter
        (residual_measurable hm s hu measurableSet_Ici)
  have hpiece (n : ℕ) : μ (E y n) = μ (E 0 n) * expMeasure a (Ici y) := by
    let D : Set ℝ := Iic s ∩ ({_t | n = 0} ∪ Iio s)
    have hD : MeasurableSet D :=
      measurableSet_Iic.inter ((MeasurableSet.const _).union measurableSet_Iio)
    have key (z : ℝ) (hz : 0 ≤ z) : μ (E z n) =
        (∫⁻ x in D, expMeasure a (Ici (s - x)) ∂μ.map (arrivalTime X n)) *
          expMeasure a (Ici z) := by
      let V := {p : ℝ × ℝ | p.1 ∈ D ∧ s + z ≤ p.1 + p.2}
      have hV : MeasurableSet V := (hD.preimage measurable_fst).inter
        (measurableSet_le measurable_const (measurable_fst.add measurable_snd))
      have hpair : IndepFun (arrivalTime X n) (X n) μ := by
        have h := hind.indepFun_sum_range_succ hm n
        rwa [Finset.sum_fn] at h
      have hprod := (indepFun_iff_map_prod_eq_prod_map_map
        (arrival_measurable hm n).aemeasurable (hm n).aemeasurable).1 hpair
      rw [hlaw n] at hprod
      have h : E z n =ᵐ[μ] (fun ω => (arrivalTime X n ω, X n ω)) ⁻¹' V :=
        eventuallyEq_set.2 <| (ae_positive ha hm hlaw).mono fun ω hω =>
          event_iff (crossing_exists hu s ω) hω hs hz n
      rw [measure_congr h, ← Measure.map_apply ((arrival_measurable hm n).prodMk (hm n)) hV, hprod,
        Measure.prod_apply hV, ← lintegral_indicator hD,
        ← lintegral_mul_const' _ _ (measure_ne_top _ _)]
      refine lintegral_congr fun x => ?_
      by_cases hx : x ∈ D
      · rw [indicator_of_mem hx, ← exp_Ici_add ha (sub_nonneg.2 hx.1) hz]
        congr 1
        ext
        simp [V, hx, sub_add_eq_add_sub, add_comm x]
      · simp [V, preimage, hx]
    rw [key y hy, key 0 le_rfl, exp_nonpos ha le_rfl, mul_one]
  rw [hsum y, tsum_congr hpiece, ENNReal.tsum_mul_right, ← hsum 0,
    residual_tail_nonpos le_rfl hu, measure_univ, one_mul]

private lemma residual_law (ha : 0 < a) (hm : ∀ n, Measurable (X n))
    (hind : iIndepFun X μ) (hlaw : ∀ n, μ.map (X n) = expMeasure a)
    (hu : ∀ ω : Ω, ∀ r : ℝ, ∃ n, r < arrivalTime X n ω)
    {s : ℝ} (hs : 0 ≤ s) : μ.map (residual X s) = expMeasure a := by
  refine Measure.ext_of_Ici _ _ fun y => ?_
  rw [Measure.map_apply (residual_measurable hm s hu) measurableSet_Ici]
  obtain hy | hy := le_total 0 y
  · exact residual_tail ha hm hind hlaw hu hs hy
  · rw [residual_tail_nonpos hy hu, exp_nonpos ha hy, measure_univ]

private lemma age_tail_nonpos {t x : ℝ} (ht : 0 ≤ t) (hx : x ≤ 0) :
    age X t ⁻¹' Ici x = univ :=
  eq_univ_of_forall fun _ => hx.trans (sub_nonneg.2 (selected_arrival_le ht))

private lemma age_tail_above (ha : 0 < a) (hm : ∀ n, Measurable (X n))
    (hlaw : ∀ n, μ.map (X n) = expMeasure a) {t x : ℝ} (hx : t < x) :
    μ (age X t ⁻¹' Ici x) = 0 :=
  measure_eq_zero_iff_ae_notMem.2 <| (ae_positive ha hm hlaw).mono fun _ hω (h : x ≤ t - _) =>
    hx.not_ge <| h.trans <| sub_le_self _ <| Finset.sum_nonneg fun k _ => (hω k).le

-- On a path with no arrival at the earlier time, the two tail events
-- say that the first arrival after that time is at or after `t + y`.
private lemma joint_tail (ha : 0 < a) (hm : ∀ n, Measurable (X n))
    (hind : iIndepFun X μ) (hlaw : ∀ n, μ.map (X n) = expMeasure a)
    (hu : ∀ ω : Ω, ∀ r : ℝ, ∃ n, r < arrivalTime X n ω)
    {t x y : ℝ} (hx : 0 ≤ x) (hxt : x ≤ t) (hy : 0 ≤ y) :
    μ (age X t ⁻¹' Ici x ∩ residual X t ⁻¹' Ici y) = expMeasure a (Ici (x + y)) := by
  obtain ⟨s, hs, rfl⟩ : ∃ s, 0 ≤ s ∧ t = s + x :=
    ⟨t - x, sub_nonneg.2 hxt, (sub_add_cancel t x).symm⟩
  have hpos : ∀ᵐ ω ∂μ, 0 < residual X s ω :=
    ae_of_ae_map (residual_measurable hm s hu).aemeasurable
      (residual_law ha hm hind hlaw hu hs ▸ exp_positive ha)
  rw [← residual_tail ha hm hind hlaw hu hs (add_nonneg hx hy)]
  refine measure_congr <| eventuallyEq_set.2 ?_
  filter_upwards [ae_positive ha hm hlaw, hpos] with ω hω hres
  have hij : arrivalIndex X s ω ≤ arrivalIndex X (s + x) ω :=
    index_le (le_trans (by linarith) (index_crosses (crossing_exists hu (s + x) ω)))
  simp [age, residual] at hres ⊢
  constructor
  · rintro ⟨hage, hnext⟩
    have e : arrivalIndex X (s + x) ω = arrivalIndex X s ω := by
      refine hij.antisymm' (not_lt.1 fun hlt => ?_)
      linarith [arrival_mono hω (Nat.succ_le_of_lt hlt)]
    rw [e] at hnext
    linarith
  · intro hnext
    have e : arrivalIndex X (s + x) ω = arrivalIndex X s ω :=
      hij.antisymm' (index_le (by linarith))
    have := selected_arrival_le (X := X) (ω := ω) hs
    rw [e]
    exact ⟨by linarith, by linarith⟩

end OMA.S_mo_331175

theorem OMA.solution : type_of% @OMA.S_mo_331175.main := by
  intro Ω _ μ _ a X t ha ht hm hind hlaw hu
  have hAm : Measurable (age X t) := (selected_arrival_measurable hm (index_measurable hm t hu)).const_sub t
  have hA (x : ℝ) (hxt : x ≤ t) : μ (age X t ⁻¹' Ici x) = expMeasure a (Ici x) := by
    obtain hx | hx := le_total 0 x
    · have h := joint_tail ha hm hind hlaw hu hx hxt le_rfl
      rwa [residual_tail_nonpos le_rfl hu, inter_univ, add_zero] at h
    · rw [age_tail_nonpos ht hx, exp_nonpos ha hx, measure_univ]
  have hrect (x y : ℝ) :
      μ (age X t ⁻¹' Ici x ∩ residual X t ⁻¹' Ici y) =
        μ (age X t ⁻¹' Ici x) * μ (residual X t ⁻¹' Ici y) := by
    obtain hy | hy := le_total y 0
    · rw [residual_tail_nonpos hy hu, inter_univ, measure_univ, mul_one]
    obtain hx | hx := le_total x 0
    · rw [age_tail_nonpos ht hx, univ_inter, measure_univ, one_mul]
    by_cases hxt : x ≤ t
    · rw [joint_tail ha hm hind hlaw hu hx hxt hy, hA x hxt,
        residual_tail ha hm hind hlaw hu ht hy, exp_Ici_add ha hx hy]
    · have h0 := age_tail_above ha hm hlaw (lt_of_not_ge hxt)
      rw [measure_mono_null inter_subset_left h0, h0, zero_mul]
  refine ⟨?_, residual_law ha hm hind hlaw hu ht, ?_⟩
  · have h (f : Ω → ℝ) : MeasurableSpace.comap f inferInstance =
        .generateFrom (preimage f '' range Ici) := by
      rw [← MeasurableSpace.comap_generateFrom, ← borel_eq_generateFrom_Ici,
        ← BorelSpace.measurable_eq]
    refine IndepSets.indep hAm.comap_le (residual_measurable hm t hu).comap_le (isPiSystem_Ici.comap _)
      (isPiSystem_Ici.comap _) (h _) (h _) ((IndepSets_iff _ _ _).2 ?_)
    rintro _ _ ⟨_, ⟨x, rfl⟩, rfl⟩ ⟨_, ⟨y, rfl⟩, rfl⟩
    exact hrect x y
  · refine Measure.ext_of_Ici _ _ fun x => ?_
    rw [Measure.map_apply hAm measurableSet_Ici,
      Measure.map_apply ((hm 0).min measurable_const) measurableSet_Ici]
    by_cases hxt : x ≤ t
    · rw [show (fun ω => min (X 0 ω) t) ⁻¹' Ici x = X 0 ⁻¹' Ici x by ext; simp [hxt],
        ← Measure.map_apply (hm 0) measurableSet_Ici, hlaw 0, hA x hxt]
    · rw [show (fun ω => min (X 0 ω) t) ⁻¹' Ici x = ∅ by ext; simp [hxt],
        age_tail_above ha hm hlaw (lt_of_not_ge hxt), measure_empty]

end
