import OMAStatements.S_mo_257399_c2

namespace OMA.P_mo_257399_c2

open MeasureTheory Metric ProbabilityTheory Set

lemma cdf_cont (ν : Measure ℝ) [IsProbabilityMeasure ν] (h : ∀ c, ν {c} = 0) :
    Continuous (cdf ν) := by
  rw [continuous_iff_continuousAt]
  intro c
  have h1 := (cdf ν).measure_singleton c
  rw [measure_cdf, h c] at h1
  have h2 : cdf ν c ≤ Function.leftLim (cdf ν) c := by
    have := ENNReal.ofReal_eq_zero.1 h1.symm
    linarith
  have h3 : Function.leftLim (cdf ν) c = cdf ν c :=
    le_antisymm ((cdf ν).mono.leftLim_le le_rfl) h2
  rw [(cdf ν).mono.continuousAt_iff_leftLim_eq_rightLim, h3, (cdf ν).rightLim_eq]

lemma pit (ν : Measure ℝ) [IsProbabilityMeasure ν] (h : ∀ c, ν {c} = 0) :
    ν.map (cdf ν) = volume.restrict (Ioc 0 1) := by
  have hc := cdf_cont ν h
  have hv : ∀ s, ν (Iic s) = ENNReal.ofReal (cdf ν s) := fun s => by
    rw [cdf_eq_real, ofReal_measureReal]
  have hex : ∀ u : ℝ, 0 < u → u < 1 → ∃ s, cdf ν s = u := by
    intro u h0 h1
    have ha := ((tendsto_cdf_atBot ν).eventually (gt_mem_nhds h0)).exists
    have hb := ((tendsto_cdf_atTop ν).eventually (lt_mem_nhds h1)).exists
    obtain ⟨a, ha⟩ := ha
    obtain ⟨b, hb⟩ := hb
    exact mem_range_of_exists_le_of_exists_ge hc ⟨a, ha.le⟩ ⟨b, hb.le⟩
  have : IsFiniteMeasure (ν.map (cdf ν)) := Measure.isFiniteMeasure_map _ _
  refine Measure.ext_of_Iic _ _ fun t => ?_
  rw [Measure.map_apply hc.measurable measurableSet_Iic,
    Measure.restrict_apply measurableSet_Iic]
  rcases lt_or_ge t 0 with ht | ht
  · have e1 : cdf ν ⁻¹' Iic t = ∅ := by
      ext x
      have := cdf_nonneg ν x
      simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false]
      linarith
    have e2 : Iic t ∩ Ioc (0 : ℝ) 1 = ∅ := by
      ext x
      simp only [mem_inter_iff, mem_Iic, mem_Ioc, mem_empty_iff_false, iff_false]
      intro hx
      linarith [hx.1, hx.2.1]
    rw [e1, e2]; simp
  rcases le_or_gt 1 t with ht1 | ht1
  · have e1 : cdf ν ⁻¹' Iic t = univ := by
      ext x
      have := cdf_le_one ν x
      simp only [mem_preimage, mem_Iic, mem_univ, iff_true]
      linarith
    have e2 : Iic t ∩ Ioc (0 : ℝ) 1 = Ioc 0 1 := by
      ext x
      simp only [mem_inter_iff, mem_Iic, mem_Ioc, and_iff_right_iff_imp]
      intro hx
      linarith [hx.2]
    rw [e1, e2]; simp
  have e2 : Iic t ∩ Ioc (0 : ℝ) 1 = Ioc 0 t := by
    ext x
    simp only [mem_inter_iff, mem_Iic, mem_Ioc]
    constructor
    · rintro ⟨a, b, c⟩; exact ⟨b, a⟩
    · rintro ⟨a, b⟩; exact ⟨b, a, by linarith⟩
  rw [e2, Real.volume_Ioc, sub_zero]
  apply le_antisymm
  · have key : ∀ u : ℝ, t < u → u < 1 → (ν (cdf ν ⁻¹' Iic t)).toReal ≤ u := by
      intro u h0 h1
      obtain ⟨s, hs⟩ := hex u (by linarith) h1
      have hsub : cdf ν ⁻¹' Iic t ⊆ Iic s := by
        intro x hx
        by_contra hxs
        have h3 : s ≤ x := le_of_lt (not_le.1 hxs)
        have := (cdf ν).mono h3
        have h4 : cdf ν x ≤ t := hx
        linarith
      have := measure_mono (μ := ν) hsub
      rw [hv, hs] at this
      exact ENNReal.toReal_le_of_le_ofReal (by linarith) this
    rw [← ENNReal.ofReal_toReal (measure_ne_top ν (cdf ν ⁻¹' Iic t))]
    apply ENNReal.ofReal_le_ofReal
    by_contra hcon
    push Not at hcon
    obtain ⟨u, hu1, hu2⟩ := exists_between (lt_min hcon ht1)
    have := key u hu1 (hu2.trans_le (min_le_right _ _))
    linarith [hu2.trans_le (min_le_left _ _)]
  · rcases ht.eq_or_lt with h0 | h0
    · rw [← h0]; simp
    obtain ⟨s, hs⟩ := hex t h0 ht1
    rw [← hs, ← hv]
    apply measure_mono
    intro x hx
    exact (cdf ν).mono hx

lemma arc (α θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 2 * Real.pi) :
    MeasurableSet ((fun y : ℝ => Circle.exp (2 * Real.pi * y)) ⁻¹'
      (Circle.exp '' Icc α (α + θ))) ∧
    volume.restrict (Ioc 0 1) ((fun y : ℝ => Circle.exp (2 * Real.pi * y)) ⁻¹'
      (Circle.exp '' Icc α (α + θ))) = ENNReal.ofReal (θ / (2 * Real.pi)) := by
  have hp := Real.pi_pos
  set S := (fun y : ℝ => Circle.exp (2 * Real.pi * y)) ⁻¹' (Circle.exp '' Icc α (α + θ)) with hS
  have hcl : IsClosed S := by
    apply IsClosed.preimage (by fun_prop)
    exact (isCompact_Icc.image (by fun_prop)).isClosed
  have hmem : ∀ y, y ∈ S ↔ ∃ m : ℤ, α ≤ 2 * Real.pi * (y + m) ∧ 2 * Real.pi * (y + m) ≤ α + θ := by
    intro y
    simp only [hS, mem_preimage, mem_image, mem_Icc]
    constructor
    · rintro ⟨x, hx, he⟩
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 he
      refine ⟨m, ?_⟩
      have : 2 * Real.pi * (y + m) = x := by rw [hm]; ring
      rw [this]; exact hx
    · rintro ⟨m, hm⟩
      refine ⟨_, hm, Circle.exp_eq_exp.2 ⟨m, by ring⟩⟩
  refine ⟨hcl.measurableSet, ?_⟩
  rw [Measure.restrict_apply hcl.measurableSet]
  set a := α / (2 * Real.pi) with ha
  set s := θ / (2 * Real.pi) with hs
  have ha' : α = 2 * Real.pi * a := by rw [ha]; field_simp
  have hs' : θ = 2 * Real.pi * s := by rw [hs]; field_simp
  have hs1 : s ≤ 1 := by rw [hs, div_le_one (by positivity)]; exact h1
  have hmem' : ∀ y, y ∈ S ↔ ∃ m : ℤ, a ≤ y + m ∧ y + m ≤ a + s := by
    intro y
    rw [hmem]
    have h2p : 0 < 2 * Real.pi := by positivity
    refine exists_congr fun m => ?_
    rw [ha', hs', ← mul_add, mul_le_mul_iff_right₀ h2p, mul_le_mul_iff_right₀ h2p]
  have hfd := (isAddFundamentalDomain_Ioc (zero_lt_one (α := ℝ)) 0 volume).measure_set_eq
    (isAddFundamentalDomain_Ioc (zero_lt_one (α := ℝ)) a volume) hcl.measurableSet (by
      rintro ⟨g, hg⟩
      obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hg
      ext y
      rw [mem_preimage, hmem', hmem']
      change (∃ m : ℤ, a ≤ k • (1 : ℝ) + y + m ∧ k • (1 : ℝ) + y + m ≤ a + s) ↔ _
      constructor
      · rintro ⟨m, h⟩
        refine ⟨m + k, ?_⟩
        have : y + ((m + k : ℤ) : ℝ) = k • (1 : ℝ) + y + m := by push_cast; simp; ring
        rw [this]; exact h
      · rintro ⟨m, h⟩
        refine ⟨m - k, ?_⟩
        have : k • (1 : ℝ) + y + ((m - k : ℤ) : ℝ) = y + m := by push_cast; simp; ring
        rw [this]; exact h)
  rw [zero_add] at hfd
  rw [hfd]
  have hv : volume (Ioc a (a + s)) = ENNReal.ofReal s := by
    rw [Real.volume_Ioc]; congr 1; ring
  apply le_antisymm
  · have hsub : S ∩ Ioc a (a + 1) ⊆ Ioc a (a + s) ∪ {a + 1} := by
      rintro y ⟨hy, hy1, hy2⟩
      obtain ⟨m, hm1, hm2⟩ := (hmem' y).1 hy
      rcases lt_trichotomy m 0 with hm | hm | hm
      · right
        have : (m : ℝ) ≤ -1 := by exact_mod_cast (by omega : m ≤ -1)
        exact le_antisymm hy2 (by linarith)
      · left
        subst hm
        simp at hm2
        exact ⟨hy1, hm2⟩
      · exfalso
        have : (1 : ℝ) ≤ m := by exact_mod_cast hm
        linarith
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    rw [hv]; simp
  · rw [← hv]
    apply measure_mono
    rintro y ⟨hy1, hy2⟩
    exact ⟨(hmem' y).2 ⟨0, by simpa using hy1.le, by simpa using hy2⟩, hy1, by linarith⟩

lemma slice_null {n : ℕ} (i : Fin n) (c : ℝ) :
    volume {x : EuclideanSpace ℝ (Fin n) | x i = c} = 0 := by
  have h := (PiLp.volume_preserving_ofLp (Fin n)).measure_preimage
    (s := {f : Fin n → ℝ | f i = c})
    (measurableSet_eq_fun (measurable_pi_apply i) measurable_const).nullMeasurableSet
  rw [volume_pi, Measure.pi_hyperplane] at h
  exact h

end OMA.P_mo_257399_c2

open MeasureTheory Metric ProbabilityTheory Set OMA.P_mo_257399_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_257399_c2.main := by
  intro n hn
  set B := closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 with hB
  let i : Fin n := ⟨0, hn⟩
  have hB0 : volume B ≠ 0 := (measure_closedBall_pos volume _ one_pos).ne'
  have hBt : volume B ≠ ⊤ := measure_closedBall_lt_top.ne
  have : IsProbabilityMeasure (cond volume B) := cond_isProbabilityMeasure_of_finite hB0 hBt
  have hm : Measurable (fun x : EuclideanSpace ℝ (Fin n) => x i) := by fun_prop
  set ν := (cond volume B).map (fun x : EuclideanSpace ℝ (Fin n) => x i) with hν
  have : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hm.aemeasurable
  have hat : ∀ c, ν {c} = 0 := by
    intro c
    rw [hν, Measure.map_apply hm (measurableSet_singleton c)]
    exact cond_absolutelyContinuous (slice_null i c)
  have hF := cdf_cont ν hat
  refine ⟨fun x => Circle.exp (2 * Real.pi * cdf ν (x i)), ?_, ?_⟩
  · apply Continuous.continuousOn
    have : Continuous (fun x : EuclideanSpace ℝ (Fin n) => cdf ν (x i)) :=
      hF.comp (by fun_prop)
    fun_prop
  · intro α θ h0 h1
    obtain ⟨hS, hv⟩ := arc α θ h0 h1
    rw [← pit ν hat, Measure.map_apply hF.measurable hS, hν,
      Measure.map_apply hm (hF.measurable hS),
      cond_apply isClosed_closedBall.measurableSet] at hv
    rw [← hv, mul_right_comm, ENNReal.inv_mul_cancel hB0 hBt, one_mul]
    rfl
