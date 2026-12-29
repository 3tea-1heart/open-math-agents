import OMAStatements.S_mo_296623_c2

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace OMA.P_mo_296623_c2
open OMA.S_mo_296623_c2

lemma blocks {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {ι : Type} [Fintype ι] (W : ℕ → ι → Ω → ℝ)
    (hm : ∀ j i, Measurable (W j i)) (hl : ∀ j i, P.map (W j i) = ν)
    (hi : iIndepFun (fun p : ℕ × ι => W p.1 p.2) P) (S : Set (ι → ℝ)) (hS : MeasurableSet S) (n : ℕ) :
    P.real (⋂ j ∈ Finset.range n, {ω | (fun i => W j i ω) ∈ S})
      = ((Measure.pi fun _ : ι => ν).real S) ^ n := by
  have h1 := (iIndepFun_iff_map_fun_eq_infinitePi_map (fun p : ℕ × ι => hm p.1 p.2)).1 hi
  simp only [hl] at h1
  have h2 := Measure.infinitePi_map_curry (fun (_ : ℕ) (_ : ι) => ν)
  rw [← h1, Measure.map_map (by fun_prop) (by fun_prop)] at h2
  have h3 : (⇑(MeasurableEquiv.curry ℕ ι ℝ) ∘ fun ω (p : ℕ × ι) => W p.1 p.2 ω)
      = fun ω j i => W j i ω := by
    funext ω j i; rfl
  rw [h3, Measure.infinitePi_eq_pi (μ := fun _ : ι => ν)] at h2
  have h4 : (⋂ j ∈ Finset.range n, {ω | (fun i => W j i ω) ∈ S})
      = (fun ω j i => W j i ω) ⁻¹' ((↑(Finset.range n) : Set ℕ).pi fun _ => S) := by
    ext ω; simp [Set.mem_pi]
  have h5 : P (⋂ j ∈ Finset.range n, {ω | (fun i => W j i ω) ∈ S})
      = ((Measure.pi fun _ : ι => ν) S) ^ n := by
    rw [h4, ← Measure.map_apply (by fun_prop)
      (MeasurableSet.pi (Finset.countable_toSet _) fun _ _ => hS), h2,
      Measure.infinitePi_pi _ (fun _ _ => hS)]
    simp
  rw [measureReal_def, h5, ENNReal.toReal_pow, measureReal_def]

section pit
variable {ν : Measure ℝ} [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure ν] in
lemma ivt (hc : Continuous (cdf ν)) {t : ℝ} (h0 : 0 < t) (h1 : t < 1) : ∃ c, cdf ν c = t :=
  mem_range_of_exists_le_of_exists_ge hc
    (((tendsto_cdf_atBot ν).eventually (gt_mem_nhds h0)).exists.imp fun _ h => h.le)
    (((tendsto_cdf_atTop ν).eventually (lt_mem_nhds h1)).exists.imp fun _ h => h.le)

lemma pit_lt (hc : Continuous (cdf ν)) {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) :
    ν.real {x | cdf ν x < t} = t := by
  rcases h0.eq_or_lt with rfl | h0
  · have : {x | cdf ν x < 0} = ∅ := by
      ext x; simpa using cdf_nonneg ν x
    simp [this]
  apply le_antisymm
  · obtain ⟨c, hc'⟩ := ivt hc h0 h1
    calc _ ≤ ν.real (Iic c) := measureReal_mono (fun x hx => by
            by_contra h
            have := monotone_cdf ν (not_le.1 h).le
            simp only [Set.mem_ofPred_eq] at hx
            linarith)
      _ = t := by rw [← cdf_eq_real, hc']
  · apply le_of_forall_lt
    intro s hs
    obtain ⟨c, hc'⟩ := ivt hc (t := (max s 0 + t) / 2) (by positivity)
      (by have := max_lt hs h0; linarith)
    have h2 := max_lt hs h0
    have h3 := le_max_left s 0
    calc s < cdf ν c := by rw [hc']; linarith
      _ = ν.real (Iic c) := cdf_eq_real _ _
      _ ≤ _ := measureReal_mono (fun x hx => by
            have := monotone_cdf ν hx
            simp only [Set.mem_ofPred_eq]
            linarith)

lemma pit_gt (hc : Continuous (cdf ν)) {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) :
    ν.real {x | 1 - t < cdf ν x} = t := by
  have hle : ν.real {x | cdf ν x ≤ 1 - t} = 1 - t := by
    rcases h0.eq_or_lt with rfl | h0
    · have : {x | cdf ν x ≤ 1 - 0} = Set.univ := by
        ext x; simpa using cdf_le_one ν x
      rw [this]; simp
    apply le_antisymm
    · apply le_of_forall_gt
      intro s hs
      have h2 := lt_min hs (by linarith : 1 - t < 1)
      have h3 := min_le_left s 1
      have h4 := min_le_right s 1
      obtain ⟨c, hc'⟩ := ivt hc (t := (min s 1 + (1 - t)) / 2) (by linarith) (by linarith)
      calc _ ≤ ν.real (Iic c) := measureReal_mono (fun x hx => by
              by_contra h
              have := monotone_cdf ν (not_le.1 h).le
              simp only [Set.mem_ofPred_eq] at hx
              linarith)
        _ = cdf ν c := (cdf_eq_real _ _).symm
        _ < s := by rw [hc']; linarith
    · obtain ⟨c, hc'⟩ := ivt hc (t := 1 - t) (by linarith) (by linarith)
      calc 1 - t = ν.real (Iic c) := by rw [← cdf_eq_real, hc']
        _ ≤ _ := measureReal_mono (fun x hx => by
              have := monotone_cdf ν hx
              simp only [Set.mem_ofPred_eq]
              linarith)
  have hms : MeasurableSet {x | cdf ν x ≤ 1 - t} := measurableSet_le hc.measurable measurable_const
  have : {x | 1 - t < cdf ν x} = {x | cdf ν x ≤ 1 - t}ᶜ := by ext x; simp
  rw [this, probReal_compl_eq_one_sub hms, hle]
  ring

lemma pi_real {ι : Type} [Fintype ι] (s : ι → Set ℝ) :
    (Measure.pi fun _ : ι => ν).real (Set.univ.pi s) = ∏ i, ν.real (s i) := by
  simp [Measure.real, Measure.pi_pi, ENNReal.toReal_prod]
end pit

lemma ecdf_nonneg {k : ℕ} (x : Fin k → ℝ) (t : ℝ) : 0 ≤ ecdf x t := by
  unfold ecdf; positivity

lemma ecdf_le_one {k : ℕ} (x : Fin k → ℝ) (t : ℝ) : ecdf x t ≤ 1 := by
  unfold ecdf
  apply div_le_one_of_le₀ _ (by positivity)
  exact_mod_cast (Finset.card_le_univ _).trans (by simp)

lemma ecdf_eq_one {k : ℕ} (hk : 0 < k) (x : Fin k → ℝ) (t : ℝ) (h : ∀ i, x i ≤ t) : ecdf x t = 1 := by
  unfold ecdf
  have : (0 : ℝ) < k := by exact_mod_cast hk
  simp [h, this.ne']

lemma ecdf_eq_zero {k : ℕ} (x : Fin k → ℝ) (t : ℝ) (h : ∀ i, t < x i) : ecdf x t = 0 := by
  unfold ecdf
  simp [Finset.filter_eq_empty_iff, h]

lemma ecdf_ge {k : ℕ} (hk : 0 < k) (x : Fin k → ℝ) (t : ℝ) (h : ∃ i, x i ≤ t) :
    1 / (k : ℝ) ≤ ecdf x t := by
  unfold ecdf
  have : (0 : ℝ) < k := by exact_mod_cast hk
  gcongr
  obtain ⟨i, hi⟩ := h
  exact_mod_cast Finset.card_pos.2 ⟨i, by simpa using hi⟩

lemma ecdf_le {k : ℕ} (hk : 0 < k) (x : Fin k → ℝ) (t : ℝ) (h : ∃ i, t < x i) :
    ecdf x t ≤ 1 - 1 / (k : ℝ) := by
  unfold ecdf
  have h0 : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨i, hi⟩ := h
  have h1 : (Finset.univ.filter fun i => x i ≤ t).card < k := by
    have := Finset.card_lt_univ_of_notMem (s := Finset.univ.filter fun i => x i ≤ t) (x := i)
      (by simpa using hi)
    simpa using this
  have h2 : ((Finset.univ.filter fun i => x i ≤ t).card : ℝ) + 1 ≤ k := by exact_mod_cast h1
  rw [one_sub_div h0.ne']
  gcongr
  linarith

lemma abs_le_one' {a b : ℝ} (h1 : 0 ≤ a) (h2 : a ≤ 1) (h3 : 0 ≤ b) (h4 : b ≤ 1) : |a - b| ≤ 1 :=
  abs_le.2 ⟨by linarith, by linarith⟩

section one
variable {ν : Measure ℝ}

lemma one_pt {m : ℕ} (x : Fin m → ℝ) (t : ℝ) : |ecdf x t - cdf ν t| ≤ 1 :=
  abs_le_one' (ecdf_nonneg _ _) (ecdf_le_one _ _) (cdf_nonneg _ _) (cdf_le_one _ _)

lemma ksOne_le_one {m : ℕ} (x : Fin m → ℝ) : ksOne ν x ≤ 1 := ciSup_le fun t => one_pt x t

lemma ksOne_le_iff {m : ℕ} (x : Fin m → ℝ) (y : ℝ) :
    ksOne ν x ≤ y ↔ ∀ t, |ecdf x t - cdf ν t| ≤ y :=
  ciSup_le_iff ⟨1, by rintro _ ⟨t, rfl⟩; exact one_pt x t⟩

lemma ksOne_event [IsProbabilityMeasure ν] (hc : Continuous (cdf ν)) {m : ℕ} (hm : 0 < m) {t : ℝ}
    (h1 : t ≤ 1 / m) (x : Fin m → ℝ) :
    ksOne ν x ≤ 1 - t ↔
      x ∈ ((Set.univ.pi fun _ => {x | cdf ν x < t}) ∪ (Set.univ.pi fun _ => {x | 1 - t < cdf ν x}))ᶜ := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  rw [ksOne_le_iff, Set.mem_compl_iff, ← not_iff_not, not_not]
  push Not
  simp only [Set.mem_union, Set.mem_pi, Set.mem_univ, true_imp_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨s, hs⟩
    rcases lt_abs.1 hs with h | h
    · left
      have h2 : ∀ i, x i ≤ s := by
        by_contra hcon
        push Not at hcon
        have := ecdf_le hm x s hcon
        have := cdf_nonneg ν s
        linarith
      intro i
      have := monotone_cdf ν (h2 i)
      have := ecdf_le_one x s
      linarith
    · right
      have h2 : ∀ i, s < x i := by
        by_contra hcon
        push Not at hcon
        have := ecdf_ge hm x s hcon
        have := cdf_le_one ν s
        linarith
      intro i
      have := monotone_cdf ν (h2 i).le
      have := ecdf_nonneg x s
      linarith
  · rintro (h | h)
    · obtain ⟨i, hi⟩ := Finite.exists_max x
      refine ⟨x i, lt_abs.2 (Or.inl ?_)⟩
      rw [ecdf_eq_one hm x _ hi]
      linarith [h i]
    · obtain ⟨i, hi⟩ := Finite.exists_min x
      have h2 : ∀ᶠ s in 𝓝[<] (x i), 1 - t < cdf ν s :=
        (hc.continuousAt.eventually (lt_mem_nhds (h i))).filter_mono nhdsWithin_le_nhds
      obtain ⟨s, hs1, hs2⟩ := (h2.and self_mem_nhdsWithin).exists
      refine ⟨s, lt_abs.2 (Or.inr ?_)⟩
      rw [ecdf_eq_zero x s fun j => lt_of_lt_of_le hs2 (hi j)]
      linarith

lemma ksOne_prob [IsProbabilityMeasure ν] (hc : Continuous (cdf ν)) {m : ℕ} (hm : 0 < m) {t : ℝ}
    (h0 : 0 ≤ t) (h1 : t ≤ 1 / m) (h2 : t ≤ 1 / 2) :
    MeasurableSet {x : Fin m → ℝ | ksOne ν x ≤ 1 - t} ∧
    (Measure.pi fun _ : Fin m => ν).real {x | ksOne ν x ≤ 1 - t} = 1 - 2 * t ^ m := by
  have he : {x : Fin m → ℝ | ksOne ν x ≤ 1 - t} =
      ((Set.univ.pi fun _ => {x | cdf ν x < t}) ∪ (Set.univ.pi fun _ => {x | 1 - t < cdf ν x}))ᶜ := by
    ext x; exact ksOne_event hc hm h1 x
  have mA : MeasurableSet (Set.univ.pi fun _ : Fin m => {x | cdf ν x < t}) :=
    MeasurableSet.univ_pi fun _ => measurableSet_lt hc.measurable measurable_const
  have mB : MeasurableSet (Set.univ.pi fun _ : Fin m => {x | 1 - t < cdf ν x}) :=
    MeasurableSet.univ_pi fun _ => measurableSet_lt measurable_const hc.measurable
  rw [he]
  refine ⟨(mA.union mB).compl, ?_⟩
  rw [probReal_compl_eq_one_sub (mA.union mB), measureReal_union _ mB, pi_real, pi_real,
    pit_lt hc h0 (by linarith), pit_gt hc h0 (by linarith)]
  · simp; ring
  · rw [Set.disjoint_left]
    intro x hx hy
    have a := hx ⟨0, hm⟩ trivial
    have b := hy ⟨0, hm⟩ trivial
    simp only [Set.mem_ofPred_eq] at a b
    linarith
end one

lemma maxStat_event {Ω : Type} (D : ℕ → Ω → ℝ) {n : ℕ} (hn : 0 < n) (y : ℝ) :
    {ω | maxStat D n ω ≤ y} = ⋂ j ∈ Finset.range n, {ω | D j ω ≤ y} := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  ext ω
  simp only [maxStat, Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_range]
  rw [ciSup_le_iff (Set.finite_range _).bddAbove]
  exact ⟨fun h j hj => h ⟨j, hj⟩, fun h j => h j j.2⟩

section oneMain
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Measure ℝ} [IsProbabilityMeasure ν]

lemma one_formula (hc : Continuous (cdf ν)) {m : ℕ} (hm : 0 < m) (X : ℕ → Fin m → Ω → ℝ)
    (hX : ∀ j i, Measurable (X j i)) (hl : ∀ j i, P.map (X j i) = ν)
    (hi : iIndepFun (fun p : ℕ × Fin m => X p.1 p.2) P) {n : ℕ} (hn : 0 < n) {t : ℝ}
    (h0 : 0 ≤ t) (h1 : t ≤ 1 / m) (h2 : t ≤ 1 / 2) :
    P.real {ω | maxStat (fun j ω => ksOne ν fun i => X j i ω) n ω ≤ 1 - t} = (1 - 2 * t ^ m) ^ n := by
  obtain ⟨a, b⟩ := ksOne_prob hc hm h0 h1 h2
  rw [maxStat_event _ hn, ← b, ← blocks X hX hl hi _ a n]
  rfl

lemma one_limit (hc : Continuous (cdf ν)) {m : ℕ} (hm : 0 < m) (X : ℕ → Fin m → Ω → ℝ)
    (hX : ∀ j i, Measurable (X j i)) (hl : ∀ j i, P.map (X j i) = ν)
    (hi : iIndepFun (fun p : ℕ × Fin m => X p.1 p.2) P) :
    HasWeibullLimit P (maxStat fun j ω => ksOne ν fun i => X j i ω)
          (fun _ => 1) (fun n => (2 * (n : ℝ)) ^ (-(1 / (m : ℝ)))) m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  intro x
  unfold weibullCDF
  split_ifs with hx
  · have ht : Tendsto (fun n : ℕ => (2 * (n : ℝ)) ^ (-(1 / (m : ℝ))) * (-x)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => 2 * (n : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
      simpa using ((tendsto_rpow_neg_atTop (y := 1 / (m : ℝ)) (by positivity)).comp h1).mul_const (-x)
    have hlim : Tendsto (fun n : ℕ => (1 + (-((-x) ^ m) / (n : ℝ))) ^ n) atTop
        (𝓝 (Real.exp (-((-x) ^ m)))) := Real.tendsto_one_add_div_pow_exp _
    rw [Real.rpow_natCast]
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop 0,
      ht.eventually (ge_mem_nhds (show (0 : ℝ) < 1 / m by positivity)),
      ht.eventually (ge_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with n hn h1 h2
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have := one_formula hc hm X hX hl hi hn
      (mul_nonneg (by positivity) (by linarith)) h1 h2
    have e : 1 + (2 * (n : ℝ)) ^ (-(1 / (m : ℝ))) * x
      = 1 - (2 * (n : ℝ)) ^ (-(1 / (m : ℝ))) * (-x) := by ring
    simp only [e]
    rw [this, mul_pow, ← Real.rpow_natCast (_ ^ (-(1 / (m : ℝ)))) m, ← Real.rpow_mul (by positivity),
      show -(1 / (m : ℝ)) * m = -1 by field_simp, Real.rpow_neg_one]
    congr 1
    field_simp
    ring
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : {ω | maxStat (fun j ω => ksOne ν fun i => X j i ω) n ω ≤
        1 + (2 * (n : ℝ)) ^ (-(1 / (m : ℝ))) * x} = Set.univ := by
      rw [maxStat_event _ hn]
      ext ω
      simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro j _
      have : 0 ≤ (2 * (n : ℝ)) ^ (-(1 / (m : ℝ))) * x :=
        mul_nonneg (by positivity) (not_lt.1 hx)
      linarith [ksOne_le_one (ν := ν) fun i => X j i ω]
    rw [this]; simp
end oneMain

/-- Uniqueness of the exponent. -/
lemma unique_exp {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (M : ℕ → Ω → ℝ) (u₀ s₀ : ℕ → ℝ) (hs₀ : ∀ᶠ n in atTop, 0 < s₀ n) {β α : ℝ} (hβ : 0 < β) (hα : 0 < α)
    (h₀ : HasWeibullLimit P M u₀ s₀ β) (u s : ℕ → ℝ) (h : HasWeibullLimit P M u s α) : α = β := by
  set γ := α / β with hγ
  have hγ0 : 0 < γ := by positivity
  -- normalized points
  have key : ∀ v : ℝ, 0 < v →
      Tendsto (fun n => (u₀ n - u n) / s₀ n + s n / s₀ n * v) atTop (𝓝 (v ^ γ)) := by
    intro v hv
    have hvγ : 0 < v ^ γ := by positivity
    have h1 := h (-v)
    have e1 : weibullCDF α (-v) = Real.exp (-((v ^ γ) ^ β)) := by
      rw [weibullCDF, if_pos (by linarith), neg_neg, ← Real.rpow_mul hv.le, hγ, div_mul_cancel₀ _ hβ.ne']
    rw [e1] at h1
    rw [tendsto_order]
    constructor
    · intro c hc
      set c' := max c (v ^ γ / 2)
      have hc' : c' < v ^ γ := max_lt hc (by linarith)
      have hc0 : 0 < c' := lt_of_lt_of_le (by positivity) (le_max_right _ _)
      have h2 := h₀ (-c')
      rw [weibullCDF, if_pos (by linarith), neg_neg] at h2
      have h3 : Real.exp (-((v ^ γ) ^ β)) < Real.exp (-(c' ^ β)) :=
        Real.exp_lt_exp.2 (neg_lt_neg (Real.rpow_lt_rpow hc0.le hc' hβ))
      filter_upwards [h1.eventually_lt h2 h3, hs₀] with n hn hs
      by_contra hcon
      push Not at hcon
      refine absurd hn (not_lt.2 (measureReal_mono fun ω hω => ?_))
      simp only [Set.mem_ofPred_eq] at hω ⊢
      have h4 : (u₀ n - u n) / s₀ n + s n / s₀ n * v ≤ c' := hcon.trans (le_max_left _ _)
      have h5 := mul_le_mul_of_nonneg_left h4 hs.le
      have h6 : s₀ n * ((u₀ n - u n) / s₀ n + s n / s₀ n * v) = u₀ n - u n + s n * v := by
        field_simp
      linarith
    · intro c hc
      have hc0 : 0 < c := hvγ.trans hc
      have h2 := h₀ (-c)
      rw [weibullCDF, if_pos (by linarith), neg_neg] at h2
      have h3 : Real.exp (-(c ^ β)) < Real.exp (-((v ^ γ) ^ β)) :=
        Real.exp_lt_exp.2 (neg_lt_neg (Real.rpow_lt_rpow hvγ.le hc hβ))
      filter_upwards [h2.eventually_lt h1 h3, hs₀] with n hn hs
      by_contra hcon
      push Not at hcon
      refine absurd hn (not_lt.2 (measureReal_mono fun ω hω => ?_))
      simp only [Set.mem_ofPred_eq] at hω ⊢
      have h5 := mul_le_mul_of_nonneg_left hcon hs.le
      have h6 : s₀ n * ((u₀ n - u n) / s₀ n + s n / s₀ n * v) = u₀ n - u n + s n * v := by
        field_simp
      linarith
  have k1 := key 1 one_pos
  have k2 := key 2 two_pos
  have k4 := key 4 four_pos
  have l1 := (k2.sub k1).const_mul 2
  have l2 := k4.sub k2
  have l3 := tendsto_nhds_unique (l1.congr fun n => by ring) l2
  have e4 : (4 : ℝ) ^ γ = 2 ^ γ * 2 ^ γ := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
  rw [e4, Real.one_rpow] at l3
  have g1 : (1 : ℝ) < 2 ^ γ := Real.one_lt_rpow (by norm_num) hγ0
  have g2 : (2 : ℝ) ^ γ = 2 := by
    have : ((2 : ℝ) ^ γ - 1) * (2 ^ γ - 2) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h <;> linarith
  have g3 : γ = 1 := by
    have : (2 : ℝ) ^ γ = 2 ^ (1 : ℝ) := by rw [g2, Real.rpow_one]
    have h7 := congrArg Real.log this
    rw [Real.log_rpow two_pos, Real.log_rpow two_pos] at h7
    exact mul_right_cancel₀ (Real.log_pos one_lt_two).ne' h7
  rw [hγ, div_eq_one_iff_eq hβ.ne'] at g3
  exact g3

lemma ksTwo_le_one {a b : ℕ} (x : Fin a → ℝ) (y : Fin b → ℝ) : ksTwo x y ≤ 1 :=
  ciSup_le fun _ => abs_le_one' (ecdf_nonneg _ _) (ecdf_le_one _ _) (ecdf_nonneg _ _) (ecdf_le_one _ _)

lemma ksTwo_ge {a b : ℕ} (ha : 0 < a) (x : Fin a → ℝ) (y : Fin b → ℝ) (c : ℝ)
    (hx : ∀ i, x i ≤ c) (hy : ∀ i, c < y i) : 1 ≤ ksTwo x y := by
  have h := le_ciSup (f := fun t => |ecdf x t - ecdf y t|)
    ⟨1, by
      rintro _ ⟨t, rfl⟩
      exact abs_le_one' (ecdf_nonneg _ _) (ecdf_le_one _ _) (ecdf_nonneg _ _) (ecdf_le_one _ _)⟩ c
  simp only [ecdf_eq_one ha x c hx, ecdf_eq_zero y c hy, sub_zero, abs_one] at h
  exact h

lemma two_none {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hc : Continuous (cdf ν)) {a b : ℕ} (ha : 0 < a)
    (Z : ℕ → Fin a ⊕ Fin b → Ω → ℝ)
    (hZ : ∀ j i, Measurable (Z j i)) (hl : ∀ j i, P.map (Z j i) = ν)
    (hi : iIndepFun (fun p : ℕ × (Fin a ⊕ Fin b) => Z p.1 p.2) P) (α : ℝ) (u s : ℕ → ℝ) :
    ¬ HasWeibullLimit P
      (maxStat fun j ω => ksTwo (fun i => Z j (Sum.inl i) ω) (fun i => Z j (Sum.inr i) ω)) u s α := by
  intro h
  obtain ⟨c, hc'⟩ := ivt hc (t := 1 / 2) (by norm_num) (by norm_num)
  have hc1 : ν.real (Iic c) = 1 / 2 := by rw [← cdf_eq_real, hc']
  have hc2 : ν.real (Ioi c) = 1 / 2 := by
    rw [← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, hc1]; norm_num
  let T : Fin a ⊕ Fin b → Set ℝ := Sum.elim (fun _ => Iic c) (fun _ => Ioi c)
  have hT : MeasurableSet (Set.univ.pi T) := MeasurableSet.univ_pi fun i => by
    rcases i with i | i
    · exact measurableSet_Iic
    · exact measurableSet_Ioi
  set q := (Measure.pi fun _ : Fin a ⊕ Fin b => ν).real (Set.univ.pi T)ᶜ with hq
  have hq0 : 0 ≤ q := measureReal_nonneg
  have hq1 : q < 1 := by
    rw [hq, probReal_compl_eq_one_sub hT, pi_real]
    have : 0 < ∏ i, ν.real (T i) := Finset.prod_pos fun i _ => by
      rcases i with i | i
      · change 0 < ν.real (Iic c); rw [hc1]; norm_num
      · change 0 < ν.real (Ioi c); rw [hc2]; norm_num
    linarith
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1
  have h1 := h (-1)
  rw [weibullCDF, if_pos (by norm_num), neg_neg, Real.one_rpow] at h1
  have p1 : 0 < Real.exp (-1) := Real.exp_pos _
  have p2 : Real.exp (-1) < 1 := by rw [← Real.exp_zero, Real.exp_lt_exp]; norm_num
  obtain ⟨n, ⟨n1, n2⟩, n3, n4⟩ := ((h1.eventually (Ioo_mem_nhds (half_lt_self p1) p2)).and
    ((hpow.eventually (gt_mem_nhds (half_pos p1))).and (eventually_gt_atTop 0))).exists
  rw [maxStat_event _ n4] at n1 n2
  rcases le_or_gt 1 (u n + s n * (-1)) with hy | hy
  · have : (⋂ j ∈ Finset.range n, {ω | ksTwo (fun i => Z j (Sum.inl i) ω) (fun i => Z j (Sum.inr i) ω)
        ≤ u n + s n * (-1)}) = Set.univ := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact fun j _ => (ksTwo_le_one _ _).trans hy
    rw [this] at n2
    simp at n2
  · have := blocks Z hZ hl hi _ hT.compl n
    rw [← hq] at this
    have h5 : P.real (⋂ j ∈ Finset.range n, {ω | ksTwo (fun i => Z j (Sum.inl i) ω)
        (fun i => Z j (Sum.inr i) ω) ≤ u n + s n * (-1)}) ≤ q ^ n := by
      rw [← this]
      refine measureReal_mono ?_ (measure_ne_top _ _)
      intro ω hω
      simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hω ⊢
      intro j hj hmem
      have := ksTwo_ge ha (fun i => Z j (Sum.inl i) ω) (fun i => Z j (Sum.inr i) ω) c
        (fun i => hmem (Sum.inl i) trivial) (fun i => hmem (Sum.inr i) trivial)
      linarith [hω j hj]
    linarith

end OMA.P_mo_296623_c2

open OMA.P_mo_296623_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_296623_c2.main := by
  intro Ω _ P _ ν _ hc
  refine ⟨fun m hm X hX hl hi => ?_, fun a b ha _ Z hZ hl hi α u s _ _ => two_none hc ha Z hZ hl hi α u s⟩
  have h := one_limit hc hm X hX hl hi
  refine ⟨h, fun α u s hα _ h' => unique_exp _ _ _ ?_ (by exact_mod_cast hm) hα h u s h'⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  positivity
