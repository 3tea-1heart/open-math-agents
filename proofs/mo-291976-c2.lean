import OMAStatements.S_mo_291976_c2

namespace OMA.P_mo_291976_c2

open OMA.S_mo_291976_c2 MeasureTheory Filter Topology

lemma countable_index {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [TopologicalSpace.SeparableSpace H] {ι : Type} (b : HilbertBasis ι ℂ H) : Countable ι := by
  refine Pairwise.countable_of_isOpen_disjoint (s := fun i => Metric.ball (b i) (1 / 2)) ?_
    (fun i => Metric.isOpen_ball) (fun i => ⟨b i, by simp⟩)
  intro i j hij
  apply Metric.ball_disjoint_ball
  have h1 : ‖b i - b j‖ ^ 2 = 2 := by
    rw [@norm_sub_sq ℂ, b.orthonormal.1 i, b.orthonormal.1 j, b.orthonormal.2 hij]
    norm_num
  rw [dist_eq_norm]
  nlinarith [norm_nonneg (b i - b j)]

lemma measurable_norm_of_weak {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [MeasurableSpace Ω] {ι : Type} [Countable ι] (b : HilbertBasis ι ℂ H) (f : Ω → H)
    (hf : ∀ y, Measurable (fun t => inner ℂ y (f t))) : Measurable (fun t => ‖f t‖) := by
  have h : ∀ t, ‖f t‖ = Real.sqrt (∑' i, ‖inner ℂ (b i) (f t)‖ ^ 2) := by
    intro t
    have h1 := (b.hasSum_inner_mul_inner (f t) (f t)).tsum_eq
    have h2 : ∀ i, inner ℂ (f t) (b i) * inner ℂ (b i) (f t)
        = ((‖inner ℂ (b i) (f t)‖ ^ 2 : ℝ) : ℂ) := by
      intro i
      rw [← inner_conj_symm (f t) (b i), mul_comm, RCLike.mul_conj]
      norm_cast
    simp_rw [h2] at h1
    rw [← Complex.ofReal_tsum, inner_self_eq_norm_sq_to_K] at h1
    have h3 : (∑' i, ‖inner ℂ (b i) (f t)‖ ^ 2) = ‖f t‖ ^ 2 :=
      Complex.ofReal_injective (h1.trans (by push_cast; rfl))
    rw [h3, Real.sqrt_sq (norm_nonneg _)]
  simp_rw [h]
  apply Measurable.sqrt
  have h4 : ∀ t, (∑' i, ‖inner ℂ (b i) (f t)‖ ^ 2)
      = (∑' i, ENNReal.ofReal (‖inner ℂ (b i) (f t)‖ ^ 2)).toReal := by
    intro t
    rw [ENNReal.tsum_toReal_eq (fun i => ENNReal.ofReal_ne_top)]
    exact tsum_congr fun i => (ENNReal.toReal_ofReal (by positivity)).symm
  simp_rw [h4]
  exact (Measurable.tsum fun i =>
    ((hf (b i)).norm.pow_const 2).ennreal_ofReal).ennreal_toReal

lemma positive_part {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (φ : ℕ → Ω → H →L[ℂ] H) (ψ : Ω → H →L[ℂ] H)
    (hm : ∀ n, @Measurable Ω (H →WOT[ℂ] H) _ (borel (H →WOT[ℂ] H))
      (fun t => ContinuousLinearMapWOT.ofCLM (φ n t)))
    (hc : ∀ t x, Tendsto (fun n => φ n t x) atTop (𝓝 (ψ t x)))
    (ι : Type) (b : HilbertBasis ι ℂ H) (ρ : H →L[ℂ] H)
    (hs : Summable (fun i => inner ℂ (b i) (ρ (b i)))) (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ (E : Set Ω) (p : H →L[ℂ] H), MeasurableSet E ∧ p ∈ Set.univ ∧ IsStarProjection p ∧
      μ E < ENNReal.ofReal ε ∧ ‖traceIn b (ρ * (1 - p))‖ < δ ∧
      Tendsto (fun n => ⨆ t ∈ Eᶜ, ‖(φ n t - ψ t) * p‖ₑ) atTop (𝓝 0) := by
  classical
  have hcount := countable_index b
  have hw : ∀ n x y, Measurable (fun t => inner ℂ y (φ n t x)) := by
    intro n x y
    let _ : MeasurableSpace (H →WOT[ℂ] H) := borel _
    have : BorelSpace (H →WOT[ℂ] H) := ⟨rfl⟩
    have h1 : Continuous (fun A : H →WOT[ℂ] H => inner ℂ y (A x)) :=
      ContinuousLinearMapWOT.continuous_inner_apply continuous_id x y
    exact h1.measurable.comp (hm n)
  have hw' : ∀ x y, Measurable (fun t => inner ℂ y (ψ t x)) := by
    intro x y
    refine measurable_of_tendsto_metrizable (fun n => hw n x y) ?_
    rw [tendsto_pi_nhds]
    intro t
    exact Tendsto.inner tendsto_const_nhds (hc t x)
  have hn : ∀ n x, Measurable (fun t => ‖(φ n t - ψ t) x‖) := by
    intro n x
    apply measurable_norm_of_weak b
    intro y
    simp only [sub_apply, inner_sub_right]
    exact (hw n x y).sub (hw' x y)
  obtain ⟨s, hs'⟩ : ∃ s : Finset ι, ‖∑ i ∈ s, inner ℂ (b i) (ρ (b i))
      - ∑' i, inner ℂ (b i) (ρ (b i))‖ < δ := by
    have h := (Metric.tendsto_nhds.1 hs.hasSum δ hδ).exists
    simpa only [dist_eq_norm] using h
  let p : H →L[ℂ] H := ∑ i ∈ s, InnerProductSpace.rankOne ℂ (b i) (b i)
  have hpx : ∀ x, p x = ∑ i ∈ s, inner ℂ (b i) x • b i := by
    intro x; simp [p]
  have hpb : ∀ j, p (b j) = if j ∈ s then b j else 0 := by
    intro j
    rw [hpx]
    have : ∀ i, inner ℂ (b i) (b j) = if i = j then (1:ℂ) else 0 :=
      fun i => (orthonormal_iff_ite.1 b.orthonormal) i j
    simp [this, ite_smul]
  have hproj : IsStarProjection p := by
    constructor
    · ext x
      change p (p x) = p x
      conv_lhs => rw [hpx x]
      rw [map_sum, hpx x]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [map_smul, hpb, if_pos hi]
    · have : p.IsPositive := by
        apply ContinuousLinearMap.isPositive_sum
        intro i _
        exact InnerProductSpace.isPositive_rankOne_self _
      exact this.isSelfAdjoint
  let g : ℕ → Ω → ℝ := fun n t => ∑ i ∈ s, ‖(φ n t - ψ t) (b i)‖
  have hgm : ∀ n, StronglyMeasurable (g n) := fun n =>
    (Finset.measurable_sum s fun i _ => hn n (b i)).stronglyMeasurable
  have hg0 : ∀ t, Tendsto (fun n => g n t) atTop (𝓝 0) := by
    intro t
    have : Tendsto (fun n => g n t) atTop (𝓝 (∑ i ∈ s, (0:ℝ))) := by
      refine tendsto_finsetSum _ fun i _ => ?_
      have := ((hc t (b i)).sub_const (ψ t (b i))).norm
      simpa using this
    simpa using this
  obtain ⟨E, hE, hμ, hu⟩ := tendstoUniformlyOn_of_ae_tendsto' (μ := μ) (f := g) (g := fun _ => 0)
    hgm stronglyMeasurable_const (Eventually.of_forall hg0) (half_pos hε)
  refine ⟨E, p, hE, Set.mem_univ _, hproj, ?_, ?_, ?_⟩
  · refine hμ.trans_lt ?_
    exact (ENNReal.ofReal_lt_ofReal_iff hε).2 (half_lt_self hε)
  · have h1 : ∀ i, inner ℂ (b i) ((ρ * (1 - p)) (b i))
        = inner ℂ (b i) (ρ (b i)) - if i ∈ s then inner ℂ (b i) (ρ (b i)) else 0 := by
      intro i
      change inner ℂ (b i) (ρ (b i - p (b i))) = _
      rw [hpb]
      split_ifs <;> simp
    unfold traceIn
    simp_rw [h1]
    have h2 : HasSum (fun i => if i ∈ s then inner ℂ (b i) (ρ (b i)) else 0)
        (∑ i ∈ s, inner ℂ (b i) (ρ (b i))) := by
      have h3 : HasSum (fun i => if i ∈ s then inner ℂ (b i) (ρ (b i)) else 0)
          (∑ i ∈ s, if i ∈ s then inner ℂ (b i) (ρ (b i)) else 0) :=
        hasSum_sum_of_ne_finset_zero (fun i hi => if_neg hi)
      rwa [Finset.sum_congr rfl fun i hi => if_pos hi] at h3
    rw [(hs.hasSum.sub h2).tsum_eq, norm_sub_rev]
    exact hs'
  · have hbound : ∀ n t, ‖(φ n t - ψ t) * p‖ ≤ g n t := by
      intro n t
      refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun i _ => norm_nonneg _) ?_
      intro x
      change ‖(φ n t - ψ t) (p x)‖ ≤ _
      rw [hpx, map_sum, Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [map_smul, norm_smul, mul_comm]
      gcongr
      have := norm_inner_le_norm (𝕜 := ℂ) (b i) x
      rwa [b.orthonormal.1 i, one_mul] at this
    rw [ENNReal.tendsto_nhds_zero]
    intro η hη
    obtain ⟨r, hr0, hr⟩ := ENNReal.lt_iff_exists_real_btwn.1 hη
    have hrpos : 0 < r := by simpa using hr.1
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hu r hrpos] with n hn'
    refine iSup₂_le fun t ht => ?_
    have h3 := hn' t ht
    rw [dist_comm, Real.dist_eq, sub_zero] at h3
    refine le_trans ?_ hr.2.le
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ((hbound n t).trans ((le_abs_self _).trans h3.le))

/-! ### The counterexample -/

/-- Multiplication by the indicator of `s` on `L²`. -/
noncomputable def ind {α : Type*} [MeasurableSpace α] (μ : Measure α) {s : Set α}
    (hs : MeasurableSet s) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun f => ((Lp.memLp f).indicator hs).toLp
      map_add' := by
        intro f g
        rw [← MemLp.toLp_add]
        apply MemLp.toLp_congr
        filter_upwards [Lp.coeFn_add f g] with x hx
        by_cases h : x ∈ s
        · simp only [Set.indicator_of_mem h, Pi.add_apply]
          exact hx
        · simp [h]
      map_smul' := by
        intro c f
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        apply MemLp.toLp_congr
        filter_upwards [Lp.coeFn_smul c f] with x hx
        by_cases h : x ∈ s <;> simp [h, hx] } 1 (by
    intro f
    rw [one_mul]
    change ‖((Lp.memLp f).indicator hs).toLp‖ ≤ ‖f‖
    rw [Lp.norm_toLp, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) (eLpNorm_indicator_le _))

section
variable {α : Type*} [MeasurableSpace α] (μ : Measure α)

lemma ind_coe {s : Set α} (hs : MeasurableSet s) (f : Lp ℂ 2 μ) :
    (ind μ hs f : α → ℂ) =ᵐ[μ] s.indicator f := by
  have h : ind μ hs f = ((Lp.memLp f).indicator hs).toLp := by
    unfold ind
    rw [LinearMap.mkContinuous_apply]
    rfl
  rw [h]
  exact MemLp.coeFn_toLp _

lemma ind_comm {s t : Set α} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    ind μ hs * ind μ ht = ind μ ht * ind μ hs := by
  ext1 f
  change ind μ hs (ind μ ht f) = ind μ ht (ind μ hs f)
  apply Lp.ext
  filter_upwards [ind_coe μ hs (ind μ ht f), ind_coe μ ht (ind μ hs f), ind_coe μ hs f,
    ind_coe μ ht f] with x h1 h2 h3 h4
  rw [h1, h2]
  by_cases h : x ∈ s <;> by_cases h' : x ∈ t <;> simp [h, h', h3, h4]

lemma ind_idem {s : Set α} (hs : MeasurableSet s) : ind μ hs * ind μ hs = ind μ hs := by
  ext1 f
  change ind μ hs (ind μ hs f) = ind μ hs f
  apply Lp.ext
  filter_upwards [ind_coe μ hs (ind μ hs f), ind_coe μ hs f] with x h1 h2
  rw [h1]
  by_cases h : x ∈ s <;> simp [h, h2]

lemma ind_star {s : Set α} (hs : MeasurableSet s) : star (ind μ hs) = ind μ hs := by
  have : IsSelfAdjoint (ind μ hs) := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro f g
    change inner ℂ (ind μ hs f) g = inner ℂ f (ind μ hs g)
    rw [L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ind_coe μ hs f, ind_coe μ hs g] with x h1 h2
    rw [h1, h2]
    by_cases h : x ∈ s <;> simp [h]
  exact this

lemma ind_tendsto {I : ℕ → Set α} (hI : ∀ n, MeasurableSet (I n))
    (h0 : Tendsto (fun n => μ (I n)) atTop (𝓝 0)) (f : Lp ℂ 2 μ) :
    Tendsto (fun n => ind μ (hI n) f) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := (Lp.memLp f).eLpNorm_indicator_le (by norm_num) (by norm_num) (half_pos hε)
  filter_upwards [(ENNReal.tendsto_nhds_zero.1 h0) (ENNReal.ofReal δ) (by simpa using hδ)]
    with n hn
  rw [dist_zero_right]
  have h1 := h (I n) (hI n) hn
  change ‖((Lp.memLp f).indicator (hI n)).toLp‖ < ε
  rw [Lp.norm_toLp]
  refine (ENNReal.toReal_le_of_le_ofReal (half_pos hε).le h1).trans_lt (half_lt_self hε)

end

/-- The von Neumann algebra of all operators commuting with a self-adjoint family. -/
noncomputable def comm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : Set (H →L[ℂ] H)) : VonNeumannAlgebra H where
  toStarSubalgebra := StarSubalgebra.centralizer ℂ S
  centralizer_centralizer' := by
    change Set.centralizer (Set.centralizer
      ((StarSubalgebra.centralizer ℂ S : StarSubalgebra ℂ (H →L[ℂ] H)) : Set (H →L[ℂ] H))) =
      ((StarSubalgebra.centralizer ℂ S : StarSubalgebra ℂ (H →L[ℂ] H)) : Set (H →L[ℂ] H))
    rw [StarSubalgebra.coe_centralizer]
    exact Set.centralizer_centralizer_centralizer _

lemma mem_comm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : Set (H →L[ℂ] H)) (x : H →L[ℂ] H) :
    x ∈ (comm S : Set (H →L[ℂ] H)) ↔ ∀ g ∈ S, g * x = x * g ∧ star g * x = x * star g :=
  StarSubalgebra.mem_centralizer_iff ℂ

/-- The sliding dyadic intervals. -/
def I (n : ℕ) : Set ℝ :=
  Set.Ico ((n : ℝ) / 2 ^ Nat.log 2 n - 1) (((n : ℝ) + 1) / 2 ^ Nat.log 2 n - 1)

lemma I_meas (n : ℕ) : MeasurableSet (I n) := measurableSet_Ico

lemma I_vol (n : ℕ) : volume (I n) = ENNReal.ofReal ((1 / 2) ^ Nat.log 2 n) := by
  rw [I, Real.volume_Ico]
  congr 1
  rw [one_div, inv_pow]
  field_simp
  ring

lemma log_tendsto : Tendsto (fun n => Nat.log 2 n) atTop atTop := by
  rw [tendsto_atTop]
  intro k
  filter_upwards [eventually_ge_atTop (2 ^ k)] with n hn
  exact Nat.le_log_of_pow_le (by norm_num) hn

lemma I_cover (N : ℕ) (x : ℝ) (hx : x ∈ Set.Ico (0:ℝ) 1) : ∃ n, N ≤ n ∧ x ∈ I n := by
  have hp : (0:ℝ) < 2 ^ N := by positivity
  have h0 : 0 ≤ 2 ^ N * (1 + x) := by have := hx.1; positivity
  have h1 := Nat.floor_le h0
  have h2 := Nat.lt_floor_add_one (2 ^ N * (1 + x))
  have h3 : 2 ^ N ≤ ⌊2 ^ N * (1 + x)⌋₊ := by
    apply Nat.le_floor; push_cast; nlinarith [hx.1]
  have h4 : ⌊2 ^ N * (1 + x)⌋₊ < 2 ^ (N + 1) := by
    rw [Nat.floor_lt h0]; push_cast; rw [pow_succ]; nlinarith [hx.2]
  have h5 : Nat.log 2 ⌊2 ^ N * (1 + x)⌋₊ = N := Nat.log_eq_of_pow_le_of_lt_pow h3 h4
  refine ⟨_, (Nat.lt_two_pow_self).le.trans h3, ?_⟩
  rw [I, h5]
  constructor
  · rw [sub_le_iff_le_add, div_le_iff₀ hp]; linarith
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ hp]; linarith

lemma negative_part : ¬ (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] (M : VonNeumannAlgebra H),
      EgoroffIn.{0, 0} (M : Set (H →L[ℂ] H))) := by
  intro hall
  let μ : Measure ℝ := volume.restrict (Set.Ico 0 1)
  have : Fact ((2:ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  let P : ℕ → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := fun n => ind μ (I_meas n)
  let M := comm (Set.range P)
  have hPM : ∀ n, P n ∈ (M : Set (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)) := by
    intro n
    rw [mem_comm]
    rintro _ ⟨m, rfl⟩
    have h1 : star (P m) = P m := ind_star μ _
    rw [h1]
    exact ⟨ind_comm μ _ _, ind_comm μ _ _⟩
  have h0M : (0 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) ∈ (M : Set (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)) := by
    rw [mem_comm]; intro g _; simp
  have hvol : Tendsto (fun n => μ (I n)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => ENNReal.ofReal ((1 / 2 : ℝ) ^ Nat.log 2 n)) atTop (𝓝 0) := by
      have := ENNReal.tendsto_ofReal ((tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num)).comp log_tendsto)
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le) ?_
    intro n
    exact (Measure.restrict_apply_le _ _).trans (I_vol n).le
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 μ)
  let ξ : Lp ℂ 2 μ := (memLp_const (1:ℂ)).toLp (fun _ => (1:ℂ))
  have hξ : ξ ≠ 0 := by
    intro h
    have h1 : (ξ : ℝ → ℂ) =ᵐ[μ] fun _ => 1 := MemLp.coeFn_toLp _
    rw [h] at h1
    have h2 : ∀ᵐ x ∂μ, False := by
      filter_upwards [h1, Lp.coeFn_zero ℂ 2 μ] with x h3 h4
      rw [h4] at h3
      simp at h3
    rw [ae_iff] at h2
    simp [μ] at h2
  let ρ := InnerProductSpace.rankOne ℂ ξ ξ
  have hsum : HasSum (fun i => inner ℂ (b i) (ρ (b i))) (inner ℂ ξ ξ) := by
    have := b.hasSum_inner_mul_inner ξ ξ
    have h1 : (fun i => inner ℂ (b i) (ρ (b i))) =
        fun i => inner ℂ ξ (b i) * inner ℂ (b i) ξ := by
      funext i
      change inner ℂ (b i) (inner ℂ ξ (b i) • ξ) = _
      rw [inner_smul_right]
    rw [h1]
    exact this
  have hpos : 0 < ‖ξ‖ ^ 2 := by have := norm_pos_iff.2 hξ; positivity
  obtain ⟨E, p, hE, hpM, hp, hμE, htr, hlim⟩ := hall (Lp ℂ 2 μ) M PUnit (Measure.dirac PUnit.unit)
    (fun n _ => P n) (fun _ => 0) (fun n _ => hPM n) (fun _ => h0M)
    (fun n => @measurable_const _ _ (borel _) _ _)
    (fun _ f => by simpa using ind_tendsto μ I_meas hvol f) w b ρ
    (InnerProductSpace.isPositive_rankOne_self ξ) hsum.summable 1 (‖ξ‖ ^ 2) one_pos hpos
  have hEe : PUnit.unit ∈ Eᶜ := by
    intro h
    rw [Measure.dirac_apply' _ hE] at hμE
    simp [h] at hμE
  have hev : ∀ᶠ n in atTop, P n * p = 0 := by
    have h1 := hlim.eventually_lt_const (show (0:ENNReal) < 1 by norm_num)
    filter_upwards [h1] with n hn
    have h2 : ‖(P n - 0) * p‖ₑ < 1 := lt_of_le_of_lt
      (le_iSup₂ (f := fun (t : PUnit) (_ : t ∈ Eᶜ) => ‖(P n - 0) * p‖ₑ) PUnit.unit hEe) hn
    rw [sub_zero, ← ofReal_norm, ENNReal.ofReal_lt_one] at h2
    have h3 : P n * p = p * P n := ((mem_comm _ _).1 hpM (P n) ⟨n, rfl⟩).1
    have h4 : (P n * p) * (P n * p) = P n * p := by
      calc (P n * p) * (P n * p) = P n * (p * P n) * p := by noncomm_ring
        _ = (P n * P n) * (p * p) := by rw [← h3]; noncomm_ring
        _ = P n * p := by rw [show P n * P n = P n from ind_idem μ _, hp.isIdempotentElem.eq]
    have h5 := norm_mul_le (P n * p) (P n * p)
    rw [h4] at h5
    have h6 : ‖P n * p‖ = 0 := by nlinarith [norm_nonneg (P n * p)]
    exact norm_eq_zero.1 h6
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  have hp0 : p = 0 := by
    ext1 f
    rw [zero_apply]
    apply Lp.ext
    have h1 : ∀ n, ∀ᵐ x ∂μ, N ≤ n → x ∈ I n → (p f : ℝ → ℂ) x = 0 := by
      intro n
      by_cases hn : N ≤ n
      · have h2 : ind μ (I_meas n) (p f) = 0 := by
          have := congrArg (fun T => T f) (hN n hn)
          exact this
        have h3 := ind_coe μ (I_meas n) (p f)
        rw [h2] at h3
        filter_upwards [h3, Lp.coeFn_zero ℂ 2 μ] with x h4 h5 _ hx
        rw [h5, Set.indicator_of_mem hx] at h4
        exact h4.symm
      · exact Eventually.of_forall fun x h => absurd h hn
    filter_upwards [ae_all_iff.2 h1, ae_restrict_mem measurableSet_Ico, Lp.coeFn_zero ℂ 2 μ]
      with x h2 h3 h4
    obtain ⟨n, hn, hx⟩ := I_cover N x h3
    rw [h2 n hn hx, h4]
    rfl
  rw [hp0, sub_zero, mul_one] at htr
  unfold traceIn at htr
  rw [hsum.tsum_eq, inner_self_eq_norm_sq_to_K] at htr
  simp at htr

end OMA.P_mo_291976_c2

theorem OMA.solution : type_of% @OMA.S_mo_291976_c2.main := by
  refine ⟨?_, OMA.P_mo_291976_c2.negative_part⟩
  intro H _ _ _ _ Ω _ μ _ φ ψ _ _ hm hc ι b ρ _ hs ε δ hε hδ
  exact OMA.P_mo_291976_c2.positive_part μ φ ψ hm hc ι b ρ hs ε δ hε hδ
