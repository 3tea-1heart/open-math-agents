import OMAStatements.S_mo_439858_c2
open Filter Topology OMA.S_mo_439858_c2
namespace OMA.P_mo_439858_c2
variable (L : PeriodPair)

lemma countable_lattice : (L.lattice : Set ℂ).Countable := by
  have : Countable L.lattice := L.latticeEquivProd.toEquiv.countable_iff.mpr inferInstance
  exact Set.countable_coe_iff.mp this

lemma rank_lt : 1 < Module.rank ℝ ℂ := by
  rw [Complex.rank_real_complex]; norm_num

lemma preconn : IsPreconnected ((L.lattice : Set ℂ)ᶜ) :=
  ((countable_lattice L).isConnected_compl_of_one_lt_rank rank_lt).isPreconnected

lemma cobdd : Tendsto L.weierstrassP (𝓝[≠] 0) (Bornology.cobounded ℂ) := by
  apply tendsto_cobounded_of_meromorphicOrderAt_neg
  rw [L.order_weierstrassP 0 (zero_mem _)]
  exact WithTop.coe_lt_coe.mpr (by norm_num : (-2 : ℤ) < 0)

lemma near0 : ∀ᶠ z in 𝓝[≠] (0:ℂ), z ∉ L.lattice := by
  have h := L.compl_lattice_sdiff_singleton_mem_nhds 0
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds h] with z hz hz'
  intro h1
  exact hz' ⟨h1, hz⟩

lemma infinite_range : (L.weierstrassP '' (L.lattice : Set ℂ)ᶜ).Infinite := by
  intro hf
  have h1 : ∀ᶠ w in Bornology.cobounded ℂ, w ∉ L.weierstrassP '' (L.lattice : Set ℂ)ᶜ :=
    hf.isBounded
  obtain ⟨z, hz, hz'⟩ := (((cobdd L).eventually h1).and (near0 L)).exists
  exact hz ⟨z, hz', rfl⟩

lemma hasDeriv {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt L.weierstrassP (L.derivWeierstrassP z) z := by
  have := ((L.analyticOnNhd_weierstrassP z hz).differentiableAt).hasDerivAt
  rwa [L.deriv_weierstrassP] at this

lemma hasDeriv2 {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt L.derivWeierstrassP (6 * L.weierstrassP z ^ 2 - L.g₂ / 2) z := by
  have hd : ∀ w ∉ L.lattice, HasDerivAt L.derivWeierstrassP (deriv L.derivWeierstrassP w) w :=
    fun w hw => ((L.analyticOnNhd_derivWeierstrassP w hw).differentiableAt).hasDerivAt
  have hopen : IsOpen ((L.lattice : Set ℂ)ᶜ) := L.isClosed_lattice.isOpen_compl
  have key : ∀ w ∈ (L.lattice : Set ℂ)ᶜ, L.derivWeierstrassP w •
      (2 * deriv L.derivWeierstrassP w - 12 * L.weierstrassP w ^ 2 + L.g₂) = 0 := by
    intro w hw
    have h1 := (hd w hw).pow 2
    have h2 := ((((hasDeriv L hw).pow 3).const_mul 4).sub ((hasDeriv L hw).const_mul L.g₂)).sub_const L.g₃
    have h3 := h1.congr_of_eventuallyEq (f₁ := fun z => 4 * L.weierstrassP z ^ 3 - L.g₂ * L.weierstrassP z - L.g₃) (by
      filter_upwards [hopen.mem_nhds hw] with v hv
      exact (L.derivWeierstrassP_sq v hv).symm)
    have h4 := h3.unique h2
    simp only [smul_eq_mul]
    push_cast at h4
    linear_combination h4
  have han : AnalyticOnNhd ℂ (fun w => 2 * deriv L.derivWeierstrassP w - 12 * L.weierstrassP w ^ 2 + L.g₂)
      ((L.lattice : Set ℂ)ᶜ) := by
    intro w hw
    have a1 := (L.analyticOnNhd_derivWeierstrassP w hw).deriv
    have a2 := L.analyticOnNhd_weierstrassP w hw
    fun_prop
  rcases AnalyticOnNhd.eq_zero_or_eq_zero_of_smul_eq_zero L.analyticOnNhd_derivWeierstrassP han key
    (preconn L) with h | h
  · exfalso
    obtain ⟨a, ha⟩ := hopen.exists_is_const_of_deriv_eq_zero (preconn L)
      (L.differentiableOn_weierstrassP) (fun w hw => by rw [L.deriv_weierstrassP]; exact h w hw)
    refine infinite_range L ((Set.finite_singleton a).subset ?_)
    rintro _ ⟨w, hw, rfl⟩
    exact ha w hw
  · have := hd z hz
    convert this using 1
    have h5 := h z hz
    linear_combination -h5 / 2

/-- the function `℘(a+b)` in terms of `℘, ℘'` at `a`, `b`, first near `a = 0`. -/
lemma add_near {c : ℂ} (hc : c ∉ L.lattice) : ∀ᶠ z in 𝓝[≠] (0:ℂ),
    4 * (L.weierstrassP z + L.weierstrassP (c - z) + L.weierstrassP c) *
      (L.weierstrassP z - L.weierstrassP (c - z)) ^ 2 =
      (L.derivWeierstrassP z - L.derivWeierstrassP (c - z)) ^ 2 := by
  have hopen : IsOpen ((L.lattice : Set ℂ)ᶜ) := L.isClosed_lattice.isOpen_compl
  set e := L.weierstrassPExcept 0 with he
  set e' := L.derivWeierstrassPExcept 0 with he'
  let y : ℂ → ℂ := fun z => L.weierstrassP (c - z)
  let y' : ℂ → ℂ := fun z => L.derivWeierstrassP (c - z)
  have ae : AnalyticAt ℂ e 0 := L.analyticAt_weierstrassPExcept 0
  have ae' : AnalyticAt ℂ e' 0 := L.analyticAt_derivWeierstrassPExcept 0
  have ay : AnalyticAt ℂ y 0 := by
    apply AnalyticAt.fun_comp (g := L.weierstrassP) (f := fun z => c - z)
    · simpa using L.analyticOnNhd_weierstrassP c hc
    · fun_prop
  have ay' : AnalyticAt ℂ y' 0 := by
    apply AnalyticAt.fun_comp (g := L.derivWeierstrassP) (f := fun z => c - z)
    · simpa using L.analyticOnNhd_derivWeierstrassP c hc
    · fun_prop
  let E : ℂ → ℂ := fun z =>
    (-4 * z * (e' z - y' z) + z ^ 4 * (e' z - y' z) ^ 2 - 8 * (e z - y z) - 4 * z ^ 2 * (e z - y z) ^ 2)
      / (4 * (1 + z ^ 2 * (e z - y z)) ^ 2) - e z - y z
  have aE : AnalyticAt ℂ E 0 := by
    have hne : 4 * (1 + (0:ℂ) ^ 2 * (e 0 - y 0)) ^ 2 ≠ 0 := by norm_num
    have h1 : AnalyticAt ℂ (fun z => 4 * (1 + z ^ 2 * (e z - y z)) ^ 2) 0 := by fun_prop
    have h2 : AnalyticAt ℂ (fun z => -4 * z * (e' z - y' z) + z ^ 4 * (e' z - y' z) ^ 2
      - 8 * (e z - y z) - 4 * z ^ 2 * (e z - y z) ^ 2) 0 := by fun_prop
    exact ((h2.div h1 hne).sub ae).sub ay
  have hE0 : E 0 = L.weierstrassP c := by
    simp [E, y, he]; ring
  let T : ℂ → ℂ := fun z =>
    ((L.derivWeierstrassP z - y' z) / (L.weierstrassP z - y z)) ^ 2 / 4 - L.weierstrassP z - y z
  have near_c : ∀ᶠ z in 𝓝[≠] (0:ℂ), c - z ∉ L.lattice := by
    apply mem_nhdsWithin_of_mem_nhds
    have : ContinuousAt (fun z => c - z) 0 := by fun_prop
    exact this.preimage_mem_nhds (hopen.mem_nhds (by simpa using hc))
  have near_ne : ∀ᶠ z in 𝓝[≠] (0:ℂ), L.weierstrassP z - y z ≠ 0 := by
    have h2 : ∀ᶠ z in 𝓝[≠] (0:ℂ), ‖y z‖ < ‖y 0‖ + 1 :=
      (ay.continuousAt.norm.tendsto.mono_left nhdsWithin_le_nhds).eventually_lt_const (by linarith)
    have h3 := (tendsto_norm_atTop_iff_cobounded.mpr (cobdd L)).eventually_ge_atTop (‖y 0‖ + 1)
    filter_upwards [h2, h3] with z h4 h5 h6
    rw [sub_eq_zero.mp h6] at h5
    linarith
  have hP : ∀ z, L.weierstrassP z = e z + 1 / z ^ 2 := by
    intro z
    have := L.weierstrassPExcept_add 0 z
    simp at this
    rw [← this]; simp [he]
  have hP' : ∀ z, L.derivWeierstrassP z = e' z - 2 / z ^ 3 := by
    intro z
    have := L.derivWeierstrassPExcept_def 0 z
    simp at this
    rw [he', this]; ring
  have hET : ∀ᶠ z in 𝓝[≠] (0:ℂ), E z = T z := by
    filter_upwards [near_ne, self_mem_nhdsWithin] with z h1 h2
    have hz : z ≠ 0 := h2
    have h3 : 1 + z ^ 2 * (e z - y z) ≠ 0 := by
      intro h
      apply h1
      rw [hP]
      field_simp
      linear_combination h
    have h4 : (L.derivWeierstrassP z - y' z) / (L.weierstrassP z - y z) =
        (z ^ 3 * (e' z - y' z) - 2) / (z * (1 + z ^ 2 * (e z - y z))) := by
      rw [div_eq_div_iff h1 (mul_ne_zero hz h3), hP, hP']
      field_simp
      ring
    simp only [E, T]
    rw [h4, hP z]
    generalize e z = a at *
    generalize e' z = a' at *
    generalize y z = b at *
    generalize y' z = b' at *
    field_simp
    ring
  have hT' : ∀ᶠ z in 𝓝[≠] (0:ℂ), HasDerivAt T 0 z := by
    filter_upwards [near_ne, near0 L, near_c] with z h1 h2 h3
    have d1 := hasDeriv L h2
    have d2 := hasDeriv2 L h2
    have hs : HasDerivAt (fun z => c - z) (-1) z := by simpa using (hasDerivAt_id z).const_sub c
    have d3 : HasDerivAt y (L.derivWeierstrassP (c - z) * (-1)) z := (hasDeriv L h3).comp z hs
    have d4 : HasDerivAt y' ((6 * L.weierstrassP (c - z) ^ 2 - L.g₂ / 2) * (-1)) z :=
      (hasDeriv2 L h3).comp z hs
    have d5 := (((((d2.sub d4).div (d1.sub d3) h1).pow 2).div_const 4).sub d1).sub d3
    refine d5.congr_deriv ?_
    have s1 := L.derivWeierstrassP_sq z h2
    have s2 := L.derivWeierstrassP_sq (c - z) h3
    simp only [y, y', Pi.sub_apply, Pi.div_apply] at h1 ⊢
    generalize L.weierstrassP z = a at *
    generalize L.derivWeierstrassP z = a' at *
    generalize L.weierstrassP (c - z) = b at *
    generalize L.derivWeierstrassP (c - z) = b' at *
    have : ((6 * a ^ 2 - L.g₂ / 2 - (6 * b ^ 2 - L.g₂ / 2) * -1) * (a - b) -
        (a' - b') * (a' - b' * -1)) = 2 * (a - b) ^ 3 := by
      linear_combination -s1 + s2
    rw [this]
    generalize a - b = d at h1
    have h6 : (2 : ℂ) * d ^ 3 / d ^ 2 = 2 * d := by field_simp
    have h7 : (a' - b') / d * d = a' - b' := by field_simp
    rw [h6]
    push_cast
    linear_combination h7
  have hE' : ∀ᶠ z in 𝓝[≠] (0:ℂ), deriv E z = 0 := by
    filter_upwards [eventually_eventually_nhdsWithin.mpr hET, hT', self_mem_nhdsWithin] with z h1 h2 h3
    rw [(isOpen_compl_singleton.nhdsWithin_eq h3)] at h1
    exact (h2.congr_of_eventuallyEq h1).deriv
  have hE'' : ∀ᶠ z in 𝓝 (0:ℂ), deriv E z = 0 :=
    (aE.deriv.frequently_zero_iff_eventually_zero).mp hE'.frequently
  have hconst : ∀ᶠ z in 𝓝 (0:ℂ), E z = E 0 := by
    obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.mp (hE''.and aE.eventually_analyticAt)
    filter_upwards [Metric.ball_mem_nhds 0 hr] with z hz
    exact Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball _ _).isPreconnected
      (fun w hw => (hb w hw).2.differentiableAt.differentiableWithinAt)
      (fun w hw => (hb w hw).1) hz (Metric.mem_ball_self hr)
  filter_upwards [near_ne, hET, mem_nhdsWithin_of_mem_nhds hconst] with z h1 h2 h3
  rw [h3, hE0] at h2
  simp only [T, y, y'] at h1 h2
  rw [h2]
  field_simp
  ring

lemma add_formula {a b : ℂ} (ha : a ∉ L.lattice) (hb : b ∉ L.lattice) (hab : a + b ∉ L.lattice) :
    4 * (L.weierstrassP a + L.weierstrassP b + L.weierstrassP (a + b)) *
      (L.weierstrassP a - L.weierstrassP b) ^ 2 =
      (L.derivWeierstrassP a - L.derivWeierstrassP b) ^ 2 := by
  set c := a + b with hc
  let U : Set ℂ := ((L.lattice : Set ℂ) ∪ (fun z => c - z) '' (L.lattice : Set ℂ))ᶜ
  have hU : ∀ z, z ∈ U ↔ z ∉ L.lattice ∧ c - z ∉ L.lattice := by
    intro z
    simp only [U, Set.mem_compl_iff, Set.mem_union, not_or, SetLike.mem_coe, Set.mem_image]
    refine and_congr Iff.rfl (not_congr ⟨?_, fun h => ⟨c - z, h, by ring⟩⟩)
    rintro ⟨w, hw, rfl⟩
    simpa using hw
  have hUp : IsPreconnected U :=
    (((countable_lattice L).union ((countable_lattice L).image _)).isConnected_compl_of_one_lt_rank
      rank_lt).isPreconnected
  let Q : ℂ → ℂ := fun z => 4 * (L.weierstrassP z + L.weierstrassP (c - z) + L.weierstrassP c) *
      (L.weierstrassP z - L.weierstrassP (c - z)) ^ 2 -
      (L.derivWeierstrassP z - L.derivWeierstrassP (c - z)) ^ 2
  have hQ : AnalyticOnNhd ℂ Q U := by
    intro z hz
    obtain ⟨h1, h2⟩ := (hU z).mp hz
    have a1 := L.analyticOnNhd_weierstrassP z h1
    have a2 := L.analyticOnNhd_derivWeierstrassP z h1
    have hs : AnalyticAt ℂ (fun z => c - z) z := by fun_prop
    have a3 : AnalyticAt ℂ (fun z => L.weierstrassP (c - z)) z :=
      AnalyticAt.fun_comp (g := L.weierstrassP) (L.analyticOnNhd_weierstrassP (c - z) h2) hs
    have a4 : AnalyticAt ℂ (fun z => L.derivWeierstrassP (c - z)) z :=
      AnalyticAt.fun_comp (g := L.derivWeierstrassP) (L.analyticOnNhd_derivWeierstrassP (c - z) h2) hs
    fun_prop
  have hopen : IsOpen ((L.lattice : Set ℂ)ᶜ) := L.isClosed_lattice.isOpen_compl
  have near_c : ∀ᶠ z in 𝓝[≠] (0:ℂ), c - z ∉ L.lattice := by
    apply mem_nhdsWithin_of_mem_nhds
    have : ContinuousAt (fun z => c - z) 0 := by fun_prop
    exact this.preimage_mem_nhds (hopen.mem_nhds (by simpa using hab))
  obtain ⟨z₀, ⟨h1, h2⟩, h3⟩ := (((eventually_eventually_nhdsWithin.mpr (add_near L hab)).and
    ((near0 L).and near_c)).and self_mem_nhdsWithin).exists
  rw [(isOpen_compl_singleton.nhdsWithin_eq h3)] at h1
  have := hQ.eqOn_zero_of_preconnected_of_eventuallyEq_zero hUp ((hU z₀).mpr h2) (by
    filter_upwards [h1] with z hz
    simp only [Q, Pi.zero_apply]
    linear_combination hz) ((hU a).mpr ⟨ha, by simpa [hc] using hb⟩)
  simp only [Q, Pi.zero_apply] at this
  have h5 : c - a = b := by rw [hc]; ring
  rw [h5] at this
  linear_combination this

/-- the points `m - t n`, `m n : ℤ`, are dense for irrational `t`. -/
lemma dense_real {t : ℝ} (ht : Irrational t) : Dense {x : ℝ | ∃ m n : ℤ, x = m - t * n} := by
  have h := (dense_addSubgroupClosure_pair_iff (a := t) (b := 1)).mpr (by simpa using ht)
  refine h.mono ?_
  intro x hx
  obtain ⟨m, n, h⟩ := AddSubgroup.mem_closure_pair.mp hx
  refine ⟨n, -m, ?_⟩
  rw [← h]; simp; ring

lemma dense_lattice {t : ℝ} (ht : Irrational t) :
    Dense {w : ℂ | ∃ l ∈ L.lattice, ∃ l' ∈ L.lattice, w = l' - (t : ℂ) * l} := by
  let φ : ℝ × ℝ → ℂ := fun p => (p.1 : ℂ) * L.ω₁ + (p.2 : ℂ) * L.ω₂
  have hφ : Continuous φ := by fun_prop
  have hs : Function.Surjective φ := by
    intro w
    refine ⟨(L.basis.repr w 0, L.basis.repr w 1), ?_⟩
    have := L.basis.sum_repr w
    simpa [φ, Fin.sum_univ_two] using this
  have h1 := hs.denseRange.dense_image hφ ((dense_real ht).prod (dense_real ht))
  refine h1.mono ?_
  rintro _ ⟨⟨x, y⟩, ⟨⟨m, n, hx⟩, ⟨m', n', hy⟩⟩, rfl⟩
  refine ⟨n * L.ω₁ + n' * L.ω₂, PeriodPair.mem_lattice.mpr ⟨n, n', rfl⟩,
    m * L.ω₁ + m' * L.ω₂, PeriodPair.mem_lattice.mpr ⟨m, m', rfl⟩, ?_⟩
  simp only at hx hy
  simp only [φ, hx, hy]
  push_cast
  ring

/-- `℘(r z)` -/
noncomputable def F (r : ℝ) : ℂ → ℂ := fun z => L.weierstrassP ((r : ℂ) * z)

lemma F_analytic {r : ℝ} (hr : r ≠ 0) (z : ℂ) :
    AnalyticAt ℂ (F L r) z ↔ (r : ℂ) * z ∉ L.lattice := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  constructor
  · intro h hz
    apply L.not_continuousAt_weierstrassP _ hz
    have h1 : ContinuousAt (F L r) ((fun w => w / (r:ℂ)) ((r : ℂ) * z)) := by
      have : (r : ℂ) * z / r = z := by field_simp
      simpa [this] using h.continuousAt
    have h2 : ContinuousAt (fun w : ℂ => w / (r:ℂ)) ((r : ℂ) * z) := by fun_prop
    have h3 := ContinuousAt.comp (f := fun w : ℂ => w / (r:ℂ)) h1 h2
    refine h3.congr (Eventually.of_forall fun w => ?_)
    simp only [F, Function.comp]
    congr 1
    field_simp
  · intro h
    exact AnalyticAt.fun_comp (g := L.weierstrassP) (L.analyticOnNhd_weierstrassP _ h) (by fun_prop)

lemma F_elliptic {r : ℝ} (hr : r ≠ 0) : IsElliptic (F L r) := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  refine ⟨?_, L.ω₁ / r, L.ω₂ / r, ?_, ?_⟩
  · intro z
    exact MeromorphicAt.comp_analyticAt (L.meromorphic_weierstrassP _) (by fun_prop)
  · have h := L.indep
    rw [LinearIndependent.pair_iff] at h ⊢
    intro s t hst
    apply h
    have h2 : (r : ℂ) * (s • (L.ω₁ / r) + t • (L.ω₂ / r)) = 0 := by rw [hst, mul_zero]
    simp only [Complex.real_smul] at h2 ⊢
    field_simp at h2
    exact h2
  · intro z
    constructor
    · have : (r : ℂ) * (z + L.ω₁ / r) = r * z + L.ω₁ := by field_simp
      simp only [F, this]
      exact L.weierstrassP_add_coe _ ⟨_, L.ω₁_mem_lattice⟩
    · have : (r : ℂ) * (z + L.ω₂ / r) = r * z + L.ω₂ := by field_simp
      simp only [F, this]
      exact L.weierstrassP_add_coe _ ⟨_, L.ω₂_mem_lattice⟩

lemma indep_pair {r s : ℝ} (hr : r ≠ 0) (hs : s ≠ 0) (h : Irrational (s / r)) :
    ¬ AlgDependent ![F L r, F L s] := by
  rintro ⟨P, hP, hrel⟩
  apply hP
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  apply MvPolynomial.funext_set (fun _ => L.weierstrassP '' (L.lattice : Set ℂ)ᶜ)
    (fun _ => infinite_range L)
  intro x hx
  obtain ⟨a, ha, hxa⟩ := hx 0 trivial
  obtain ⟨b, hb, hxb⟩ := hx 1 trivial
  have hx' : x = ![L.weierstrassP a, L.weierstrassP b] := by
    ext i; fin_cases i <;> simp [hxa, hxb]
  rw [hx', map_zero]
  have hopen : IsOpen ((L.lattice : Set ℂ)ᶜ) := L.isClosed_lattice.isOpen_compl
  let G : ℂ → ℂ := fun w => MvPolynomial.eval ![L.weierstrassP a, L.weierstrassP w] P
  have hG : ContinuousOn G ((L.lattice : Set ℂ)ᶜ) := by
    intro w hw
    apply ContinuousAt.continuousWithinAt
    have h1 : ContinuousAt (fun w => ![L.weierstrassP a, L.weierstrassP w]) w := by
      rw [continuousAt_pi]
      intro i
      fin_cases i
      · exact continuousAt_const
      · exact (L.analyticOnNhd_weierstrassP w hw).continuousAt
    exact ContinuousAt.comp (g := fun v : Fin 2 → ℂ => MvPolynomial.eval v P)
      (MvPolynomial.continuous_eval P).continuousAt h1
  by_contra hne
  have hW : IsOpen ((L.lattice : Set ℂ)ᶜ ∩ G ⁻¹' {0}ᶜ) :=
    hG.isOpen_inter_preimage hopen isOpen_compl_singleton
  have hW' : IsOpen ((fun w => w + ((s / r : ℝ) : ℂ) * a) ⁻¹' ((L.lattice : Set ℂ)ᶜ ∩ G ⁻¹' {0}ᶜ)) :=
    hW.preimage (by fun_prop)
  obtain ⟨w, hw, l, hl, l', hl', hwl⟩ := (dense_lattice L h).inter_open_nonempty _ hW'
    ⟨b - ((s / r : ℝ) : ℂ) * a, by
      simp only [Set.mem_preimage, sub_add_cancel]
      exact ⟨hb, hne⟩⟩
  obtain ⟨hw1, hw2⟩ := hw
  apply hw2
  have e1 : (r : ℂ) * ((a - l) / r) = a - l := by field_simp
  have e2 : (s : ℂ) * ((a - l) / r) = w + ((s / r : ℝ) : ℂ) * a - l' := by
    rw [hwl]; push_cast; field_simp; ring
  have p1 : L.weierstrassP (a - l) = L.weierstrassP a := L.weierstrassP_sub_coe a ⟨l, hl⟩
  have p2 : L.weierstrassP (w + ((s / r : ℝ) : ℂ) * a - l') =
      L.weierstrassP (w + ((s / r : ℝ) : ℂ) * a) := L.weierstrassP_sub_coe _ ⟨l', hl'⟩
  have := hrel ((a - l) / r) (by
    intro i
    fin_cases i
    · refine (F_analytic L hr _).mpr ?_
      rw [e1]
      intro h0
      exact ha (by simpa using add_mem h0 hl)
    · refine (F_analytic L hs _).mpr ?_
      rw [e2]
      intro h0
      exact hw1 (by simpa using add_mem h0 hl'))
  have e3 : (fun i => (![F L r, F L s] : Fin 2 → ℂ → ℂ) i ((a - l) / r)) =
      ![L.weierstrassP a, L.weierstrassP (w + ((s / r : ℝ) : ℂ) * a)] := by
    ext i
    fin_cases i
    · change L.weierstrassP ((r : ℂ) * ((a - l) / r)) = L.weierstrassP a
      rw [e1, p1]
    · change L.weierstrassP ((s : ℂ) * ((a - l) / r)) =
        L.weierstrassP (w + ((s / r : ℝ) : ℂ) * a)
      rw [e2, p2]
  rw [e3] at this
  exact this

lemma dep_of_comp {m n : ℕ} (f : Fin n → ℂ → ℂ) (e : Fin m → Fin n) (he : Function.Injective e)
    (h : AlgDependent (fun i => f (e i))) : AlgDependent f := by
  obtain ⟨P, hP, hrel⟩ := h
  refine ⟨MvPolynomial.rename e P, ?_, ?_⟩
  · intro h0
    exact hP (MvPolynomial.rename_injective e he (by rw [h0, map_zero]))
  · intro z hz
    rw [MvPolynomial.eval_rename]
    exact hrel z (fun i => hz (e i))

/-- the relation of the addition theorem, with the derivatives eliminated -/
lemma dep_triple {r s : ℝ} (hr : r ≠ 0) (hs : s ≠ 0) (hrs : r + s ≠ 0) :
    AlgDependent ![F L r, F L s, F L (r + s)] := by
  let q : MvPolynomial (Fin 3) ℂ → MvPolynomial (Fin 3) ℂ := fun X =>
    4 * X ^ 3 - MvPolynomial.C L.g₂ * X - MvPolynomial.C L.g₃
  let X : Fin 3 → MvPolynomial (Fin 3) ℂ := MvPolynomial.X
  refine ⟨(4 * (X 0 + X 1 + X 2) * (X 0 - X 1) ^ 2 - q (X 0) - q (X 1)) ^ 2 -
    4 * q (X 0) * q (X 1), ?_, ?_⟩
  · intro h0
    let A : ℂ := 4 * (4 - L.g₂ - L.g₃) * (- L.g₃)
    obtain ⟨w, hw⟩ : ∃ w : ℂ, w ^ 2 ≠ A := by
      by_cases hA : A = 0
      · exact ⟨1, by rw [hA]; norm_num⟩
      · exact ⟨0, by simpa using Ne.symm hA⟩
    apply hw
    have := congrArg (MvPolynomial.eval ![1, 0, (w + (4 - L.g₂ - L.g₃) - L.g₃) / 4 - 1]) h0
    simp [q, X] at this
    simp only [A]
    linear_combination this
  · intro z hz
    have h0 := (F_analytic L hr z).mp (hz 0)
    have h1 := (F_analytic L hs z).mp (hz 1)
    have h2 := (F_analytic L hrs z).mp (hz 2)
    have e : ((r + s : ℝ) : ℂ) * z = r * z + s * z := by push_cast; ring
    rw [e] at h2
    have ha := add_formula L h0 h1 h2
    have s0 := L.derivWeierstrassP_sq _ h0
    have s1 := L.derivWeierstrassP_sq _ h1
    simp only [q, X, map_sub, map_mul, map_pow, map_add, MvPolynomial.eval_X, MvPolynomial.eval_C,
      map_ofNat]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, F, e]
    rw [← s0, ← s1, ha]
    ring

/-- the scaling factors `1, √2, √2 + 1, √2 + 2, ...` -/
noncomputable def rr : ℕ → ℝ
  | 0 => 1
  | k + 1 => √2 + k

lemma rr_pos (k : ℕ) : rr k ≠ 0 := by
  cases k with
  | zero => simp [rr]
  | succ k => simp only [rr]; positivity

lemma rr_irr {i j : ℕ} (h : i ≠ j) : Irrational (rr j / rr i) := by
  have h2 := irrational_sqrt_two
  cases i with
  | zero =>
    cases j with
    | zero => exact absurd rfl h
    | succ j => simpa [rr] using h2.add_natCast j
  | succ i =>
    cases j with
    | zero => simpa [rr] using (h2.add_natCast i).inv
    | succ j =>
      rintro ⟨x, hx⟩
      have hp : √2 + (i:ℝ) ≠ 0 := by positivity
      simp only [rr] at hx
      rw [eq_div_iff hp] at hx
      by_cases h1 : x = 1
      · subst h1
        apply h
        have : (i:ℝ) = j := by push_cast at hx; linarith
        have : i = j := by exact_mod_cast this
        rw [this]
      · apply h2
        have h3 : (x:ℝ) - 1 ≠ 0 := by
          intro h4; apply h1; exact_mod_cast (sub_eq_zero.mp h4)
        refine ⟨(j - x * i) / (x - 1), ?_⟩
        push_cast
        rw [div_eq_iff h3]
        linarith

/-- the square lattice -/
noncomputable def L0 : PeriodPair where
  ω₁ := 1
  ω₂ := Complex.I
  indep := by
    rw [LinearIndependent.pair_iff]
    intro s t h
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp at h1 h2
    exact ⟨h1, h2⟩

end OMA.P_mo_439858_c2

open OMA.S_mo_439858_c2 OMA.P_mo_439858_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_439858_c2.main := by
  intro n hn
  have pair_eq : ∀ (f : Fin n → ℂ → ℂ) (i j : Fin n),
      (![f i, f j] : Fin 2 → ℂ → ℂ) = fun k => f (![i, j] k) := by
    intro f i j
    ext k; fin_cases k <;> rfl
  constructor
  · intro h
    by_contra hne
    have h3 : 3 ≤ n := by omega
    let f : Fin n → ℂ → ℂ := fun i => F L0 (rr i)
    have hf := (h f (fun i => F_elliptic L0 (rr_pos i))).mp (by
      apply dep_of_comp f (Fin.castLE h3) (Fin.castLE_injective h3)
      have h4 := dep_triple L0 (rr_pos 0) (rr_pos 1) (by
        have := rr_pos 2
        simp only [rr] at this ⊢
        push_cast at this ⊢
        intro h; apply this; linarith)
      convert h4 using 1
      ext k
      fin_cases k
      · rfl
      · rfl
      · simp only [f]
        have : rr 2 = rr 0 + rr 1 := by simp [rr]; ring
        simp [this])
    obtain ⟨i, j, hij, hd⟩ := hf
    exact indep_pair L0 (rr_pos i) (rr_pos j) (rr_irr (fun h => hij (Fin.ext h))) hd
  · rintro rfl f -
    constructor
    · intro h
      refine ⟨0, 1, by decide, ?_⟩
      have : (![f 0, f 1] : Fin 2 → ℂ → ℂ) = f := by
        ext k; fin_cases k <;> rfl
      rwa [this]
    · rintro ⟨i, j, hij, h⟩
      rw [pair_eq] at h
      refine dep_of_comp f ![i, j] ?_ h
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all
