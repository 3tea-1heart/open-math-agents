import OMAStatements.S_mo_456270_c2

open MeasureTheory OMA.S_mo_456270_c2

namespace OMA.P_mo_456270_c2

/-! ### Balls are Lipschitz domains -/

lemma sqrt_lip (R m n : ℝ) (hR : 0 < R) (hm : 0 ≤ m) (hn : 0 ≤ n) (hm' : m ≤ R / 2)
    (hn' : n ≤ R / 2) : |Real.sqrt (R ^ 2 - m ^ 2) - Real.sqrt (R ^ 2 - n ^ 2)| ≤ |m - n| := by
  have key : ∀ m n : ℝ, 0 ≤ m → 0 ≤ n → m ≤ R / 2 → n ≤ R / 2 → m ≤ n →
      Real.sqrt (R ^ 2 - m ^ 2) ≤ Real.sqrt (R ^ 2 - n ^ 2) + (n - m) := by
    intro m n hm hn hm' hn' h
    have h1 : R / 2 ≤ Real.sqrt (R ^ 2 - n ^ 2) := by
      apply Real.le_sqrt_of_sq_le
      nlinarith
    have h2 : Real.sqrt (R ^ 2 - n ^ 2) ^ 2 = R ^ 2 - n ^ 2 := Real.sq_sqrt (by nlinarith)
    apply Real.sqrt_le_iff.mpr
    constructor
    · linarith
    · nlinarith
  rcases le_total m n with h | h
  · have h1 := key m n hm hn hm' hn' h
    have h2 : Real.sqrt (R ^ 2 - n ^ 2) ≤ Real.sqrt (R ^ 2 - m ^ 2) :=
      Real.sqrt_le_sqrt (by nlinarith)
    rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · have h1 := key n m hn hm hn' hm' h
    have h2 : Real.sqrt (R ^ 2 - m ^ 2) ≤ Real.sqrt (R ^ 2 - n ^ 2) :=
      Real.sqrt_le_sqrt (by nlinarith)
    rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
    linarith

lemma norm_proj_sq (u z : Space) (hu : ‖u‖ = 1) :
    ‖z - inner ℝ u z • u‖ ^ 2 = ‖z‖ ^ 2 - (inner ℝ u z) ^ 2 := by
  rw [norm_sub_sq_real, inner_smul_right, real_inner_comm, norm_smul, hu]
  simp only [Real.norm_eq_abs, mul_one, sq_abs]
  ring

lemma ball_lipschitz (c : Space) (R : ℝ) (hR : 0 < R) : IsLipschitzDomain (Metric.ball c R) := by
  refine ⟨Metric.isOpen_ball, (convex_ball c R).isConnected ⟨c, Metric.mem_ball_self hR⟩, ?_⟩
  intro p hp
  rw [frontier_ball c hR.ne', mem_sphere_iff_norm] at hp
  obtain ⟨u, hudef⟩ : ∃ u : Space, u = (-(1 / R)) • (p - c) := ⟨_, rfl⟩
  have hu : ‖u‖ = 1 := by
    rw [hudef, norm_smul, hp, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
    field_simp
  have hpc : p - c = (-R) • u := by
    rw [hudef, smul_smul]
    have : -R * -(1 / R) = 1 := by field_simp
    rw [this, one_smul]
  have huu : inner ℝ u u = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  refine ⟨u, hu, R / 2, by positivity, 1,
    fun z => inner ℝ u c - Real.sqrt (R ^ 2 - (min ‖z - (c - inner ℝ u c • u)‖ (R / 2)) ^ 2), ?_, ?_⟩
  · apply LipschitzWith.of_dist_le_mul
    intro a b
    rw [Real.dist_eq, NNReal.coe_one, one_mul, sub_sub_sub_cancel_left, abs_sub_comm]
    refine (sqrt_lip R _ _ hR (by positivity) (by positivity) (min_le_right _ _)
      (min_le_right _ _)).trans ?_
    refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
    rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)]
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [dist_eq_norm, sub_sub_sub_cancel_right]
  · intro x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have e1 : x - inner ℝ u x • u - (c - inner ℝ u c • u)
        = (x - c) - inner ℝ u (x - c) • u := by
      rw [inner_sub_right]; module
    have hxc : x - c = (x - p) + (-R) • u := by rw [← hpc]; abel
    have hs : inner ℝ u (x - c) = inner ℝ u (x - p) - R := by
      rw [hxc, inner_add_right, inner_smul_right, huu]; ring
    have e2 : (x - c) - inner ℝ u (x - c) • u = (x - p) - inner ℝ u (x - p) • u := by
      rw [hs, hxc]; module
    have hle : |inner ℝ u (x - p)| ≤ ‖x - p‖ := by
      have := abs_real_inner_le_norm u (x - p)
      rwa [hu, one_mul] at this
    have hneg : inner ℝ u (x - c) < 0 := by
      have := le_abs_self (inner ℝ u (x - p)); linarith
    have hm : ‖x - inner ℝ u x • u - (c - inner ℝ u c • u)‖ ≤ R / 2 := by
      rw [e1, e2]
      apply le_of_sq_le_sq _ (by positivity)
      rw [norm_proj_sq _ _ hu]
      nlinarith [norm_nonneg (x - p), sq_nonneg (inner ℝ u (x - p))]
    simp only
    rw [min_eq_left hm, e1, norm_proj_sq _ _ hu, Metric.mem_ball, dist_eq_norm]
    have h3 : inner ℝ u (x - c) = inner ℝ u x - inner ℝ u c := inner_sub_right _ _ _
    constructor
    · intro h
      have : -(inner ℝ u (x - c)) < Real.sqrt (R ^ 2 - (‖x - c‖ ^ 2 - inner ℝ u (x - c) ^ 2)) := by
        apply Real.lt_sqrt_of_sq_lt
        nlinarith [norm_nonneg (x - c)]
      linarith
    · intro h
      have h4 : -(inner ℝ u (x - c)) < Real.sqrt (R ^ 2 - (‖x - c‖ ^ 2 - inner ℝ u (x - c) ^ 2)) := by
        linarith
      rw [Real.lt_sqrt (by linarith)] at h4
      apply lt_of_pow_lt_pow_left₀ 2 hR.le
      nlinarith

/-! ### One-dimensional profiles -/

/-- Smooth plateau: `1` for `|t - c| ≤ s`, `0` for `|t - c| ≥ 2 s`. -/
noncomputable def P (c s t : ℝ) : ℝ :=
  Real.smoothTransition (2 + (t - c) / s) * Real.smoothTransition (2 - (t - c) / s)

lemma P_smooth (c s : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (P c s) := by
  unfold P
  apply ContDiff.mul
  · exact Real.smoothTransition.contDiff.comp (by fun_prop)
  · exact Real.smoothTransition.contDiff.comp (by fun_prop)

lemma P_nonneg (c s t : ℝ) : 0 ≤ P c s t :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

lemma P_le_one (c s t : ℝ) : P c s t ≤ 1 :=
  mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.le_one _)

lemma P_one {c s t : ℝ} (hs : 0 < s) (h : |t - c| ≤ s) : P c s t = 1 := by
  have h1 := abs_le.mp h
  have h2 : (t - c) / s ≤ 1 := by rw [div_le_one hs]; exact h1.2
  have h3 : -1 ≤ (t - c) / s := by rw [le_div_iff₀ hs]; linarith [h1.1]
  unfold P
  rw [Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), one_mul]

lemma P_zero {c s t : ℝ} (hs : 0 < s) (h : 2 * s ≤ |t - c|) : P c s t = 0 := by
  unfold P
  rcases le_abs.mp h with h | h
  · have h2 : 2 ≤ (t - c) / s := by rw [le_div_iff₀ hs]; exact h
    rw [Real.smoothTransition.zero_of_nonpos (x := 2 - (t - c) / s) (by linarith), mul_zero]
  · have h2 : (t - c) / s ≤ -2 := by rw [div_le_iff₀ hs]; linarith
    rw [Real.smoothTransition.zero_of_nonpos (x := 2 + (t - c) / s) (by linarith), zero_mul]

lemma dP_one {c s t : ℝ} (hs : 0 < s) (h : |t - c| ≤ s) : deriv (P c s) t = 0 := by
  apply IsLocalMax.deriv_eq_zero
  refine Filter.Eventually.of_forall fun y => ?_
  rw [P_one hs h]; exact P_le_one _ _ _

lemma dP_zero {c s t : ℝ} (hs : 0 < s) (h : 2 * s ≤ |t - c|) : deriv (P c s) t = 0 := by
  apply IsLocalMin.deriv_eq_zero
  refine Filter.Eventually.of_forall fun y => ?_
  rw [P_zero hs h]; exact P_nonneg _ _ _

lemma dP_nonpos {c s t : ℝ} (hs : 0 < s) (h : c < t) : deriv (P c s) t ≤ 0 := by
  have he : P c s =ᶠ[nhds t] fun t => Real.smoothTransition (2 - (t - c) / s) := by
    filter_upwards [lt_mem_nhds h] with y hy
    have : 0 ≤ (y - c) / s := div_nonneg (by linarith) hs.le
    unfold P
    rw [Real.smoothTransition.one_of_one_le (x := 2 + (y - c) / s) (by linarith), one_mul]
  rw [he.deriv_eq]
  apply Antitone.deriv_nonpos
  intro a b hab
  apply Real.smoothTransition.monotone
  have : (a - c) / s ≤ (b - c) / s := by gcongr
  linarith

lemma dP_neg (c : ℝ) {s : ℝ} (hs : 0 < s) :
    ∃ t, c + s < t ∧ t < c + 2 * s ∧ deriv (P c s) t < 0 := by
  obtain ⟨t, ht, h⟩ := exists_deriv_eq_slope (P c s) (show c + s < c + 2 * s by linarith)
    (P_smooth c s).continuous.continuousOn
    ((P_smooth c s).differentiable (by simp)).differentiableOn
  refine ⟨t, ht.1, ht.2, ?_⟩
  rw [h, P_zero hs (t := c + 2 * s) (by rw [add_sub_cancel_left]; exact le_abs_self _),
    P_one hs (t := c + s) (by rw [add_sub_cancel_left, abs_of_pos hs])]
  apply div_neg_of_neg_of_pos <;> linarith

lemma dP_smooth (c s : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (deriv (P c s)) :=
  (contDiff_infty_iff_deriv.mp (P_smooth c s)).2

/-! ### Products of profiles -/

/-- Product of three functions of one coordinate each. -/
def pr (f g h : ℝ → ℝ) (x : Space) : ℝ := f (x 0) * g (x 1) * h (x 2)

lemma pr_smooth {f g h : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) : ContDiff ℝ (⊤ : ℕ∞) (pr f g h) := by
  unfold pr
  exact ((hf.comp (by fun_prop)).mul (hg.comp (by fun_prop))).mul (hh.comp (by fun_prop))

lemma pr_fderiv {f g h : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (j : Fin 3) (x : Space) :
    pd j (pr f g h) x = (if j = 0 then deriv f (x 0) * g (x 1) * h (x 2) else 0)
      + (if j = 1 then f (x 0) * deriv g (x 1) * h (x 2) else 0)
      + (if j = 2 then f (x 0) * g (x 1) * deriv h (x 2) else 0) := by
  have hp : ∀ i : Fin 3, HasFDerivAt (fun x : Space => x i)
      (EuclideanSpace.proj i : Space →L[ℝ] ℝ) x := fun i =>
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt
  have h0 := ((hf.differentiable (by simp)) (x 0)).hasDerivAt.comp_hasFDerivAt x (hp 0)
  have h1 := ((hg.differentiable (by simp)) (x 1)).hasDerivAt.comp_hasFDerivAt x (hp 1)
  have h2 := ((hh.differentiable (by simp)) (x 2)).hasDerivAt.comp_hasFDerivAt x (hp 2)
  have h3 := (h0.mul h1).mul h2
  have h4 : fderiv ℝ (pr f g h) x = _ := h3.fderiv
  unfold pd
  rw [h4]
  fin_cases j <;> simp <;> ring

lemma pd0 {f g h : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) : pd 0 (pr f g h) = pr (deriv f) g h := by
  ext x; rw [pr_fderiv hf hg hh]; simp [pr]

lemma pd1 {f g h : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) : pd 1 (pr f g h) = pr f (deriv g) h := by
  ext x; rw [pr_fderiv hf hg hh]; simp [pr]

lemma pd2 {f g h : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) : pd 2 (pr f g h) = pr f g (deriv h) := by
  ext x; rw [pr_fderiv hf hg hh]; simp [pr]

/-! ### Test functions -/

lemma tpd {Ω : Set Space} {φ : Space → ℝ} (h : IsTest Ω φ) (j : Fin 3) :
    IsTest Ω (pd j φ) := by
  refine ⟨?_, h.2.1.fderiv_apply ℝ _, (tsupport_fderiv_apply_subset ℝ _).trans h.2.2⟩
  exact (h.1.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const

lemma tmem {Ω : Set Space} {φ : Space → ℝ} (h : IsTest Ω φ) :
    MemLp φ 2 (volume.restrict Ω) :=
  (h.1.continuous.memLp_of_hasCompactSupport h.2.1).restrict _

lemma tset {Ω : Set Space} {φ : Space → ℝ} (h : IsTest Ω φ) (f : Space → ℝ) :
    ∫ x in Ω, f x * φ x = ∫ x, f x * φ x := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  rw [image_eq_zero_of_notMem_tsupport fun hx' => hx (h.2.2 hx'), mul_zero]

lemma tibp {Ω : Set Space} {f φ : Space → ℝ} (hf : IsTest Ω f) (h : IsTest Ω φ)
    (j : Fin 3) : ∫ x in Ω, f x * pd j φ x
      = - ∫ x in Ω, pd j f x * φ x := by
  have int : ∀ a b : Space → ℝ, IsTest Ω a → IsTest Ω b → Integrable (fun x => a x * b x) := by
    intro a b ha hb
    exact (ha.1.continuous.mul hb.1.continuous).integrable_of_hasCompactSupport ha.2.1.mul_right
  rw [tset (tpd h j), tset h]
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (int _ _ (tpd hf j) h)
    (int _ _ hf (tpd h j)) (int _ _ hf h)
    (fun x _ => (hf.1.differentiable (by simp)) x) (fun x _ => (h.1.differentiable (by simp)) x)

lemma box_test {Ω : Set Space} {p : Space} {ρ : ℝ} (hρ : 0 < ρ)
    (hΩ : Metric.ball p (8 * ρ) ⊆ Ω) {φ : Space → ℝ} (h : ContDiff ℝ (⊤ : ℕ∞) φ)
    (h0 : ∀ x, φ x ≠ 0 → ∀ i, |x i - p i| ≤ 4 * ρ) : IsTest Ω φ := by
  have hs : tsupport φ ⊆ Metric.closedBall p (7 * ρ) := by
    apply closure_minimal _ Metric.isClosed_closedBall
    intro x hx
    have hx' := h0 x hx
    rw [Metric.mem_closedBall, dist_eq_norm]
    apply le_of_sq_le_sq _ (by positivity)
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    have : ∀ i, ((x - p) i) ^ 2 ≤ (4 * ρ) ^ 2 := fun i => sq_le_sq' (abs_le.mp (hx' i)).1
      (abs_le.mp (hx' i)).2
    nlinarith [this 0, this 1, this 2]
  refine ⟨h, HasCompactSupport.intro' (isCompact_closedBall p (7 * ρ)) Metric.isClosed_closedBall
    fun x hx => ?_, hs.trans ((Metric.closedBall_subset_ball (by linarith)).trans hΩ)⟩
  by_contra hne
  exact hx (hs (subset_tsupport _ hne))

/-! ### Vanishing of the potential where the field vanishes -/

lemma vanish {Ω : Set Space} (hΩ : IsOpen Ω) {w v : Space → Space} {G : Fin 3 → Space → Space}
    (hv : IsH1 Ω v G) {C : ℝ}
    (h : ∀ ω ⊆ Ω, IsLipschitzDomain ω → Bornology.IsBounded ω → h1Norm ω v G ≤ C * l2Norm ω w)
    {K : Set Space} (hK : IsClosed K) (hw : ∀ x ∉ K, w x = 0) :
    ∀ᵐ x ∂(volume.restrict Ω), x ∉ K → v x = 0 := by
  rw [ae_restrict_iff' hΩ.measurableSet, ae_iff]
  apply measure_null_of_locally_null
  intro x hx
  simp only [Set.mem_ofPred_eq, Classical.not_imp] at hx
  obtain ⟨hxΩ, hxK, -⟩ := hx
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (hΩ.sdiff hK) x ⟨hxΩ, hxK⟩
  have hsub : Metric.ball x r ⊆ Ω := fun y hy => (hball hy).1
  have h1 := h _ hsub (ball_lipschitz x r hr) Metric.isBounded_ball
  have h2 : l2Norm (Metric.ball x r) w = 0 := by
    unfold l2Norm
    rw [setIntegral_eq_zero_of_forall_eq_zero, Real.sqrt_zero]
    intro y hy
    rw [hw y (hball hy).2]; simp
  rw [h2, mul_zero] at h1
  unfold h1Norm at h1
  have hint : Integrable (fun y => ‖v y‖ ^ 2 + ∑ j, ‖G j y‖ ^ 2)
      (volume.restrict (Metric.ball x r)) := by
    apply Integrable.add
    · exact (hv.1.mono_measure (Measure.restrict_mono hsub le_rfl)).integrable_norm_pow (by simp)
    · apply integrable_finsetSum
      intro j _
      exact ((hv.2.1 j).mono_measure (Measure.restrict_mono hsub le_rfl)).integrable_norm_pow
        (by simp)
  have hnn : ∀ y, 0 ≤ ‖v y‖ ^ 2 + ∑ j, ‖G j y‖ ^ 2 := fun y => by positivity
  have h3 : ∫ y in Metric.ball x r, (‖v y‖ ^ 2 + ∑ j, ‖G j y‖ ^ 2) = 0 :=
    le_antisymm (Real.sqrt_eq_zero'.mp (le_antisymm h1 (Real.sqrt_nonneg _)))
      (integral_nonneg hnn)
  rw [integral_eq_zero_iff_of_nonneg hnn hint, Filter.EventuallyEq,
    ae_restrict_iff' Metric.isOpen_ball.measurableSet, ae_iff] at h3
  refine ⟨_, Filter.inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hr)), measure_mono_null ?_ h3⟩
  rintro y ⟨hy, hyb⟩
  simp only [Set.mem_ofPred_eq, Classical.not_imp] at hy ⊢
  refine ⟨hyb, fun h0 => hy.2.2 ?_⟩
  have h4 : 0 ≤ ∑ j, ‖G j y‖ ^ 2 := by positivity
  have h5 : ‖v y‖ ^ 2 + ∑ j, ‖G j y‖ ^ 2 = 0 := h0
  have h6 : ‖v y‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖v y‖]
  exact norm_eq_zero.mp (pow_eq_zero_iff (by norm_num) |>.mp h6)

/-! ### The field -/

lemma coord_memLp {μ : Measure Space} {v : Space → Space} (h : MemLp v 2 μ) (i : Fin 3) :
    MemLp (fun x => v x i) 2 μ :=
  (EuclideanSpace.proj i : Space →L[ℝ] ℝ).comp_memLp' h

lemma vec_memLp {μ : Measure Space} {v : Space → Space} (h : ∀ i, MemLp (fun x => v x i) 2 μ) :
    MemLp v 2 μ := by
  have : v = fun x => ∑ i, (v x i) • (EuclideanSpace.single i (1 : ℝ) : Space) := by
    ext x k
    simp [Finset.sum_apply, Pi.single_apply]
  rw [this]
  exact memLp_finsetSum _ fun i _ =>
    (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single i (1 : ℝ) : Space)).comp_memLp' (h i)

theorem key (Ω : Set Space) (hΩ : IsOpen Ω) (hne : Ω.Nonempty) :
    ∃ w : Space → Space, MemLp w 2 (volume.restrict Ω) ∧ IsDivFree Ω w ∧
      (∃ v G, IsPotential Ω w v G) ∧
      ∀ v G, IsPotential Ω w v G → ∀ C' : ℝ,
        ∃ ω ⊆ Ω, IsLipschitzDomain ω ∧ Bornology.IsBounded ω ∧
          C' * l2Norm ω w < h1Norm ω v G := by
  obtain ⟨p, hp⟩ := hne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ p hp
  obtain ⟨ρ, hρ, hball⟩ : ∃ ρ : ℝ, 0 < ρ ∧ Metric.ball p (8 * ρ) ⊆ Ω :=
    ⟨r / 8, by positivity, by rwa [mul_div_cancel₀ _ (by norm_num : (8 : ℝ) ≠ 0)]⟩
  have hρ2 : 0 < ρ / 2 := by positivity
  have h2ρ : 0 < 2 * ρ := by positivity
  have sA := P_smooth (p 0) ρ
  have sB := P_smooth (p 1) ρ
  have sE := P_smooth (p 2) ρ
  have sA' := dP_smooth (p 0) ρ
  have sE' := dP_smooth (p 2) ρ
  obtain ⟨F, hF⟩ : ∃ F, F = pr (P (p 0) ρ) (P (p 1) ρ) (P (p 2) ρ) := ⟨_, rfl⟩
  have hFt : IsTest Ω F := by
    apply box_test hρ hball (hF ▸ pr_smooth sA sB sE)
    intro x hx i
    by_contra hi
    push Not at hi
    apply hx
    rw [hF, pr]
    fin_cases i
    · rw [P_zero hρ (t := x 0) (by simp at hi; linarith)]; ring
    · rw [P_zero hρ (t := x 1) (by simp at hi; linarith)]; ring
    · rw [P_zero hρ (t := x 2) (by simp at hi; linarith)]; ring
  have F0 : pd 0 F = pr (deriv (P (p 0) ρ)) (P (p 1) ρ) (P (p 2) ρ) := by rw [hF, pd0 sA sB sE]
  have F2 : pd 2 F = pr (P (p 0) ρ) (P (p 1) ρ) (deriv (P (p 2) ρ)) := by rw [hF, pd2 sA sB sE]
  have F02 : pd 2 (pd 0 F) = pd 0 (pd 2 F) := by rw [F0, F2, pd2 sA' sB sE, pd0 sA sB sE']
  obtain ⟨w, hw⟩ : ∃ w : Space → Space, w = fun x => !₂[-pd 2 F x, 0, pd 0 F x] := ⟨_, rfl⟩
  have w0 : ∀ x, w x 0 = -pd 2 F x := fun x => by rw [hw]; simp
  have w1 : ∀ x, w x 1 = 0 := fun x => by rw [hw]; simp
  have w2 : ∀ x, w x 2 = pd 0 F x := fun x => by rw [hw]; simp
  refine ⟨w, ?_, ?_, ?_, ?_⟩
  · apply vec_memLp
    intro i
    fin_cases i
    · simp only [Fin.zero_eta, w0]; exact (tmem (tpd hFt 2)).neg
    · simp only [Fin.mk_one, w1]; exact MemLp.zero
    · simp only [Fin.reduceFinMk, w2]; exact (tmem (tpd hFt 0))
  · intro φ hφ
    have e : ∀ x, ∑ i, w x i * pd i φ x = pd 0 F x * pd 2 φ x - pd 2 F x * pd 0 φ x := by
      intro x; rw [Fin.sum_univ_three, w0, w1, w2]; ring
    simp only [e]
    rw [integral_sub, tibp (tpd hFt 0) hφ 2, tibp (tpd hFt 2) hφ 0, F02, sub_self]
    · exact (tmem (tpd hFt 0)).integrable_mul (tmem (tpd hφ 2))
    · exact (tmem (tpd hFt 2)).integrable_mul (tmem (tpd hφ 0))
  · refine ⟨fun x => !₂[0, F x, 0], fun j x => !₂[0, pd j F x, 0], ⟨?_, ?_, ?_⟩, ?_⟩
    · apply vec_memLp
      intro i
      fin_cases i
      · simp
      · simpa using (tmem hFt)
      · simp
    · intro j
      apply vec_memLp
      intro i
      fin_cases i
      · simp
      · simpa using (tmem (tpd hFt j))
      · simp
    · intro φ hφ i j
      fin_cases i
      · simp
      · simpa using tibp hFt hφ j
      · simp
    · refine Filter.Eventually.of_forall fun x => ?_
      rw [hw]
      ext i
      fin_cases i <;> simp [curl]
  · intro v G hv C
    by_contra hcon
    push Not at hcon
    -- the closed set outside which `w` vanishes
    obtain ⟨K, hKdef⟩ : ∃ K : Set Space, K = {x | |x 1 - p 1| ≤ 2 * ρ ∧ |x 0 - p 0| ≤ 2 * ρ ∧
      (ρ ≤ |x 0 - p 0| ∨ ρ ≤ |x 2 - p 2|)} := ⟨_, rfl⟩
    have hK : IsClosed K := by
      rw [hKdef]
      have c1 : IsClosed {x : Space | |x 1 - p 1| ≤ 2 * ρ} := isClosed_le (by fun_prop) (by fun_prop)
      have c2 : IsClosed {x : Space | |x 0 - p 0| ≤ 2 * ρ} := isClosed_le (by fun_prop) (by fun_prop)
      have c3 : IsClosed {x : Space | ρ ≤ |x 0 - p 0|} := isClosed_le (by fun_prop) (by fun_prop)
      have c4 : IsClosed {x : Space | ρ ≤ |x 2 - p 2|} := isClosed_le (by fun_prop) (by fun_prop)
      exact c1.inter (c2.inter (c3.union c4))
    have hwK : ∀ x ∉ K, w x = 0 := by
      intro x hx
      have hx0 : pd 0 F x = 0 ∧ pd 2 F x = 0 := by
        rw [F0, F2, pr, pr]
        rw [hKdef, Set.mem_ofPred_eq] at hx
        by_cases a1 : |x 1 - p 1| ≤ 2 * ρ
        · by_cases a0 : |x 0 - p 0| ≤ 2 * ρ
          · have a2 : ¬ (ρ ≤ |x 0 - p 0| ∨ ρ ≤ |x 2 - p 2|) := fun h => hx ⟨a1, a0, h⟩
            push Not at a2
            rw [dP_one hρ a2.1.le, dP_one hρ a2.2.le]; simp
          · push Not at a0
            rw [dP_zero hρ a0.le, P_zero hρ a0.le]; simp
        · push Not at a1
          rw [P_zero hρ a1.le]; simp
      rw [hw]
      ext i
      fin_cases i <;> simp [hx0.1, hx0.2]
    have hvan := vanish hΩ hv.1 hcon hK hwK
    -- the test function
    have tX := P_smooth (p 0 + 3 * (ρ / 2)) (ρ / 2)
    have tB := P_smooth (p 1) (2 * ρ)
    have tZ := P_smooth (p 2) (ρ / 2)
    obtain ⟨φ, hφdef⟩ : ∃ φ, φ = pr (P (p 0 + 3 * (ρ / 2)) (ρ / 2)) (P (p 1) (2 * ρ))
      (P (p 2) (ρ / 2)) := ⟨_, rfl⟩
    have hφ : IsTest Ω φ := by
      apply box_test hρ hball (hφdef ▸ pr_smooth tX tB tZ)
      intro x hx i
      by_contra hi
      push Not at hi
      apply hx
      rw [hφdef, pr]
      fin_cases i
      · have hi' : 4 * ρ < |x 0 - p 0| := hi
        rw [P_zero hρ2 (t := x 0) (by
          rcases lt_abs.mp hi' with h | h
          · exact le_abs.mpr (Or.inl (by linarith))
          · exact le_abs.mpr (Or.inr (by linarith)))]
        ring
      · have hi' : 4 * ρ < |x 1 - p 1| := hi
        rw [P_zero h2ρ (t := x 1) (by linarith)]; ring
      · have hi' : 4 * ρ < |x 2 - p 2| := hi
        rw [P_zero hρ2 (t := x 2) (by linarith)]; ring
    have hφK : ∀ x ∈ K, pd 0 φ x = 0 ∧ pd 1 φ x = 0 := by
      intro x hx
      rw [hKdef, Set.mem_ofPred_eq] at hx
      obtain ⟨a1, a0, a2⟩ := hx
      rw [hφdef, pd0 tX tB tZ, pd1 tX tB tZ, pr, pr, dP_one h2ρ a1]
      refine ⟨?_, by ring⟩
      by_cases b : ρ ≤ |x 2 - p 2|
      · rw [P_zero hρ2 (t := x 2) (by linarith)]; ring
      · have a3 := a2.resolve_right b
        have : deriv (P (p 0 + 3 * (ρ / 2)) (ρ / 2)) (x 0) = 0 := by
          have a0' := abs_le.mp a0
          rcases le_abs.mp a3 with h | h
          · exact dP_one hρ2 (abs_le.mpr ⟨by linarith, by linarith⟩)
          · exact dP_zero hρ2 (le_abs.mpr (Or.inr (by linarith)))
        rw [this]; ring
    have z : ∀ i j, (∀ x ∈ K, pd j φ x = 0) → ∫ x in Ω, G j x i * φ x = 0 := by
      intro i j hj
      have h1 := hv.1.2.2 φ hφ i j
      have h2 : ∫ x in Ω, v x i * pd j φ x = 0 := by
        apply integral_eq_zero_of_ae
        filter_upwards [hvan] with x hx
        by_cases hxK : x ∈ K
        · simp [hj x hxK]
        · simp [hx hxK]
      linarith
    have hzero : ∫ x in Ω, w x 2 * φ x = 0 := by
      have e : ∫ x in Ω, w x 2 * φ x = ∫ x in Ω, (G 0 x 1 * φ x - G 1 x 0 * φ x) := by
        apply integral_congr_ae
        filter_upwards [hv.2] with x hx
        rw [← hx]
        simp [curl]; ring
      rw [e, integral_sub, z 1 0 fun x hx => (hφK x hx).1, z 0 1 fun x hx => (hφK x hx).2, sub_zero]
      · exact (coord_memLp (hv.1.2.1 0) 1).integrable_mul (tmem hφ)
      · exact (coord_memLp (hv.1.2.1 1) 0).integrable_mul (tmem hφ)
    rw [tset hφ] at hzero
    obtain ⟨t, t1, t2, t3⟩ := dP_neg (p 0) hρ
    have hpos : 0 < ∫ x, -(w x 2 * φ x) := by
      have hc : Continuous fun x => -(w x 2 * φ x) := by
        simp only [w2]
        exact ((tpd hFt 0).1.continuous.mul hφ.1.continuous).neg
      apply hc.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := !₂[t, p 1, p 2])
      · exact (hφ.2.1.mul_left (f := fun x => w x 2)).neg
      · intro x
        show (0 : ℝ) ≤ -(w x 2 * φ x)
        rw [w2, F0, hφdef]
        have n1 := P_nonneg (p 1) ρ (x 1)
        have n2 := P_nonneg (p 2) ρ (x 2)
        have n3 := P_nonneg (p 1) (2 * ρ) (x 1)
        have n4 := P_nonneg (p 2) (ρ / 2) (x 2)
        have n5 := P_nonneg (p 0 + 3 * (ρ / 2)) (ρ / 2) (x 0)
        have n6 : deriv (P (p 0) ρ) (x 0) * P (p 0 + 3 * (ρ / 2)) (ρ / 2) (x 0) ≤ 0 := by
          by_cases h : p 0 < x 0
          · exact mul_nonpos_of_nonpos_of_nonneg (dP_nonpos hρ h) n5
          · rw [P_zero hρ2 (t := x 0) (le_abs.mpr (Or.inr (by linarith))), mul_zero]
        have n7 : 0 ≤ P (p 1) ρ (x 1) * P (p 2) ρ (x 2) * P (p 1) (2 * ρ) (x 1)
          * P (p 2) (ρ / 2) (x 2) := by positivity
        unfold pr
        nlinarith [mul_nonneg (neg_nonneg.mpr n6) n7]
      · show -(w !₂[t, p 1, p 2] 2 * φ !₂[t, p 1, p 2]) ≠ 0
        rw [w2, F0, hφdef]
        simp only [pr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        rw [P_one hρ (t := p 1) (by rw [sub_self, abs_zero]; positivity), P_one hρ (t := p 2) (by rw [sub_self, abs_zero]; positivity),
          P_one h2ρ (t := p 1) (by rw [sub_self, abs_zero]; positivity), P_one hρ2 (t := p 2) (by rw [sub_self, abs_zero]; positivity),
          P_one hρ2 (t := t) (abs_le.mpr ⟨by linarith, by linarith⟩)]
        simp [t3.ne]
    rw [integral_neg, hzero] at hpos
    simp at hpos

end OMA.P_mo_456270_c2

theorem OMA.solution : type_of% @OMA.S_mo_456270_c2.main := by
  intro Ω h _
  exact OMA.P_mo_456270_c2.key Ω h.1 h.2.1.nonempty
