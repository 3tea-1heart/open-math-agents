import OMAStatements.S_mo_419622_c2

namespace OMA.P_mo_419622_c2

open Filter Topology MeasureTheory
open scoped ContDiff NNReal ENNReal
open OMA.S_mo_419622_c2

variable {d : ℕ}

lemma ae_bound {F : Type} [NormedAddCommGroup F] {G : E d → F} {C : ℝ≥0}
    (h : eLpNorm G ∞ volume ≤ C) : ∀ᵐ x, ‖G x‖ ≤ C := by
  rw [eLpNorm_exponent_top] at h
  filter_upwards [ae_le_eLpNormEssSup (f := G) (μ := volume)] with x hx
  have := hx.trans h
  rw [← ofReal_norm] at this
  simpa using (ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top).1 this

lemma int_inner {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {G f : E d → F}
    (hG : MemLp G ∞ volume) (hf : Integrable f volume) :
    Integrable (fun x => inner ℝ (G x) (f x)) volume := by
  obtain ⟨C, hC⟩ : ∃ C : ℝ≥0, eLpNorm G ∞ volume ≤ C :=
    ⟨(eLpNorm G ∞ volume).toNNReal, by rw [ENNReal.coe_toNNReal hG.2.ne]⟩
  refine (hf.norm.const_mul (C : ℝ)).mono' (hG.1.inner hf.1) ?_
  filter_upwards [ae_bound hC] with x hx
  exact (norm_inner_le_norm _ _).trans (by gcongr)

lemma abs_int_inner {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {G f : E d → F}
    {C : ℝ≥0} (hC : eLpNorm G ∞ volume ≤ C) (hf : Integrable f volume) :
    |∫ x, inner ℝ (G x) (f x)| ≤ C * ∫ x, ‖f x‖ := by
  rw [← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hf.norm.const_mul (C : ℝ)) ?_
  filter_upwards [ae_bound hC] with x hx
  exact (norm_inner_le_norm _ _).trans (by gcongr)

lemma ev_Ioc : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Set.Ioc (0 : ℝ) 1 :=
  Ioc_mem_nhdsGT one_pos

/-- convergence on smooth test functions implies convergence on `L^1` -/
lemma tendsto_of_smooth {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {G : ℝ → E d → F} {G₀ : E d → F}
    (hG : BoundedInLinfty G) (hG₀ : MemLp G₀ ∞ volume)
    (h : ∀ f : E d → F, ContDiff ℝ ∞ f → HasCompactSupport f →
      Tendsto (fun ε => ∫ x, inner ℝ (G ε x) (f x)) (𝓝[>] 0) (𝓝 (∫ x, inner ℝ (G₀ x) (f x)))) :
    TendstoWeakly G G₀ := by
  intro g hg
  obtain ⟨C, hC⟩ := hG
  obtain ⟨C₀, hC₀⟩ : ∃ C : ℝ≥0, eLpNorm G₀ ∞ volume ≤ C :=
    ⟨(eLpNorm G₀ ∞ volume).toNNReal, by rw [ENNReal.coe_toNNReal hG₀.2.ne]⟩
  rw [Metric.tendsto_nhds]
  intro δ hδ
  set η : ℝ := δ / (2 * (C + C₀ + 1)) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨f, hfc, hfs, hfg⟩ := MemLp.exist_eLpNorm_sub_le
    ENNReal.one_ne_top le_rfl (memLp_one_iff_integrable.2 hg) hη0
  have hfi : Integrable f volume := hfs.continuous.integrable_of_hasCompactSupport hfc
  have hgf : Integrable (g - f) volume := hg.sub hfi
  have hn : ∫ x, ‖(g - f) x‖ ≤ η := by
    rw [integral_norm_eq_lintegral_enorm hgf.1, ← eLpNorm_one_eq_lintegral_enorm]
    exact ENNReal.toReal_le_of_le_ofReal hη0.le hfg
  have key : ∀ (H : E d → F) (D : ℝ≥0), MemLp H ∞ volume → eLpNorm H ∞ volume ≤ D →
      |(∫ x, inner ℝ (H x) (g x)) - ∫ x, inner ℝ (H x) (f x)| ≤ D * η := by
    intro H D hH hD
    rw [← integral_sub (int_inner hH hg) (int_inner hH hfi)]
    simp_rw [← inner_sub_right]
    exact (abs_int_inner hD hgf).trans (by gcongr)
  filter_upwards [ev_Ioc, (Metric.tendsto_nhds.1 (h f hfs hfc)) (δ / 2) (by positivity)]
    with ε hε h2
  have h1 := key (G ε) C (hC ε hε).1 (hC ε hε).2
  have h3 := key G₀ C₀ hG₀ hC₀
  rw [Real.dist_eq] at h2 ⊢
  have h4 : (C + C₀ : ℝ) * η < δ / 2 := by
    rw [hη, mul_div_assoc', div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  rw [abs_lt] at *
  rw [abs_le] at *
  rw [add_mul] at h4
  constructor <;> linarith [h1.1, h1.2, h3.1, h3.2, h2.1, h2.2]

lemma real_int {u g : E d → ℝ} : ∫ x, inner ℝ (u x) (g x) = ∫ x, u x * g x := by
  congr 1; ext x; simp [mul_comm]

lemma dphi_int {φ : E d → ℝ} (h1 : ContDiff ℝ ∞ φ) (h2 : HasCompactSupport φ) (v : E d) :
    Integrable (fun x => fderiv ℝ φ x v) volume := by
  refine Continuous.integrable_of_hasCompactSupport ?_ ?_
  · exact (h1.continuous_fderiv (by simp)).clm_apply continuous_const
  · exact h2.fderiv_apply (𝕜 := ℝ) v

/-- weak gradient tested with a smooth vector field -/
lemma field_test {u : E d → ℝ} {G : E d → E d} (hu : MemLp u ∞ volume) (hG : MemLp G ∞ volume)
    (h : IsWeakGradient u G) {f : E d → E d} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    ∫ x, inner ℝ (G x) (f x) = - ∫ x, u x * ∑ i,
      fderiv ℝ (fun y => inner ℝ (EuclideanSpace.basisFun (Fin (2 * d)) ℝ i) (f y)) x
        (EuclideanSpace.basisFun (Fin (2 * d)) ℝ i) := by
  set b := EuclideanSpace.basisFun (Fin (2 * d)) ℝ
  have c1 : ∀ i, ContDiff ℝ ∞ (fun y => inner ℝ (b i) (f y)) := fun i => contDiff_const.inner ℝ hf
  have c2 : ∀ i, HasCompactSupport (fun y => inner ℝ (b i) (f y)) := fun i =>
    hfc.comp_left (g := fun z => inner ℝ (b i) z) (by simp)
  have e1 : ∀ x, inner ℝ (G x) (f x) = ∑ i, inner ℝ (G x) (b i) * inner ℝ (b i) (f x) := fun x =>
    (b.sum_inner_mul_inner (G x) (f x)).symm
  simp_rw [e1, Finset.mul_sum]
  rw [integral_finsetSum, integral_finsetSum, ← Finset.sum_neg_distrib]
  · exact Finset.sum_congr rfl fun i _ => by rw [h _ (c1 i) (c2 i) (b i), neg_neg]
  · intro i _
    have := int_inner hu (dphi_int (c1 i) (c2 i) (b i))
    refine this.congr (ae_of_all _ fun x => ?_)
    simp [mul_comm]
  · intro i _
    have : Integrable (fun x => (inner ℝ (b i) (f x) : ℝ) • b i) volume :=
      ((c1 i).continuous.integrable_of_hasCompactSupport (c2 i)).smul_const _
    refine (int_inner hG this).congr (ae_of_all _ fun x => ?_)
    simp [inner_smul_right, mul_comm]

lemma part2 {Φ : ℝ → E d → ℝ} {DΦ : ℝ → E d → E d} {Φ₀ : E d → ℝ} {DΦ₀ : E d → E d}
    (hw : ∀ ε ∈ Set.Ioc (0 : ℝ) 1, IsWeakGradient (Φ ε) (DΦ ε))
    (h1 : BoundedInLinfty Φ) (h2 : BoundedInLinfty DΦ)
    (h3 : MemLp Φ₀ ∞ volume) (h4 : TendstoWeakly Φ Φ₀)
    (h5 : MemLp DΦ₀ ∞ volume) (h6 : IsWeakGradient Φ₀ DΦ₀) : TendstoWeakly DΦ DΦ₀ := by
  refine tendsto_of_smooth h2 h5 fun f hf hfc => ?_
  rw [field_test h3 h5 h6 hf hfc]
  have hi : Integrable (fun x => ∑ i,
      fderiv ℝ (fun y => inner ℝ (EuclideanSpace.basisFun (Fin (2 * d)) ℝ i) (f y)) x
        (EuclideanSpace.basisFun (Fin (2 * d)) ℝ i)) volume := by
    refine integrable_finsetSum _ fun i _ => dphi_int (contDiff_const.inner ℝ hf) ?_ _
    exact hfc.comp_left (g := fun z => inner ℝ (EuclideanSpace.basisFun (Fin (2 * d)) ℝ i) z)
      (by simp)
  have := (h4 _ hi).neg
  simp only [real_int] at this
  refine this.congr' ?_
  filter_upwards [ev_Ioc] with ε hε
  obtain ⟨C, hC⟩ := h1
  obtain ⟨D, hD⟩ := h2
  exact (field_test (hC ε hε).1 (hD ε hε).1 (hw ε hε) hf hfc).symm

/-- the weight -/
noncomputable def s (x : E d) : ℝ := Real.exp (-‖x‖ ^ 2)

lemma s_pos (x : E d) : 0 < s x := Real.exp_pos _
lemma s_cont : Continuous (s (d := d)) := by unfold s; fun_prop

lemma s_mem : MemLp (s (d := d)) 2 volume := by
  rw [memLp_two_iff_integrable_sq s_cont.aestronglyMeasurable]
  have := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := E d) (b := 2) (by simp) 0 0).norm
  refine this.congr (ae_of_all _ fun x => ?_)
  simp only [s, Complex.norm_exp, ← Real.exp_nat_mul]
  congr 1
  simp [← Complex.ofReal_pow]

lemma part1 {Φ : ℝ → E d → ℝ} {DΦ : ℝ → E d → E d} {Φ₀ : E d → ℝ}
    (hw : ∀ ε ∈ Set.Ioc (0 : ℝ) 1, IsWeakGradient (Φ ε) (DΦ ε))
    (h2 : BoundedInLinfty DΦ) (h4 : TendstoWeakly Φ Φ₀) :
    ∃ DΦ₀ : E d → E d, MemLp DΦ₀ ∞ volume ∧ IsWeakGradient Φ₀ DΦ₀ := by
  obtain ⟨C, hC⟩ := h2
  have hm : ∀ ε ∈ Set.Ioc (0 : ℝ) 1, MemLp (fun x => s x • DΦ ε x) 2 volume := by
    intro ε hε
    refine (s_mem.const_mul (C : ℝ)).mono
      (s_cont.aestronglyMeasurable.smul (hC ε hε).1.1) ?_
    filter_upwards [ae_bound (hC ε hε).2] with x hx
    rw [norm_smul, norm_mul, mul_comm]
    gcongr
    simpa using hx
  classical
  let k : ℝ → Lp (E d) 2 (volume : Measure (E d)) := fun ε =>
    if hε : ε ∈ Set.Ioc (0 : ℝ) 1 then (hm ε hε).toLp else 0
  have hk : ∀ ε ∈ Set.Ioc (0 : ℝ) 1, k ε =ᵐ[volume] fun x => s x • DΦ ε x := by
    intro ε hε
    simp only [k, dif_pos hε]
    exact (hm ε hε).coeFn_toLp
  have hkb : ∀ ε ∈ Set.Ioc (0 : ℝ) 1, ‖k ε‖ ≤ C * ‖(s_mem (d := d)).toLp‖ := by
    intro ε hε
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [hk ε hε, (s_mem (d := d)).coeFn_toLp, ae_bound (hC ε hε).2] with x h1 h2 h3
    rw [h1, h2, norm_smul, mul_comm]
    gcongr
  -- weak limit along an ultrafilter
  let U : Ultrafilter ℝ := Ultrafilter.of (𝓝[>] (0 : ℝ))
  have hU : (U : Filter ℝ) ≤ 𝓝[>] (0 : ℝ) := Ultrafilter.of_le _
  obtain ⟨K, hK⟩ : ∃ K : Lp (E d) 2 (volume : Measure (E d)), ∀ g : Lp (E d) 2 volume,
      Tendsto (fun ε => inner ℝ (k ε) g) U (𝓝 (inner ℝ K g)) := by
    let ψ : ℝ → WeakDual ℝ (Lp (E d) 2 (volume : Measure (E d))) := fun ε =>
      StrongDual.toWeakDual (InnerProductSpace.toDual ℝ _ (k ε))
    have hc := WeakDual.isCompact_closedBall (𝕜 := ℝ) (E := Lp (E d) 2 (volume : Measure (E d)))
      0 (C * ‖(s_mem (d := d)).toLp‖)
    obtain ⟨ψ₀, -, hψ⟩ := hc.ultrafilter_le_nhds (U.map ψ) (by
      rw [le_principal_iff]
      show ∀ᶠ ε in (U : Filter ℝ), _
      filter_upwards [hU ev_Ioc] with ε hε
      simpa [ψ] using hkb ε hε)
    refine ⟨(InnerProductSpace.toDual ℝ _).symm (WeakDual.toStrongDual ψ₀), fun g => ?_⟩
    rw [InnerProductSpace.toDual_symm_apply]
    have h : Tendsto ψ U (𝓝 ψ₀) := hψ
    have := ((WeakDual.eval_continuous g).tendsto ψ₀).comp h
    simpa [ψ, Function.comp_def] using this
  -- pointwise bound
  have hKb : ∀ᵐ x, ‖K x‖ ≤ C * s x := by
    have hKm : StronglyMeasurable (K : E d → E d) := Lp.stronglyMeasurable K
    have hKl : MemLp (K : E d → E d) 2 volume := Lp.memLp K
    let A : Set (E d) := {x | C * s x < ‖K x‖}
    have hA : MeasurableSet A :=
      measurableSet_lt (s_cont.measurable.const_mul _) hKm.norm.measurable
    have hg : MemLp (A.indicator (K : E d → E d)) 2 volume := hKl.indicator hA
    have hsg : Integrable (fun x => s x • A.indicator (K : E d → E d) x) volume :=
      memLp_one_iff_integrable.1 (hg.smul (s_mem (d := d)))
    have b1 : inner ℝ K hg.toLp ≤ C * ∫ x, ‖s x • A.indicator (K : E d → E d) x‖ := by
      refine le_of_tendsto (hK hg.toLp) ?_
      filter_upwards [hU ev_Ioc] with ε hε
      refine le_trans (le_of_eq ?_) ((le_abs_self _).trans (abs_int_inner (hC ε hε).2 hsg))
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hk ε hε, hg.coeFn_toLp] with x hx hx'
      rw [hx, hx', real_inner_smul_left, real_inner_smul_right]
    have i1 : Integrable (fun x => inner ℝ (K x) (A.indicator (K : E d → E d) x)) volume := by
      refine (L2.integrable_inner (𝕜 := ℝ) K hg.toLp).congr ?_
      filter_upwards [hg.coeFn_toLp] with x hx
      rw [hx]
    have b2 : ∫ x, (inner ℝ (K x) (A.indicator (K : E d → E d) x)
        - C * ‖s x • A.indicator (K : E d → E d) x‖) ≤ 0 := by
      rw [integral_sub i1 (hsg.norm.const_mul _), integral_const_mul, sub_nonpos]
      refine le_trans (le_of_eq ?_) b1
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hg.coeFn_toLp] with x hx
      rw [hx]
    have pt : ∀ x, inner ℝ (K x) (A.indicator (K : E d → E d) x)
        - C * ‖s x • A.indicator (K : E d → E d) x‖
        = A.indicator (fun x => ‖K x‖ * (‖K x‖ - C * s x)) x := by
      intro x
      by_cases hx : x ∈ A
      · simp only [Set.indicator_of_mem hx, real_inner_self_eq_norm_sq, norm_smul,
          Real.norm_of_nonneg (s_pos x).le]
        ring
      · simp [Set.indicator_of_notMem hx]
    have nn : ∀ x, 0 ≤ inner ℝ (K x) (A.indicator (K : E d → E d) x)
        - C * ‖s x • A.indicator (K : E d → E d) x‖ := by
      intro x
      rw [pt]
      refine Set.indicator_nonneg (fun y hy => ?_) x
      exact mul_nonneg (norm_nonneg _) (sub_nonneg.2 (le_of_lt hy))
    have z := (integral_eq_zero_iff_of_nonneg nn (i1.sub (hsg.norm.const_mul _))).1
      (le_antisymm b2 (integral_nonneg nn))
    filter_upwards [z] with x hx
    by_contra hcon
    have hxA : x ∈ A := not_le.1 hcon
    have hx2 := (pt x).symm.trans hx
    rw [Set.indicator_of_mem hxA] at hx2
    have h1 : C * s x < ‖K x‖ := hxA
    have h0 : 0 ≤ C * s x := mul_nonneg C.2 (s_pos x).le
    have : 0 < ‖K x‖ * (‖K x‖ - C * s x) := mul_pos (by linarith) (by linarith)
    simp only [Pi.zero_apply] at hx2
    linarith
  refine ⟨fun x => (s x)⁻¹ • K x, ?_, ?_⟩
  · refine memLp_top_of_bound
      ((s_cont.inv₀ fun x => (s_pos x).ne').aestronglyMeasurable.smul (Lp.aestronglyMeasurable K)) C ?_
    filter_upwards [hKb] with x hx
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (s_pos x).le, inv_mul_le_iff₀ (s_pos x)]
    linarith
  · intro φ hφ hφc v
    have hg : MemLp (fun x => (φ x * (s x)⁻¹) • v) 2 (volume : Measure (E d)) := by
      refine Continuous.memLp_of_hasCompactSupport ?_ ?_
      · exact (hφ.continuous.mul (s_cont.inv₀ fun x => (s_pos x).ne')).smul continuous_const
      · exact (hφc.mul_right).smul_right
    have a1 := (h4 _ (dphi_int hφ hφc v)).mono_left hU
    simp only [real_int] at a1
    have a2 := (hK hg.toLp).neg
    have e : ∀ L : Lp (E d) 2 (volume : Measure (E d)), inner ℝ L hg.toLp =
        ∫ x, inner ℝ ((s x)⁻¹ • L x) v * φ x := by
      intro L
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hg.coeFn_toLp] with x hx
      rw [hx, inner_smul_right, real_inner_smul_left]
      ring
    rw [← e K]
    refine tendsto_nhds_unique a1 (a2.congr' ?_)
    filter_upwards [hU ev_Ioc] with ε hε
    rw [hw ε hε φ hφ hφc v, e]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hk ε hε] with x hx
    rw [hx, inv_smul_smul₀ (s_pos x).ne']

end OMA.P_mo_419622_c2

open OMA.P_mo_419622_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_419622_c2.main := by
  intro d Φ DΦ Φ₀ hw h1 h2 h3 h4
  exact ⟨part1 hw h2 h4, fun DΦ₀ h5 h6 => part2 hw h1 h2 h3 h4 h5 h6⟩
