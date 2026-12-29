import OMAStatements.S_mo_255273_c2
open OMA.S_mo_255273_c2 MeasureTheory
namespace OMA.P_mo_255273_c2

lemma nodes_card : nodes.card = 24 := by
  unfold nodes; decide +kernel

lemma sum_neg (F : (Fin 3 → ℤ) → ℝ) : ∑ a ∈ nodes, F (-a) = ∑ a ∈ nodes, F a := by
  refine Finset.sum_bij' (fun a _ => -a) (fun a _ => -a) ?_ ?_ ?_ ?_ ?_ <;>
    simp [nodes, Fintype.mem_piFinset] <;> grind

lemma point_neg (a : Fin 3 → ℤ) : point (-a) = - point a := by
  ext i; simp [point, neg_div]

lemma point_norm {a : Fin 3 → ℤ} (h : a ∈ nodes) : ‖point a‖ = 1 := by
  have h2 : (a 0 : ℝ) ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 5 := by
    simp only [nodes, Finset.mem_filter] at h; exact_mod_cast h.2
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
  simp [point, Fin.sum_univ_three, div_pow]
  linarith

lemma node_zero {a : Fin 3 → ℤ} (h : a ∈ nodes) : a 0 * a 1 * a 2 = 0 := by
  revert a; unfold nodes; decide +kernel

lemma mass : (volume : Measure E).toSphere.real Set.univ = 4 * Real.pi := by
  rw [Measure.toSphere_real_apply_univ, Measure.real, EuclideanSpace.volume_ball_fin_three]
  have h : (0 : ℝ) ≤ Real.pi * (4 / 3) := by positivity
  simp [ENNReal.toReal_ofReal, h]; ring_nf
  rw [ENNReal.toReal_ofReal (by positivity)]; ring

lemma map_neg : ((volume : Measure E).toSphere).map (fun x => -x) = (volume : Measure E).toSphere := by
  ext s hs
  have hm : Measurable (fun x : Metric.sphere (0 : E) 1 => -x) := continuous_neg.measurable
  rw [Measure.map_apply hm hs, Measure.toSphere_apply' _ (hm hs), Measure.toSphere_apply' _ hs]
  congr 1
  rw [← Measure.measure_neg (volume : Measure E)]
  congr 1
  ext z
  simp only [Set.mem_neg, Set.mem_smul, Set.mem_image, Set.mem_preimage]
  constructor
  · rintro ⟨r, hr, _, ⟨x, hx, rfl⟩, h⟩
    exact ⟨r, hr, _, ⟨-x, hx, rfl⟩, by simpa [neg_eq_iff_eq_neg] using h⟩
  · rintro ⟨r, hr, _, ⟨x, hx, rfl⟩, h⟩
    exact ⟨r, hr, _, ⟨-x, by simpa using hx, rfl⟩, by simp [h]⟩

lemma int_neg (f : E → ℝ) (hf : Continuous f) :
    (∫ x : Metric.sphere (0 : E) 1, f (-x) ∂(volume : Measure E).toSphere)
      = ∫ x : Metric.sphere (0 : E) 1, f x ∂(volume : Measure E).toSphere := by
  have hm : Measurable (fun x : Metric.sphere (0 : E) 1 => -x) := continuous_neg.measurable
  have hs : AEStronglyMeasurable (fun x : Metric.sphere (0 : E) 1 => f x)
      ((volume : Measure E).toSphere.map (fun x => -x)) :=
    (hf.comp continuous_subtype_val).aestronglyMeasurable
  have h := integral_map hm.aemeasurable hs
  rw [map_neg] at h
  rw [h]
  rfl

lemma hess_eq (f : E → ℝ) (x : E) (i j : Fin 3) : hessian f x i j =
    fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  simp [hessian, iteratedFDeriv_two_apply]

lemma entry_le {f : E → ℝ} (hf : ContDiff ℝ 2 f) {x : E} (hx : ‖x‖ = 1) (i j : Fin 3) :
    |hessian f x i j| ≤ sphereTerm f := by
  have hc : Continuous (fderiv ℝ (fderiv ℝ f)) :=
    (hf.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)
  have hb : BddAbove (Set.range fun q : Metric.sphere (0 : E) 1 × Fin 3 × Fin 3 =>
      |hessian f q.1 q.2.1 q.2.2|) := by
    apply IsCompact.bddAbove
    apply isCompact_range
    simp only [hess_eq]
    fun_prop
  exact le_ciSup hb (⟨⟨x, by simpa using hx⟩, i, j⟩ : Metric.sphere (0 : E) 1 × Fin 3 × Fin 3)

lemma sphereTerm_nonneg (f : E → ℝ) : 0 ≤ sphereTerm f := Real.iSup_nonneg fun _ => abs_nonneg _

lemma coord_le {u : E} (hu : ‖u‖ = 1) (i : Fin 3) : |u i| ≤ 1 := by
  simpa [hu] using PiLp.norm_apply_le u i

lemma expand (u : E) : u = ∑ i, u i • EuclideanSpace.single i (1 : ℝ) := by
  ext j; simp [Finset.sum_apply, Pi.single_apply]

lemma op_le {f : E → ℝ} (hf : ContDiff ℝ 2 f) {x u v : E} (hx : ‖x‖ = 1) (hu : ‖u‖ = 1)
    (hv : ‖v‖ = 1) : |fderiv ℝ (fderiv ℝ f) x u v| ≤ 9 * sphereTerm f := by
  have : fderiv ℝ (fderiv ℝ f) x u v = ∑ i, ∑ j, u i * v j * hessian f x i j := by
    conv_lhs => rw [expand u, expand v]
    simp only [hess_eq, map_sum, map_smul, _root_.sum_apply,
      _root_.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [this]
  calc _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, sphereTerm f := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_))
        rw [abs_mul, abs_mul]
        have h1 := coord_le hu i
        have h2 := coord_le hv j
        have h3 := entry_le hf hx i j
        calc _ ≤ 1 * 1 * sphereTerm f := by gcongr
          _ = _ := by ring
    _ = _ := by simp; ring

/-- great circle -/
noncomputable def gc (x w : E) (t : ℝ) : E := Real.cos t • x + Real.sin t • w

lemma gc_norm {x w : E} (hx : ‖x‖ = 1) (hw : ‖w‖ = 1) (h : inner ℝ x w = 0) (t : ℝ) :
    ‖gc x w t‖ = 1 := by
  have : ‖gc x w t‖ ^ 2 = 1 := by
    unfold gc
    rw [norm_add_sq_real]
    simp [norm_smul, hx, hw, inner_smul_left, inner_smul_right, h]
  nlinarith [norm_nonneg (gc x w t)]

lemma gc_deriv (x w : E) (t : ℝ) : HasDerivAt (gc x w) (gc x w (t + Real.pi / 2)) t := by
  have := ((Real.hasDerivAt_cos t).smul_const x).add ((Real.hasDerivAt_sin t).smul_const w)
  have h : gc x w (t + Real.pi / 2) = -Real.sin t • x + Real.cos t • w := by
    simp [gc, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  rw [h]
  exact this

lemma gc_pi (x w : E) (t : ℝ) : gc x w (t + Real.pi) = - gc x w t := by
  simp [gc]; abel

lemma lem1 {f : E → ℝ} (hf : ContDiff ℝ 2 f) {x w v : E} (hx : ‖x‖ = 1) (hw : ‖w‖ = 1)
    (h : inner ℝ x w = 0) (hv : ‖v‖ = 1) (t : ℝ) :
    |fderiv ℝ f (gc x w t) v - fderiv ℝ f (- gc x w t) v| ≤ 9 * sphereTerm f * Real.pi := by
  have hd : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have key := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ)
    (f := fun s => fderiv ℝ f (gc x w s) v)
    (f' := fun s => fderiv ℝ (fderiv ℝ f) (gc x w s) (gc x w (s + Real.pi / 2)) v)
    (C := 9 * sphereTerm f) (x := t + Real.pi) (y := t)
    (fun s _ => by
      have h1 := (hd (gc x w s)).hasFDerivAt.comp_hasDerivAt s (gc_deriv x w s)
      exact (h1.clm_apply (hasDerivAt_const s v)).hasDerivWithinAt.congr_deriv (by simp))
    (fun s _ => op_le hf (gc_norm hx hw h _) (gc_norm hx hw h _) hv)
    (Set.mem_univ _) (Set.mem_univ _)
  simpa [gc_pi, abs_of_pos Real.pi_pos] using key

lemma lem2 {f : E → ℝ} (hf : ContDiff ℝ 2 f) {x w : E} (hx : ‖x‖ = 1) (hw : ‖w‖ = 1)
    (h : inner ℝ x w = 0) (t : ℝ) (ht : |t| ≤ Real.pi) :
    |(f (gc x w t) + f (- gc x w t)) - (f x + f (-x))| ≤ 9 * sphereTerm f * Real.pi * Real.pi := by
  have hd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have key := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ)
    (f := fun s => f (gc x w s) + f (- gc x w s))
    (f' := fun s => fderiv ℝ f (gc x w s) (gc x w (s + Real.pi / 2))
      - fderiv ℝ f (- gc x w s) (gc x w (s + Real.pi / 2)))
    (C := 9 * sphereTerm f * Real.pi) (x := 0) (y := t)
    (fun s _ => by
      have h1 := (hd (gc x w s)).hasFDerivAt.comp_hasDerivAt s (gc_deriv x w s)
      have h2 := (hd (- gc x w s)).hasFDerivAt.comp_hasDerivAt s (gc_deriv x w s).neg
      exact ((h1.add h2).congr_deriv (by simp [sub_eq_add_neg])).hasDerivWithinAt)
    (fun s _ => lem1 hf hx hw h (gc_norm hx hw h _) s)
    (Set.mem_univ _) (Set.mem_univ _)
  have h0 : gc x w 0 = x := by simp [gc]
  simp only [h0, Real.norm_eq_abs, sub_zero] at key
  refine key.trans ?_
  have := sphereTerm_nonneg f
  have := Real.pi_pos
  gcongr

lemma lem3 {f : E → ℝ} (hf : ContDiff ℝ 2 f) {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    |(f y + f (- y)) - (f x + f (-x))| ≤ 9 * sphereTerm f * Real.pi * Real.pi := by
  have hT : 0 ≤ 9 * sphereTerm f * Real.pi * Real.pi := by
    have := sphereTerm_nonneg f
    have := Real.pi_pos
    positivity
  set a : ℝ := inner ℝ x y with ha
  set z : E := y - a • x with hz
  have hxz : inner ℝ x z = 0 := by simp [hz, inner_sub_right, inner_smul_right, hx, ← ha]
  have hyz : y = a • x + z := by simp [hz]
  have hn : a ^ 2 + ‖z‖ ^ 2 = 1 := by
    have : ‖y‖ ^ 2 = a ^ 2 + ‖z‖ ^ 2 := by
      conv_lhs => rw [hyz, norm_add_sq_real]
      simp [norm_smul, hx, inner_smul_left, hxz]
    rw [← this, hy]; norm_num
  by_cases h0 : z = 0
  · have : a = 1 ∨ a = -1 := by
      rw [h0] at hn; simpa using hn
    rcases this with h1 | h1 <;> rw [hyz, h0, h1] <;> simp [add_comm, hT]
  · have hz0 : ‖z‖ ≠ 0 := by simpa using h0
    have hw : ‖(‖z‖⁻¹ • z)‖ = 1 := by simp [norm_smul, hz0]
    have hxw : inner ℝ x (‖z‖⁻¹ • z) = 0 := by simp [inner_smul_right, hxz]
    have h1 : ‖(⟨a, ‖z‖⟩ : ℂ)‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_mk, Real.sqrt_eq_one]; linarith
    have h2 : (⟨a, ‖z‖⟩ : ℂ) ≠ 0 := by intro h; simp [h] at h1
    have := lem2 hf hx hw hxw (Complex.arg ⟨a, ‖z‖⟩) (Complex.abs_arg_le_pi _)
    have h3 : gc x (‖z‖⁻¹ • z) (Complex.arg ⟨a, ‖z‖⟩) = y := by
      rw [gc, Complex.cos_arg h2, Complex.sin_arg, h1]
      simp [smul_smul, hz0, ← hyz]
    rwa [h3] at this

lemma estimate {f : E → ℝ} (hf : ContDiff ℝ 2 f) :
    schemeError f ≤ (36 * Real.pi ^ 3) * sphereTerm f := by
  set K := 9 * sphereTerm f * Real.pi * Real.pi with hK
  have hpi := Real.pi_pos
  obtain ⟨x0, hx0⟩ : ∃ x : E, ‖x‖ = 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  set h : E → ℝ := fun x => f x + f (-x) - (f x0 + f (-x0)) with hh
  have hfc := hf.continuous
  have hint : ∀ g : E → ℝ, Continuous g → Integrable
      (fun x : Metric.sphere (0 : E) 1 => g x) (volume : Measure E).toSphere := fun g hg =>
    (hg.comp continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have e1 : (∫ x : Metric.sphere (0 : E) 1, h x ∂(volume : Measure E).toSphere)
      = 2 * (∫ x : Metric.sphere (0 : E) 1, f x ∂(volume : Measure E).toSphere)
        - 4 * Real.pi * (f x0 + f (-x0)) := by
    have i2 := hint (fun x => f (-x)) (by fun_prop)
    have i1 := hint f hfc
    simp only [hh]
    have s1 := integral_sub (i1.add i2)
      (integrable_const (f x0 + f (-x0)) (μ := (volume : Measure E).toSphere))
    simp only [Pi.add_apply] at s1
    rw [s1, integral_add i1 i2, int_neg f hfc, integral_const, mass, smul_eq_mul]
    ring
  have e2 : ∑ a ∈ nodes, h (point a) = 2 * ∑ a ∈ nodes, f (point a) - 24 * (f x0 + f (-x0)) := by
    have := sum_neg fun a => f (point a)
    simp only [point_neg] at this
    simp only [hh]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, this, Finset.sum_const, nodes_card]
    simp; ring
  have b1 : |∫ x : Metric.sphere (0 : E) 1, h x ∂(volume : Measure E).toSphere|
      ≤ K * (4 * Real.pi) := by
    rw [← mass]
    have hb : ∀ x : Metric.sphere (0 : E) 1, ‖h x‖ ≤ K := fun x =>
      lem3 hf hx0 (mem_sphere_zero_iff_norm.mp x.2)
    exact norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall hb)
  have b2 : |∑ a ∈ nodes, h (point a)| ≤ 24 * K := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun a ha => lem3 hf hx0 (point_norm ha)).trans ?_)
    simp [nodes_card, hK]
  have e3 : (∫ x : Metric.sphere (0 : E) 1, f x ∂(volume : Measure E).toSphere)
      - 4 * Real.pi / 24 * ∑ a ∈ nodes, f (point a)
      = ((∫ x : Metric.sphere (0 : E) 1, h x ∂(volume : Measure E).toSphere)
        - 4 * Real.pi / 24 * ∑ a ∈ nodes, h (point a)) / 2 := by
    rw [e1, e2]; ring
  rw [schemeError, e3]
  have b3 : |4 * Real.pi / 24 * ∑ a ∈ nodes, h (point a)| ≤ K * (4 * Real.pi) := by
    rw [abs_mul, abs_of_pos (by positivity)]
    calc _ ≤ 4 * Real.pi / 24 * (24 * K) := by gcongr
      _ = _ := by ring
  have b4 : 36 * Real.pi ^ 3 * sphereTerm f = K * (4 * Real.pi) := by rw [hK]; ring
  rw [b4]
  rw [abs_le] at *
  constructor <;> linarith [b1.1, b1.2, b3.1, b3.2]

/-- the test polynomial `(x y z)²` -/
noncomputable def q : MvPolynomial (Fin 3) ℝ :=
  (MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2) ^ 2

lemma q_eval : (fun x : E => MvPolynomial.eval x.ofLp q) = fun x : E => (x 0 * x 1 * x 2) ^ 2 := by
  ext x; simp [q]

lemma q_cont : ContDiff ℝ 2 (fun x : E => (x 0 * x 1 * x 2) ^ 2) := by fun_prop

lemma q_err : 0 < schemeError (fun x : E => (x 0 * x 1 * x 2) ^ 2) := by
  have hs : ∑ a ∈ nodes, (point a 0 * point a 1 * point a 2) ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun a ha => ?_
    have : (a 0 : ℝ) * a 1 * a 2 = 0 := by exact_mod_cast node_zero ha
    have h2 : point a 0 * point a 1 * point a 2 = (a 0 : ℝ) * a 1 * a 2 / √5 ^ 3 := by
      simp only [point]; ring
    rw [h2, this]; simp
  rw [schemeError, hs, mul_zero, sub_zero, abs_pos]
  apply ne_of_gt
  have hc : Continuous fun x : Metric.sphere (0 : E) 1 => (x.1 0 * x.1 1 * x.1 2) ^ 2 := by fun_prop
  let y : Metric.sphere (0 : E) 1 := ⟨WithLp.toLp 2 fun _ => 1 / √3, by
    simp [EuclideanSpace.norm_eq]⟩
  refine hc.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (HasCompactSupport.of_compactSpace _) (fun x => sq_nonneg _) (x := y) ?_
  simp [y]

lemma q_hess (i j : Fin 3) : hessian (fun x : E => (x 0 * x 1 * x 2) ^ 2) 0 i j = 0 := by
  have hc : ∀ k : Fin 3, HasFDerivAt (fun x : E => x k) (EuclideanSpace.proj k : E →L[ℝ] ℝ) 0 :=
    fun k => (EuclideanSpace.proj k : E →L[ℝ] ℝ).hasFDerivAt
  have hg : ContDiff ℝ 2 (fun x : E => x 0 * x 1 * x 2) := by fun_prop
  have hd : Differentiable ℝ (fun x : E => x 0 * x 1 * x 2) := hg.differentiable (by norm_num)
  have hg0 : HasFDerivAt (fun x : E => x 0 * x 1 * x 2) (0 : E →L[ℝ] ℝ) 0 := by
    have := ((hc 0).mul (hc 1)).mul (hc 2)
    exact this.congr_fderiv (by ext v; simp)
  have hd2 : DifferentiableAt ℝ (fderiv ℝ (fun x : E => x 0 * x 1 * x 2)) 0 :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) 0
  have h1 : fderiv ℝ (fun x : E => (x 0 * x 1 * x 2) ^ 2) =
      fun x => (2 * (x 0 * x 1 * x 2)) • fderiv ℝ (fun x : E => x 0 * x 1 * x 2) x := by
    ext x v
    rw [((hd x).hasFDerivAt.pow 2).fderiv]
    simp
  have h2 : HasFDerivAt (fun x : E => (2 * (x 0 * x 1 * x 2)) •
      fderiv ℝ (fun x : E => x 0 * x 1 * x 2) x) (0 : E →L[ℝ] E →L[ℝ] ℝ) 0 := by
    have := (hg0.const_mul 2).smul hd2.hasFDerivAt
    exact this.congr_fderiv (by ext u v; simp [hg0.fderiv])
  rw [hess_eq, h1, h2.fderiv]
  simp

end OMA.P_mo_255273_c2
open OMA.P_mo_255273_c2

theorem OMA.solution : type_of% @OMA.S_mo_255273_c2.main := by
  constructor
  · rintro ⟨C, hC⟩
    have h1 := hC q
    rw [q_eval] at h1
    have h2 : originTerm (fun x : E => (x 0 * x 1 * x 2) ^ 2) = 0 := by
      simp [originTerm, q_hess]
    rw [h2, mul_zero] at h1
    exact absurd q_err (not_lt.mpr h1)
  · set A : Set ℝ := {C : ℝ | ∀ f : E → ℝ, ContDiff ℝ 2 f → schemeError f ≤ C * sphereTerm f} with hA
    have hpos : ∀ C ∈ A, 0 < C := fun C hC => by
      have h1 := hC _ q_cont
      have h2 := q_err
      have h3 := sphereTerm_nonneg (fun x : E => (x 0 * x 1 * x 2) ^ 2)
      by_contra h
      nlinarith
    have hne : A.Nonempty := ⟨_, fun f hf => estimate hf⟩
    have hbd : BddBelow A := ⟨0, fun C hC => (hpos C hC).le⟩
    have hcl : IsClosed A := by
      simp only [hA, Set.ofPred_forall]
      exact isClosed_iInter fun f => isClosed_iInter fun _ =>
        isClosed_le continuous_const (by fun_prop)
    have hm := hcl.csInf_mem hne hbd
    exact ⟨sInf A, hpos _ hm, hm, fun C hC => csInf_le hbd hC⟩
