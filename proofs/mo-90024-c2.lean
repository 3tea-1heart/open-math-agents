import OMAStatements.S_mo_90024_c2

namespace OMA.P_mo_90024_c2

open Filter Topology

/-- The `k`th derivative at `0` of `x ^ k * g x` is `k! * g 0`. -/
lemma id_pow_mul (k : ℕ) (g : ℝ → ℝ) (hg : AnalyticAt ℝ g 0) :
    iteratedDeriv k (fun x => x ^ k * g x) 0 = k.factorial * g 0 := by
  rw [iteratedDeriv_fun_mul (by fun_prop) hg.contDiffAt, Finset.sum_range_succ,
    Finset.sum_eq_zero]
  · simp [iteratedDeriv_pow, Nat.descFactorial_self]
  · intro i hi
    have hi : i < k := Finset.mem_range.1 hi
    rw [iteratedDeriv_pow, zero_pow (by omega)]
    simp

/-- Bounded coefficients give an analytic power series on the open unit ball. -/
lemma analyticAt_series (t : ℕ → ℝ) (ht : ∀ k, |t k| ≤ 1) (y : ℝ) (hy : |y| < 1) :
    AnalyticAt ℝ (fun y => ∑' j, t j * y ^ j) y := by
  have hr : ((1 : NNReal) : ENNReal) ≤ (FormalMultilinearSeries.ofScalars ℝ t).radius := by
    apply FormalMultilinearSeries.le_radius_of_bound _ 1
    intro n
    rw [FormalMultilinearSeries.ofScalars_norm]
    simpa using ht n
  have h := (FormalMultilinearSeries.ofScalars ℝ t).hasFPowerSeriesOnBall
    (lt_of_lt_of_le (by simp) hr)
  have h2 := h.analyticAt_of_mem (y := y) (by
    refine Metric.eball_subset_eball hr ?_
    rw [Metric.mem_eball, edist_dist, ENNReal.ofReal_lt_coe_iff (by simp)]
    simpa using hy)
  refine h2.congr (Eventually.of_forall fun z => ?_)
  simp [FormalMultilinearSeries.sum, mul_comm]

lemma peel (t : ℕ → ℝ) (ht : ∀ k, |t k| ≤ 1) (y : ℝ) (hy : |y| < 1) (k : ℕ) :
    ∑' j, t j * y ^ j = ∑ j ∈ Finset.range k, t j * y ^ j
      + y ^ k * ∑' j, t (j + k) * y ^ j := by
  have hs : Summable fun j => t j * y ^ j := by
    refine Summable.of_norm_bounded (summable_geometric_of_lt_one (abs_nonneg y) hy) fun j => ?_
    rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (by positivity) (ht j)
  rw [← hs.sum_add_tsum_nat_add k, ← tsum_mul_left]
  congr 1
  exact tsum_congr fun j => by ring

/-- An entire function that is `1` at `0` and `0` at the other integers. -/
lemma exists_S : ∃ S : ℂ → ℂ, Differentiable ℂ S ∧ S 0 = 1 ∧ ∀ n : ℤ, n ≠ 0 → S n = 0 := by
  have hd : HasDerivAt (fun z : ℂ => Complex.sin (Real.pi * z)) (Real.pi : ℂ) 0 := by
    have h1 : HasDerivAt (fun z : ℂ => (Real.pi : ℂ) * z) (Real.pi : ℂ) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul (Real.pi : ℂ)
    simpa using h1.csin
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  refine ⟨fun z => dslope (fun z : ℂ => Complex.sin (Real.pi * z)) 0 z / Real.pi, ?_, ?_, ?_⟩
  · apply Differentiable.div_const
    rw [← differentiableOn_univ, Complex.differentiableOn_dslope univ_mem]
    fun_prop
  · simp only [dslope_same, hd.deriv]
    exact div_self hpi
  · intro n hn
    have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    simp only [dslope_of_ne _ hn', slope_def_field]
    rw [mul_comm, Complex.sin_int_mul_pi]
    simp

lemma real_analytic (F : ℂ → ℂ) (hF : Differentiable ℂ F) :
    AnalyticOnNhd ℝ (fun x : ℝ => (F x).re) Set.univ := by
  intro x _
  have h1 : AnalyticAt ℝ F (x : ℂ) := (hF.analyticAt _).restrictScalars
  have h2 : AnalyticAt ℝ (fun x : ℝ => (x : ℂ)) x := Complex.ofRealCLM.analyticAt x
  have h3 : AnalyticAt ℝ (fun x : ℝ => F x) x := AnalyticAt.fun_comp h1 h2
  exact AnalyticAt.fun_comp (Complex.reCLM.analyticAt _) h3

/-- Every real sequence is interpolated at `1, 2, 3, ...` by an entire function. -/
lemma interp (S : ℂ → ℂ) (hS : Differentiable ℂ S) (h0 : S 0 = 1)
    (hn : ∀ n : ℤ, n ≠ 0 → S n = 0) (c : ℕ → ℂ) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ ∀ n : ℕ, F ((n : ℂ) + 1) = c n := by
  have hB : ∀ n : ℕ, ∃ m : ℕ, ∀ z : ℂ, ‖z‖ ≤ ((n : ℝ) + 1) / 2 →
      ‖c n * (z / ((n : ℂ) + 1)) ^ m * S (z - ((n : ℂ) + 1))‖ ≤ (1 / 2) ^ n := by
    intro n
    obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) (((n : ℝ) + 1) / 2)).exists_bound_of_continuousOn
      (f := fun z => c n * S (z - ((n : ℂ) + 1)))
      (by have := hS.continuous; fun_prop)
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (by simp; positivity))
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < (1 / 2) ^ n / (B + 1) by positivity)
      (show (1 / 2 : ℝ) < 1 by norm_num)
    refine ⟨m, fun z hz => ?_⟩
    have h1 := hB z (by simpa using hz)
    have h2 : ‖z / ((n : ℂ) + 1)‖ ≤ 1 / 2 := by
      have : ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 := by
        exact_mod_cast Complex.norm_natCast (n + 1)
      rw [norm_div, this, div_le_iff₀ (by positivity)]
      linarith
    calc ‖c n * (z / ((n : ℂ) + 1)) ^ m * S (z - ((n : ℂ) + 1))‖
        = ‖z / ((n : ℂ) + 1)‖ ^ m * ‖c n * S (z - ((n : ℂ) + 1))‖ := by
          simp only [norm_mul, norm_pow]; ring
      _ ≤ (1 / 2) ^ m * B := by gcongr
      _ ≤ (1 / 2) ^ n / (B + 1) * (B + 1) := by gcongr; linarith
      _ = (1 / 2) ^ n := by field_simp
  choose m hm using hB
  set e : ℕ → ℂ → ℂ := fun n z => c n * (z / ((n : ℂ) + 1)) ^ m n * S (z - ((n : ℂ) + 1)) with he
  have hed : ∀ n, Differentiable ℂ (e n) := by
    intro n
    simp only [he]
    fun_prop
  have hgeo : Summable fun n : ℕ => ((1 : ℝ) / 2) ^ n :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have key : ∀ N : ℕ, ∀ z : ℂ, ‖z‖ < (N : ℝ) / 2 → ∀ i : ℕ, ‖e (i + N) z‖ ≤ (1 / 2) ^ (i + N) := by
    intro N z hz i
    apply hm
    push_cast
    have : (0 : ℝ) ≤ i := by positivity
    linarith
  refine ⟨fun z => ∑' n, e n z, ?_, ?_⟩
  · intro z
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * ‖z‖)
    have hU : Metric.ball (0 : ℂ) ((N : ℝ) / 2) ∈ 𝓝 z :=
      Metric.isOpen_ball.mem_nhds (by simp; linarith)
    have hg : Summable fun i : ℕ => ((1 : ℝ) / 2) ^ (i + N) :=
      (summable_nat_add_iff N).2 hgeo
    have h1 : DifferentiableOn ℂ (fun z => ∑' i, e (i + N) z) (Metric.ball (0 : ℂ) ((N : ℝ) / 2)) :=
      Complex.differentiableOn_tsum_of_summable_norm hg (fun i => (hed _).differentiableOn)
        Metric.isOpen_ball (fun i w hw => key N w (by simpa using hw) i)
    have h2 : DifferentiableAt ℂ (fun z => ∑ i ∈ Finset.range N, e i z + ∑' i, e (i + N) z) z :=
      (DifferentiableAt.fun_sum fun i _ => (hed i) z).add (h1.differentiableAt hU)
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [hU] with w hw
    have hs : Summable fun i => e (i + N) w :=
      Summable.of_norm_bounded hg (key N w (by simpa using hw))
    exact (((summable_nat_add_iff N).1 hs).sum_add_tsum_nat_add N).symm
  · intro n
    have hne : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    show ∑' i, e i ((n : ℂ) + 1) = c n
    rw [tsum_eq_single n]
    · simp [he, h0, div_self hne]
    · intro i hi
      have := hn ((n : ℤ) - i) (by omega)
      have h2 : (n : ℂ) + 1 - ((i : ℂ) + 1) = (((n : ℤ) - i : ℤ) : ℂ) := by push_cast; ring
      simp only [he]
      rw [h2, this, mul_zero]

/-- Adding a series in `x / (1 + x ^ 2)` with a factor `s` makes the Taylor coefficients integers. -/
lemma adjust (f s : ℝ → ℝ) (hf : AnalyticOnNhd ℝ f Set.univ) (hs : AnalyticOnNhd ℝ s Set.univ)
    (hs0 : s 0 = 1) :
    ∃ T : ℝ → ℝ, AnalyticOnNhd ℝ T Set.univ ∧
      ∀ k : ℕ, ∃ a : ℤ, iteratedDeriv k (fun x => f x + s x * T x) 0 / (k.factorial : ℝ) = a := by
  set u : ℝ → ℝ := fun x => x / (1 + x ^ 2) with hu
  have hua : ∀ x, AnalyticAt ℝ u x := fun x => by
    simp only [hu]
    exact AnalyticAt.div (by fun_prop) (by fun_prop) (by positivity)
  have hu1 : ∀ x, |u x| < 1 := fun x => by
    simp only [hu]
    rw [abs_div, abs_of_pos (show (0 : ℝ) < 1 + x ^ 2 by positivity), div_lt_one (by positivity)]
    nlinarith [sq_abs x, sq_nonneg (|x| - 1), abs_nonneg x]
  let co : ℕ → (ℝ → ℝ) → ℝ := fun k g => iteratedDeriv k g 0 / (k.factorial : ℝ)
  let A : (k : ℕ) → ((j : ℕ) → j < k → ℝ) → ℝ := fun k r =>
    co k f + ∑ j : Fin k, r j j.2 * co k (fun x => s x * u x ^ (j : ℕ))
  let t : ℕ → ℝ := fun k => Nat.strongRec (motive := fun _ => ℝ) (fun k r => ⌈A k r⌉ - A k r) k
  have htk : ∀ k, t k = ⌈A k fun j _ => t j⌉ - A k fun j _ => t j := fun k =>
    Nat.strongRec_eq (motive := fun _ => ℝ) (fun k r => (⌈A k r⌉ : ℝ) - A k r) k
  have ht : ∀ k, |t k| ≤ 1 := by
    intro k
    rw [htk, abs_le]
    constructor
    · linarith [Int.le_ceil (A k fun j _ => t j)]
    · linarith [Int.ceil_lt_add_one (A k fun j _ => t j)]
  have hTa : ∀ t : ℕ → ℝ, (∀ k, |t k| ≤ 1) → ∀ x, AnalyticAt ℝ (fun x => ∑' j, t j * u x ^ j) x :=
    fun t ht x => AnalyticAt.fun_comp (g := fun y => ∑' j, t j * y ^ j)
      (analyticAt_series t ht (u x) (hu1 x)) (hua x)
  refine ⟨fun x => ∑' j, t j * u x ^ j, fun x _ => hTa t ht x, fun k => ⟨⌈A k fun j _ => t j⌉, ?_⟩⟩
  have hf0 := hf 0 trivial
  have hs00 := hs 0 trivial
  have hu0 := hua 0
  set R : ℝ → ℝ := fun x => ∑' j, t (j + (k + 1)) * u x ^ j with hR
  have hRa : AnalyticAt ℝ R 0 := hTa (fun j => t (j + (k + 1))) (fun j => ht _) 0
  have hv : AnalyticAt ℝ (fun x : ℝ => (1 + x ^ 2)⁻¹) 0 :=
    AnalyticAt.inv (by fun_prop) (by norm_num)
  have hdec : (fun x => f x + s x * ∑' j, t j * u x ^ j) = fun x =>
      (f x + ∑ j ∈ Finset.range k, t j * (s x * u x ^ j)) +
        x ^ k * (s x * ((1 + x ^ 2)⁻¹) ^ k * (t k + u x * R x)) := by
    funext x
    rw [peel t ht (u x) (hu1 x) (k + 1), Finset.sum_range_succ, mul_add, mul_add, Finset.mul_sum]
    have h1 : ∀ j, s x * (t j * u x ^ j) = t j * (s x * u x ^ j) := fun j => by ring
    simp only [h1]
    have h2 : u x ^ k = x ^ k * ((1 + x ^ 2)⁻¹) ^ k := by
      rw [← mul_pow]; rfl
    rw [pow_succ, h2]
    ring
  have hterm : ∀ j, AnalyticAt ℝ (fun x => s x * u x ^ j) 0 := fun j => hs00.mul (hu0.pow j)
  have hterm' : ∀ j, AnalyticAt ℝ (fun x => t j * (s x * u x ^ j)) 0 := fun j =>
    analyticAt_const.mul (hterm j)
  have hlast : AnalyticAt ℝ (fun x => s x * ((1 + x ^ 2)⁻¹) ^ k * (t k + u x * R x)) 0 :=
    (hs00.mul (hv.pow k)).mul (analyticAt_const.add (hu0.mul hRa))
  have hsum : AnalyticAt ℝ (fun x => ∑ j ∈ Finset.range k, t j * (s x * u x ^ j)) 0 :=
    Finset.analyticAt_fun_sum _ fun j _ => hterm' j
  have hfs : AnalyticAt ℝ (fun x => f x + ∑ j ∈ Finset.range k, t j * (s x * u x ^ j)) 0 :=
    hf0.add hsum
  have hpl : AnalyticAt ℝ
      (fun x => x ^ k * (s x * ((1 + x ^ 2)⁻¹) ^ k * (t k + u x * R x))) 0 :=
    (show AnalyticAt ℝ (fun x : ℝ => x ^ k) 0 by fun_prop).mul hlast
  rw [hdec, iteratedDeriv_fun_add hfs.contDiffAt hpl.contDiffAt,
    id_pow_mul k _ hlast, iteratedDeriv_fun_add hf0.contDiffAt hsum.contDiffAt,
    iteratedDeriv_fun_sum fun j _ => (hterm' j).contDiffAt]
  have hk : (k.factorial : ℝ) ≠ 0 := by positivity
  have hval : s 0 * ((1 + (0 : ℝ) ^ 2)⁻¹) ^ k * (t k + u 0 * R 0) = t k := by
    simp [hs0, hu]
  have hAk : A k (fun j _ => t j) =
      (iteratedDeriv k f 0 + ∑ j ∈ Finset.range k,
        iteratedDeriv k (fun x => t j * (s x * u x ^ j)) 0) / k.factorial := by
    simp only [A, co]
    rw [Fin.sum_univ_eq_sum_range
      (fun j => t j * (iteratedDeriv k (fun x => s x * u x ^ j) 0 / (k.factorial : ℝ))) k, add_div,
      Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [iteratedDeriv_const_mul_field, mul_div_assoc]
  rw [hval, add_div, ← hAk, mul_div_cancel_left₀ _ hk, htk k]
  ring

end OMA.P_mo_90024_c2

open OMA.P_mo_90024_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_90024_c2.main := by
  obtain ⟨S, hS, h0, hn⟩ := exists_S
  obtain ⟨F, hF, hFn⟩ := interp S hS h0 hn fun n => (Nat.nth Nat.Prime n : ℂ)
  have hfa := real_analytic F hF
  have hsa := real_analytic S hS
  obtain ⟨T, hT, hTk⟩ := adjust _ _ hfa hsa (by simp [h0])
  refine ⟨_, fun x hx => (hfa x hx).add ((hsa x hx).mul (hT x hx)), hTk, fun n => ?_⟩
  have h1 := hn ((n : ℤ) + 1) (by omega)
  push_cast at h1
  have h2 := hFn n
  simp [h1, h2]
