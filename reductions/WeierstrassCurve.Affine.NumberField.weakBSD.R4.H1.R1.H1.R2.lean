import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H1_R1

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R4.H1.R1.H1.R2 of step WeierstrassCurve.Affine.NumberField.weakBSD.R4.H1.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H1_R1_H1_R2

/-
The arithmetic input is an upper bound for the absolute mass of an initial
segment. The independent cancellation input is a bound on a finite
exponential sum at one cusp. Both involve only rational curves.

For context, Breuil, Conrad, Diamond and Taylor proved modularity over ℚ
(https://math.stanford.edu/~conrad/papers/tswfinal.pdf). The argument here
does not assume an L-function for a modular form or a functional equation.
For the first estimate, absolute convergence at each real r > 3/2 would
suffice by weighting with n^r. See @eilamc14, PR 115862, for an independent
proof of rational absolute convergence.

We bound the omitted terms for every m by (m+4)! times y^m times the
absolute sum at 2. The Mellin integral thus gives an entire continuation.
Transport of the coefficients uses the imported R4 theorem of @dongbei-vb,
building on @Deathtr0yer.
-/

open Filter Asymptotics MeasureTheory
open scoped Topology

/-- Unsigned mass of coefficients in a finite interval. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (r : ℝ), 3/2 < r →
    (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, ‖(E.LFunction k : ℂ)‖) =O[atTop]
      fun n ↦ (n:ℝ)^r

/-- Rapid cancellation in finite exponentially weighted sums at the origin. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (m : ℕ),
    (fun y : ℝ ↦ ∑ n ∈ Finset.range ⌈1 / y^2⌉₊,
      (E.LFunction n : ℂ) * (Real.exp (-n*y) : ℂ)) =O[𝓝[>] 0] fun y ↦ y^m

lemma exp_pow (x : ℝ) (hx : 0 ≤ x) (m : ℕ) :
    x^m * Real.exp (-x) ≤ m.factorial := by
  rw [Real.exp_neg,←div_eq_mul_inv,div_le_iff₀ (Real.exp_pos x)]
  rw [mul_comm]
  exact (div_le_iff₀ (by positivity : 0 < (m.factorial:ℝ))).mp
    (Real.pow_div_factorial_le_exp x hx m)

lemma kernel (x y : ℝ) (hx : 0 ≤ x) (hy : 0 < y) :
    x^2 * Real.exp (-x*y) ≤ 2/y^2 := by
  rw [le_div_iff₀ (by positivity)]
  have h := exp_pow (x*y) (by positivity) 2
  norm_num [Nat.factorial,neg_mul] at h
  rw [neg_mul]
  linarith

lemma far (x y : ℝ) (hx : 1 ≤ x) (hy : 1 ≤ y) :
    x^2 * Real.exp (-x*y) ≤ 8*Real.exp (-(1/2)*y) := by
  have h : -x*y ≤ -x*(1/2)+(-(1/2))*y := by nlinarith
  have hz : x^2 * Real.exp (-x*(1/2)) ≤ 8 := by
    convert kernel x (1/2) (by linarith) (by norm_num) using 1
    norm_num
  calc
    _ ≤ x^2 * Real.exp (-x*(1/2)+(-(1/2))*y) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h) (sq_nonneg _)
    _ ≤ _ := by rw [Real.exp_add,←mul_assoc];gcongr

/-- Above the cutoff x ≥ y⁻², absorb every power of y⁻¹ into the exponential. -/
lemma small_tail (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (h : 1 ≤ x*y^2) (m : ℕ) :
    x^2 * Real.exp (-x*y) ≤ ((m+4).factorial:ℝ)*y^m := by
  have hle : x ≤ (x*y)^2 := by
    calc
      x = x*1 := by ring
      _ ≤ x*(x*y^2) := by gcongr
      _ = _ := by ring
  have hpow : 1 ≤ (x*y^2)^m := one_le_pow₀ h
  calc
    _ ≤ ((x*y)^2)^2 * Real.exp (-x*y) * (x*y^2)^m := by
      apply le_trans _ (le_mul_of_one_le_right (by positivity) hpow)
      gcongr
    _ = ((x*y)^(m+4) * Real.exp (-(x*y))) * y^m := by
      rw [pow_add,show x*y^2=x*y*y by ring,mul_pow (x*y) y m,neg_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (exp_pow _ (by positivity) _) (by positivity)

lemma weight (a : ℕ → ℂ) (a0 : a 0 = 0) (n : ℕ) (y B : ℝ)
    (h : (n:ℝ)^2 * Real.exp (-n*y) ≤ B) :
    ‖a n * (Real.exp (-n*y) : ℂ)‖ ≤ ‖LSeries.term a 2 n‖ * B := by
  by_cases hn : n=0
  · simp [hn,a0]
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
    LSeries.norm_term_eq,if_neg hn]
  norm_num [Real.rpow_two]
  have hn' : 0 < (n:ℝ) := by positivity
  field_simp
  rw [mul_assoc]
  rw [neg_mul] at h
  exact mul_le_mul_of_nonneg_left h (norm_nonneg _)

lemma heat_sum (a : ℕ → ℂ) (a0 : a 0 = 0) (h : LSeriesSummable a 2)
    {y : ℝ} (hy : 0 < y) :
    Summable fun n ↦ a n * (Real.exp (-n*y) : ℂ) :=
  Summable.of_norm_bounded (h.norm.mul_right (2/y^2)) fun n ↦
    weight a a0 n y _ (kernel _ y (by positivity) hy)

/-- Local uniform majorant on a positive ray. -/
lemma heat_cont (a : ℕ → ℂ) (a0 : a 0 = 0) (h : LSeriesSummable a 2) :
    ContinuousOn (fun y : ℝ ↦ ∑' n, a n * (Real.exp (-n*y) : ℂ)) (Set.Ioi 0) := by
  intro y (hy : 0 < y)
  have hh : 0 < y/2 := by linarith
  have hc : ContinuousOn (fun z : ℝ ↦ ∑' n, a n * (Real.exp (-n*z) : ℂ)) (Set.Ioi (y/2)) := by
    apply continuousOn_tsum (fun i ↦ by fun_prop) (h.norm.mul_right (2/(y/2)^2))
    intro n t (ht : y/2 < t)
    apply weight a a0
    exact (kernel _ t (by positivity) (hh.trans ht)).trans (by gcongr)
  exact (hc.continuousAt (isOpen_Ioi.mem_nhds (by exact show y/2 < y by linarith))).continuousWithinAt

lemma heat_inf (a : ℕ → ℂ) (a0 : a 0 = 0) (h : LSeriesSummable a 2) :
    (fun y : ℝ ↦ ∑' n, a n * (Real.exp (-n*y) : ℂ)) =O[atTop]
      (fun y ↦ Real.exp (-(1/2)*y)) := by
  apply IsBigO.of_bound ((∑' n, ‖LSeries.term a 2 n‖)*8)
  filter_upwards [eventually_ge_atTop (1:ℝ)] with y hy
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),mul_assoc,←tsum_mul_right]
  have sm := (heat_sum a a0 h (by linarith : 0 < y)).norm
  apply (norm_tsum_le_tsum_norm sm).trans
  apply sm.tsum_le_tsum _ (h.norm.mul_right (8*Real.exp (-(1/2)*y)))
  intro n
  by_cases hn : n=0
  · simp [hn,a0]
  exact weight a a0 n y _ (far _ _ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn) hy)

/-- The absolute series at 2 pays for the entire tail. -/
lemma truncation (a : ℕ → ℂ) (a0 : a 0 = 0) (h : LSeriesSummable a 2)
    (m N : ℕ) {y : ℝ} (hy : 0 < y) (hN : 1 ≤ (N:ℝ)*y^2) :
    ‖(∑' n, a n * (Real.exp (-n*y) : ℂ)) -
      ∑ n ∈ Finset.range N, a n * (Real.exp (-n*y) : ℂ)‖ ≤
      (∑' n, ‖LSeries.term a 2 n‖) * ((m+4).factorial * y^m) := by
  have sm := heat_sum a a0 h hy
  rw [← sm.sum_add_tsum_nat_add N,add_sub_cancel_left,←tsum_mul_right]
  have hh := (summable_nat_add_iff N).mpr sm.norm
  have hh' := h.norm.mul_right (((m+4).factorial : ℝ)*y^m)
  apply (norm_tsum_le_tsum_norm hh).trans
  have l : ∀ n : ℕ, 0 ≤ ‖LSeries.term a 2 n‖ * (((m+4).factorial : ℝ)*y^m) :=
    fun n ↦ by positivity
  rw [← hh'.sum_add_tsum_nat_add N]
  apply le_add_of_nonneg_of_le (Finset.sum_nonneg (fun i _ ↦ l i))
  apply hh.tsum_le_tsum _ ((summable_nat_add_iff N).mpr hh')
  intro n
  have lb : 1 ≤ ((n+N:ℕ):ℝ)*y^2 := hN.trans (by gcongr; try omega)
  have pos : 0 < ((n+N:ℕ):ℝ) := by
    by_contra! hl
    exact not_lt_of_ge lb ((mul_nonpos_of_nonpos_of_nonneg hl (sq_nonneg y)).trans_lt zero_lt_one)
  exact weight a a0 _ _ _ (small_tail _ _ pos hy lb m)

lemma heat_zero (a : ℕ → ℂ) (a0 : a 0 = 0) (h : LSeriesSummable a 2)
    (hcut : (∀ m : ℕ,
      (fun y : ℝ ↦ ∑ n ∈ Finset.range ⌈1 / y^2⌉₊,
        a n * (Real.exp (-n*y) : ℂ)) =O[𝓝[>] 0] fun y ↦ y^m)) (m : ℕ) :
    (fun y : ℝ ↦ ∑' n, a n * (Real.exp (-n*y) : ℂ)) =O[𝓝[>] 0] fun y ↦ y^m := by
  let g := fun y : ℝ ↦ ∑ n ∈ Finset.range ⌈1 / y^2⌉₊, a n * (Real.exp (-n*y) : ℂ)
  have er : ((fun y : ℝ ↦ ∑' n, a n * (Real.exp (-n*y) : ℂ)) - g) =O[𝓝[>] 0] fun y ↦ y^m := by
    refine IsBigO.of_bound ((∑' n, ‖LSeries.term a 2 n‖)*((m+4).factorial:ℝ)) ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have py : 0 < y := hy
    dsimp only [Pi.sub_apply]
    rw [Real.norm_eq_abs,abs_of_pos (pow_pos py m),mul_assoc]
    refine truncation a a0 h m _ py ?_
    exact (div_le_iff₀ (by positivity : (0:ℝ)<y^2)).mp (Nat.le_ceil (1/y^2))
  have hc : g =O[𝓝[>] 0] fun y ↦ y^m := hcut m
  simpa only [Pi.sub_apply,sub_add_cancel] using er.add hc

lemma entire (a : ℕ → ℂ) (a0 : a 0 = 0) (h : LSeriesSummable a 2)
    (hcut : (∀ m : ℕ,
      (fun y : ℝ ↦ ∑ n ∈ Finset.range ⌈1 / y^2⌉₊,
        a n * (Real.exp (-n*y) : ℂ)) =O[𝓝[>] 0] fun y ↦ y^m)) :
    Differentiable ℂ (mellin (fun y : ℝ ↦ ∑' n, a n * (Real.exp (-n*y) : ℂ))) := by
  intro s
  obtain ⟨m,hm⟩ := exists_nat_gt (-s.re)
  refine mellin_differentiableAt_of_isBigO_rpow_exp (b := -(m:ℝ))
    (by norm_num : (0:ℝ)<1/2)
    ((heat_cont a a0 h).locallyIntegrableOn measurableSet_Ioi) (heat_inf a a0 h) ?_ (by linarith)
  simpa only [neg_neg,Real.rpow_natCast] using heat_zero a a0 h hcut m

lemma value (a : ℕ → ℂ) (a0 : a 0 = 0) (h : LSeriesSummable a 2)
    {s : ℂ} (hs : 0 < s.re) (ha : LSeriesSummable a s) :
    mellin (fun y : ℝ ↦ ∑' n, a n * (Real.exp (-n*y) : ℂ)) s =
      Complex.Gamma s * LSeries a s := by
  have summ : Summable (fun n : ℕ ↦ ‖a n‖ / (n : ℝ)^s.re) := by
    refine ha.norm.congr ?_
    intro n
    rw [LSeries.norm_term_eq]
    by_cases hn : n=0 <;> simp [hn,a0]
  have hh := hasSum_mellin (a:=a) (p:=fun n : ℕ ↦ (n:ℝ))
    (F:=fun y : ℝ ↦ ∑' n, a n * (Real.exp (-n*y) : ℂ))
    (fun n ↦ by by_cases hn : n=0;exact Or.inl (hn ▸ a0);right;positivity)
    hs (fun _ hy ↦ (heat_sum a a0 h hy).hasSum) summ
  rw [← hh.tsum_eq, LSeries_def₀ a0, ←tsum_mul_left]
  apply tsum_congr
  intro n
  simp only [Complex.ofReal_natCast, mul_div_assoc]

/-- Reconstruction on the full half-plane by Mellin transformation. -/
lemma extend (a : ℕ → ℂ) (a0 : a 0 = 0)
    (growth : (∀ r : ℝ, 3/2 < r →
      (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, ‖a k‖) =O[atTop] fun n ↦ (n:ℝ)^r))
    (decay : (∀ m : ℕ,
      (fun y : ℝ ↦ ∑ n ∈ Finset.range ⌈1 / y^2⌉₊,
        a n * (Real.exp (-n*y) : ℂ)) =O[𝓝[>] 0] fun y ↦ y^m)) :
    ∃ L : ℂ → ℂ, Differentiable ℂ L ∧ ∀ s : ℂ, 3/2 < s.re → L s = LSeries a s := by
  have sm (s : ℂ) (hs : 3/2 < s.re) : LSeriesSummable a s := by
    obtain ⟨r,lr,ur⟩ := exists_between hs
    exact LSeriesSummable_of_sum_norm_bigO (growth r lr) (by linarith) ur
  have h := sm 2 (by norm_num)
  let F := mellin (fun y : ℝ ↦ ∑' n, a n * (Real.exp (-n*y) : ℂ))
  have d : Differentiable ℂ F := entire a a0 h decay
  refine ⟨fun s ↦ F s * (Complex.Gamma s)⁻¹,?_,?_⟩
  · exact d.mul Complex.differentiable_one_div_Gamma
  intro s hs
  have pos : 0 < s.re := by linarith
  have eq : F s = Complex.Gamma s * LSeries a s := value a a0 h pos (sm s hs)
  change F s * (Complex.Gamma s)⁻¹ = LSeries a s
  rw [eq,mul_comm (Complex.Gamma s),mul_assoc,mul_inv_cancel₀ (Complex.Gamma_ne_zero_of_re_pos pos),mul_one]

lemma rational (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (growth : (∀ r : ℝ, 3/2 < r →
      (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, ‖(E.LFunction k : ℂ)‖) =O[atTop] fun n ↦ (n:ℝ)^r))
    (decay : (∀ m : ℕ,
      (fun y : ℝ ↦ ∑ n ∈ Finset.range ⌈1 / y^2⌉₊,
        (E.LFunction n : ℂ) * (Real.exp (-n*y) : ℂ)) =O[𝓝[>] 0] fun y ↦ y^m)) :
    ∃ L : ℂ → ℂ, Meromorphic L ∧ ∀ s : ℂ, 3/2 < s.re → L s = E.LSeries s := by
  obtain ⟨L,d,eq⟩ := extend (fun n ↦ (E.LFunction n : ℂ)) (by simp) growth decay
  exact ⟨L,fun s ↦ (d.analyticAt s).meromorphicAt,eq⟩

lemma degreeOne (K : Type) [Field K] [NumberField K] (hd : Module.finrank ℚ K = 1) :
    Nonempty (K ≃+* ℚ) :=
  ⟨(RingEquiv.ofBijective (algebraMap ℚ K)
    (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hd)).symm⟩

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H1_R1.H1 := by
  intro h1 h2 K _ _ _ E hE hd
  obtain ⟨e⟩ := degreeOne K hd
  let W : WeierstrassCurve.Affine ℚ := E.map e.toRingHom
  have hw : W.IsElliptic := by
    unfold W
    rw [WeierstrassCurve.isElliptic_iff, WeierstrassCurve.map_Δ]
    exact (E.isElliptic_iff.mp hE).map e.toRingHom
  obtain ⟨L,mer,eq⟩ := rational W (h1 W) (h2 W)
  have hLF : E.LFunction = W.LFunction :=
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4.LFunction_eq_of_ringEquiv e E
  refine ⟨L,mer,fun s hs ↦ ?_⟩
  rw [eq s hs]
  unfold WeierstrassCurve.LSeries
  rw [hLF]

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H1_R1_H1_R2
