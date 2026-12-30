import OMAStatements.S_mo_364141_c2

namespace OMA.P_mo_364141_c2
open OMA.S_mo_364141_c2 Filter Topology

noncomputable def A (t : ℝ) : ℝ :=
  ∑' k : ℕ, (-1) ^ k * t ^ k / ((k.factorial : ℝ) * (k.factorial : ℝ))

noncomputable def B (t : ℝ) : ℝ :=
  ∑' k : ℕ, (-1) ^ k * t ^ k / ((k.factorial : ℝ) * ((k + 1).factorial : ℝ))

lemma one_le_fac (k : ℕ) : (1 : ℝ) ≤ (k.factorial : ℝ) := by
  exact_mod_cast Nat.succ_le_of_lt k.factorial_pos

lemma bound_aux (t R : ℝ) (h : |t| ≤ R) (k m : ℕ) :
    ‖(-1) ^ k * t ^ k / ((k.factorial : ℝ) * (m.factorial : ℝ))‖ ≤ R ^ k / (k.factorial : ℝ) := by
  have h1 := one_le_fac k
  have h2 := one_le_fac m
  rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
    Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  have h3 : |t| ^ k ≤ R ^ k := by gcongr
  have h4 : (k.factorial : ℝ) ≤ (k.factorial : ℝ) * (m.factorial : ℝ) := by nlinarith
  exact div_le_div₀ (le_trans (by positivity) h3) h3 (by positivity) h4

lemma sA (t : ℝ) : Summable fun k : ℕ =>
    (-1) ^ k * t ^ k / ((k.factorial : ℝ) * (k.factorial : ℝ)) :=
  Summable.of_norm_bounded (Real.summable_pow_div_factorial |t|)
    fun k => bound_aux t _ le_rfl k k

lemma sB (t : ℝ) : Summable fun k : ℕ =>
    (-1) ^ k * t ^ k / ((k.factorial : ℝ) * ((k + 1).factorial : ℝ)) :=
  Summable.of_norm_bounded (Real.summable_pow_div_factorial |t|)
    fun k => bound_aux t _ le_rfl k (k + 1)

lemma hasDerivAt_A (t : ℝ) : HasDerivAt A (-B t) t := by
  have key := hasDerivAt_tsum_of_isPreconnected
    (g := fun (k : ℕ) (z : ℝ) => (-1) ^ k * z ^ k / ((k.factorial : ℝ) * (k.factorial : ℝ)))
    (g' := fun (k : ℕ) (z : ℝ) =>
      (-1) ^ k * ((k : ℝ) * z ^ (k - 1)) / ((k.factorial : ℝ) * (k.factorial : ℝ)))
    (u := fun k : ℕ => (|t| + 1) ^ k / (k.factorial : ℝ))
    (t := Metric.ball 0 (|t| + 1)) (y₀ := t) (y := t)
    (Real.summable_pow_div_factorial _) Metric.isOpen_ball
    (convex_ball _ _).isPreconnected
    (fun k y _ => ((hasDerivAt_pow k y).const_mul _).div_const _)
    (fun k y hy => by
      rw [mem_ball_zero_iff, Real.norm_eq_abs] at hy
      have h1 := one_le_fac k
      have h2 : (k : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.self_le_factorial k
      rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_mul, norm_pow,
        Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), Nat.abs_cast]
      have h3 : |y| ^ (k - 1) ≤ (|t| + 1) ^ k := by
        calc |y| ^ (k - 1) ≤ (|t| + 1) ^ (k - 1) := by gcongr
          _ ≤ (|t| + 1) ^ k := by
            apply pow_le_pow_right₀ (by linarith [abs_nonneg t]) (Nat.sub_le _ _)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h5 : (k : ℝ) * |y| ^ (k - 1) ≤ (k.factorial : ℝ) * (|t| + 1) ^ k := by gcongr
      nlinarith)
    (by simp) (sA t) (by simp)
  have e : (∑' k : ℕ, (-1) ^ k * ((k : ℝ) * t ^ (k - 1)) /
      ((k.factorial : ℝ) * (k.factorial : ℝ))) = -B t := by
    have hs : Summable fun k : ℕ => (-1) ^ k * ((k : ℝ) * t ^ (k - 1)) /
      ((k.factorial : ℝ) * (k.factorial : ℝ)) := by
      rw [← summable_nat_add_iff 1]
      refine (sB t).neg.congr fun k => ?_
      rw [Nat.factorial_succ]; push_cast
      have := k.factorial_pos
      field_simp
      ring
    rw [hs.tsum_eq_zero_add, B, ← tsum_neg]
    simp only [CharP.cast_eq_zero, zero_mul, mul_zero, zero_div, zero_add]
    refine tsum_congr fun k => ?_
    rw [Nat.factorial_succ]; push_cast
    have := k.factorial_pos
    field_simp
    ring
  rw [e] at key
  exact key

lemma hasDerivAt_T (t : ℝ) : HasDerivAt (fun z => z * B z) (A t) t := by
  have key := hasDerivAt_tsum_of_isPreconnected
    (g := fun (k : ℕ) (z : ℝ) =>
      (-1) ^ k * z ^ (k + 1) / ((k.factorial : ℝ) * ((k + 1).factorial : ℝ)))
    (g' := fun (k : ℕ) (z : ℝ) => (-1) ^ k * z ^ k / ((k.factorial : ℝ) * (k.factorial : ℝ)))
    (u := fun k : ℕ => (|t| + 1) ^ k / (k.factorial : ℝ))
    (t := Metric.ball 0 (|t| + 1)) (y₀ := t) (y := t)
    (Real.summable_pow_div_factorial _) Metric.isOpen_ball
    (convex_ball _ _).isPreconnected
    (fun k y _ => by
      have h := ((hasDerivAt_pow (k + 1) y).const_mul ((-1 : ℝ) ^ k)).div_const
        ((k.factorial : ℝ) * ((k + 1).factorial : ℝ))
      refine h.congr_deriv ?_
      rw [Nat.factorial_succ]; push_cast
      have := k.factorial_pos
      field_simp)
    (fun k y hy => by
      rw [mem_ball_zero_iff, Real.norm_eq_abs] at hy
      exact bound_aux y _ hy.le k k)
    (by simp) (((sB t).mul_left t).congr fun k => by ring) (by simp)
  refine key.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
  simp only [B]
  rw [← tsum_mul_left]
  exact tsum_congr fun k => by ring

lemma contA : Continuous A :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_A t).continuousAt

/-- even / odd partial sums enclose the alternating sum -/
lemma enclose (m : ℕ → ℕ) (hm : Monotone m) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1)
    (hs : Summable fun k : ℕ => (-1) ^ k * t ^ k / ((k.factorial : ℝ) * ((m k).factorial : ℝ)))
    (n : ℕ) :
    ∑ k ∈ Finset.range (2 * n), (-1) ^ k * t ^ k / ((k.factorial : ℝ) * ((m k).factorial : ℝ)) ≤
      ∑' k : ℕ, (-1) ^ k * t ^ k / ((k.factorial : ℝ) * ((m k).factorial : ℝ)) ∧
    ∑' k : ℕ, (-1) ^ k * t ^ k / ((k.factorial : ℝ) * ((m k).factorial : ℝ)) ≤
      ∑ k ∈ Finset.range (2 * n + 1),
        (-1) ^ k * t ^ k / ((k.factorial : ℝ) * ((m k).factorial : ℝ)) := by
  have ha : Antitone fun k : ℕ => t ^ k / ((k.factorial : ℝ) * ((m k).factorial : ℝ)) := by
    refine antitone_nat_of_succ_le fun k => ?_
    have e1 : ((k.factorial : ℕ) : ℝ) ≤ ((k + 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (Nat.le_succ k)
    have e2 : (((m k).factorial : ℕ) : ℝ) ≤ ((m (k + 1)).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (hm (Nat.le_succ k))
    have e3 : t ^ (k + 1) ≤ t ^ k := pow_le_pow_of_le_one h0 h1 (Nat.le_succ k)
    have := one_le_fac k
    have := one_le_fac (m k)
    gcongr
  have hl := hs.hasSum.tendsto_sum_nat
  simp only [mul_div_assoc] at hl ⊢
  exact ⟨ha.alternating_series_le_tendsto hl n, ha.tendsto_le_alternating_series hl n⟩

lemma encA (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) (n : ℕ) :
    ∑ k ∈ Finset.range (2 * n), (-1) ^ k * t ^ k / ((k.factorial : ℝ) * (k.factorial : ℝ)) ≤ A t ∧
    A t ≤ ∑ k ∈ Finset.range (2 * n + 1), (-1) ^ k * t ^ k / ((k.factorial : ℝ) * (k.factorial : ℝ)) :=
  enclose (fun k => k) monotone_id t h0 h1 (sA t) n

lemma encB (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) (n : ℕ) :
    ∑ k ∈ Finset.range (2 * n), (-1) ^ k * t ^ k / ((k.factorial : ℝ) * ((k + 1).factorial : ℝ)) ≤ B t ∧
    B t ≤ ∑ k ∈ Finset.range (2 * n + 1), (-1) ^ k * t ^ k / ((k.factorial : ℝ) * ((k + 1).factorial : ℝ)) :=
  enclose (fun k => k + 1) (fun _ _ h => Nat.succ_le_succ h) t h0 h1 (sB t) n

lemma A_lb (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : 1 - t ≤ A t := by
  have := (encA t h0 h1 1).1
  norm_num [Finset.sum_range_succ] at this
  linarith

lemma B_lb (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : 1 / 2 ≤ B t := by
  have := (encB t h0 h1 1).1
  norm_num [Finset.sum_range_succ, Nat.factorial] at this
  linarith

noncomputable def g (t : ℝ) : ℝ := t * B t - 2 * A t

lemma hasDerivAt_g (t : ℝ) : HasDerivAt g (A t + 2 * B t) t := by
  have := (hasDerivAt_T t).sub ((hasDerivAt_A t).const_mul 2)
  exact this.congr_deriv (by ring)

lemma contg : Continuous g :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_g t).continuousAt

lemma g_mono : StrictMonoOn g (Set.Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) contg.continuousOn fun x hx => ?_
  rw [interior_Icc] at hx
  rw [(hasDerivAt_g x).deriv]
  linarith [A_lb x hx.1.le hx.2.le, B_lb x hx.1.le hx.2.le, hx.2]

lemma g_neg : g (1 / (1.0986702957852257 + 1 / 10 ^ 15)) < 0 := by
  have h1 := (encA (1 / (1.0986702957852257 + 1 / 10 ^ 15)) (by norm_num) (by norm_num) 8).1
  have h2 := (encB (1 / (1.0986702957852257 + 1 / 10 ^ 15)) (by norm_num) (by norm_num) 8).2
  norm_num [Finset.sum_range_succ, Nat.factorial] at h1 h2
  unfold g
  norm_num
  linarith

lemma g_pos : 0 < g (1 / (1.0986702957852257 - 1 / 10 ^ 15)) := by
  have h1 := (encA (1 / (1.0986702957852257 - 1 / 10 ^ 15)) (by norm_num) (by norm_num) 8).2
  have h2 := (encB (1 / (1.0986702957852257 - 1 / 10 ^ 15)) (by norm_num) (by norm_num) 8).1
  norm_num [Finset.sum_range_succ, Nat.factorial] at h1 h2
  unfold g
  norm_num
  linarith

lemma exists_root : ∃ c : ℝ, 0 < c ∧ c < 1 ∧ g c = 0 ∧
    |1 / c - 1.0986702957852257| < 1 / 10 ^ 15 := by
  obtain ⟨c, hc, h⟩ := intermediate_value_Ioo
    (a := 1 / (1.0986702957852257 + 1 / 10 ^ 15)) (b := 1 / (1.0986702957852257 - 1 / 10 ^ 15))
    (by norm_num) contg.continuousOn ⟨g_neg, g_pos⟩
  have h0 : 0 < c := lt_trans (by norm_num) hc.1
  refine ⟨c, h0, lt_trans hc.2 (by norm_num), h, ?_⟩
  have e1 := one_div_lt_one_div_of_lt (by norm_num) hc.1
  have e2 := one_div_lt_one_div_of_lt h0 hc.2
  rw [one_div_one_div] at e1 e2
  rw [abs_lt]; constructor <;> linarith

lemma J0_eq (x : ℝ) : besselJ0 x = A ((x / 2) ^ 2) := by
  unfold besselJ0 A
  exact tsum_congr fun k => by rw [pow_mul]

lemma J1_eq (x : ℝ) : x * besselJ1 x = 2 * ((x / 2) ^ 2 * B ((x / 2) ^ 2)) := by
  unfold besselJ1 B
  rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]
  exact tsum_congr fun k => by rw [← pow_mul]; ring

lemma root_iff (x : ℝ) : x * besselJ1 x = 4 * besselJ0 x ↔ g ((x / 2) ^ 2) = 0 := by
  rw [J0_eq, J1_eq, g]; constructor <;> intro h <;> linarith

section
variable (c : ℝ)

noncomputable def phi (r : ℝ) : ℝ := A (c * r ^ 2)
noncomputable def psi (r : ℝ) : ℝ := r ^ 2 / 2 * B (c * r ^ 2)

lemma dphi (r : ℝ) : HasDerivAt (phi c) (-(2 * c * r * B (c * r ^ 2))) r := by
  have h : HasDerivAt (fun r : ℝ => c * r ^ 2) (c * (2 * r)) r := by
    simpa using (hasDerivAt_pow 2 r).const_mul c
  have := (hasDerivAt_A (c * r ^ 2)).comp r h
  exact this.congr_deriv (by ring)

lemma dpsi (hc : c ≠ 0) (r : ℝ) : HasDerivAt (psi c) (r * phi c r) r := by
  have h : HasDerivAt (fun r : ℝ => c * r ^ 2) (c * (2 * r)) r := by
    simpa using (hasDerivAt_pow 2 r).const_mul c
  have := ((hasDerivAt_T (c * r ^ 2)).comp r h).div_const (2 * c)
  have e : psi c = fun x => ((fun z => z * B z) ∘ fun r => c * r ^ 2) x / (2 * c) := by
    funext x; simp only [psi, Function.comp]; field_simp
  rw [e]
  refine this.congr_deriv ?_
  simp only [phi]; field_simp

lemma cphi : Continuous (phi c) := contA.comp (by fun_prop)

end

noncomputable def Fi (f : ℝ → ℝ) (ρ : ℝ) : ℝ := ∫ r in (0 : ℝ)..ρ, r * f r

section
variable {f : ℝ → ℝ} (hf : Continuous f)
include hf

lemma dF (ρ : ℝ) : HasDerivAt (Fi f) (ρ * f ρ) ρ := by
  have c1 : Continuous fun r => r * f r := by fun_prop
  exact intervalIntegral.integral_hasDerivAt_right (c1.intervalIntegrable _ _)
    (c1.stronglyMeasurableAtFilter _ _) c1.continuousAt

lemma cF : Continuous (Fi f) :=
  continuous_iff_continuousAt.2 fun t => (dF hf t).continuousAt

lemma cm : Continuous fun x => Fi f x / x := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    have h := (dF hf 0)
    rw [hasDerivAt_iff_tendsto_slope] at h
    rw [continuousAt_iff_punctured_nhds]
    have e0 : Fi f 0 = 0 := by simp [Fi]
    convert h using 1
    · funext y; simp [slope_def_field, e0]
    · simp
  · exact (cF hf).continuousAt.div continuousAt_id hx

lemma cK : Continuous fun x => Fi f x ^ 2 / x := by
  have := (cF hf).mul (cm hf)
  refine this.congr fun x => ?_
  simp only [Pi.mul_apply]
  ring

/-- the comparison function -/
noncomputable def H (c : ℝ) (f : ℝ → ℝ) (ρ : ℝ) : ℝ :=
  1 / c * (∫ r in (0 : ℝ)..ρ, r * f r ^ 2) - 4 * (∫ r in (0 : ℝ)..ρ, Fi f r ^ 2 / r)
    - 1 / c * (Fi f ρ ^ 2 * phi c ρ / psi c ρ)

omit hf in
lemma rng {c ρ : ℝ} (hc : 0 < c) (hc1 : c < 1) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) :
    0 ≤ c * ρ ^ 2 ∧ c * ρ ^ 2 ≤ 1 := by
  have : ρ ^ 2 ≤ 1 := pow_le_one₀ h0 h1
  exact ⟨by positivity, by nlinarith⟩

lemma dH {c : ℝ} (hc : 0 < c) (hc1 : c < 1) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) :
    HasDerivAt (H c f) (1 / c * ρ * (f ρ - Fi f ρ * phi c ρ / psi c ρ) ^ 2) ρ := by
  have hB := B_lb _ (rng hc hc1 h0.le h1.le).1 (rng hc hc1 h0.le h1.le).2
  have hB' : B (c * ρ ^ 2) ≠ 0 := by linarith
  have hpsi : psi c ρ ≠ 0 := by
    unfold psi; positivity
  have c1 : Continuous fun r => r * f r ^ 2 := by fun_prop
  have d1 : HasDerivAt (fun ρ => ∫ r in (0 : ℝ)..ρ, r * f r ^ 2) (ρ * f ρ ^ 2) ρ :=
    intervalIntegral.integral_hasDerivAt_right (c1.intervalIntegrable _ _)
      (c1.stronglyMeasurableAtFilter _ _) c1.continuousAt
  have d2 : HasDerivAt (fun ρ => ∫ r in (0 : ℝ)..ρ, Fi f r ^ 2 / r) (Fi f ρ ^ 2 / ρ) ρ :=
    intervalIntegral.integral_hasDerivAt_right ((cK hf).intervalIntegrable _ _)
      ((cK hf).stronglyMeasurableAtFilter _ _) (cK hf).continuousAt
  have d3 := ((((dF hf ρ).pow 2).mul (dphi c ρ)).div (dpsi c hc.ne' ρ) hpsi)
  have := ((d1.const_mul (1 / c)).sub (d2.const_mul 4)).sub (d3.const_mul (1 / c))
  refine HasDerivAt.congr_deriv this ?_
  simp only [psi, Pi.pow_apply, Pi.mul_apply]
  field_simp
  ring

lemma contH {c : ℝ} (hc : 0 < c) (hc1 : c < 1) : ContinuousOn (H c f) (Set.Icc 0 1) := by
  have c1 : Continuous fun r => r * f r ^ 2 := by fun_prop
  have k1 : Continuous fun ρ => ∫ r in (0 : ℝ)..ρ, r * f r ^ 2 :=
    intervalIntegral.continuous_primitive (fun _ _ => c1.intervalIntegrable _ _) 0
  have k2 : Continuous fun ρ => ∫ r in (0 : ℝ)..ρ, Fi f r ^ 2 / r :=
    intervalIntegral.continuous_primitive (fun _ _ => (cK hf).intervalIntegrable _ _) 0
  refine ContinuousOn.sub (by fun_prop) (ContinuousOn.mul continuousOn_const ?_)
  intro ρ hρ
  rcases hρ.1.eq_or_lt with h | h
  · subst h
    have e0 : Fi f 0 = 0 := by simp [Fi]
    have e1 : Fi f 0 ^ 2 * phi c 0 / psi c 0 = 0 := by simp [e0]
    change Tendsto _ _ (𝓝 (Fi f 0 ^ 2 * phi c 0 / psi c 0))
    rw [e1]
    have lim : Tendsto (fun x => 4 * (Fi f x / x) ^ 2 * |phi c x|) (𝓝[Set.Icc 0 1] 0) (𝓝 0) := by
      have : Continuous fun x => 4 * (Fi f x / x) ^ 2 * |phi c x| :=
        (continuous_const.mul ((cm hf).pow 2)).mul (cphi c).abs
      have h := this.tendsto 0
      simp only [div_zero] at h
      norm_num at h
      exact h.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ lim
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hB := B_lb _ (rng hc hc1 hx.1 hx.2).1 (rng hc hc1 hx.1 hx.2).2
    rcases hx.1.eq_or_lt with h | h
    · subst h; simp [e0]
    · have e : Fi f x ^ 2 * phi c x / psi c x =
          (Fi f x / x) ^ 2 * phi c x * (2 / B (c * x ^ 2)) := by
        have : B (c * x ^ 2) ≠ 0 := by linarith
        unfold psi; field_simp
      have b : 2 / B (c * x ^ 2) ≤ 4 := by
        rw [div_le_iff₀ (by linarith)]; linarith
      have b0 : 0 ≤ 2 / B (c * x ^ 2) := div_nonneg (by norm_num) (by linarith)
      rw [e, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg b0, abs_of_nonneg (sq_nonneg _)]
      have : 0 ≤ (Fi f x / x) ^ 2 * |phi c x| := by positivity
      nlinarith
  · have hB := B_lb _ (rng hc hc1 h.le hρ.2).1 (rng hc hc1 h.le hρ.2).2
    have hpsi : psi c ρ ≠ 0 := by
      have : B (c * ρ ^ 2) ≠ 0 := by linarith
      unfold psi; positivity
    exact ((((cF hf).continuousAt.pow 2).mul (cphi c).continuousAt).div
      (dpsi c hc.ne' ρ).continuousAt hpsi).continuousWithinAt

omit hf in
lemma H0 (c : ℝ) : H c f 0 = 0 := by simp [H, Fi]

omit hf in
lemma H1 {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (hg : g c = 0) :
    H c f 1 = 1 / c * (∫ r in (0 : ℝ)..1, r * f r ^ 2) -
      (4 * (∫ r in (0 : ℝ)..1, Fi f r ^ 2 / r) + Fi f 1 ^ 2) := by
  have hB := B_lb c hc.le hc1.le
  have hB' : B c ≠ 0 := by linarith
  have e : A c = c * B c / 2 := by unfold g at hg; linarith
  have : 1 / c * (Fi f 1 ^ 2 * phi c 1 / psi c 1) = Fi f 1 ^ 2 := by
    simp only [phi, psi, one_pow, mul_one, e]
    field_simp
  rw [H, this]; ring

lemma main_ineq {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (hg : g c = 0) :
    4 * (∫ r in (0 : ℝ)..1, Fi f r ^ 2 / r) + Fi f 1 ^ 2 ≤
      1 / c * (∫ r in (0 : ℝ)..1, r * f r ^ 2) := by
  have hm : MonotoneOn (H c f) (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (contH hf hc hc1) ?_ ?_
    · intro x hx
      rw [interior_Icc] at hx
      exact (dH hf hc hc1 hx.1 hx.2).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(dH hf hc hc1 hx.1 hx.2).deriv]
      have := hx.1
      positivity
  have := hm (by simp) (by simp) (zero_le_one' ℝ)
  rw [H0, H1 hc hc1 hg] at this
  linarith

end

lemma Fi_phi {c : ℝ} (hc : 0 < c) (ρ : ℝ) : Fi (phi c) ρ = psi c ρ := by
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := ρ)
    (fun x _ => dpsi c hc.ne' x)
    ((continuous_id.mul (cphi c)).intervalIntegrable _ _)
  rw [Fi, this]; simp [psi]

lemma main_eq {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (hg : g c = 0) :
    4 * (∫ r in (0 : ℝ)..1, Fi (phi c) r ^ 2 / r) + Fi (phi c) 1 ^ 2 =
      1 / c * (∫ r in (0 : ℝ)..1, r * phi c r ^ 2) := by
  have hm : AntitoneOn (H c (phi c)) (Set.Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (contH (cphi c) hc hc1) ?_ ?_
    · intro x hx
      rw [interior_Icc] at hx
      exact (dH (cphi c) hc hc1 hx.1 hx.2).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(dH (cphi c) hc hc1 hx.1 hx.2).deriv, Fi_phi hc]
      have hB := B_lb _ (rng hc hc1 hx.1.le hx.2.le).1 (rng hc hc1 hx.1.le hx.2.le).2
      have h0 := hx.1
      have hpsi : psi c x ≠ 0 := by
        have : B (c * x ^ 2) ≠ 0 := by linarith
        unfold psi; positivity
      rw [mul_div_cancel_left₀ _ hpsi]; simp
  have := hm (by simp) (by simp) (zero_le_one' ℝ)
  rw [H0, H1 hc hc1 hg] at this
  linarith [main_ineq (cphi c) hc hc1 hg]

lemma phi_int_pos {c : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    0 < ∫ r in (0 : ℝ)..1, r * phi c r ^ 2 := by
  refine intervalIntegral.intervalIntegral_pos_of_pos_on
    ((continuous_id.mul ((cphi c).pow 2)).intervalIntegrable _ _) (fun x hx => ?_) one_pos
  have h := rng hc hc1 hx.1.le hx.2.le
  have hA := A_lb _ h.1 h.2
  have : x ^ 2 < 1 := pow_lt_one₀ hx.1.le hx.2 (by norm_num)
  have : 0 < phi c x := by unfold phi; nlinarith
  have := hx.1
  positivity

lemma adm_iff_aux {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (hg : g c = 0) :
    IsLeast {C : ℝ | Admissible C} (1 / c) := by
  constructor
  · intro f hf
    set f' : ℝ → ℝ := fun x => f (Set.projIcc 0 1 zero_le_one x) with hf'
    have cf' : Continuous f' :=
      hf.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun x => Subtype.prop _
    have ee : ∀ x ∈ Set.Icc (0 : ℝ) 1, f' x = f x := fun x hx => by
      simp [hf', Set.projIcc_of_mem _ hx]
    have eF : ∀ ρ ∈ Set.Icc (0 : ℝ) 1, (∫ r in (0 : ℝ)..ρ, r * f r) = Fi f' ρ := fun ρ hρ => by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le hρ.1] at hx
      simp only [ee x ⟨hx.1, hx.2.trans hρ.2⟩]
    have e1 : (∫ ρ in (0 : ℝ)..1, (∫ r in (0 : ℝ)..ρ, r * f r) ^ 2 / ρ) =
        ∫ r in (0 : ℝ)..1, Fi f' r ^ 2 / r := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le zero_le_one] at hx
      simp only [eF x hx]
    have e2 : (∫ r in (0 : ℝ)..1, r * f r ^ 2) = ∫ r in (0 : ℝ)..1, r * f' r ^ 2 := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le zero_le_one] at hx
      simp only [ee x hx]
    rw [e1, e2, eF 1 (by simp)]
    exact main_ineq cf' hc hc1 hg
  · intro C hC
    have h := hC (phi c) (cphi c).continuousOn
    change 4 * (∫ r in (0 : ℝ)..1, Fi (phi c) r ^ 2 / r) + Fi (phi c) 1 ^ 2 ≤ _ at h
    rw [main_eq hc hc1 hg] at h
    exact le_of_mul_le_mul_right h (phi_int_pos hc hc1)

end OMA.P_mo_364141_c2

open OMA.P_mo_364141_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_364141_c2.main := by
  obtain ⟨c, hc, hc1, hg, hn⟩ := exists_root
  have hs : (2 * √c / 2) ^ 2 = c := by
    rw [mul_div_cancel_left₀ _ two_ne_zero, Real.sq_sqrt hc.le]
  have hv : 4 / (2 * √c) ^ 2 = 1 / c := by
    rw [mul_pow, Real.sq_sqrt hc.le]; field_simp; norm_num
  refine ⟨2 * √c, ⟨⟨by positivity, ?_⟩, ?_⟩, ?_, ?_⟩
  · rw [root_iff, hs, hg]
  · rintro x ⟨hx, hr⟩
    rw [root_iff] at hr
    by_contra hlt
    push Not at hlt
    have h1 : (x / 2) ^ 2 < c := by
      rw [← hs]; gcongr
    have := g_mono ⟨by positivity, by linarith⟩ ⟨hc.le, hc1.le⟩ h1
    linarith
  · rw [hv]; exact adm_iff_aux hc hc1 hg
  · rw [hv]; exact hn
