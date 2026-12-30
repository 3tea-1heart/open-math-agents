import OMAStatements.S_mo_74976_c2

namespace OMA.P_mo_74976_c2

open OMA.S_mo_74976_c2 Filter Asymptotics intervalIntegral

/-- the partial harmonic sum -/
noncomputable def H (n : ℕ) : ℝ := ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / k

lemma H_succ (n : ℕ) : H (n + 1) = H n + 1 / ((n : ℝ) + 1) := by
  unfold H
  rw [Finset.sum_Icc_succ_top (by omega)]
  push_cast
  rfl

lemma f_nat (n : ℕ) : f n = H n - Real.log n := by
  simp [f, H]

lemma floorSum_mono : Monotone (fun s : ℝ => H ⌊s⌋₊) := by
  intro a b hab
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Icc_subset_Icc le_rfl (Nat.floor_mono hab)) (fun _ _ _ => by positivity)

lemma piece (n : ℕ) : ∫ s in (n : ℝ)..((n + 1 : ℕ) : ℝ), H ⌊s⌋₊ = H n := by
  have h : ∫ s in (n : ℝ)..((n + 1 : ℕ) : ℝ), H ⌊s⌋₊ = ∫ s in (n : ℝ)..((n + 1 : ℕ) : ℝ), H n := by
    apply integral_congr_ae
    have h1 : ∀ᵐ s : ℝ, s ≠ ((n + 1 : ℕ) : ℝ) := by
      simp [MeasureTheory.ae_iff]
    filter_upwards [h1] with s hs hmem
    rw [Set.uIoc_of_le (by push_cast; linarith)] at hmem
    have : ⌊s⌋₊ = n := by
      rw [Nat.floor_eq_iff (le_trans (Nat.cast_nonneg n) hmem.1.le)]
      refine ⟨hmem.1.le, ?_⟩
      have := lt_of_le_of_ne hmem.2 hs
      push_cast at this
      exact this
    rw [this]
  rw [h]
  simp

lemma int_floor (n : ℕ) : ∫ s in (0 : ℝ)..n, H ⌊s⌋₊ = n * H n - n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← integral_add_adjacent_intervals (b := (n : ℝ)) floorSum_mono.intervalIntegrable
      floorSum_mono.intervalIntegrable, ih, piece, H_succ]
    have : (n : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp
    ring

lemma F_nat (n : ℕ) : F n = n * f n := by
  have h : F n = ∫ s in (0 : ℝ)..n, (H ⌊s⌋₊ - Real.log s) := rfl
  rw [h, integral_sub floorSum_mono.intervalIntegrable intervalIntegrable_log', int_floor,
    integral_log, f_nat]
  simp
  ring

/-- the remainder integral -/
noncomputable def R (m n : ℕ) : ℝ := ∫ x in (0 : ℝ)..1, bernoulliFun m x / ((n : ℝ) + x) ^ (m + 1)

lemma cont_div (m j : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ContinuousOn (fun x : ℝ => bernoulliFun m x / ((n : ℝ) + x) ^ j) (Set.uIcc 0 1) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  apply ContinuousOn.div
  · exact (contDiff_bernoulliFun m).continuous.continuousOn
  · fun_prop
  · intro x hx
    rw [Set.uIcc_of_le zero_le_one] at hx
    have : 0 < (n : ℝ) + x := by linarith [hx.1]
    positivity

lemma R_step (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    R m n = (bernoulliFun (m + 1) 1 / ((n : ℝ) + 1) ^ (m + 1)
      - bernoulliFun (m + 1) 0 / (n : ℝ) ^ (m + 1)) / (m + 1) + R (m + 1) n := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hm : (m : ℝ) + 1 ≠ 0 := by positivity
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt
      (fun x : ℝ => bernoulliFun (m + 1) x / ((n : ℝ) + x) ^ (m + 1) / (m + 1))
      (bernoulliFun m x / ((n : ℝ) + x) ^ (m + 1)
        - bernoulliFun (m + 1) x / ((n : ℝ) + x) ^ (m + 1 + 1)) x := by
    intro x hx
    rw [Set.uIcc_of_le zero_le_one] at hx
    have hp : 0 < (n : ℝ) + x := by linarith [hx.1]
    have h1 := hasDerivAt_bernoulliFun (m + 1) x
    have h2 : HasDerivAt (fun x : ℝ => ((n : ℝ) + x) ^ (m + 1))
        (((m + 1 : ℕ) : ℝ) * ((n : ℝ) + x) ^ m * 1) x := by
      have := ((hasDerivAt_id x).const_add (n : ℝ)).pow (m + 1)
      exact this
    have h3 := (h1.div h2 (by positivity)).div_const ((m : ℝ) + 1)
    refine h3.congr_deriv ?_
    rw [Nat.add_sub_cancel]
    push_cast
    have hq : (n : ℝ) + x ≠ 0 := hp.ne'
    generalize (n : ℝ) + x = y at hq
    field_simp
    try ring
  have key := integral_eq_sub_of_hasDerivAt hd
    ((cont_div m (m + 1) hn).intervalIntegrable.sub
      (cont_div (m + 1) (m + 1 + 1) hn).intervalIntegrable)
  rw [integral_sub (cont_div m (m + 1) hn).intervalIntegrable
    (cont_div (m + 1) (m + 1 + 1) hn).intervalIntegrable] at key
  unfold R
  rw [sub_eq_iff_eq_add] at key
  rw [key]
  simp only [add_zero]
  ring

lemma R_zero {n : ℕ} (hn : 1 ≤ n) : R 0 n = Real.log ((n : ℝ) + 1) - Real.log n := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun x : ℝ => Real.log ((n : ℝ) + x))
      (bernoulliFun 0 x / ((n : ℝ) + x) ^ (0 + 1)) x := by
    intro x hx
    rw [Set.uIcc_of_le zero_le_one] at hx
    have hp : 0 < (n : ℝ) + x := by linarith [hx.1]
    have := ((hasDerivAt_id x).const_add (n : ℝ)).log hp.ne'
    simpa using this
  have key := integral_eq_sub_of_hasDerivAt hd (cont_div 0 (0 + 1) hn).intervalIntegrable
  unfold R
  rw [key]
  simp

lemma R_bound (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → |R m n| ≤ C / (n : ℝ) ^ (m + 1) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (contDiff_bernoulliFun m).continuous.continuousOn
  have hC0 : 0 ≤ C := le_trans (norm_nonneg _) (hC 0 (by simp))
  refine ⟨C, hC0, fun n hn => ?_⟩
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have := norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (f := fun x => bernoulliFun m x / ((n : ℝ) + x) ^ (m + 1)) (C := C / (n : ℝ) ^ (m + 1)) (by
      intro x hx
      rw [Set.uIoc_of_le zero_le_one] at hx
      have hp : 0 < (n : ℝ) + x := by linarith [hx.1]
      rw [norm_div, Real.norm_of_nonneg (by positivity : 0 ≤ ((n : ℝ) + x) ^ (m + 1))]
      have h1 := hC x ⟨hx.1.le, hx.2⟩
      have h2 : (n : ℝ) ≤ n + x := by linarith [hx.1]
      gcongr)
  simpa [R] using this

lemma expansion_succ (K n : ℕ) : expansion (K + 1) n = expansion K n
    - (bernoulli (2 * K + 2) : ℝ) / ((2 * (K : ℝ) + 2) * (n : ℝ) ^ (2 * K + 2)) := by
  unfold expansion
  rw [Finset.sum_Icc_succ_top (by omega)]
  have : 2 * (K + 1) = 2 * K + 2 := by ring
  rw [this]
  push_cast
  ring

lemma incr (K : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (f (n + 1 : ℕ) - expansion K (n + 1)) - (f n - expansion K n) = - R (2 * K + 1) n := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  induction K with
  | zero =>
    have h := R_step 0 hn
    rw [R_zero hn] at h
    simp only [bernoulliFun_one, zero_add] at h
    rw [f_nat, f_nat, H_succ]
    simp only [expansion]
    simp
    have e : R 1 n = Real.log ((n : ℝ) + 1) - Real.log n
        - ((1 - 1 / 2) / ((n : ℝ) + 1) ^ 1 - (0 - 1 / 2) / (n : ℝ) ^ 1) / ((0 : ℕ) + 1) := by
      linarith
    rw [e]
    have : (n : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  | succ K ih =>
    have h1 := R_step (2 * K + 1) hn
    have h2 := R_step (2 * K + 1 + 1) hn
    rw [bernoulliFun_endpoints_eq_of_ne_one (by omega), bernoulliFun_eval_zero] at h1 h2
    rw [bernoulli_eq_zero_of_odd (n := 2 * K + 1 + 1 + 1) ⟨K + 1, by ring⟩ (by omega)] at h2
    have e : 2 * (K + 1) + 1 = 2 * K + 1 + 1 + 1 := by ring
    rw [e, expansion_succ, expansion_succ]
    simp only [Rat.cast_zero, zero_div, sub_zero, zero_add] at h2
    rw [← h2]
    have h3 : R (2 * K + 1 + 1) n = R (2 * K + 1) n -
      ((bernoulli (2 * K + 1 + 1) : ℝ) / ((n : ℝ) + 1) ^ (2 * K + 1 + 1)
      - (bernoulli (2 * K + 1 + 1) : ℝ) / (n : ℝ) ^ (2 * K + 1 + 1)) / ((2 * K + 1 : ℕ) + 1) := by
      linarith
    rw [h3]
    have h4 : (2 * (K : ℝ) + 2) ≠ 0 := by positivity
    have h5 : (n : ℝ) + 1 ≠ 0 := by positivity
    have h6 : (n : ℝ) ≠ 0 := by positivity
    have h7 : (((2 * K + 1 : ℕ) : ℝ) + 1) = 2 * (K : ℝ) + 2 := by push_cast; ring
    rw [h7]
    have h8 : ∀ b x : ℝ, b / ((2 * (K : ℝ) + 2) * x) = b / x / (2 * (K : ℝ) + 2) := by
      intro b x; rw [div_div, mul_comm]
    rw [h8, h8]
    push_cast at ih ⊢
    rw [sub_div]
    linarith

lemma tele (M : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    1 / (m : ℝ) ^ (M + 2) ≤ 2 * (1 / (m : ℝ) ^ (M + 1) - 1 / ((m + 1 : ℕ) : ℝ) ^ (M + 1)) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h1 : 1 / ((m + 1 : ℕ) : ℝ) ^ (M + 1) ≤ 1 / ((m : ℝ) ^ M * (m + 1)) := by
    push_cast
    rw [pow_succ]
    have : (m : ℝ) ≤ m + 1 := by linarith
    gcongr
  have h2 : 1 / (m : ℝ) ^ (M + 2) ≤ 2 * (1 / (m : ℝ) ^ (M + 1) - 1 / ((m : ℝ) ^ M * (m + 1))) := by
    have e : 2 * (1 / (m : ℝ) ^ (M + 1) - 1 / ((m : ℝ) ^ M * (m + 1)))
        = 2 / ((m : ℝ) ^ (M + 1) * (m + 1)) := by
      field_simp
      ring
    rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
    have : (0 : ℝ) < (m : ℝ) ^ (M + 1) := by positivity
    have e2 : (m : ℝ) ^ (M + 2) = (m : ℝ) ^ (M + 1) * m := by ring
    rw [e2]
    nlinarith
  linarith

lemma tail (A : ℕ → ℝ) (g C : ℝ) (M : ℕ) (hC : 0 ≤ C) (hA : Tendsto A atTop (nhds g))
    (h : ∀ n : ℕ, 1 ≤ n → |A (n + 1) - A n| ≤ C / (n : ℝ) ^ (M + 2)) {n : ℕ} (hn : 1 ≤ n) :
    |A n - g| ≤ 2 * C / (n : ℝ) ^ (M + 1) := by
  have hj : ∀ j : ℕ, |A n - A (n + j)|
      ≤ 2 * C * (1 / (n : ℝ) ^ (M + 1) - 1 / ((n + j : ℕ) : ℝ) ^ (M + 1)) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have h1 := h (n + j) (by omega)
      have h2 := mul_le_mul_of_nonneg_left (tele M (m := n + j) (by omega)) hC
      have h3 := abs_sub_le (A n) (A (n + j)) (A (n + j + 1))
      rw [abs_sub_comm (A (n + j)) (A (n + j + 1))] at h3
      rw [div_eq_mul_one_div] at h1
      rw [← add_assoc]
      linarith
  have hlim : Tendsto (fun j : ℕ => |A n - A (n + j)|) atTop (nhds |A n - g|) := by
    have : Tendsto (fun j : ℕ => A (n + j)) atTop (nhds g) := by
      have := (tendsto_add_atTop_iff_nat n).2 hA
      simpa [add_comm] using this
    exact (tendsto_const_nhds.sub this).abs
  refine le_of_tendsto' hlim fun j => (hj j).trans ?_
  have : 0 ≤ 1 / ((n + j : ℕ) : ℝ) ^ (M + 1) := by positivity
  rw [mul_sub, mul_one_div]
  have := mul_nonneg (mul_nonneg zero_le_two hC) this
  linarith

lemma lim_f : Tendsto (fun n : ℕ => f n) atTop (nhds Real.eulerMascheroniConstant) := by
  refine Real.tendsto_harmonic_sub_log.congr fun n => ?_
  rw [f_nat, H, harmonic_eq_sum_Icc]
  push_cast
  simp

lemma lim_inv_pow (c : ℝ) (j : ℕ) (hj : j ≠ 0) :
    Tendsto (fun n : ℕ => c / (n : ℝ) ^ j) atTop (nhds 0) :=
  tendsto_const_nhds.div_atTop ((tendsto_pow_atTop hj).comp tendsto_natCast_atTop_atTop)

lemma lim_expansion (K : ℕ) : Tendsto (fun n : ℕ => expansion K n) atTop (nhds 0) := by
  induction K with
  | zero =>
    refine (lim_inv_pow (1 / 2) 1 one_ne_zero).congr fun n => ?_
    simp [expansion]
    ring
  | succ K ih =>
    have := ih.sub (lim_inv_pow ((bernoulli (2 * K + 2) : ℝ) / (2 * (K : ℝ) + 2)) (2 * K + 2)
      (by omega))
    rw [sub_zero] at this
    refine this.congr fun n => ?_
    rw [expansion_succ, div_div]

lemma f_bigO (K : ℕ) :
    (fun n : ℕ => f n - Real.eulerMascheroniConstant - expansion K n)
        =O[atTop] fun n : ℕ => 1 / (n : ℝ) ^ (2 * K + 2) := by
  obtain ⟨C, hC, hR⟩ := R_bound (2 * (K + 1) + 1)
  have hlim : Tendsto (fun n : ℕ => f n - expansion (K + 1) n) atTop
      (nhds Real.eulerMascheroniConstant) := by
    simpa using lim_f.sub (lim_expansion (K + 1))
  set b : ℝ := (bernoulli (2 * K + 2) : ℝ) / (2 * (K : ℝ) + 2) with hb
  refine IsBigO.of_bound (2 * C + |b|) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 := tail (fun n : ℕ => f n - expansion (K + 1) n) _ C (2 * K + 2) hC hlim (by
    intro m hm
    have := incr (K + 1) hm
    rw [this, abs_neg]
    exact hR m hm) hn
  have h2 : 2 * C / (n : ℝ) ^ (2 * K + 2 + 1) ≤ 2 * C / (n : ℝ) ^ (2 * K + 2) := by
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ hn' (by omega))
  have h3 : f n - Real.eulerMascheroniConstant - expansion K n
      = (f n - expansion (K + 1) n - Real.eulerMascheroniConstant)
        - b / (n : ℝ) ^ (2 * K + 2) := by
    rw [expansion_succ, hb, div_div]
    ring
  rw [h3, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), add_mul, mul_one_div, mul_one_div]
  refine (abs_sub _ _).trans ?_
  rw [abs_div, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) ^ (2 * K + 2))]
  linarith

end OMA.P_mo_74976_c2

open OMA.P_mo_74976_c2 OMA.S_mo_74976_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_74976_c2.main := by
  have h0 : ∀ n : ℕ, 1 ≤ n → F n / n = f n := by
    intro n hn
    have : (n : ℝ) ≠ 0 := by positivity
    rw [F_nat]
    field_simp
  refine ⟨h0, fun K => ⟨f_bigO K, (f_bigO K).congr' ?_ Filter.EventuallyEq.rfl⟩⟩
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  rw [h0 n hn]
