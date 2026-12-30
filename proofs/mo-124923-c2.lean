import OMAStatements.S_mo_124923_c2

open OMA.S_mo_124923_c2 Filter Topology

namespace OMA.P_mo_124923_c2

lemma pow_ne {q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) : 1 - q ^ (n + 1) ≠ 0 := by
  intro h
  have h1 : q ^ (n + 1) = 1 := (sub_eq_zero.mp h).symm
  have h2 : ‖q‖ ^ (n + 1) = 1 := by rw [← norm_pow, h1, norm_one]
  have h3 := pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero n)
  exact absurd h2 h3.ne

lemma one_ne {q : ℂ} (hq : ‖q‖ < 1) : 1 - q ≠ 0 := by
  simpa using pow_ne hq 0

lemma step {q : ℂ} (hq : ‖q‖ < 1) (u : ℂ) (n : ℕ) :
    u ^ (n + 1) / qFact q (n + 1) * (1 - q ^ (n + 1)) = (1 - q) * u * (u ^ n / qFact q n) := by
  have h1 := pow_ne hq n
  have h2 := one_ne hq
  have h3 : qFact q n ≠ 0 := by
    unfold qFact qNum
    exact Finset.prod_ne_zero_iff.mpr fun k _ => div_ne_zero (pow_ne hq k) h2
  have h4 : qFact q (n + 1) = qFact q n * ((1 - q ^ (n + 1)) / (1 - q)) := by
    unfold qFact qNum
    rw [Finset.prod_range_succ]
  rw [h4]
  field_simp
  ring

lemma tendsto_one_sub {q : ℂ} (hq : ‖q‖ < 1) :
    Tendsto (fun n : ℕ => 1 - q ^ (n + 1)) atTop (𝓝 1) := by
  have := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).comp (tendsto_add_atTop_nat 1)
  simpa using this.const_sub 1

/-- Dividing by a sequence tending to one keeps a geometrically dominated series summable. -/
lemma summ_div {z : ℂ} (hz : ‖z‖ < 1) {d : ℕ → ℂ} (hd : Tendsto d atTop (𝓝 1)) :
    Summable fun n : ℕ => z ^ (n + 1) / ((n + 1 : ℂ) * d n) := by
  have hg : Summable fun n : ℕ => 2 * ‖z‖ ^ (n + 1) :=
    (((summable_geometric_of_lt_one (norm_nonneg z) hz).comp_injective
      (add_left_injective 1))).mul_left 2
  apply Summable.of_norm_bounded_eventually_nat hg
  have h1 : ∀ᶠ n in atTop, (1 / 2 : ℝ) < ‖d n‖ := by
    have := hd.norm
    rw [norm_one] at this
    exact this.eventually (lt_mem_nhds (by norm_num))
  filter_upwards [h1] with n hn
  have h2 : ‖(n + 1 : ℂ)‖ = (n + 1 : ℝ) := by
    have := Complex.norm_natCast (n + 1)
    push_cast at this
    exact this
  rw [norm_div, norm_mul, norm_pow, h2, div_le_iff₀ (by positivity)]
  have h3 : (0 : ℝ) ≤ ‖z‖ ^ (n + 1) := by positivity
  have h4 : (1 : ℝ) / 2 ≤ (n + 1 : ℝ) * ‖d n‖ := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  nlinarith

lemma summ_e {q u : ℂ} (hq : ‖q‖ < 1) (hu : ‖(1 - q) * u‖ < 1) :
    Summable fun n : ℕ => u ^ n / qFact q n := by
  obtain ⟨r, hr1, hr2⟩ := exists_between hu
  apply summable_of_ratio_norm_eventually_le hr2
  have h1 : Tendsto (fun n : ℕ => r * ‖1 - q ^ (n + 1)‖) atTop (𝓝 r) := by
    simpa using (tendsto_one_sub hq).norm.const_mul r
  filter_upwards [h1.eventually (lt_mem_nhds hr1)] with n hn
  have h2 : 0 < ‖1 - q ^ (n + 1)‖ := norm_pos_iff.mpr (pow_ne hq n)
  have h3 := congrArg norm (step hq u n)
  rw [norm_mul, norm_mul] at h3
  have h4 : 0 ≤ ‖u ^ n / qFact q n‖ := norm_nonneg _
  have h5 : ‖u ^ (n + 1) / qFact q (n + 1)‖ * ‖1 - q ^ (n + 1)‖ ≤
      (r * ‖u ^ n / qFact q n‖) * ‖1 - q ^ (n + 1)‖ := by
    rw [h3]; nlinarith
  exact le_of_mul_le_mul_right h5 h2

/-- The logarithm of the q-exponential. -/
noncomputable def L (q u : ℂ) : ℂ :=
  ∑' n : ℕ, ((1 - q) * u) ^ (n + 1) / ((n + 1 : ℂ) * (1 - q ^ (n + 1)))

lemma tail_tendsto {q : ℂ} (hq : ‖q‖ < 1) {c : ℕ → ℂ} (hc : Summable c) :
    Tendsto (fun N : ℕ => ∑' n : ℕ, (q ^ N) ^ (n + 1) * c n) atTop (𝓝 0) := by
  have h0 := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq
  have := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
    (f := fun (N : ℕ) (n : ℕ) => (q ^ N) ^ (n + 1) * c n) (g := fun _ => (0 : ℂ))
    (bound := fun n => ‖c n‖) hc.norm
    (fun n => by
      have := (h0.pow (n + 1)).mul_const (c n)
      simpa using this)
    (Eventually.of_forall fun N n => by
      rw [norm_mul, norm_pow, norm_pow]
      have : (‖q‖ ^ N) ^ (n + 1) ≤ 1 :=
        pow_le_one₀ (by positivity) (pow_le_one₀ (norm_nonneg q) hq.le)
      nlinarith [norm_nonneg (c n)])
  simpa using this

lemma small {q u : ℂ} (hq : ‖q‖ < 1) (hu : ‖(1 - q) * u‖ < 1) (N : ℕ) :
    ‖(1 - q) * (u * q ^ N)‖ < 1 := by
  rw [← mul_assoc, norm_mul, norm_pow]
  have : ‖q‖ ^ N ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
  nlinarith [norm_nonneg ((1 - q) * u)]

lemma e_tendsto {q u : ℂ} (hq : ‖q‖ < 1) (hu : ‖(1 - q) * u‖ < 1) :
    Tendsto (fun N : ℕ => qExp q (u * q ^ N)) atTop (𝓝 1) := by
  have h1 := tail_tendsto hq ((summable_nat_add_iff 1).mpr (summ_e hq hu))
  have h2 := h1.const_add 1
  rw [add_zero] at h2
  refine h2.congr fun N => ?_
  unfold qExp
  rw [(summ_e hq (small hq hu N)).tsum_eq_zero_add]
  congr 1
  · simp [qFact]
  · exact tsum_congr fun n => by rw [mul_pow]; ring

lemma L_tendsto {q u : ℂ} (hq : ‖q‖ < 1) (hu : ‖(1 - q) * u‖ < 1) :
    Tendsto (fun N : ℕ => L q (u * q ^ N)) atTop (𝓝 0) := by
  refine (tail_tendsto hq (summ_div hu (tendsto_one_sub hq))).congr fun N => ?_
  unfold L
  exact tsum_congr fun n => by rw [← mul_assoc (1 - q), mul_pow ((1 - q) * u)]; ring

lemma e_step {q u : ℂ} (hq : ‖q‖ < 1) (hu : ‖(1 - q) * u‖ < 1) :
    qExp q (u * q) = (1 - (1 - q) * u) * qExp q u := by
  have hu' : ‖(1 - q) * (u * q)‖ < 1 := by simpa using small hq hu 1
  have s1 := summ_e hq hu
  have s2 := summ_e hq hu'
  have h : qExp q u - qExp q (u * q) = (1 - q) * u * qExp q u := by
    unfold qExp
    rw [← s1.tsum_sub s2, (s1.sub s2).tsum_eq_zero_add, ← tsum_mul_left]
    simp only [pow_zero, sub_self, zero_add]
    exact tsum_congr fun n => by rw [← step hq u n, mul_pow]; ring
  linear_combination -h

lemma neg_log {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => z ^ (n + 1) / (n + 1 : ℂ)) (-Complex.log (1 - z)) := by
  have h := (hasSum_nat_add_iff' 1).mpr (Complex.hasSum_taylorSeries_neg_log hz)
  simpa using h

lemma L_step {q u : ℂ} (hq : ‖q‖ < 1) (hu : ‖(1 - q) * u‖ < 1) :
    L q (u * q) = L q u + Complex.log (1 - (1 - q) * u) := by
  have hu' : ‖(1 - q) * (u * q)‖ < 1 := by simpa using small hq hu 1
  have s1 := summ_div hu (tendsto_one_sub hq)
  have s2 := summ_div hu' (tendsto_one_sub hq)
  have h : L q u - L q (u * q) = -Complex.log (1 - (1 - q) * u) := by
    unfold L
    rw [← s1.tsum_sub s2, ← (neg_log hu).tsum_eq]
    refine tsum_congr fun n => ?_
    have h1 := pow_ne hq n
    have h2 : (n + 1 : ℂ) ≠ 0 := Nat.cast_add_one_ne_zero n
    rw [← mul_assoc, mul_pow _ q]
    field_simp
  linear_combination -h

lemma one_sub_ne {z : ℂ} (hz : ‖z‖ < 1) : 1 - z ≠ 0 := by
  simpa using pow_ne hz 0

lemma e_eq {q u : ℂ} (hq : ‖q‖ < 1) (hu : ‖(1 - q) * u‖ < 1) :
    qExp q u = Complex.exp (L q u) := by
  have h1 : ∀ N : ℕ, qExp q (u * q ^ N) * Complex.exp (-L q (u * q ^ N)) =
      qExp q u * Complex.exp (-L q u) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have hs := small hq hu N
      rw [← ih, pow_succ, ← mul_assoc, e_step hq hs, L_step hq hs, neg_add, Complex.exp_add,
        Complex.exp_neg (Complex.log _), Complex.exp_log (one_sub_ne hs)]
      have := one_sub_ne hs
      linear_combination (qExp q (u * q ^ N) * Complex.exp (-L q (u * q ^ N))) * mul_inv_cancel₀ this
  have h2 : Tendsto (fun N : ℕ => qExp q (u * q ^ N) * Complex.exp (-L q (u * q ^ N))) atTop
      (𝓝 (1 * Complex.exp (-0))) :=
    (e_tendsto hq hu).mul ((Complex.continuous_exp.tendsto _).comp (L_tendsto hq hu).neg)
  simp only [h1] at h2
  have h3 := tendsto_nhds_unique h2 tendsto_const_nhds
  rw [neg_zero, Complex.exp_zero, one_mul, Complex.exp_neg] at h3
  have h4 := Complex.exp_ne_zero (L q u)
  field_simp at h3
  exact h3.symm

/-- Exchange of the two summations. -/
lemma swap {q : ℂ} (hq : ‖q‖ < 1) {b w s : ℕ → ℂ} (hb : Summable b)
    (hw : Summable fun m : ℕ => ‖w m‖ * ‖q‖ ^ m)
    (hs : ∀ n : ℕ, HasSum (fun m : ℕ => w m * (q ^ (n + 1)) ^ m) (s n)) :
    HasSum (fun m : ℕ => ∑' n : ℕ, w m * (q ^ (n + 1)) ^ m * b n) (∑' n : ℕ, s n * b n) := by
  have hF : Summable fun p : ℕ × ℕ => w p.1 * (q ^ (p.2 + 1)) ^ p.1 * b p.2 := by
    refine Summable.of_norm_bounded (hw.mul_of_nonneg hb.norm (fun _ => by positivity)
      (fun _ => norm_nonneg _)) fun p => ?_
    rw [norm_mul, norm_mul, norm_pow, norm_pow]
    have h1 : (‖q‖ ^ (p.2 + 1)) ^ p.1 ≤ ‖q‖ ^ p.1 := by
      apply pow_le_pow_left₀ (by positivity)
      exact pow_le_of_le_one (norm_nonneg q) hq.le (Nat.succ_ne_zero _)
    gcongr
  have h1 := hF.hasSum.prod_fiberwise fun m => (hF.prod_factor m).hasSum
  have h2 : ∑' p : ℕ × ℕ, w p.1 * (q ^ (p.2 + 1)) ^ p.1 * b p.2 = ∑' n : ℕ, s n * b n := by
    rw [hF.tsum_prod, ← Summable.tsum_comm (f := fun m n : ℕ => w m * (q ^ (n + 1)) ^ m * b n) hF]
    exact tsum_congr fun n => ((hs n).mul_right (b n)).tsum_eq
  rw [← h2]
  exact h1

end OMA.P_mo_124923_c2

open OMA.P_mo_124923_c2

theorem OMA.solution : type_of% @OMA.S_mo_124923_c2.main := by
  intro q x hq hx
  have hd := tendsto_one_sub hq
  have hn : ∀ n : ℕ, ‖q ^ (n + 1)‖ < 1 := fun n => by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero n)
  refine ⟨fun i => summ_e hq (small hq hx i), summ_div hx (by simpa using hd.pow 2), ?_, ?_⟩
  · have h := swap hq (w := fun _ => 1) (summ_div hx hd)
      (by simpa using summable_geometric_of_lt_one (norm_nonneg q) hq)
      (fun n => by simpa using hasSum_geometric_of_norm_lt_one (hn n))
    have h2 := h.cexp
    convert h2 using 1
    · funext i
      rw [e_eq hq (small hq hx i)]
      simp only [Function.comp, L]
      congr 1
      exact tsum_congr fun n => by rw [← mul_assoc (1 - q), mul_pow ((1 - q) * x)]; ring
    · congr 1
      refine tsum_congr fun n => ?_
      have h1 := pow_ne hq n
      have h2 : (n + 1 : ℂ) ≠ 0 := Nat.cast_add_one_ne_zero n
      field_simp
  · have hg : ∀ {r : ℂ}, ‖r‖ < 1 →
        HasSum (fun m : ℕ => (m + 1 : ℂ) * r ^ m) (1 / (1 - r) ^ 2) := by
      intro r hr
      have := hasSum_choose_mul_geometric_of_norm_lt_one 1 hr
      simpa using this
    have hw : Summable fun m : ℕ => ‖(m + 1 : ℂ)‖ * ‖q‖ ^ m := by
      simpa using (hg hq).summable.norm
    have h := swap hq (w := fun m => (m + 1 : ℂ)) (neg_log hx).summable hw (fun n => hg (hn n))
    have h2 := h.cexp
    convert h2 using 1
    · funext m
      have hz : ‖(1 - q) * x * q ^ m‖ < 1 := by simpa [mul_assoc] using small hq hx m
      have h3 : ∑' n : ℕ, (m + 1 : ℂ) * (q ^ (n + 1)) ^ m * (((1 - q) * x) ^ (n + 1) / (n + 1 : ℂ))
          = ((m + 1 : ℕ) : ℂ) * (-Complex.log (1 - (1 - q) * x * q ^ m)) := by
        rw [← (neg_log hz).tsum_eq, ← tsum_mul_left]
        exact tsum_congr fun n => by rw [mul_pow ((1 - q) * x)]; push_cast; ring
      simp only [Function.comp]
      rw [h3, Complex.exp_nat_mul, Complex.exp_neg, Complex.exp_log (one_sub_ne hz), inv_pow]
    · congr 1
      refine tsum_congr fun n => ?_
      have h1 := pow_ne hq n
      have h2 : (n + 1 : ℂ) ≠ 0 := Nat.cast_add_one_ne_zero n
      field_simp
