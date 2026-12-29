import OMAStatements.S_mo_291946_c2

namespace OMA.P_mo_291946_c2
open Filter Topology MeasureTheory

noncomputable def g (z : ℂ) (m : ℤ) : ℂ :=
  Complex.Gamma (2 * z + 1) / (Complex.Gamma (z - m + 1) * Complex.Gamma (z + m + 1))

lemma g_neg (z : ℂ) (m : ℤ) : g z (-m) = g z m := by
  unfold g; push_cast
  rw [sub_neg_eq_add, ← sub_eq_add_neg, mul_comm (Complex.Gamma (z + m + 1))]

lemma g_rec (z : ℂ) (m : ℤ) : (z + m + 1) * g z (m + 1) = (z - m) * g z m := by
  unfold g
  have h1 := Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (z - m)
  have h2 := Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (z + m + 1)
  have e1 : z - ((m + 1 : ℤ) : ℂ) + 1 = z - m := by push_cast; ring
  have e2 : z + ((m + 1 : ℤ) : ℂ) + 1 = z + m + 1 + 1 := by push_cast; ring
  rw [e1, e2]
  simp only [div_eq_mul_inv, mul_inv]
  rw [h1, h2]; ring

lemma g_rec_nat (z : ℂ) (m : ℕ) : (z + m + 1) * g z ((m + 1 : ℕ) : ℤ) = (z - m) * g z (m : ℤ) := by
  have := g_rec z m
  push_cast at this ⊢; exact this

lemma nsq (z : ℂ) (m : ℕ) : ‖z + m + 1‖ ^ 2 = (m + 1 + z.re) ^ 2 + z.im ^ 2 ∧
    ‖z - m‖ ^ 2 = (m - z.re) ^ 2 + z.im ^ 2 := by
  constructor <;> · rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring

lemma quad_ev (a b c : ℝ) (ha : 0 < a) : ∃ M : ℕ, 1 ≤ M ∧ ∀ m : ℕ, M ≤ m → b * m + c ≤ a * (m:ℝ) ^ 2 := by
  obtain ⟨M, hM⟩ := exists_nat_ge ((|b| + |c|) / a)
  refine ⟨M + 1, by omega, fun m hm => ?_⟩
  have h1 : (M : ℝ) + 1 ≤ m := by exact_mod_cast hm
  have h2 : |b| + |c| ≤ a * m := by
    rw [div_le_iff₀ ha] at hM; nlinarith
  have h0 : (0:ℝ) ≤ M := by positivity
  have h3 : (1:ℝ) ≤ m := by linarith
  have h4 := mul_le_mul_of_nonneg_right h2 (by linarith : (0:ℝ) ≤ m)
  have h5 := le_abs_self b
  have h6 := le_abs_self c
  have h7 := abs_nonneg c
  nlinarith

lemma ratio_ev (z : ℂ) (p : ℝ) (hp : 0 < p) (hz : p < 1 + 2 * z.re) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ m : ℕ, M ≤ m →
      ((m:ℝ) + 1) ^ p * ‖z - m‖ ≤ (m:ℝ) ^ p * ‖z + m + 1‖ := by
  set x := z.re with hx
  obtain ⟨M, hM1, hM⟩ := quad_ev (2 * (1 + 2 * x - p)) (4 * p * (1 + x) - (1 + 2 * x))
    (2 * p * ((1 + x) ^ 2 + z.im ^ 2)) (by linarith)
  refine ⟨M, hM1, fun m hm => ?_⟩
  have hq := hM m hm
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hM1.trans hm
  obtain ⟨n1, n2⟩ := nsq z m
  rw [← hx] at n1 n2
  have hD : 0 < ((m:ℝ) + 1 + x) ^ 2 + z.im ^ 2 := by
    have : 0 < (m:ℝ) + 1 + x := by linarith
    positivity
  set D := ((m:ℝ) + 1 + x) ^ 2 + z.im ^ 2 with hDdef
  have hr : 2 * p / m ≤ (2 * m + 1) * (1 + 2 * x) / D := by
    rw [div_le_div_iff₀ (by linarith) hD, hDdef]; nlinarith
  have hs : ‖z - m‖ ^ 2 ≤ Real.exp (-(2 * p / m)) * D := by
    have e : ‖z - m‖ ^ 2 = (1 - (2 * m + 1) * (1 + 2 * x) / D) * D := by
      rw [n2]; field_simp; rw [hDdef]; ring
    rw [e]
    refine mul_le_mul_of_nonneg_right ?_ hD.le
    have := Real.add_one_le_exp (-(2 * p / m))
    linarith
  have ht : (((m:ℝ) + 1) ^ p) ≤ (m:ℝ) ^ p * Real.exp (p / m) := by
    have : (m:ℝ) + 1 ≤ m * Real.exp (1 / m) := by
      have := Real.add_one_le_exp (1 / (m:ℝ))
      have h2 := mul_le_mul_of_nonneg_left this (by linarith : (0:ℝ) ≤ m)
      have h3 : (m:ℝ) * (1 / m + 1) = m + 1 := by field_simp; ring
      linarith
    calc ((m:ℝ) + 1) ^ p ≤ (m * Real.exp (1 / m)) ^ p :=
          Real.rpow_le_rpow (by linarith) this hp.le
      _ = _ := by
          rw [Real.mul_rpow (by linarith) (Real.exp_pos _).le, ← Real.exp_mul]; ring_nf
  have hexp : Real.exp (-(2 * p / m)) = (Real.exp (p / m))⁻¹ ^ 2 := by
    rw [← Real.exp_neg, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hz1 : ‖z - m‖ ≤ (Real.exp (p / m))⁻¹ * ‖z + m + 1‖ := by
    have hE := Real.exp_pos (p / m)
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, ← hexp, n1]; exact hs
  have hE := Real.exp_pos (p / m)
  calc _ ≤ ((m:ℝ) ^ p * Real.exp (p / m)) * ((Real.exp (p / m))⁻¹ * ‖z + m + 1‖) := by gcongr
    _ = _ := by field_simp

lemma ne_succ (z : ℂ) (hz : -(1/2) < z.re) (m : ℕ) : z + m + 1 ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this
  have : (0:ℝ) ≤ m := by positivity
  linarith

lemma g_bound (z : ℂ) (p : ℝ) (hp : 0 < p) (hz : p < 1 + 2 * z.re) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 1 ≤ m → ‖g z m‖ ≤ C * (m:ℝ) ^ (-p) := by
  obtain ⟨M, hM1, hM⟩ := ratio_ev z p hp hz
  set u : ℕ → ℝ := fun m => (m:ℝ) ^ p * ‖g z m‖ with hu
  have hu0 : ∀ m, 0 ≤ u m := fun m => by positivity
  have step : ∀ m, M ≤ m → u (m + 1) ≤ u m := by
    intro m hm
    have h := hM m hm
    have hne : 0 < ‖z + m + 1‖ := norm_pos_iff.2 (ne_succ z (by linarith) m)
    have hr : ‖z + m + 1‖ * ‖g z ((m + 1 : ℕ) : ℤ)‖ = ‖z - m‖ * ‖g z m‖ := by
      rw [← norm_mul, g_rec_nat, norm_mul]
    have : u (m + 1) * ‖z + m + 1‖ ≤ u m * ‖z + m + 1‖ := by
      calc u (m + 1) * ‖z + m + 1‖ = ((m:ℝ) + 1) ^ p * (‖z + m + 1‖ * ‖g z ((m + 1 : ℕ) : ℤ)‖) := by
            simp only [hu]; push_cast; ring
        _ = (((m:ℝ) + 1) ^ p * ‖z - m‖) * ‖g z m‖ := by rw [hr]; ring
        _ ≤ ((m:ℝ) ^ p * ‖z + m + 1‖) * ‖g z m‖ := by gcongr
        _ = _ := by simp only [hu]; ring
    exact le_of_mul_le_mul_right this hne
  have hmono : ∀ k, u (M + k) ≤ u M := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => exact (step (M + k) (by omega)).trans ih
  refine ⟨∑ i ∈ Finset.range (M + 1), u i, Finset.sum_nonneg fun i _ => hu0 i, fun m hm => ?_⟩
  have hb : u m ≤ ∑ i ∈ Finset.range (M + 1), u i := by
    rcases le_total m M with h | h
    · exact Finset.single_le_sum (fun i _ => hu0 i) (Finset.mem_range.2 (by omega))
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      exact (hmono k).trans (Finset.single_le_sum (fun i _ => hu0 i) (Finset.mem_range.2 (by omega)))
  have hmp : (0:ℝ) < m := by exact_mod_cast hm
  calc ‖g z m‖ = u m * (m:ℝ) ^ (-p) := by
        simp only [hu]; rw [Real.rpow_neg hmp.le]; field_simp
    _ ≤ _ := by gcongr

lemma summable_g (z : ℂ) (hz : 0 < z.re) : Summable (fun m : ℤ => g z m) := by
  obtain ⟨C, hC, h⟩ := g_bound z (1 + z.re) (by linarith) (by linarith)
  have hn : Summable (fun m : ℕ => g z (m : ℤ)) := by
    refine Summable.of_norm_bounded_eventually_nat (g := fun m : ℕ => C * (m:ℝ) ^ (-(1 + z.re)))
      ((Real.summable_nat_rpow.2 (by linarith)).mul_left C) ?_
    filter_upwards [eventually_ge_atTop 1] with m hm using h m hm
  exact Summable.of_nat_of_neg hn (by simpa only [g_neg] using hn)

lemma g_tendsto (z : ℂ) (hz : -(1/2) < z.re) : Tendsto (fun m : ℕ => g z (m : ℤ)) atTop (𝓝 0) := by
  obtain ⟨C, hC, h⟩ := g_bound z ((1 + 2 * z.re) / 2) (by linarith) (by linarith)
  have h1 : Tendsto (fun m : ℕ => C * (m:ℝ) ^ (-((1 + 2 * z.re) / 2))) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (y := (1 + 2 * z.re) / 2) (by linarith)).comp
      tendsto_natCast_atTop_atTop).const_mul C
  refine squeeze_zero_norm' ?_ h1
  filter_upwards [eventually_ge_atTop 1] with m hm using h m hm

/-- summable error terms: `g m / (m+1+z)` -/
lemma summable_err (z : ℂ) (hz : -(1/2) < z.re) :
    Summable (fun m : ℕ => ‖g z (m : ℤ) / (z + m + 1)‖) := by
  set p := (1 + 2 * z.re) / 2 with hp
  obtain ⟨C, hC, h⟩ := g_bound z p (by linarith) (by linarith)
  refine Summable.of_norm_bounded_eventually_nat (g := fun m : ℕ => (2 * C) * (m:ℝ) ^ (-(1 + p)))
      ((Real.summable_nat_rpow.2 (by linarith)).mul_left _) ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have h1 : (m:ℝ) / 2 ≤ ‖z + m + 1‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    simp; linarith
  rw [norm_norm, norm_div]
  calc ‖g z m‖ / ‖z + m + 1‖ ≤ (C * (m:ℝ) ^ (-p)) / ((m:ℝ) / 2) := by
        gcongr
        exact h m hm
    _ = _ := by
        rw [neg_add, Real.rpow_add (by linarith), Real.rpow_neg_one]; field_simp

lemma pair_eq (z : ℂ) (hz : -(1/2) < z.re) (m : ℕ) :
    g z (m : ℤ) + g z ((m : ℤ) + 1) = (2 * z + 1) * (g z (m : ℤ) / (z + m + 1)) := by
  have h := g_rec z m
  have hne := ne_succ z hz m
  push_cast at h
  field_simp
  linear_combination h

lemma summable_pair (z : ℂ) (hz : -(1/2) < z.re) :
    Summable (fun m : ℤ => g z m + g z (m + 1)) := by
  have hn : Summable (fun m : ℕ => g z (m : ℤ) + g z ((m : ℤ) + 1)) := by
    simp only [pair_eq z hz]
    exact (Summable.of_norm (summable_err z hz)).mul_left _
  refine Summable.of_nat_of_neg_add_one hn ?_
  refine hn.congr fun m => ?_
  have e : (-((m:ℤ) + 1) + 1) = -(m:ℤ) := by ring
  rw [e, g_neg, g_neg, add_comm]

lemma summable_step (z : ℂ) (hz : -(1/2) < z.re) (n : ℕ) (hn : Odd n) :
    Summable (fun m : ℤ => g z m + g z (m + n)) := by
  obtain ⟨r, rfl⟩ := hn
  induction r with
  | zero => simpa using summable_pair z hz
  | succ r ih =>
    have h0 := summable_pair z hz
    have h1 := (Equiv.addRight ((2 * r + 1 : ℕ) : ℤ)).summable_iff.2 h0
    have h2 := (Equiv.addRight ((2 * r + 2 : ℕ) : ℤ)).summable_iff.2 h0
    refine ((ih.sub h1).add h2).congr fun m => ?_
    simp only [Function.comp, Equiv.coe_addRight]
    push_cast
    ring_nf


/-- root filter: a continuous 2π-periodic function with summable Fourier coefficients -/
lemma filter_sum (Φ : ℝ → ℂ) (hc : Continuous Φ) (hp : Function.Periodic Φ (2 * Real.pi))
    (a : ℤ → ℂ) (ha : ∀ m : ℤ, ∫ t in (-Real.pi)..Real.pi, Complex.exp (-(m * t * Complex.I)) * Φ t
      = 2 * Real.pi * a m) (hs : Summable a) (n : ℕ) (hn : 1 ≤ n) :
    HasSum (fun k : ℤ => a (k * n)) ((∑ j ∈ Finset.range n, Φ (2 * (Real.pi * j / n))) / n) := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let f : C(AddCircle (2 * Real.pi), ℂ) := ⟨hp.lift, hc.quotient_lift _⟩
  have hfx : ∀ x : ℝ, f (x : AddCircle (2 * Real.pi)) = Φ x := fun x => hp.lift_coe x
  have hco : ∀ m : ℤ, fourierCoeff f m = a m := by
    intro m
    rw [fourierCoeff_eq_intervalIntegral f m (-Real.pi)]
    have e : -Real.pi + 2 * Real.pi = Real.pi := by ring
    rw [e]
    have e2 : ∀ t : ℝ, (fourier (-m) (t : AddCircle (2 * Real.pi)) : ℂ) • f (t : AddCircle (2 * Real.pi))
        = Complex.exp (-(m * t * Complex.I)) * Φ t := by
      intro t
      rw [hfx, fourier_coe_apply, smul_eq_mul]
      congr 2
      have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      push_cast; field_simp
    simp_rw [e2]
    rw [ha, Complex.real_smul]
    have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    push_cast; field_simp
  have hs' : Summable (fourierCoeff f) := by
    rw [show fourierCoeff f = a from funext hco]; exact hs
  have hF : ∀ x : ℝ, HasSum (fun m : ℤ => a m * Complex.exp (m * x * Complex.I)) (Φ x) := by
    intro x
    have := has_pointwise_sum_fourier_series_of_summable hs' (x : AddCircle (2 * Real.pi))
    rw [hfx] at this
    convert this using 2 with m
    rw [hco, fourier_coe_apply, smul_eq_mul]
    congr 2
    have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    push_cast; field_simp
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have h1 := (hasSum_sum (s := Finset.range n) fun j _ => hF (2 * (Real.pi * j / n))).div_const (n : ℂ)
  have key : ∀ m : ℤ, (∑ j ∈ Finset.range n,
      a m * Complex.exp (m * ((2 * (Real.pi * j / n) : ℝ) : ℂ) * Complex.I)) / n
        = if (n : ℤ) ∣ m then a m else 0 := by
    intro m
    set w := Complex.exp (2 * Real.pi * Complex.I * m / n) with hw
    have e : ∀ j : ℕ, Complex.exp (m * ((2 * (Real.pi * j / n) : ℝ) : ℂ) * Complex.I) = w ^ j := by
      intro j
      rw [hw, ← Complex.exp_nat_mul]; congr 1; push_cast; field_simp
    simp_rw [e]
    rw [← Finset.mul_sum]
    split_ifs with hd
    · obtain ⟨q, rfl⟩ := hd
      have : w = 1 := by
        rw [hw, Complex.exp_eq_one_iff]
        exact ⟨q, by push_cast; field_simp⟩
      rw [this]; simp; field_simp
    · have hw1 : w ≠ 1 := by
        rw [hw, Ne, Complex.exp_eq_one_iff]
        rintro ⟨q, hq⟩
        apply hd
        refine ⟨q, ?_⟩
        have h2 := Complex.two_pi_I_ne_zero
        have h3 : (m : ℂ) = n * q := by
          field_simp at hq
          have : (2 * Real.pi * Complex.I : ℂ) * m = (2 * Real.pi * Complex.I) * (n * q) := by
            linear_combination (2 * Real.pi * Complex.I : ℂ) * hq
          exact mul_left_cancel₀ h2 this
        exact_mod_cast h3
      have hwn : w ^ n = 1 := by
        rw [hw, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
        exact ⟨m, by field_simp⟩
      rw [geom_sum_eq hw1, hwn]; simp
  simp_rw [key] at h1
  have hinj : Function.Injective (fun k : ℤ => k * (n : ℤ)) :=
    mul_left_injective₀ (by exact_mod_cast (by omega : n ≠ 0))
  rw [← hinj.hasSum_iff] at h1
  · have e : (fun k : ℤ => a (k * n)) =
        (fun i : ℤ => if (n : ℤ) ∣ i then a i else 0) ∘ fun k : ℤ => k * (n : ℤ) := by
      funext k; simp
    rw [e]; exact h1
  · intro m hm
    rw [if_neg]
    rintro ⟨q, rfl⟩
    exact hm ⟨q, by simp [mul_comm]⟩

noncomputable def F (z : ℂ) (t : ℝ) : ℂ := ((4 * Real.cos (t / 2) ^ 2 : ℝ) : ℂ) ^ z

lemma one_add_exp (t : ℝ) : 1 + Complex.exp (t * Complex.I)
    = 2 * Real.cos (t / 2) * Complex.exp ((t / 2 : ℝ) * Complex.I) := by
  have h : Complex.exp (t * Complex.I) = Complex.exp ((t / 2 : ℝ) * Complex.I) ^ 2 := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have h2 : ((Real.sin (t / 2) : ℝ) : ℂ) ^ 2 = 1 - (Real.cos (t / 2) : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, Real.sin_sq]; push_cast; ring
  linear_combination ((Real.sin (t / 2) : ℝ) : ℂ) ^ 2 * Complex.I_sq - h2

lemma norm_one_add_exp (t : ℝ) : ‖1 + Complex.exp (t * Complex.I)‖ = 2 * |Real.cos (t / 2)| := by
  rw [one_add_exp, norm_mul, Complex.norm_exp_ofReal_mul_I, norm_mul, Complex.norm_real]; simp

lemma F_periodic (z : ℂ) : Function.Periodic (F z) (2 * Real.pi) := by
  intro t
  unfold F
  have : (t + 2 * Real.pi) / 2 = t / 2 + Real.pi := by ring
  rw [this, Real.cos_add_pi, neg_sq]

lemma F_neg (z : ℂ) (t : ℝ) : F z (-t) = F z t := by
  unfold F; rw [neg_div, Real.cos_neg]

lemma F_contAt (z : ℂ) (t : ℝ) (h : 0 < z.re ∨ Real.cos (t / 2) ≠ 0) : ContinuousAt (F z) t := by
  have h1 : ContinuousAt (fun x : ℝ => (x : ℂ) ^ z) (4 * Real.cos (t / 2) ^ 2) :=
    Complex.continuousAt_ofReal_cpow_const _ _ (h.imp id fun h => by positivity)
  have h2 : ContinuousAt (fun t : ℝ => 4 * Real.cos (t / 2) ^ 2) t := by fun_prop
  exact ContinuousAt.comp (f := fun t : ℝ => 4 * Real.cos (t / 2) ^ 2) h1 h2

lemma qF_cont (z : ℂ) (hz : -(1/2) < z.re) (q : ℝ → ℂ) (hq : Continuous q) (K : ℝ) (hK : 0 ≤ K)
    (hb : ∀ t, ‖q t‖ ≤ K * ‖1 + Complex.exp (t * Complex.I)‖) :
    Continuous (fun t => q t * F z t) := by
  rw [continuous_iff_continuousAt]
  intro t
  by_cases h : Real.cos (t / 2) = 0
  · have hq0 : ∀ s, Real.cos (s / 2) = 0 → q s = 0 := by
      intro s hs
      have := hb s
      rw [norm_one_add_exp, hs] at this
      simpa using this
    have hbd : ∀ s, ‖q s * F z s‖ ≤ K * (4 * Real.cos (s / 2) ^ 2) ^ (1 / 2 + z.re) := by
      intro s
      by_cases hs : Real.cos (s / 2) = 0
      · rw [hq0 s hs]; simp; positivity
      · have hpos : 0 < 4 * Real.cos (s / 2) ^ 2 := by positivity
        rw [norm_mul, F, Complex.norm_cpow_eq_rpow_re_of_pos hpos, Real.rpow_add hpos,
          ← Real.sqrt_eq_rpow, ← mul_assoc]
        gcongr
        refine (hb s).trans (le_of_eq ?_)
        rw [norm_one_add_exp]
        congr 1
        rw [show 4 * Real.cos (s / 2) ^ 2 = (2 * |Real.cos (s / 2)|) ^ 2 by
          rw [mul_pow, sq_abs]; norm_num, Real.sqrt_sq (by positivity)]
    have hlim : Tendsto (fun s : ℝ => K * (4 * Real.cos (s / 2) ^ 2) ^ (1 / 2 + z.re)) (𝓝 t) (𝓝 0) := by
      have hc : Continuous (fun s : ℝ => K * (4 * Real.cos (s / 2) ^ 2) ^ (1 / 2 + z.re)) := by
        refine continuous_const.mul (Continuous.rpow_const (by fun_prop) fun s => Or.inr (by linarith))
      have := hc.tendsto t
      rw [h] at this
      simpa [Real.zero_rpow (by linarith : (1 / 2 + z.re) ≠ 0),
        Real.zero_rpow (by linarith : (2⁻¹ + z.re) ≠ 0)] using this
    change Tendsto _ _ (𝓝 (q t * F z t))
    rw [hq0 t h, zero_mul]
    exact squeeze_zero_norm hbd hlim
  · exact hq.continuousAt.mul (F_contAt z t (Or.inr h))

lemma cos_pos' {t : ℝ} (ht : t ∈ Set.Ioo (-Real.pi) Real.pi) : 0 < Real.cos (t / 2) := by
  apply Real.cos_pos_of_mem_Ioo; constructor <;> linarith [ht.1, ht.2]

lemma F_deriv (z : ℂ) (t : ℝ) (ht : t ∈ Set.Ioo (-Real.pi) Real.pi) :
    ∃ F' : ℂ, HasDerivAt (F z) F' t ∧ (1 + Complex.exp (t * Complex.I)) * F'
      = Complex.I * z * (Complex.exp (t * Complex.I) - 1) * F z t := by
  have hc := cos_pos' ht
  have h1 : HasDerivAt (fun t : ℝ => (4 * Real.cos (t / 2) ^ 2 : ℝ))
      (-(4 * Real.cos (t / 2) * Real.sin (t / 2))) t := by
    have := (((Real.hasDerivAt_cos (t / 2)).comp t ((hasDerivAt_id t).div_const 2)).pow 2).const_mul 4
    exact this.congr_deriv (by simp; ring)
  have h2 := h1.ofReal_comp
  have hsl : ((4 * Real.cos (t / 2) ^ 2 : ℝ) : ℂ) ∈ Complex.slitPlane :=
    Complex.ofReal_mem_slitPlane.2 (by positivity)
  have h3 := HasDerivAt.comp (h₂ := fun x : ℂ => x ^ z) t
    ((hasDerivAt_id' (((4 * Real.cos (t / 2) ^ 2 : ℝ)) : ℂ)).cpow_const (c := z) hsl) h2
  refine ⟨_, h3, ?_⟩
  have hne : ((4 * Real.cos (t / 2) ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (4 * Real.cos (t / 2) ^ 2 : ℝ) ≠ 0)
  have hcne : ((Real.cos (t / 2) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  rw [Complex.cpow_sub _ _ hne, Complex.cpow_one]
  have e1 : Complex.exp (t * Complex.I) - 1
      = 2 * Complex.I * Real.sin (t / 2) * Complex.exp ((t / 2 : ℝ) * Complex.I) := by
    have h := one_add_exp t
    have h5 : Complex.exp (t * Complex.I) - 1 = (1 + Complex.exp (t * Complex.I)) - 2 := by ring
    have h6 : Complex.exp ((t / 2 : ℝ) * Complex.I) * Complex.exp (-((t / 2 : ℝ) * Complex.I)) = 1 := by
      rw [← Complex.exp_add]; simp
    have h7 : Complex.exp (-((t / 2 : ℝ) * Complex.I)) = Real.cos (t / 2) - Real.sin (t / 2) * Complex.I := by
      rw [← neg_mul, ← Complex.ofReal_neg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg]
      push_cast; ring
    rw [h7] at h6
    rw [h5, h]; linear_combination 2 * h6
  rw [one_add_exp, e1]
  change _ = _ * ((4 * Real.cos (t / 2) ^ 2 : ℝ) : ℂ) ^ z
  generalize ((4 * Real.cos (t / 2) ^ 2 : ℝ) : ℂ) ^ z = W
  push_cast at hcne ⊢
  field_simp
  linear_combination (-z * W * Complex.sin (t / 2)) * Complex.I_sq

lemma beta_point (z : ℂ) (t : ℝ) (ht : t ∈ Set.Ioo (-Real.pi) Real.pi) :
    |Real.cos (t / 2) / 4| • ((((1 + Real.sin (t / 2)) / 2 : ℝ) : ℂ) ^ (z + 1/2 - 1)
      * (1 - (((1 + Real.sin (t / 2)) / 2 : ℝ) : ℂ)) ^ (z + 1/2 - 1))
      = (2 * (16:ℂ) ^ z)⁻¹ * F z t := by
  have hc := cos_pos' ht
  have hs1 := Real.sin_le_one (t / 2)
  have hs2 := Real.neg_one_le_sin (t / 2)
  have e0 : (1 : ℂ) - (((1 + Real.sin (t / 2)) / 2 : ℝ) : ℂ) = ((1 - (1 + Real.sin (t / 2)) / 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [e0, ← Complex.mul_cpow_ofReal_nonneg (by linarith) (by linarith), ← Complex.ofReal_mul]
  have e1 : (1 + Real.sin (t / 2)) / 2 * (1 - (1 + Real.sin (t / 2)) / 2) = (Real.cos (t / 2) / 2) ^ 2 := by
    rw [div_pow, Real.cos_sq']; ring
  rw [e1]
  set c := Real.cos (t / 2) with hcdef
  have hb : (0:ℝ) < (c / 2) ^ 2 := by positivity
  have hbne : (((c / 2) ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have e2 : z + 1 / 2 - 1 = z - ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
  have e3 : (((c / 2) ^ 2 : ℝ) : ℂ) ^ (((1 / 2 : ℝ)) : ℂ) = ((c / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_cpow hb.le, ← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]
  rw [e2, Complex.cpow_sub _ _ hbne, e3]
  have e4 : F z t = (16:ℂ) ^ z * (((c / 2) ^ 2 : ℝ) : ℂ) ^ z := by
    unfold F
    rw [show (4 * Real.cos (t / 2) ^ 2 : ℝ) = 16 * (c / 2) ^ 2 by rw [hcdef]; ring, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (by norm_num) hb.le]
    norm_num
  rw [e4, abs_of_pos (by positivity), Complex.real_smul]
  have h16 : (16:ℂ) ^ z ≠ 0 := by rw [Complex.cpow_def_of_ne_zero (by norm_num)]; exact Complex.exp_ne_zero _
  have hcne : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  generalize (((c / 2) ^ 2 : ℝ) : ℂ) ^ z = W
  push_cast
  field_simp
  ring

lemma img : (fun t : ℝ => (1 + Real.sin (t / 2)) / 2) '' Set.Ioo (-Real.pi) Real.pi = Set.Ioo 0 1 := by
  ext u
  constructor
  · rintro ⟨t, ht, rfl⟩
    have h1 : Real.sin (t / 2) < 1 := by
      rw [← Real.sin_pi_div_two]
      exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [ht.1]) le_rfl (by linarith [ht.2])
    have h2 : -1 < Real.sin (t / 2) := by
      rw [← Real.sin_pi_div_two, ← Real.sin_neg]
      exact Real.sin_lt_sin_of_lt_of_le_pi_div_two le_rfl (by linarith [ht.2]) (by linarith [ht.1])
    constructor <;> dsimp only <;> linarith
  · rintro ⟨h0, h1⟩
    refine ⟨2 * Real.arcsin (2 * u - 1), ⟨?_, ?_⟩, ?_⟩
    · have := Real.neg_pi_div_two_lt_arcsin.2 (by linarith : -1 < 2 * u - 1); linarith
    · have := Real.arcsin_lt_pi_div_two.2 (by linarith : 2 * u - 1 < 1); linarith
    · dsimp only
      rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0), Real.sin_arcsin (by linarith) (by linarith)]
      ring

lemma img_deriv (t : ℝ) : HasDerivAt (fun t : ℝ => (1 + Real.sin (t / 2)) / 2) (Real.cos (t / 2) / 4) t := by
  have := (((Real.hasDerivAt_sin (t / 2)).comp t ((hasDerivAt_id t).div_const 2)).const_add 1).div_const 2
  exact this.congr_deriv (by simp; ring)

lemma img_inj : Set.InjOn (fun t : ℝ => (1 + Real.sin (t / 2)) / 2) (Set.Ioo (-Real.pi) Real.pi) := by
  intro a ha b hb h
  have : Real.sin (a / 2) = Real.sin (b / 2) := by dsimp only at h; linarith
  have := Real.injOn_sin (by constructor <;> linarith [ha.1, ha.2]) (by constructor <;> linarith [hb.1, hb.2]) this
  linarith

lemma F_int (z : ℂ) (hz : -(1/2) < z.re) : IntegrableOn (F z) (Set.Ioo (-Real.pi) Real.pi) ∧
    ∫ t in Set.Ioo (-Real.pi) Real.pi, F z t = (2 * (16:ℂ) ^ z) * Complex.betaIntegral (z + 1/2) (z + 1/2) := by
  have h16 : (2 * (16:ℂ) ^ z) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num)]
    exact mul_ne_zero two_ne_zero (Complex.exp_ne_zero _)
  have hw : 0 < (z + 1/2 : ℂ).re := by simp; linarith
  have hb := Complex.betaIntegral_convergent hw hw
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one, ← img,
    integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
      (fun t _ => (img_deriv t).hasDerivWithinAt) img_inj] at hb
  have hb2 := hb.congr_fun (fun t ht => beta_point z t ht) measurableSet_Ioo
  constructor
  · have : IntegrableOn (fun t => (2 * (16:ℂ) ^ z) * ((2 * (16:ℂ) ^ z)⁻¹ * F z t))
      (Set.Ioo (-Real.pi) Real.pi) := hb2.const_mul (2 * (16:ℂ) ^ z)
    refine this.congr_fun (fun t _ => ?_) measurableSet_Ioo
    dsimp only
    rw [← mul_assoc, mul_inv_cancel₀ h16, one_mul]
  · unfold Complex.betaIntegral
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, ← img,
      integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun t _ => (img_deriv t).hasDerivWithinAt) img_inj,
      setIntegral_congr_fun measurableSet_Ioo (fun t ht => beta_point z t ht), integral_const_mul,
      ← mul_assoc, mul_inv_cancel₀ h16, one_mul]

lemma F_ii (z : ℂ) (hz : -(1/2) < z.re) : IntervalIntegrable (F z) volume (-Real.pi) Real.pi := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith [Real.pi_pos])]
  exact (F_int z hz).1

noncomputable def J (z : ℂ) (m : ℤ) : ℂ :=
  ∫ t in (-Real.pi)..Real.pi, Complex.exp (-(m * t * Complex.I)) * F z t

lemma J_ii (z : ℂ) (hz : -(1/2) < z.re) (m : ℤ) : IntervalIntegrable
    (fun t : ℝ => Complex.exp (-(m * t * Complex.I)) * F z t) volume (-Real.pi) Real.pi :=
  (F_ii z hz).continuousOn_mul (by fun_prop)

lemma J_zero (z : ℂ) (hz : -(1/2) < z.re) : J z 0 = 2 * Real.pi * g z 0 := by
  have hw : 0 < (z + 1/2 : ℂ).re := by simp; linarith
  have h1 := Complex.Gamma_mul_Gamma_eq_betaIntegral hw hw
  have h2 := Complex.Gamma_mul_Gamma_add_half (z + 1/2)
  have hG1 : Complex.Gamma (z + 1) ≠ 0 := by
    apply Complex.Gamma_ne_zero_of_re_pos; simp; linarith
  have hG2 : Complex.Gamma (2 * z + 1) ≠ 0 := by
    apply Complex.Gamma_ne_zero_of_re_pos; simp; linarith
  have e1 : z + 1/2 + 1/2 = z + 1 := by ring
  have e2 : z + 1/2 + (z + 1/2) = 2 * z + 1 := by ring
  have e3 : 2 * (z + 1/2) = 2 * z + 1 := by ring
  have e4 : 1 - (2 * z + 1) = -(2 * z) := by ring
  rw [e2] at h1
  rw [e1, e3, e4] at h2
  have hJ : J z 0 = (2 * (16:ℂ) ^ z) * Complex.betaIntegral (z + 1/2) (z + 1/2) := by
    rw [← (F_int z hz).2]
    unfold J
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), integral_Ioc_eq_integral_Ioo]
    simp
  rw [hJ]
  have h16 : (16:ℂ) ^ z * ((2:ℂ) ^ (-(2 * z))) ^ 2 = 1 := by
    have h5 : (4:ℂ) ^ z = (2:ℂ) ^ z * (2:ℂ) ^ z := by
      have := Complex.mul_cpow_ofReal_nonneg (a := 2) (b := 2) (by norm_num) (by norm_num) z
      norm_num at this; exact this
    have h6 : (16:ℂ) ^ z = (4:ℂ) ^ z * (4:ℂ) ^ z := by
      have := Complex.mul_cpow_ofReal_nonneg (a := 4) (b := 4) (by norm_num) (by norm_num) z
      norm_num at this; exact this
    have h7 : (2:ℂ) ^ (-(2 * z)) = (((2:ℂ) ^ z) ^ 2)⁻¹ := by
      rw [Complex.cpow_neg, ← Complex.cpow_nat_mul]; norm_num
    have h8 : (2:ℂ) ^ z ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero two_ne_zero]; exact Complex.exp_ne_zero _
    rw [h6, h5, h7]; field_simp
  have hpi : ((Real.sqrt Real.pi : ℝ) : ℂ) ^ 2 = Real.pi := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt Real.pi_pos.le]
  unfold g
  simp only [Int.cast_zero, sub_zero, add_zero]
  rw [mul_div_assoc', eq_div_iff (mul_ne_zero hG1 hG1)]
  apply mul_right_cancel₀ hG2
  have h3 := congrArg (· ^ 2) h2
  linear_combination (-2 * (16:ℂ) ^ z * Complex.Gamma (z+1) ^ 2) * h1 + 2 * (16:ℂ) ^ z * h3
    + 2 * Complex.Gamma (2 * z + 1) ^ 2 * Real.pi * h16
    + 2 * Complex.Gamma (2 * z + 1) ^ 2 * (16:ℂ) ^ z * ((2:ℂ) ^ (-(2 * z))) ^ 2 * hpi

lemma J_rec (z : ℂ) (hz : -(1/2) < z.re) (m : ℤ) : (z + m + 1) * J z (m + 1) = (z - m) * J z m := by
  set H : ℝ → ℂ := fun t => Complex.exp (-(((m + 1 : ℤ) : ℂ) * t * Complex.I)) *
    ((1 + Complex.exp (t * Complex.I)) * F z t) with hH
  have hHc : Continuous H := by
    refine Continuous.mul (by fun_prop) (qF_cont z hz _ (by fun_prop) 1 zero_le_one fun t => ?_)
    rw [one_mul]
  have hder : ∀ t ∈ Set.Ioo (-Real.pi) Real.pi, HasDerivAt H
      (Complex.I * (z - m) * (Complex.exp (-(m * t * Complex.I)) * F z t)
        - Complex.I * (z + m + 1) * (Complex.exp (-(((m + 1 : ℤ) : ℂ) * t * Complex.I)) * F z t)) t := by
    intro t ht
    obtain ⟨F', hF, hF'⟩ := F_deriv z t ht
    have h0 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    have h1 : HasDerivAt (fun t : ℝ => Complex.exp (-(((m + 1 : ℤ) : ℂ) * t * Complex.I)))
        (Complex.exp (-(((m + 1 : ℤ) : ℂ) * t * Complex.I)) * (-(((m + 1 : ℤ) : ℂ) * 1 * Complex.I))) t :=
      (((h0.const_mul _).mul_const _).neg).cexp
    have h2 : HasDerivAt (fun t : ℝ => 1 + Complex.exp (t * Complex.I))
        (Complex.exp (t * Complex.I) * (1 * Complex.I)) t := ((h0.mul_const _).cexp).const_add 1
    have h3 := h1.mul (h2.mul hF)
    refine h3.congr_deriv ?_
    have e : Complex.exp (-(m * t * Complex.I)) = Complex.exp (-(((m + 1 : ℤ) : ℂ) * t * Complex.I)) *
        Complex.exp (t * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [e]
    simp only [Pi.mul_apply]
    push_cast
    linear_combination (Complex.exp (-(((m + 1 : ℂ)) * t * Complex.I))) * hF'
  have i1 := (J_ii z hz m).const_mul (Complex.I * (z - m))
  have i2 := (J_ii z hz (m + 1)).const_mul (Complex.I * (z + m + 1))
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith [Real.pi_pos])
    hHc.continuousOn hder (i1.sub i2)
  have hend : H Real.pi = 0 ∧ H (-Real.pi) = 0 := by
    constructor
    · simp [hH, Complex.exp_pi_mul_I]
    · have : Complex.exp (-(Real.pi * Complex.I)) = -1 := by
        rw [Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
      simp [hH, this]
  rw [hend.1, hend.2, intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at h
  change Complex.I * (z - m) * J z m - Complex.I * (z + m + 1) * J z (m + 1) = _ at h
  apply mul_left_cancel₀ Complex.I_ne_zero
  linear_combination -h

lemma J_neg (z : ℂ) (m : ℤ) : J z (-m) = J z m := by
  unfold J
  have h := intervalIntegral.integral_comp_neg (a := -Real.pi) (b := Real.pi)
    (fun t : ℝ => Complex.exp (-(m * t * Complex.I)) * F z t)
  rw [neg_neg] at h
  rw [← h]
  congr 1; ext t
  rw [F_neg]; push_cast; ring_nf

lemma J_eq (z : ℂ) (hz : -(1/2) < z.re) (m : ℤ) : J z m = 2 * Real.pi * g z m := by
  have hn : ∀ k : ℕ, J z (k : ℤ) = 2 * Real.pi * g z (k : ℤ) := by
    intro k
    induction k with
    | zero => exact J_zero z hz
    | succ k ih =>
      apply mul_left_cancel₀ (ne_succ z hz k)
      have h1 := J_rec z hz k
      have h2 := g_rec_nat z k
      push_cast at h1 h2 ⊢
      rw [h1, ih]; linear_combination (-(2 * Real.pi : ℂ)) * h2
  obtain ⟨k, rfl | rfl⟩ := m.eq_nat_or_neg
  · exact hn k
  · rw [J_neg, g_neg]; exact hn k

/-- partial sums over positive multiples of `n` -/
noncomputable def P (n : ℕ) (z : ℂ) (N : ℕ) : ℂ := ∑ k ∈ Finset.range N, g z (((k + 1 : ℕ) : ℤ) * n)

lemma lim_even (n : ℕ) (z S : ℂ) (h : HasSum (fun k : ℤ => g z (k * n)) S) :
    Tendsto (P n z) atTop (𝓝 ((S - g z 0) / 2)) := by
  have h1 := h.nat_add_neg
  have h2 := (hasSum_nat_add_iff' 1).2 h1
  have h3 := (h2.div_const 2).tendsto_sum_nat
  have e : (S + g z ((0:ℤ) * n) - ∑ i ∈ Finset.range 1, (g z (((i:ℕ):ℤ) * n) + g z (-((i:ℕ):ℤ) * n))) / 2
      = (S - g z 0) / 2 := by simp
  rw [e] at h3
  refine h3.congr fun N => Finset.sum_congr rfl fun k _ => ?_
  rw [neg_mul, g_neg]; ring

lemma lim_odd (n : ℕ) (hn : 1 ≤ n) (z S : ℂ) (hz : -(1/2) < z.re)
    (h : HasSum (fun k : ℤ => g z (k * n) + g z (k * n + n)) (2 * S)) :
    Tendsto (P n z) atTop (𝓝 ((S - g z 0) / 2)) := by
  have h1 := h.nat_add_neg_add_one
  have h2 := (h1.div_const 2).tendsto_sum_nat
  have h3 : Tendsto (fun N : ℕ => g z ((N : ℤ) * n)) atTop (𝓝 0) := by
    have := (g_tendsto z hz).comp (tendsto_id.atTop_mul_const' (by omega : 0 < n))
    refine this.congr fun N => ?_
    simp
  have h4 := ((h2.sub_const (g z 0)).add h3).div_const 2
  have e : (2 * S / 2 - g z 0 + 0) / 2 = (S - g z 0) / 2 := by ring
  rw [e] at h4
  refine h4.congr fun N => ?_
  have key : ∑ k ∈ Finset.range N, (g z (((k:ℕ):ℤ) * n) + g z (((k:ℕ):ℤ) * n + n)
      + (g z ((-(((k:ℕ):ℤ) + 1)) * n) + g z ((-(((k:ℕ):ℤ) + 1)) * n + n))) / 2 = g z 0 + 2 * P n z N - g z ((N:ℤ) * n) := by
    induction N with
    | zero => simp [P]
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, P, P, Finset.sum_range_succ]
      have a1 : (-((N:ℤ) + 1)) * n = -(((N + 1 : ℕ) : ℤ) * n) := by push_cast; ring
      have a2 : -(((N + 1 : ℕ) : ℤ) * n) + n = -((N:ℤ) * n) := by push_cast; ring
      have a3 : (N:ℤ) * n + n = ((N + 1 : ℕ) : ℤ) * n := by push_cast; ring
      rw [a1, a2, a3, g_neg, g_neg]; ring
  rw [key]; ring

lemma sub_ne (z : ℂ) (hx : z.re ≤ 0) (h0 : z ≠ 0) (m : ℕ) : z - m ≠ 0 := by
  intro h
  have h1 : z = m := sub_eq_zero.1 h
  rw [h1] at hx
  simp at hx
  exact h0 (by rw [h1, hx]; simp)

lemma add_ne (z : ℂ) (hG : ∀ m : ℕ, 2 * z ≠ -((m : ℂ) + 1)) (m : ℕ) : z + m + 1 ≠ 0 := by
  intro h
  apply hG (2 * m + 1)
  push_cast
  linear_combination 2 * h

lemma g_zero_ne (z : ℂ) (hG : ∀ m : ℕ, 2 * z ≠ -((m : ℂ) + 1)) : g z 0 ≠ 0 := by
  unfold g
  have h1 : Complex.Gamma (2 * z + 1) ≠ 0 := by
    apply Complex.Gamma_ne_zero
    intro m h; apply hG m; linear_combination h
  have h2 : Complex.Gamma (z + 1) ≠ 0 := by
    apply Complex.Gamma_ne_zero
    intro m h; apply add_ne z hG m; linear_combination h
  simp [h1, h2]

lemma g_ne (z : ℂ) (hG : ∀ m : ℕ, 2 * z ≠ -((m : ℂ) + 1)) (hx : z.re ≤ 0) (h0 : z ≠ 0) (m : ℕ) :
    g z (m : ℤ) ≠ 0 := by
  induction m with
  | zero => exact g_zero_ne z hG
  | succ m ih =>
    intro h
    have := g_rec_nat z m
    rw [h, mul_zero] at this
    exact mul_ne_zero (sub_ne z hx h0 m) ih this.symm

lemma norm_rec (z : ℂ) (m : ℕ) : ‖z + m + 1‖ * ‖g z ((m + 1 : ℕ) : ℤ)‖ = ‖z - m‖ * ‖g z m‖ := by
  rw [← norm_mul, g_rec_nat, norm_mul]

lemma mono_g (z : ℂ) (hG : ∀ m : ℕ, 2 * z ≠ -((m : ℂ) + 1)) (hx : z.re ≤ -(1/2)) :
    Monotone (fun m : ℕ => ‖g z (m : ℤ)‖) := by
  refine monotone_nat_of_le_succ fun m => ?_
  obtain ⟨n1, n2⟩ := nsq z m
  have hle : ‖z + m + 1‖ ≤ ‖z - m‖ := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [n1, n2]
    have : (0:ℝ) ≤ m := by positivity
    nlinarith
  have hp : 0 < ‖z + m + 1‖ := norm_pos_iff.2 (add_ne z hG m)
  refine le_of_mul_le_mul_left ?_ hp
  rw [norm_rec]; gcongr

lemma mono_mg (z : ℂ) (hG : ∀ m : ℕ, 2 * z ≠ -((m : ℂ) + 1)) (hx : z.re ≤ 0) :
    Monotone (fun m : ℕ => (m : ℝ) * ‖g z (m : ℤ)‖) := by
  refine monotone_nat_of_le_succ fun m => ?_
  obtain ⟨n1, n2⟩ := nsq z m
  have h0 : (0:ℝ) ≤ m := by positivity
  have hle : m * ‖z + m + 1‖ ≤ (m + 1) * ‖z - m‖ := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, mul_pow, n1, n2]
    have a1 : m * |m + 1 + z.re| ≤ (m + 1) * (m - z.re) := by
      rcases abs_cases ((m:ℝ) + 1 + z.re) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> nlinarith
    have a2 : (m * |m + 1 + z.re|) ^ 2 ≤ ((m + 1) * (m - z.re)) ^ 2 := by gcongr
    rw [mul_pow, mul_pow, sq_abs] at a2
    nlinarith [sq_nonneg z.im]
  have hp : 0 < ‖z + m + 1‖ := norm_pos_iff.2 (add_ne z hG m)
  refine le_of_mul_le_mul_left ?_ hp
  calc ‖z + m + 1‖ * (m * ‖g z m‖) = (m * ‖z + m + 1‖) * ‖g z m‖ := by ring
    _ ≤ ((m + 1) * ‖z - m‖) * ‖g z m‖ := by gcongr
    _ = (m + 1) * (‖z + m + 1‖ * ‖g z ((m + 1 : ℕ) : ℤ)‖) := by rw [norm_rec]; ring
    _ = _ := by push_cast; ring

lemma P_term (n : ℕ) (z s : ℂ) (h : Tendsto (P n z) atTop (𝓝 s)) :
    Tendsto (fun k : ℕ => g z (((k + 1 : ℕ) : ℤ) * n)) atTop (𝓝 0) := by
  have h1 := (h.comp (tendsto_add_atTop_nat 1)).sub h
  rw [sub_self] at h1
  refine h1.congr fun k => ?_
  simp [P, Finset.sum_range_succ]

lemma div_low (n : ℕ) (hn : 1 ≤ n) (z s : ℂ) (hG : ∀ m : ℕ, 2 * z ≠ -((m : ℂ) + 1))
    (hx : z.re ≤ -(1/2)) : ¬ Tendsto (P n z) atTop (𝓝 s) := by
  intro h
  have h1 := (P_term n z s h).norm
  rw [norm_zero] at h1
  have h2 : ‖g z ((0 : ℕ) : ℤ)‖ ≤ 0 := by
    refine ge_of_tendsto' h1 fun k => ?_
    have := mono_g z hG hx (Nat.zero_le ((k + 1) * n))
    simpa using this
  exact g_zero_ne z hG (by simpa using h2)

lemma no_harm (a : ℕ → ℂ) (L s : ℂ) (hL : L ≠ 0)
    (h1 : Tendsto (fun k : ℕ => (k : ℂ) * a k) atTop (𝓝 L))
    (h2 : Tendsto (fun K => ∑ k ∈ Finset.range K, a k) atTop (𝓝 s)) : False := by
  have h3 : Tendsto (fun k : ℕ => (k : ℝ) * (a k / L).re) atTop (𝓝 1) := by
    have := (Complex.continuous_re.tendsto _).comp (h1.div_const L)
    rw [div_self hL, Complex.one_re] at this
    refine this.congr fun k => ?_
    simp only [Function.comp]
    rw [mul_div_assoc, ← Complex.ofReal_natCast, Complex.re_ofReal_mul]
  have h4 : Tendsto (fun K => ∑ k ∈ Finset.range K, (a k / L).re) atTop (𝓝 (s / L).re) := by
    have := (Complex.continuous_re.tendsto _).comp (h2.div_const L)
    refine this.congr fun k => ?_
    simp only [Function.comp]
    rw [Finset.sum_div, Complex.re_sum]
  obtain ⟨M, hM⟩ := eventually_atTop.1 (h3.eventually (lt_mem_nhds (by norm_num : (1/2:ℝ) < 1)))
  set b : ℕ → ℝ := fun k => (a (k + (M + 1)) / L).re with hb
  have hlow : ∀ k : ℕ, (1/2) * (1 / ((k + (M + 1) : ℕ) : ℝ)) ≤ b k := by
    intro k
    have h := hM (k + (M + 1)) (by omega)
    have hp : (0:ℝ) < ((k + (M + 1) : ℕ) : ℝ) := by positivity
    rw [mul_one_div, div_le_iff₀ hp]
    simp only [hb]; nlinarith
  have hbs : Summable b := by
    have h5 := (h4.comp (tendsto_add_atTop_nat (M + 1))).sub_const (∑ k ∈ Finset.range (M + 1), (a k / L).re)
    refine ((hasSum_iff_tendsto_nat_of_nonneg (fun k => le_trans (by positivity) (hlow k)) _).2 (h5.congr fun K => ?_)).summable
    simp only [Function.comp, hb]
    rw [add_comm K, Finset.sum_range_add]
    simp only [add_comm (M + 1)]
    ring
  have h6 : Summable (fun k : ℕ => (1/2:ℝ) * (1 / ((k + (M + 1) : ℕ) : ℝ))) :=
    Summable.of_nonneg_of_le (fun k => by positivity) hlow hbs
  have h7 := (summable_mul_left_iff (by norm_num : (1/2:ℝ) ≠ 0)).1 h6
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff (f := fun k : ℕ => 1 / (k : ℝ)) (M + 1)).1 h7)

lemma div_even (n : ℕ) (hn : 1 ≤ n) (he : Even n) (z s : ℂ) (hG : ∀ m : ℕ, 2 * z ≠ -((m : ℂ) + 1))
    (hx : z.re ≤ 0) (hx' : -(1/2) < z.re) (h0 : z ≠ 0) : ¬ Tendsto (P n z) atTop (𝓝 s) := by
  intro h
  set b : ℕ → ℂ := fun m => (-1) ^ m * g z (m : ℤ) with hb
  have hrec : ∀ m : ℕ, (z + m + 1) * b (m + 1) = (m - z) * b m := by
    intro m
    have := g_rec_nat z m
    simp only [hb]; rw [pow_succ]; linear_combination (-(-1) ^ m) * this
  have hE : Summable (fun m : ℕ => b m / (z + m + 1)) := by
    refine Summable.of_norm ((summable_err z hx').congr fun m => ?_)
    simp [hb]
  have hstep : ∀ m : ℕ, b (m + 1) - b m = -(1 + 2 * z) * (b m / (z + m + 1)) := by
    intro m
    have h1 := hrec m
    have h2 := ne_succ z hx' m
    field_simp; linear_combination h1
  have hbk : ∀ k : ℕ, b (k * n) = g z ((k : ℤ) * n) := by
    intro k
    simp only [hb]; rw [(he.mul_left k).neg_one_pow]; simp
  -- partial sums of a
  have ha : Tendsto (fun K => ∑ k ∈ Finset.range K, b (k * n)) atTop (𝓝 (s + g z 0)) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    refine (h.add_const (g z 0)).congr fun K => ?_
    rw [Finset.sum_range_succ']
    simp only [hbk, P]; simp
  have hblock : ∀ i : ℕ, ∃ t, Tendsto (fun K => ∑ k ∈ Finset.range K, b (k * n + i)) atTop (𝓝 t) := by
    intro i
    induction i with
    | zero => exact ⟨_, ha⟩
    | succ i ih =>
      obtain ⟨t, ht⟩ := ih
      have hinj : Function.Injective (fun k : ℕ => k * n + i) := by
        intro a b hab
        have : a * n = b * n := by simpa using hab
        exact Nat.eq_of_mul_eq_mul_right (by omega) this
      have h1 := ((hE.comp_injective hinj).mul_left (-(1 + 2 * z))).hasSum.tendsto_sum_nat
      refine ⟨_, (ht.add h1).congr fun K => ?_⟩
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have := hstep (k * n + i)
      simp only [Function.comp]
      rw [← this, add_assoc (k * n) i 1]; ring
  choose t ht using hblock
  have hB : Tendsto (fun K => ∑ m ∈ Finset.range (K * n), b m) atTop (𝓝 (∑ i ∈ Finset.range n, t i)) := by
    refine (tendsto_finsetSum (Finset.range n) fun i _ => ht i).congr fun K => ?_
    rw [Finset.sum_comm]
    induction K with
    | zero => simp
    | succ K ih => rw [Finset.sum_range_succ, ih, Nat.succ_mul, Finset.sum_range_add]
  have hmul : Tendsto (fun K : ℕ => K * n) atTop atTop := tendsto_id.atTop_mul_const' (by omega : 0 < n)
  have hEE := (hE.mul_left (z * (1 + 2 * z))).hasSum.tendsto_sum_nat.comp hmul
  have hW : ∀ M : ℕ, (M : ℂ) * b M = -2 * z * ∑ m ∈ Finset.range M, b m
      + ∑ m ∈ Finset.range M, z * (1 + 2 * z) * (b m / (z + m + 1)) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have h1 := hrec M
      have h2 := ne_succ z hx' M
      have h3 : ((M:ℂ) + 1) * b (M + 1) = M * b M - 2 * z * b M + z * (1 + 2 * z) * (b M / (z + M + 1)) := by
        field_simp; linear_combination ((M:ℂ) + 1) * h1
      push_cast
      rw [h3, ih]; ring
  have hL := ((hB.const_mul (-2 * z)).add hEE)
  set L := -2 * z * ∑ i ∈ Finset.range n, t i + ∑' m : ℕ, z * (1 + 2 * z) * (b m / (z + m + 1)) with hLdef
  have hL2 : Tendsto (fun K : ℕ => ((K * n : ℕ) : ℂ) * b (K * n)) atTop (𝓝 L) :=
    hL.congr fun K => (hW (K * n)).symm
  have hL0 : L ≠ 0 := by
    intro hz0
    rw [hz0] at hL2
    have h1 := hL2.norm
    rw [norm_zero] at h1
    have h2 : (1:ℝ) * ‖g z ((1 : ℕ) : ℤ)‖ ≤ 0 := by
      refine ge_of_tendsto h1 ?_
      filter_upwards [eventually_ge_atTop 1] with K hK
      have := mono_mg z hG hx (Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)) : 1 ≤ K * n)
      simp only [hb, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_natCast]
      simpa using this
    have h3 : 0 < ‖g z ((1 : ℕ) : ℤ)‖ := norm_pos_iff.2 (g_ne z hG hx h0 1)
    linarith
  have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  refine no_harm (fun k => b (k * n)) (L / n) _ (div_ne_zero hL0 hnc) ?_ ha
  refine (hL2.div_const (n:ℂ)).congr fun K => ?_
  push_cast; field_simp

/-- the average of `F` over the `n` sample points -/
noncomputable def A (n : ℕ) (z : ℂ) : ℂ := (∑ j ∈ Finset.range n, F z (2 * (Real.pi * j / n))) / n

lemma lim_pos (n : ℕ) (hn : 1 ≤ n) (z : ℂ) (hz : 0 < z.re) :
    Tendsto (P n z) atTop (𝓝 ((A n z - g z 0) / 2)) :=
  lim_even n z _ (filter_sum (F z) (continuous_iff_continuousAt.2 fun t => F_contAt z t (Or.inl hz))
    (F_periodic z) (g z) (fun m => J_eq z (by linarith) m) (summable_g z hz) n hn)

lemma odd_factor (n : ℕ) (hn : Odd n) (w : ℂ) (hw : ‖w‖ = 1) : ‖1 + w ^ n‖ ≤ n * ‖1 + w‖ := by
  have h := geom_sum_mul (-w) n
  rw [hn.neg_pow] at h
  have h2 : 1 + w ^ n = (∑ i ∈ Finset.range n, (-w) ^ i) * (1 + w) := by linear_combination h
  rw [h2, norm_mul]
  gcongr
  refine (norm_sum_le _ _).trans ?_
  simp [hw]

lemma exp_per (t : ℝ) (q : ℕ) : Complex.exp (-((q : ℂ) * ((t + 2 * Real.pi : ℝ) : ℂ) * Complex.I))
    = Complex.exp (-((q : ℂ) * t * Complex.I)) := by
  rw [Complex.exp_eq_exp_iff_exists_int]
  exact ⟨-(q : ℤ), by push_cast; ring⟩

lemma lim_odd' (n : ℕ) (hn : Odd n) (z : ℂ) (hz : -(1/2) < z.re) :
    Tendsto (P n z) atTop (𝓝 ((A n z - g z 0) / 2)) := by
  have hn1 : 1 ≤ n := hn.pos
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  apply lim_odd n hn1 z _ hz
  set Φ : ℝ → ℂ := fun t => (1 + Complex.exp (-((n : ℂ) * t * Complex.I))) * F z t with hΦ
  have hc : Continuous Φ := by
    refine qF_cont z hz _ (by fun_prop) n (by positivity) fun t => ?_
    have h1 := odd_factor n hn (Complex.exp (-(t * Complex.I))) (by
      rw [← neg_mul, ← Complex.ofReal_neg]; exact Complex.norm_exp_ofReal_mul_I _)
    have h2 : Complex.exp (-(t * Complex.I)) ^ n = Complex.exp (-((n : ℂ) * t * Complex.I)) := by
      rw [← Complex.exp_nat_mul]; congr 1; ring
    have h3 : ‖1 + Complex.exp (-(t * Complex.I))‖ = ‖1 + Complex.exp (t * Complex.I)‖ := by
      have : 1 + Complex.exp (-(t * Complex.I)) = Complex.exp (-(t * Complex.I)) * (1 + Complex.exp (t * Complex.I)) := by
        rw [mul_add, ← Complex.exp_add]; simp; ring
      rw [this, norm_mul, ← neg_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, one_mul]
    rw [h2, h3] at h1; exact h1
  have hp : Function.Periodic Φ (2 * Real.pi) := by
    intro t
    simp only [hΦ]
    rw [F_periodic z t, exp_per t n]
  have h := filter_sum Φ hc hp (fun m => g z m + g z (m + n)) (fun m => by
      have e : ∀ t : ℝ, Complex.exp (-(m * t * Complex.I)) * Φ t =
          Complex.exp (-(m * t * Complex.I)) * F z t +
          Complex.exp (-(((m + n : ℤ) : ℂ) * t * Complex.I)) * F z t := by
        intro t
        have : Complex.exp (-(((m + n : ℤ) : ℂ) * t * Complex.I)) =
            Complex.exp (-(m * t * Complex.I)) * Complex.exp (-((n : ℂ) * t * Complex.I)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [this]; simp only [hΦ]; ring
      simp_rw [e]
      rw [intervalIntegral.integral_add (J_ii z hz m) (J_ii z hz (m + n))]
      change J z m + J z (m + n) = _
      rw [J_eq z hz, J_eq z hz]; ring) (summable_step z hz n hn) n hn1
  have e : (∑ j ∈ Finset.range n, Φ (2 * (Real.pi * j / n))) / n = 2 * A n z := by
    unfold A
    rw [mul_div_assoc', Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have : Complex.exp (-((n : ℂ) * ((2 * (Real.pi * j / n) : ℝ) : ℂ) * Complex.I)) = 1 := by
      rw [Complex.exp_eq_one_iff]
      exact ⟨-(j : ℤ), by push_cast; field_simp⟩
    simp only [hΦ]; rw [this]; norm_num
  rw [e] at h
  exact h

/-- values at natural arguments -/
lemma g_natural (z m : ℕ) : g (z : ℂ) (m : ℤ) = if m ≤ z then (((2 * z).choose (z - m) : ℕ) : ℂ) else 0 := by
  unfold g
  split_ifs with h
  · have e1 : (2 * (z : ℂ) + 1) = ((2 * z : ℕ) : ℂ) + 1 := by push_cast; ring
    have e2 : (z : ℂ) - ((m : ℤ) : ℂ) + 1 = ((z - m : ℕ) : ℂ) + 1 := by push_cast [Nat.cast_sub h]; ring
    have e3 : (z : ℂ) + ((m : ℤ) : ℂ) + 1 = ((z + m : ℕ) : ℂ) + 1 := by push_cast; ring
    rw [e1, e2, e3, Complex.Gamma_nat_eq_factorial, Complex.Gamma_nat_eq_factorial,
      Complex.Gamma_nat_eq_factorial, Nat.cast_choose ℂ (by omega : z - m ≤ 2 * z)]
    congr 4; omega
  · have e2 : (z : ℂ) - ((m : ℤ) : ℂ) + 1 = -((m - z - 1 : ℕ) : ℂ) := by
      have : m = z + 1 + (m - z - 1) := by omega
      have h2 := congrArg (fun x : ℕ => (x : ℂ)) this
      push_cast at h2
      push_cast
      linear_combination -h2
    rw [e2, Complex.Gamma_neg_nat_eq_zero]; simp

lemma P_natural (n : ℕ) (hn : 1 ≤ n) (z N : ℕ) (hN : z / n ≤ N) :
    P n (z : ℂ) N = ((∑ k ∈ Finset.Icc 1 (z / n), ((2 * z).choose (z - k * n) : ℝ) : ℝ) : ℂ) := by
  have h1 : P n (z : ℂ) N = ∑ k ∈ Finset.Icc 1 N, g (z : ℂ) (((k * n : ℕ)) : ℤ) := by
    unfold P
    rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (fun k : ℕ => g (z : ℂ) ((k : ℤ) * n)) 0 N 1]
    refine Finset.sum_congr (by ext; simp) fun k _ => by push_cast; rfl
  rw [h1, Complex.ofReal_sum]
  symm
  have hs : Finset.Icc 1 (z / n) ⊆ Finset.Icc 1 N := Finset.Icc_subset_Icc_right hN
  rw [← Finset.sum_subset hs]
  · refine Finset.sum_congr rfl fun k hk => ?_
    rw [g_natural, if_pos ((Nat.le_div_iff_mul_le (by omega)).1 (Finset.mem_Icc.1 hk).2)]
    push_cast; rfl
  · intro k hk hk'
    rw [g_natural, if_neg]
    intro h
    exact hk' (Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hk).1, (Nat.le_div_iff_mul_le (by omega)).2 h⟩)

lemma lim_zero (n : ℕ) (hn : 1 ≤ n) : Tendsto (P n 0) atTop (𝓝 ((A n 0 - g 0 0) / 2)) := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have h1 : A n 0 = 1 := by simp [A, F, hn0]
  have h2 : g 0 0 = 1 := by simp [g]
  rw [h1, h2, sub_self, zero_div]
  refine tendsto_const_nhds.congr fun N => ?_
  have := P_natural n hn 0 N (by simp)
  simpa using this.symm

lemma lim_all (n : ℕ) (hn : 1 ≤ n) (z : ℂ) (h : 0 < z.re ∨ z = 0 ∨ (Odd n ∧ -(1 / 2) < z.re)) :
    Tendsto (P n z) atTop (𝓝 ((A n z - g z 0) / 2)) := by
  rcases h with h | rfl | ⟨h1, h2⟩
  · exact lim_pos n hn z h
  · exact lim_zero n hn
  · exact lim_odd' n h1 z h2

lemma conv_cond (n : ℕ) (hn : 1 ≤ n) (z s : ℂ) (hG : ∀ m : ℕ, 2 * z ≠ -((m : ℂ) + 1))
    (h : Tendsto (P n z) atTop (𝓝 s)) : 0 < z.re ∨ z = 0 ∨ (Odd n ∧ -(1 / 2) < z.re) := by
  by_contra hc
  push Not at hc
  obtain ⟨h1, h2, h3⟩ := hc
  rcases le_or_gt z.re (-(1/2)) with hx | hx
  · exact div_low n hn z s hG hx h
  · rcases Nat.even_or_odd n with he | ho
    · exact div_even n hn he z s hG h1 hx h2 h
    · linarith [h3 ho]

lemma partial_eq (n : ℕ) (z : ℂ) : OMA.S_mo_291946_c2.partialSum n z = P n z := by
  funext N
  unfold OMA.S_mo_291946_c2.partialSum P
  rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (fun k : ℕ => g z ((k : ℤ) * n)) 0 N 1]
  refine Finset.sum_congr (by ext; simp) fun k _ => ?_
  unfold OMA.S_mo_291946_c2.term g
  push_cast; rfl

lemma closed_eq (n : ℕ) (z : ℂ) : OMA.S_mo_291946_c2.closedForm n z = (A n z - g z 0) / 2 := by
  unfold OMA.S_mo_291946_c2.closedForm A g F
  have : ∀ j : ℕ, 2 * (Real.pi * j / n) / 2 = Real.pi * j / n := fun j => by ring
  simp_rw [this]
  simp only [Int.cast_zero, sub_zero, add_zero, sq]

end OMA.P_mo_291946_c2

open OMA.P_mo_291946_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_291946_c2.main := by
  refine ⟨fun n hn z hG => ?_, fun n hn z => ?_⟩
  · rw [partial_eq, closed_eq]
    refine ⟨⟨fun ⟨s, hs⟩ => conv_cond n hn z s hG hs, fun h => ⟨_, lim_all n hn z h⟩⟩, fun s hs => ?_⟩
    exact tendsto_nhds_unique hs (lim_all n hn z (conv_cond n hn z s hG hs))
  · have h0 : 0 < (z : ℂ).re ∨ (z : ℂ) = 0 ∨ (Odd n ∧ -(1 / 2) < (z : ℂ).re) := by
      rcases Nat.eq_zero_or_pos z with rfl | hz
      · right; left; simp
      · left; simpa using hz
    have h1 := lim_all n hn (z : ℂ) h0
    have h2 : Filter.Tendsto (P n (z : ℂ)) Filter.atTop
        (nhds ((∑ k ∈ Finset.Icc 1 (z / n), ((2 * z).choose (z - k * n) : ℝ) : ℝ) : ℂ)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (z / n)] with N hN
      exact (P_natural n hn z N hN).symm
    have h3 := tendsto_nhds_unique h2 h1
    have h4 : A n (z : ℂ) = (((∑ j ∈ Finset.range n, (2 * Real.cos (Real.pi * j / n)) ^ (2 * z)) / n : ℝ) : ℂ) := by
      unfold A F
      rw [Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.cpow_natCast, ← Complex.ofReal_pow, pow_mul,
        show 2 * (Real.pi * j / n) / 2 = Real.pi * j / n by ring]
      congr 2; ring
    have h5 : g (z : ℂ) 0 = (((2 * z).choose z : ℝ) : ℂ) := by
      have := g_natural z 0
      simpa using this
    rw [h4, h5] at h3
    exact_mod_cast h3
