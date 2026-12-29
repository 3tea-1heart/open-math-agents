import OMAStatements.S_mo_353539_c2
import Mathlib
open Filter Topology
open OMA.S_mo_353539_c2
namespace OMA.P_mo_353539_c2

noncomputable def t (α : ℝ) (m : ℕ) : ℝ := (-1) ^ m * Ring.choose α m

lemma t_succ (α : ℝ) (m : ℕ) : ((m : ℝ) + 1) * t α (m + 1) = (m - α) * t α m := by
  have h1 : ((m : ℝ) + 1) * Ring.choose α (m + 1) = (α - m) * Ring.choose α m := by
    rw [Ring.choose_eq_smul, Ring.choose_eq_smul]
    simp only [descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
      Polynomial.smeval_X, Polynomial.smeval_natCast, smul_eq_mul, Nat.factorial_succ]
    have : (m.factorial : ℝ) ≠ 0 := by positivity
    have : (m : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp
    simp
    try ring
  unfold t
  rw [pow_succ]
  linear_combination (-(-1) ^ m) * h1

lemma summable_abs_t {α : ℝ} (hα : 0 < α) : Summable (fun m => |t α m|) := by
  obtain ⟨m0, hm0⟩ := exists_nat_ge α
  rw [← summable_nat_add_iff m0]
  have key : ∀ m : ℕ, α * |t α (m + m0)| =
      ((m + m0 : ℕ) : ℝ) * |t α (m + m0)| - ((m + 1 + m0 : ℕ) : ℝ) * |t α (m + 1 + m0)| := by
    intro m
    have h := congrArg abs (t_succ α (m + m0))
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (a := _ - α)] at h
    · rw [show m + 1 + m0 = m + m0 + 1 by ring]
      push_cast at h ⊢
      linarith
    · push_cast
      have : (0:ℝ) ≤ m := by positivity
      linarith
  have hs : ∀ n : ℕ, ∑ m ∈ Finset.range n, |t α (m + m0)| ≤ (m0 * |t α m0|) / α := by
    intro n
    rw [le_div_iff₀ hα, Finset.sum_mul]
    have : ∀ m ∈ Finset.range n, |t α (m + m0)| * α =
      (fun m : ℕ => ((m + m0 : ℕ) : ℝ) * |t α (m + m0)|) m -
      (fun m : ℕ => ((m + m0 : ℕ) : ℝ) * |t α (m + m0)|) (m + 1) := by
      intro m _
      rw [mul_comm]; exact key m
    rw [Finset.sum_congr rfl this, Finset.sum_range_sub']
    simp only [Nat.zero_add]
    have : 0 ≤ ((n + m0 : ℕ) : ℝ) * |t α (n + m0)| := by positivity
    linarith
  exact summable_of_sum_range_le (fun _ => abs_nonneg _) hs

lemma hasSum_lt (α : ℝ) {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    HasSum (fun m => t α m * x ^ m) ((1 - x) ^ α) := by
  have := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := α)).hasSum (y := -x) (by
    simp only [Metric.mem_eball, edist_zero_right, enorm_neg]
    rw [Real.enorm_eq_ofReal h0]
    simpa using h1)
  simp only [zero_add, binomialSeries_apply] at this
  rw [← sub_eq_add_neg] at this
  have e : (fun m => t α m * x ^ m) =
      fun n => Ring.choose α n • (List.ofFn fun _ : Fin n => -x).prod := by
    funext m
    simp only [t, smul_eq_mul, List.ofFn_const, List.prod_replicate, neg_pow x m]
    ring
  rw [e]; exact this

lemma hasSum_le {α : ℝ} (hα : 0 < α) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    HasSum (fun m => t α m * x ^ m) ((1 - x) ^ α) := by
  rcases h1.lt_or_eq with h | rfl
  · exact hasSum_lt α h0 h
  have hs : Summable (t α) := (summable_abs_t hα).of_abs
  have hA := Real.tendsto_tsum_powerSeries_nhdsWithin_lt hs.hasSum.tendsto_sum_nat
  have hB : Tendsto (fun x : ℝ => (1 - x) ^ α) (𝓝[<] 1) (𝓝 ((1 - 1) ^ α)) := by
    have : ContinuousAt (fun x : ℝ => (1 - x) ^ α) 1 :=
      (continuousAt_const.sub continuousAt_id).rpow_const (Or.inr hα.le)
    exact this.tendsto.mono_left nhdsWithin_le_nhds
  have hC : ∀ᶠ x : ℝ in 𝓝[<] 1, ∑' n, t α n * x ^ n = (1 - x) ^ α := by
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with x hx
    exact (hasSum_lt α hx.1.le hx.2).tsum_eq
  have := tendsto_nhds_unique (hA.congr' hC) hB
  rw [← this]
  simpa using hs.hasSum

lemma t_ne {α : ℝ} (hα : ∀ n : ℕ, α ≠ n) (m : ℕ) : t α m ≠ 0 := by
  induction m with
  | zero => simp [t]
  | succ m ih =>
    intro h
    have := t_succ α m
    rw [h, mul_zero] at this
    rcases mul_eq_zero.1 this.symm with h | h
    · exact hα m (by linarith)
    · exact ih h

/-- the coefficients times a growing geometric factor do not tend to zero -/
lemma not_small {α : ℝ} (hα : ∀ n : ℕ, α ≠ n) {r : ℝ} (hr : 1 < r) :
    ¬ Tendsto (fun m => |t α m| * r ^ m) atTop (𝓝 0) := by
  intro h
  obtain ⟨m0, hm0⟩ := exists_nat_ge ((1 + r * |α|) / (r - 1))
  have hr' : 0 < r - 1 := by linarith
  rw [div_le_iff₀ hr'] at hm0
  have mono : ∀ m, m0 ≤ m → |t α m| * r ^ m ≤ |t α (m+1)| * r ^ (m+1) := by
    intro m hm
    have h2 := congrArg abs (t_succ α m)
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity)] at h2
    have h3 : (m:ℝ) - |α| ≤ |(m:ℝ) - α| := by
      have := le_abs_self ((m:ℝ) - α); have := le_abs_self α; linarith
    have hm' : (m0:ℝ) ≤ m := by exact_mod_cast hm
    have h4 : (m:ℝ) + 1 ≤ r * |(m:ℝ) - α| := by nlinarith
    have h5 : ((m:ℝ)+1) * |t α m| ≤ ((m:ℝ)+1) * (|t α (m+1)| * r) := by
      calc _ ≤ (r * |(m:ℝ) - α|) * |t α m| := by gcongr
        _ = _ := by linear_combination (-r) * h2
    have h6 := le_of_mul_le_mul_left h5 (by positivity)
    rw [pow_succ]
    have : 0 < r ^ m := by positivity
    nlinarith
  have mono2 : ∀ n, |t α m0| * r ^ m0 ≤ |t α (n + m0)| * r ^ (n + m0) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      refine ih.trans ?_
      have := mono (n + m0) (by omega)
      rwa [show n + 1 + m0 = n + m0 + 1 by ring]
  have h7 := ge_of_tendsto' ((tendsto_add_atTop_iff_nat m0).2 h) mono2
  have : 0 < |t α m0| * r ^ m0 := mul_pos (abs_pos.2 (t_ne hα m0)) (by positivity)
  linarith

lemma term_split (k m : ℕ) {s : ℂ} {h : ℝ} (hk : k ≠ 0) :
    1 / (k : ℂ) ^ (s - (m : ℂ) * (h : ℂ)) = 1 / (k : ℂ) ^ s * ((((k : ℝ) ^ h) ^ m : ℝ) : ℂ) := by
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  have e : (k : ℂ) ^ ((m : ℂ) * (h : ℂ)) = ((((k : ℝ) ^ h) ^ m : ℝ) : ℂ) := by
    rw [Complex.cpow_nat_mul, Complex.ofReal_pow, Complex.ofReal_cpow (by positivity)]
    simp
  have : (k : ℂ) ^ s ≠ 0 := by simp [Complex.cpow_eq_zero_iff, hk']
  rw [Complex.cpow_sub _ _ hk', e]
  field_simp

lemma coeff_eq (α : ℝ) (m : ℕ) :
    (-1 : ℂ) ^ m * ((Ring.choose α m : ℝ) : ℂ) = ((t α m : ℝ) : ℂ) := by
  simp [t]

lemma diverges {α : ℝ} (hα : ∀ n : ℕ, α ≠ n) (s : ℂ) (N : ℕ) (hN : 2 ≤ N) (h : ℝ) (hh : 0 < h) :
    ¬ ∃ S : ℂ, Tendsto (glPartial α (zetaPartial N) s h) atTop (𝓝 S) := by
  rintro ⟨S, hS⟩
  have hNpos : (0:ℝ) < N := by positivity
  have hr : 1 < (N : ℝ) ^ h := Real.one_lt_rpow (by exact_mod_cast hN) hh
  have hrpos : (0:ℝ) < (N : ℝ) ^ h := by linarith
  apply not_small hα hr
  have h1 : Tendsto (fun m : ℕ => ((t α m : ℝ) : ℂ) * zetaPartial N (s - (m : ℂ) * (h : ℂ)))
      atTop (𝓝 0) := by
    have := ((tendsto_add_atTop_iff_nat 1).2 hS).sub hS
    rw [sub_self] at this
    refine this.congr fun m => ?_
    simp only [glPartial, Finset.sum_range_succ, coeff_eq]
    ring
  have h2 : Tendsto (fun m : ℕ => zetaPartial N (s - (m : ℂ) * (h : ℂ)) /
      ((((N : ℝ) ^ h) ^ m : ℝ) : ℂ)) atTop (𝓝 (1 / (N : ℂ) ^ s)) := by
    have e : ∀ m : ℕ, zetaPartial N (s - (m : ℂ) * (h : ℂ)) / ((((N : ℝ) ^ h) ^ m : ℝ) : ℂ) =
        ∑ k ∈ Finset.Icc 1 N, 1 / (k : ℂ) ^ s * ((((k : ℝ) ^ h / (N : ℝ) ^ h) ^ m : ℝ) : ℂ) := by
      intro m
      rw [zetaPartial, Finset.sum_div]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [term_split k m (by have := (Finset.mem_Icc.1 hk).1; omega), div_pow]
      push_cast
      ring
    simp only [e]
    have e2 : (1 / (N : ℂ) ^ s) =
        ∑ k ∈ Finset.Icc 1 N, if k = N then 1 / (k : ℂ) ^ s else 0 := by
      rw [Finset.sum_ite_eq']; simp; omega
    rw [e2]
    refine tendsto_finsetSum _ fun k hk => ?_
    split_ifs with hkN
    · subst hkN
      simp [div_self hrpos.ne']
    · have hk2 := Finset.mem_Icc.1 hk
      have hlt : (k : ℝ) ^ h / (N : ℝ) ^ h < 1 := by
        rw [div_lt_one hrpos]
        exact Real.rpow_lt_rpow (by positivity) (by exact_mod_cast lt_of_le_of_ne hk2.2 hkN) hh
      have := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hlt
      have := ((Complex.continuous_ofReal.tendsto 0).comp this).const_mul (1 / (k : ℂ) ^ s)
      simpa using this
  have hne : (1 / (N : ℂ) ^ s) ≠ 0 := by
    have : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    simp [Complex.cpow_eq_zero_iff, this]
  have h3 := (h1.div h2 hne).norm
  rw [zero_div, norm_zero] at h3
  refine h3.congr' ?_
  filter_upwards [h2.eventually_ne hne] with m hm
  have hz : zetaPartial N (s - (m : ℂ) * (h : ℂ)) ≠ 0 := by
    intro h0; apply hm; rw [h0, zero_div]
  simp only [Pi.div_apply]
  rw [mul_div_assoc, div_div_eq_mul_div, mul_div_cancel_left₀ _ hz, norm_mul, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hrpos m)]

lemma summable_log {α : ℝ} (hα : 0 < α) {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun k : ℕ => Real.log k ^ α / (k : ℝ) ^ σ) := by
  set ε := (σ - 1) / 2 / α with hε
  have hεp : 0 < ε := by positivity
  have hs : Summable (fun k : ℕ => (1 / ε) ^ α * (1 / (k : ℝ) ^ ((σ + 1) / 2))) :=
    (Real.summable_one_div_nat_rpow.2 (by linarith)).mul_left _
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) hs
  · have : 0 ≤ Real.log k := Real.log_natCast_nonneg k
    positivity
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [Real.zero_rpow hα.ne', Real.zero_rpow (show (σ+1)/2 ≠ 0 by linarith)]
    have hk' : (0:ℝ) < k := by exact_mod_cast hk
    have h1 : Real.log k ≤ (k:ℝ) ^ ε / ε := Real.log_natCast_le_rpow_div k hεp
    have h2 : Real.log k ^ α ≤ (1 / ε) ^ α * (k:ℝ) ^ ((σ - 1) / 2) := by
      calc _ ≤ ((k:ℝ) ^ ε / ε) ^ α :=
            Real.rpow_le_rpow (Real.log_natCast_nonneg k) h1 hα.le
        _ = _ := by
            rw [div_eq_inv_mul, ← one_div, Real.mul_rpow (by positivity) (by positivity),
              ← Real.rpow_mul hk'.le, hε, div_mul_cancel₀ _ hα.ne']
    rw [div_le_iff₀ (by positivity)]
    calc _ ≤ _ := h2
      _ = _ := by
        rw [mul_assoc, one_div_mul_eq_div, ← Real.rpow_sub hk']
        congr 2; ring

lemma norm_one_div (k : ℕ) {s : ℂ} (hs : 1 < s.re) :
    ‖1 / (k : ℂ) ^ s‖ = 1 / (k : ℝ) ^ s.re := by
  rw [norm_div, norm_one, Complex.norm_natCast_cpow_of_re_ne_zero _ (by linarith)]

set_option maxHeartbeats 800000 in
lemma general {α : ℝ} (hα : 0 < α) (a : ℕ → ℂ) (ha : ∀ k, ‖a k‖ ≤ 1) (f : ℂ → ℂ)
    (hf : ∀ z : ℂ, 1 < z.re → f z = ∑' k : ℕ, a k * (1 / (k : ℂ) ^ z)) (s : ℂ) (hs : 1 < s.re) :
    HasGLDeriv (𝓝[<] 0) α f s (∑' k : ℕ, a k * claimedTerm α s k) := by
  have hsum : Summable (fun k : ℕ => 1 / (k : ℝ) ^ s.re) := Real.summable_one_div_nat_rpow.2 hs
  have hx : ∀ (k : ℕ) (h : ℝ), h < 0 → 0 ≤ (k : ℝ) ^ h ∧ (k : ℝ) ^ h ≤ 1 := by
    intro k h hh
    refine ⟨by positivity, ?_⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [Real.zero_rpow hh.ne]
    · exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hk) hh.le
  refine ⟨fun h => ∑' k : ℕ, a k * (1 / (k : ℂ) ^ s) * (((1 - (k : ℝ) ^ h) ^ α : ℝ) : ℂ), ?_, ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with h hh
    have hh : h < 0 := hh
    set G : ℕ × ℕ → ℂ := fun p =>
      a p.1 * (1 / (p.1 : ℂ) ^ s) * ((t α p.2 * ((p.1 : ℝ) ^ h) ^ p.2 : ℝ) : ℂ) with hG
    have hGs : Summable G := by
      refine Summable.of_norm_bounded (hsum.mul_of_nonneg (summable_abs_t hα)
        (fun k => by positivity) (fun m => abs_nonneg _)) ?_
      rintro ⟨k, m⟩
      simp only [hG]
      rw [norm_mul, norm_mul, norm_one_div k hs, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (pow_nonneg (hx k h hh).1 m)]
      have h1 : ((k : ℝ) ^ h) ^ m ≤ 1 := pow_le_one₀ (hx k h hh).1 (hx k h hh).2
      have h2 : 0 ≤ 1 / (k : ℝ) ^ s.re := by positivity
      calc _ ≤ 1 * (1 / (k : ℝ) ^ s.re) * (|t α m| * 1) := by
            gcongr; exact ha k
        _ = _ := by ring
    have hrow : ∀ k, HasSum (fun m => G (k, m))
        (a k * (1 / (k : ℂ) ^ s) * (((1 - (k : ℝ) ^ h) ^ α : ℝ) : ℂ)) := by
      intro k
      have h1 := hasSum_le hα (hx k h hh).1 (hx k h hh).2
      have h2 := Complex.hasSum_ofReal.2 h1
      have h3 := h2.mul_left (a k * (1 / (k : ℂ) ^ s))
      simp only [hG]
      exact h3
    have htot := (hGs.hasSum.prod_fiberwise hrow).tsum_eq
    have hcol : ∀ m, HasSum (fun k => G (k, m))
        (((t α m : ℝ) : ℂ) * f (s - (m : ℂ) * (h : ℂ))) := by
      intro m
      have hsm : Summable (fun k => G (k, m)) := hGs.comp_injective (Prod.mk_left_injective m)
      have hre : 1 < (s - (m : ℂ) * (h : ℂ)).re := by
        have : (0:ℝ) ≤ m := by positivity
        simp
        nlinarith
      convert hsm.hasSum using 1
      rw [hf _ hre, ← tsum_mul_left]
      refine tsum_congr fun k => ?_
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · have e1 : s - (m : ℂ) * (h : ℂ) ≠ 0 := by
          intro h0; rw [h0] at hre; norm_num at hre
        have e2 : s ≠ 0 := by
          intro h0; rw [h0] at hs; norm_num at hs
        simp [hG, Complex.zero_cpow e1, Complex.zero_cpow e2]
      · rw [term_split k m hk.ne']
        simp only [hG]
        push_cast
        ring
    have hfin := ((Equiv.prodComm ℕ ℕ).hasSum_iff.2 hGs.hasSum).prod_fiberwise hcol
    rw [htot]
    refine hfin.tendsto_sum_nat.congr fun M => ?_
    simp only [glPartial, coeff_eq]
  · have hdom := tendsto_tsum_of_dominated_convergence (𝓕 := 𝓝[<] (0:ℝ))
      (f := fun (h : ℝ) (k : ℕ) => a k * (1 / (k : ℂ) ^ s) *
        (Complex.exp (Complex.I * Real.pi * α) * ((((1 - (k : ℝ) ^ h) / (-h)) ^ α : ℝ) : ℂ)))
      (g := fun k => a k * claimedTerm α s k) (summable_log hα hs) ?_ ?_
    · refine hdom.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with h hh
      have hh : h < 0 := hh
      rw [← tsum_mul_left]
      refine tsum_congr fun k => ?_
      have e1 : (((1 / h : ℝ) : ℂ) ^ (α : ℂ)) =
          Complex.exp (Complex.I * Real.pi * α) * (((1 / (-h)) ^ α : ℝ) : ℂ) := by
        rw [Complex.ofReal_cpow_of_nonpos (by rw [one_div]; exact (inv_lt_zero.2 hh).le),
          Complex.ofReal_cpow (by have : 0 < -h := by linarith
                                  positivity)]
        rw [mul_comm]
        congr 2
        · ring
        · push_cast
          rw [one_div, one_div, inv_neg]
      rw [e1, div_eq_mul_one_div (1 - (k : ℝ) ^ h) (-h), Real.mul_rpow
        (by linarith [(hx k h hh).2]) (by have : 0 < -h := by linarith
                                          positivity)]
      push_cast
      ring
    · intro k
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · have e2 : s ≠ 0 := by
          intro h0; rw [h0] at hs; norm_num at hs
        simp [claimedTerm, Complex.zero_cpow e2]
      have hk' : (0:ℝ) < k := by exact_mod_cast hk
      have hd : HasDerivAt (fun h : ℝ => (k : ℝ) ^ h) (Real.log k) 0 := by
        simpa using (hasDerivAt_id (0:ℝ)).const_rpow hk'
      have h1 : Tendsto (fun h : ℝ => (1 - (k : ℝ) ^ h) / (-h)) (𝓝[<] 0) (𝓝 (Real.log k)) := by
        have := hd.tendsto_slope.mono_left
          (nhdsWithin_mono 0 (fun x (hx : x < 0) => hx.ne) : 𝓝[<] (0:ℝ) ≤ 𝓝[≠] 0)
        refine this.congr fun h => ?_
        rw [slope_def_field, Real.rpow_zero, sub_zero, div_neg, ← neg_div, neg_sub]
      have h2 := h1.rpow_const (p := α) (Or.inr hα.le)
      have h3 := (Complex.continuous_ofReal.tendsto _).comp h2
      have h4 := (h3.const_mul (Complex.exp (Complex.I * Real.pi * α))).const_mul
        (a k * (1 / (k : ℂ) ^ s))
      have e : a k * claimedTerm α s k = a k * (1 / (k : ℂ) ^ s) *
          (Complex.exp (Complex.I * Real.pi * α) * ((Real.log k ^ α : ℝ) : ℂ)) := by
        simp only [claimedTerm]
        ring
      rw [e]
      exact h4
    · filter_upwards [self_mem_nhdsWithin] with h hh k
      have hh : h < 0 := hh
      have hh' : 0 < -h := by linarith
      have hn : ‖Complex.exp (Complex.I * Real.pi * α)‖ = 1 := by
        have : Complex.I * Real.pi * α = ((Real.pi * α : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      have hq : 0 ≤ (1 - (k : ℝ) ^ h) / (-h) := by
        have := (hx k h hh).2
        have : 0 ≤ 1 - (k : ℝ) ^ h := by linarith
        positivity
      rw [norm_mul, norm_mul, norm_mul, hn, norm_one_div k hs, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp [Real.zero_rpow (show s.re ≠ 0 by linarith)]
      have hk' : (0:ℝ) < k := by exact_mod_cast hk
      have hle : (1 - (k : ℝ) ^ h) / (-h) ≤ Real.log k := by
        rw [div_le_iff₀ hh', Real.rpow_def_of_pos hk']
        linarith [Real.add_one_le_exp (Real.log k * h)]
      calc _ ≤ 1 * (1 / (k : ℝ) ^ s.re) * (1 * Real.log k ^ α) := by
            gcongr; exact ha k
        _ = _ := by ring

lemma summable_claimed {α : ℝ} (hα : 0 < α) {s : ℂ} (hs : 1 < s.re) :
    Summable (claimedTerm α s) := by
  have h := (summable_log hα hs)
  have h2 : Summable (fun k : ℕ => (1 / (k : ℂ) ^ s) * ((Real.log k ^ α : ℝ) : ℂ)) := by
    refine Summable.of_norm_bounded h fun k => ?_
    rw [norm_mul, norm_one_div k hs, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
      (Real.rpow_nonneg (Real.log_natCast_nonneg k) α)]
    exact le_of_eq (by ring)
  refine (h2.mul_left (Complex.exp (Complex.I * Real.pi * α))).congr fun k => ?_
  simp only [claimedTerm]; ring

lemma claimed_zero {α : ℝ} (s : ℂ) (hs : 1 < s.re) : claimedTerm α s 0 = 0 := by
  have e2 : s ≠ 0 := by
    intro h0; rw [h0] at hs; norm_num at hs
  simp [claimedTerm, Complex.zero_cpow e2]

lemma claimed_one {α : ℝ} (hα : 0 < α) (s : ℂ) : claimedTerm α s 1 = 0 := by
  simp [claimedTerm, Real.zero_rpow hα.ne']

lemma tsum_shift {α : ℝ} (hα : 0 < α) {s : ℂ} (hs : 1 < s.re) :
    ∑' k : ℕ, claimedTerm α s (k + 2) = ∑' k : ℕ, claimedTerm α s k := by
  rw [← (summable_claimed hα hs).sum_add_tsum_nat_add 2]
  simp [Finset.sum_range_succ, claimed_zero s hs, claimed_one hα s]

end OMA.P_mo_353539_c2

open OMA.P_mo_353539_c2

theorem OMA.solution : type_of% @OMA.S_mo_353539_c2.main := by
  intro α hα
  refine ⟨fun s hs => ⟨(summable_nat_add_iff 2).2 (summable_claimed hα hs), ?_, ?_, ?_⟩,
    fun hn s N hN h hh => diverges hn s N hN h hh⟩
  · rw [tsum_shift hα hs]
    have := general hα (fun _ => 1) (by simp) riemannZeta
      (fun z hz => by simpa using zeta_eq_tsum_one_div_nat_cpow hz) s hs
    simpa using this
  · intro N
    have := general hα (fun k => if k ∈ Finset.Icc 1 N then 1 else 0)
      (fun k => by split_ifs <;> simp) (zetaPartial N)
      (fun z hz => by
        rw [tsum_eq_sum (s := Finset.Icc 1 N) (fun k hk => by rw [if_neg hk, zero_mul])]
        exact Finset.sum_congr rfl fun k hk => by rw [if_pos hk, one_mul]) s hs
    convert this using 1
    rw [tsum_eq_sum (s := Finset.Icc 2 N)]
    · refine Finset.sum_congr rfl fun k hk => ?_
      have := Finset.mem_Icc.1 hk
      rw [if_pos (Finset.mem_Icc.2 ⟨by omega, this.2⟩), one_mul]
    · intro k hk
      by_cases h1 : k = 1
      · rw [h1, claimed_one hα, mul_zero]
      · rw [if_neg, zero_mul]
        intro h2
        have := Finset.mem_Icc.1 h2
        exact hk (Finset.mem_Icc.2 ⟨by omega, this.2⟩)
  · rw [tsum_shift hα hs]
    refine ((tendsto_add_atTop_iff_nat 1).2
      (summable_claimed hα hs).hasSum.tendsto_sum_nat).congr fun N => ?_
    symm
    refine Finset.sum_subset (fun k hk => ?_) (fun k hk2 hk => ?_)
    · have := Finset.mem_Icc.1 hk
      exact Finset.mem_range.2 (by omega)
    · have h3 := Finset.mem_range.1 hk2
      have h4 : k = 0 ∨ k = 1 := by
        by_contra hc
        exact hk (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
      rcases h4 with rfl | rfl
      · exact claimed_zero s hs
      · exact claimed_one hα s
