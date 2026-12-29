import OMAStatements.S_oeis_a091984
import Mathlib

open Real BigOperators

namespace OMA.S_oeis_a091984_Aux

open OMA.S_oeis_a091984

noncomputable def F3 (x : ℝ) : ℝ :=
  x / Real.log x * (1 + 1 / Real.log x + 2 / (Real.log x) ^ 2)

noncomputable def F3Floor (x : ℝ) : ℝ :=
  x / Real.log x * (1 + 1 / Real.log x + (9 / 5 : ℝ) / (Real.log x) ^ 2)

noncomputable def liTerm (u : ℝ) (k : ℕ) : ℝ :=
  u ^ (k + 1) / ((k + 1 : ℝ) * (Nat.factorial (k + 1) : ℝ))

lemma summable_liTerm (u : ℝ) : Summable (liTerm u) := by
  have h1 : Summable (fun k : ℕ => u ^ k / (Nat.factorial k : ℝ)) :=
    Real.summable_pow_div_factorial u
  have h2 : Summable (fun k : ℕ => ‖u‖ ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)) :=
    (Real.summable_pow_div_factorial ‖u‖).comp_injective Nat.succ_injective
  refine Summable.of_norm_bounded h2 (fun k => ?_)
  simp only [liTerm, norm_div, norm_pow, norm_mul, Real.norm_natCast]
  have hk : (1 : ℝ) ≤ (k + 1 : ℝ) := by exact_mod_cast Nat.succ_pos k
  have hfac : (0 : ℝ) < (Nat.factorial (k + 1) : ℝ) := by positivity
  have hden : (Nat.factorial (k + 1) : ℝ) ≤ |(k + 1 : ℝ)| * (Nat.factorial (k + 1) : ℝ) := by
    rw [abs_of_pos (by positivity)]
    nlinarith
  exact div_le_div_of_nonneg_left (by positivity) hfac hden

lemma liTerm_nonneg {u : ℝ} (hu : 0 ≤ u) (k : ℕ) : 0 ≤ liTerm u k := by
  unfold liTerm
  positivity

lemma li_partial_le_li {x : ℝ} (hx : 1 < x) (M : ℕ) :
    Real.eulerMascheroniConstant + Real.log (Real.log x) +
      ∑ k ∈ Finset.range M, liTerm (Real.log x) k ≤ li x := by
  unfold li
  gcongr
  exact Summable.sum_le_tsum (Finset.range M) (fun k _ => liTerm_nonneg (Real.log_pos hx).le k)
    (summable_liTerm (Real.log x))

/-- Derivative of the power series part of `li` is `(exp u - 1) / u`. -/
lemma hasDerivAt_liSeries {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt (fun t : ℝ => ∑' k : ℕ, liTerm t k) ((Real.exp u - 1) / u) u := by
  let f : ℕ → ℝ → ℝ := fun k t => liTerm t k
  let f' : ℕ → ℝ → ℝ := fun k t => t ^ k / (Nat.factorial (k + 1) : ℝ)
  have hbound_pos : ∀ R : ℝ, 0 < R →
      ∀ k : ℕ, ∀ t ∈ Metric.ball (0 : ℝ) R, ‖f' k t‖ ≤ R ^ k / (Nat.factorial k : ℝ) := by
    intro R hR k t ht
    rw [Metric.mem_ball, dist_zero_right] at ht
    simp only [f', norm_div, norm_pow, Real.norm_natCast]
    have hfac1 : (Nat.factorial k : ℝ) ≤ (Nat.factorial (k + 1) : ℝ) := by
      exact_mod_cast Nat.factorial_le (Nat.le_succ k)
    have hpow : ‖t‖ ^ k ≤ R ^ k := pow_le_pow_left₀ (norm_nonneg t) ht.le k
    calc ‖t‖ ^ k / (Nat.factorial (k + 1) : ℝ)
        ≤ R ^ k / (Nat.factorial (k + 1) : ℝ) := by gcongr
      _ ≤ R ^ k / (Nat.factorial k : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hfac1
  let R := |u| + 1
  have hR : 0 < R := by positivity
  have hu_mem : u ∈ Metric.ball (0 : ℝ) R := by
    rw [Metric.mem_ball, dist_zero_right]
    simp [R]
  have hderiv : ∀ k : ℕ, ∀ t : ℝ, HasDerivAt (f k) (f' k t) t := by
    intro k t
    simp only [f, f', liTerm]
    have h1 : HasDerivAt (fun s : ℝ => s ^ (k + 1)) ((k + 1 : ℝ) * t ^ k) t := by
      simpa using hasDerivAt_pow (k + 1) t
    have h2 : HasDerivAt (fun s : ℝ => s ^ (k + 1) / ((k + 1 : ℝ) * (Nat.factorial (k + 1) : ℝ)))
        (((k + 1 : ℝ) * t ^ k) / ((k + 1 : ℝ) * (Nat.factorial (k + 1) : ℝ))) t :=
      h1.div_const _
    convert h2 using 1
    have hk : (k + 1 : ℝ) ≠ 0 := by positivity
    field_simp [hk]
  have htsum := hasDerivAt_tsum_of_isPreconnected (g := f) (g' := f')
    (u := fun k => R ^ k / (Nat.factorial k : ℝ))
    (Real.summable_pow_div_factorial R)
    Metric.isOpen_ball
    (convex_ball (0 : ℝ) R).isPreconnected
    (fun k t _ => hderiv k t)
    (fun k t ht => hbound_pos R hR k t ht)
    hu_mem
    (summable_liTerm u)
    hu_mem
  have hval : (∑' n : ℕ, f' n u) = (Real.exp u - 1) / u := by
    have hexp : Real.exp u = ∑' k : ℕ, u ^ k / (Nat.factorial k : ℝ) := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    rw [hexp, (Real.summable_pow_div_factorial u).tsum_eq_zero_add]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, add_sub_cancel_left]
    rw [← tsum_div_const]
    congr 1; ext k
    simp only [f', pow_succ]
    field_simp [hu]
  rw [hval] at htsum
  exact htsum

lemma hasDerivAt_li {x : ℝ} (hx : 1 < x) : HasDerivAt li (1 / Real.log x) x := by
  have hx0 : 0 < x := by linarith
  have hlog_pos : 0 < Real.log x := Real.log_pos hx
  have hlog_ne : Real.log x ≠ 0 := hlog_pos.ne'
  have h1 : HasDerivAt Real.log (x⁻¹) x := Real.hasDerivAt_log hx0.ne'
  have h2 : HasDerivAt (fun t => Real.log (Real.log t)) (x⁻¹ / Real.log x) x :=
    h1.log hlog_ne
  have h3 : HasDerivAt (fun t => ∑' k : ℕ, liTerm (Real.log t) k)
      (((Real.exp (Real.log x) - 1) / Real.log x) * x⁻¹) x :=
    (hasDerivAt_liSeries hlog_ne).comp x h1
  have h4 : HasDerivAt (fun t => (Real.eulerMascheroniConstant + Real.log (Real.log t)) +
      ∑' k : ℕ, liTerm (Real.log t) k)
      ((0 + x⁻¹ / Real.log x) + ((Real.exp (Real.log x) - 1) / Real.log x) * x⁻¹) x :=
    ((hasDerivAt_const x Real.eulerMascheroniConstant).add h2).add h3
  have hval : (0 + x⁻¹ / Real.log x) + ((Real.exp (Real.log x) - 1) / Real.log x) * x⁻¹ =
      1 / Real.log x := by
    rw [Real.exp_log hx0]
    field_simp [hlog_ne, hx0.ne']
    ring
  rw [hval] at h4
  exact h4

lemma hasDerivAt_F3 {x : ℝ} (hx : 1 < x) :
    HasDerivAt F3 (1 / Real.log x - 6 / (Real.log x) ^ 4) x := by
  have hx0 : 0 < x := by linarith
  have hu : Real.log x ≠ 0 := (Real.log_pos hx).ne'
  have hlog : HasDerivAt Real.log (x⁻¹) x := Real.hasDerivAt_log hx0.ne'
  have hF : F3 = fun t => t / Real.log t + t / (Real.log t) ^ 2 + 2 * t / (Real.log t) ^ 3 := by
    ext t; unfold F3; ring
  rw [hF]
  have hd1 : HasDerivAt (fun t => t / Real.log t)
      ((1 * Real.log x - x * x⁻¹) / (Real.log x) ^ 2) x :=
    (hasDerivAt_id x).div hlog hu
  have hlog2 : HasDerivAt (fun t => (Real.log t) ^ 2) (2 * Real.log x * x⁻¹) x := by
    have h := (hlog.mul hlog).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by
      change (Real.log t) ^ 2 = Real.log t * Real.log t; ring)
    exact h.congr_deriv (by ring)
  have hd2 : HasDerivAt (fun t => t / (Real.log t) ^ 2)
      ((1 * (Real.log x) ^ 2 - x * (2 * Real.log x * x⁻¹)) / ((Real.log x) ^ 2) ^ 2) x :=
    (hasDerivAt_id x).div hlog2 (pow_ne_zero 2 hu)
  have hlog3 : HasDerivAt (fun t => (Real.log t) ^ 3) (3 * (Real.log x) ^ 2 * x⁻¹) x := by
    have h := (hlog2.mul hlog).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by
      change (Real.log t) ^ 3 = (Real.log t) ^ 2 * Real.log t; ring)
    exact h.congr_deriv (by ring)
  have h2id : HasDerivAt (fun t => 2 * t) (2 : ℝ) x := by
    simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
  have hd3 : HasDerivAt (fun t => 2 * t / (Real.log t) ^ 3)
      ((2 * (Real.log x) ^ 3 - 2 * x * (3 * (Real.log x) ^ 2 * x⁻¹)) / ((Real.log x) ^ 3) ^ 2) x :=
    h2id.div hlog3 (pow_ne_zero 3 hu)
  have hsum : HasDerivAt (fun t => t / Real.log t + t / (Real.log t) ^ 2 + 2 * t / (Real.log t) ^ 3)
      ((1 * Real.log x - x * x⁻¹) / (Real.log x) ^ 2 +
        (1 * (Real.log x) ^ 2 - x * (2 * Real.log x * x⁻¹)) / ((Real.log x) ^ 2) ^ 2 +
        (2 * (Real.log x) ^ 3 - 2 * x * (3 * (Real.log x) ^ 2 * x⁻¹)) / ((Real.log x) ^ 3) ^ 2) x :=
    (hd1.add hd2).add hd3
  have hval : (1 * Real.log x - x * x⁻¹) / (Real.log x) ^ 2 +
      (1 * (Real.log x) ^ 2 - x * (2 * Real.log x * x⁻¹)) / ((Real.log x) ^ 2) ^ 2 +
      (2 * (Real.log x) ^ 3 - 2 * x * (3 * (Real.log x) ^ 2 * x⁻¹)) / ((Real.log x) ^ 3) ^ 2 =
      1 / Real.log x - 6 / (Real.log x) ^ 4 := by
    field_simp [hu, hx0.ne']
    ring
  rw [hval] at hsum
  exact hsum

lemma li_sub_F3_mono {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    li a - F3 a ≤ li b - F3 b := by
  have hmono : MonotoneOn (fun x => li x - F3 x) (Set.Ioi 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi 1) ?_ ?_ ?_
    · intro x hx
      exact ((hasDerivAt_li hx).sub (hasDerivAt_F3 hx)).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioi] at hx
      exact ((hasDerivAt_li hx).sub (hasDerivAt_F3 hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ioi] at hx
      have hd : HasDerivAt (fun x => li x - F3 x)
          (1 / Real.log x - (1 / Real.log x - 6 / (Real.log x) ^ 4)) x :=
        (hasDerivAt_li hx).sub (hasDerivAt_F3 hx)
      rw [hd.deriv]
      have hpos : 0 < Real.log x := Real.log_pos hx
      have : 1 / Real.log x - (1 / Real.log x - 6 / (Real.log x) ^ 4) = 6 / (Real.log x) ^ 4 := by ring
      rw [this]
      positivity
  exact hmono ha (ha.trans_le hab) hab

lemma li_mono : MonotoneOn li (Set.Ioi 1) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ioi 1) ?_ ?_ ?_
  · intro x hx; exact (hasDerivAt_li hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    exact (hasDerivAt_li hx).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    rw [(hasDerivAt_li hx).deriv]
    exact div_nonneg zero_le_one (Real.log_pos hx).le

lemma liStep_mono : Monotone liStep := by
  intro a b hab
  unfold liStep
  split_ifs with ha hb hb
  · exact Nat.le_refl 0
  · exact Nat.zero_le _
  · omega
  · have h1 : (1 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 1 < a)
    have h2 : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
    exact Nat.floor_mono (li_mono h1 (h1.trans_le h2) h2)

/-- Lower bound on `li` from `F3` once `a ≥ 1` has `F3 a ≤ li a`. -/
lemma F3_le_li_of_base {a x : ℝ} (ha : 1 < a) (hax : a ≤ x) (hbase : F3 a ≤ li a) :
    F3 x ≤ li x := by
  have := li_sub_F3_mono ha hax
  linarith

/-- Floor-adjusted lower bound: `F3Floor x ≤ ⌊li x⌋₊` when `F3 x ≤ li x` and `x / (log x)^3 ≥ 5`. -/
lemma F3Floor_le_floor_li {x : ℝ} (hx : 1 < x) (hF3 : F3 x ≤ li x)
    (hmargin : 5 * (Real.log x) ^ 3 ≤ x) :
    F3Floor x ≤ (⌊li x⌋₊ : ℝ) := by
  have hlog : 0 < Real.log x := Real.log_pos hx
  have hdiff : F3 x - F3Floor x = (1 / 5 : ℝ) * x / (Real.log x) ^ 3 := by
    unfold F3 F3Floor; ring
  have h1 : 1 ≤ F3 x - F3Floor x := by
    rw [hdiff, le_div_iff₀ (by positivity)]
    linarith
  have hpos : 0 ≤ F3Floor x := by
    unfold F3Floor; positivity
  have hfl : li x - 1 < (⌊li x⌋₊ : ℝ) := Nat.sub_one_lt_floor (li x)
  linarith

private lemma hasDerivAt_log_cayley {s : ℝ} (h1 : 0 < 1 + s) (h2 : 0 < 1 - s) :
    HasDerivAt (fun r => Real.log ((1 + r) / (1 - r))) (2 / (1 - s ^ 2)) s := by
  have hnum : HasDerivAt (fun r : ℝ => 1 + r) 1 s := by
    have h := (hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_id s)
    have hv : (0 : ℝ) + 1 = 1 := by norm_num
    rw [hv] at h
    exact h
  have hden : HasDerivAt (fun r : ℝ => 1 - r) (-1) s := by
    have h := (hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)
    have hv : (0 : ℝ) - 1 = -1 := by norm_num
    rw [hv] at h
    exact h
  have hquot : HasDerivAt (fun r : ℝ => (1 + r) / (1 - r))
      ((1 * (1 - s) - (1 + s) * (-1)) / (1 - s) ^ 2) s :=
    hnum.div hden h2.ne'
  have hlog : HasDerivAt (fun r : ℝ => Real.log ((1 + r) / (1 - r)))
      (((1 * (1 - s) - (1 + s) * (-1)) / (1 - s) ^ 2) / ((1 + s) / (1 - s))) s :=
    hquot.log (div_pos h1 h2).ne'
  have hval : ((1 * (1 - s) - (1 + s) * (-1)) / (1 - s) ^ 2) / ((1 + s) / (1 - s)) =
      2 / (1 - s ^ 2) := by
    have h1s2 : 1 - s ^ 2 ≠ 0 := by nlinarith
    field_simp [h1.ne', h2.ne', h1s2]
    ring
  rw [hval] at hlog
  exact hlog

/-- Exact `log` lower bound via `log((1+t)/(1-t)) ≥ 2 * (t + t^3/3 + t^5/5)` for `t ∈ [0, 1)`. -/
lemma log_one_add_div_one_sub_ge {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    2 * (t + t ^ 3 / 3 + t ^ 5 / 5) ≤ Real.log ((1 + t) / (1 - t)) := by
  have hpoly : ∀ s : ℝ, HasDerivAt (fun r => 2 * (r + r ^ 3 / 3 + r ^ 5 / 5))
      (2 * (1 + s ^ 2 + s ^ 4)) s := by
    intro s
    have h := (((hasDerivAt_id s).add ((hasDerivAt_pow 3 s).div_const 3)).add
      ((hasDerivAt_pow 5 s).div_const 5)).const_mul 2
    have hv : 2 * (1 + (3 * s ^ 2) / 3 + (5 * s ^ 4) / 5) = 2 * (1 + s ^ 2 + s ^ 4) := by ring
    exact h.congr_deriv (by norm_num)
  have hg : MonotoneOn (fun s => Real.log ((1 + s) / (1 - s)) - 2 * (s + s ^ 3 / 3 + s ^ 5 / 5))
      (Set.Ico 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1) ?_ ?_ ?_
    · intro s hs
      have h1 : (0 : ℝ) < 1 + s := by linarith [hs.1]
      have h2 : (0 : ℝ) < 1 - s := by linarith [hs.2]
      exact ((hasDerivAt_log_cayley h1 h2).sub (hpoly s)).continuousAt.continuousWithinAt
    · intro s hs
      have hmem : s ∈ Set.Ioo (0 : ℝ) 1 := by simpa [interior_Ico] using hs
      have h1 : (0 : ℝ) < 1 + s := by linarith [hmem.1]
      have h2 : (0 : ℝ) < 1 - s := by linarith [hmem.2]
      exact ((hasDerivAt_log_cayley h1 h2).sub (hpoly s)).differentiableAt.differentiableWithinAt
    · intro s hs
      have hmem : s ∈ Set.Ioo (0 : ℝ) 1 := by simpa [interior_Ico] using hs
      have h1 : (0 : ℝ) < 1 + s := by linarith [hmem.1]
      have h2 : (0 : ℝ) < 1 - s := by linarith [hmem.2]
      have hd : HasDerivAt (fun r => Real.log ((1 + r) / (1 - r)) - 2 * (r + r ^ 3 / 3 + r ^ 5 / 5))
          (2 / (1 - s ^ 2) - 2 * (1 + s ^ 2 + s ^ 4)) s :=
        (hasDerivAt_log_cayley h1 h2).sub (hpoly s)
      rw [hd.deriv]
      have : 2 / (1 - s ^ 2) - 2 * (1 + s ^ 2 + s ^ 4) = 2 * s ^ 6 / (1 - s ^ 2) := by
        have h1s2 : 1 - s ^ 2 ≠ 0 := by nlinarith
        field_simp [h1s2]
        ring
      rw [this]
      exact div_nonneg (by positivity) (by nlinarith)
  have h0 : (0 : ℝ) ∈ Set.Ico 0 1 := ⟨le_rfl, zero_lt_one⟩
  have h := hg h0 ⟨ht0, ht1⟩ ht0
  simp only [add_zero, sub_zero, div_one, Real.log_one, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_div, mul_zero] at h
  linarith

/-- Exact `log` upper bound via `log((1+t)/(1-t)) ≤ 2 * (t + t^3/3 + t^5 / (5 * (1 - t^2)))`. -/
lemma log_one_add_div_one_sub_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    Real.log ((1 + t) / (1 - t)) ≤ 2 * (t + t ^ 3 / 3 + t ^ 5 / (5 * (1 - t ^ 2))) := by
  have hpoly : ∀ s : ℝ, 0 < 1 - s ^ 2 →
      HasDerivAt (fun r => 2 * (r + r ^ 3 / 3 + r ^ 5 / (5 * (1 - r ^ 2))))
        (2 * (1 + s ^ 2 + (5 * s ^ 4 * (1 - s ^ 2) + 2 * s ^ 6) / (5 * (1 - s ^ 2) ^ 2))) s := by
    intro s h1s2
    have hden : HasDerivAt (fun r : ℝ => 5 * (1 - r ^ 2)) (5 * (-(2 * s))) s := by
      simpa using ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_pow 2 s)).const_mul 5
    have hterm5 : HasDerivAt (fun r : ℝ => r ^ 5 / (5 * (1 - r ^ 2))) _ s :=
      (hasDerivAt_pow 5 s).div hden (by positivity)
    have h := (((hasDerivAt_id s).add ((hasDerivAt_pow 3 s).div_const 3)).add hterm5).const_mul 2
    exact h.congr_deriv (by norm_num; field_simp [h1s2.ne'])
  have hg : MonotoneOn (fun s => 2 * (s + s ^ 3 / 3 + s ^ 5 / (5 * (1 - s ^ 2))) -
      Real.log ((1 + s) / (1 - s))) (Set.Ico 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1) ?_ ?_ ?_
    · intro s hs
      have h1 : (0 : ℝ) < 1 + s := by linarith [hs.1]
      have h2 : (0 : ℝ) < 1 - s := by linarith [hs.2]
      have h1s2 : (0 : ℝ) < 1 - s ^ 2 := by nlinarith
      exact ((hpoly s h1s2).sub (hasDerivAt_log_cayley h1 h2)).continuousAt.continuousWithinAt
    · intro s hs
      have hmem : s ∈ Set.Ioo (0 : ℝ) 1 := by simpa [interior_Ico] using hs
      have h1 : (0 : ℝ) < 1 + s := by linarith [hmem.1]
      have h2 : (0 : ℝ) < 1 - s := by linarith [hmem.2]
      have h1s2 : (0 : ℝ) < 1 - s ^ 2 := by nlinarith
      exact ((hpoly s h1s2).sub (hasDerivAt_log_cayley h1 h2)).differentiableAt.differentiableWithinAt
    · intro s hs
      have hmem : s ∈ Set.Ioo (0 : ℝ) 1 := by simpa [interior_Ico] using hs
      have h1 : (0 : ℝ) < 1 + s := by linarith [hmem.1]
      have h2 : (0 : ℝ) < 1 - s := by linarith [hmem.2]
      have h1s2 : (0 : ℝ) < 1 - s ^ 2 := by nlinarith
      have hd : HasDerivAt (fun r => 2 * (r + r ^ 3 / 3 + r ^ 5 / (5 * (1 - r ^ 2))) -
            Real.log ((1 + r) / (1 - r)))
          (2 * (1 + s ^ 2 + (5 * s ^ 4 * (1 - s ^ 2) + 2 * s ^ 6) / (5 * (1 - s ^ 2) ^ 2)) -
            2 / (1 - s ^ 2)) s :=
        (hpoly s h1s2).sub (hasDerivAt_log_cayley h1 h2)
      rw [hd.deriv]
      have : 2 * (1 + s ^ 2 + (5 * s ^ 4 * (1 - s ^ 2) + 2 * s ^ 6) / (5 * (1 - s ^ 2) ^ 2)) -
          2 / (1 - s ^ 2) = (4 / 5 : ℝ) * s ^ 6 / (1 - s ^ 2) ^ 2 := by
        field_simp [h1s2.ne']
        ring
      rw [this]
      exact div_nonneg (by positivity) (by positivity)
  have h0 : (0 : ℝ) ∈ Set.Ico 0 1 := ⟨le_rfl, zero_lt_one⟩
  have h := hg h0 ⟨ht0, ht1⟩ ht0
  simp only [add_zero, sub_zero, div_one, Real.log_one, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_div, mul_zero, mul_one] at h
  linarith

/-! ## Exact rational Cayley log helpers -/

lemma log_rat_le_pos (p q m tn td : ℕ) (ub : ℝ)
    (htd : 0 < td) (ht : (tn : ℝ) < td)
    (hrel : (p : ℝ) / q = (2 : ℝ) ^ m * ((1 + (tn : ℝ) / td) / (1 - (tn : ℝ) / td)))
    (hub : (m : ℝ) * (6931471808 / 10000000000 : ℝ) +
      2 * (((tn : ℝ) / td) + ((tn : ℝ) / td) ^ 3 / 3 +
        ((tn : ℝ) / td) ^ 5 / (5 * (1 - ((tn : ℝ) / td) ^ 2))) ≤ ub) :
    Real.log ((p : ℝ) / q) ≤ ub := by
  have ht0 : 0 ≤ (tn : ℝ) / td := by positivity
  have ht1 : (tn : ℝ) / td < 1 := (div_lt_one (by positivity)).2 ht
  have h1 : 0 < (1 + (tn : ℝ) / td) / (1 - (tn : ℝ) / td) :=
    div_pos (by linarith) (by linarith)
  rw [hrel, Real.log_mul (by positivity) h1.ne', Real.log_pow]
  have hlog2 : Real.log 2 ≤ (6931471808 / 10000000000 : ℝ) :=
    (Real.log_two_lt_d9).le.trans (by norm_num)
  have hlogt := log_one_add_div_one_sub_le ht0 ht1
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  nlinarith

lemma log_rat_ge_pos (p q m tn td : ℕ) (lb : ℝ)
    (htd : 0 < td) (ht : (tn : ℝ) < td)
    (hrel : (p : ℝ) / q = (2 : ℝ) ^ m * ((1 + (tn : ℝ) / td) / (1 - (tn : ℝ) / td)))
    (hlb : lb ≤ (m : ℝ) * (6931471803 / 10000000000 : ℝ) +
      2 * (((tn : ℝ) / td) + ((tn : ℝ) / td) ^ 3 / 3 +
        ((tn : ℝ) / td) ^ 5 / 5)) :
    lb ≤ Real.log ((p : ℝ) / q) := by
  have ht0 : 0 ≤ (tn : ℝ) / td := by positivity
  have ht1 : (tn : ℝ) / td < 1 := (div_lt_one (by positivity)).2 ht
  have h1 : 0 < (1 + (tn : ℝ) / td) / (1 - (tn : ℝ) / td) :=
    div_pos (by linarith) (by linarith)
  rw [hrel, Real.log_mul (by positivity) h1.ne', Real.log_pow]
  have hlog2 : (6931471803 / 10000000000 : ℝ) ≤ Real.log 2 :=
    (by norm_num : (6931471803 / 10000000000 : ℝ) ≤ 0.6931471803).trans (Real.log_two_gt_d9).le
  have hlogt := log_one_add_div_one_sub_ge ht0 ht1
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  nlinarith

lemma log_rat_le_neg (p q m tn td : ℕ) (ub : ℝ)
    (htd : 0 < td) (ht : (tn : ℝ) < td)
    (hrel : (p : ℝ) / q = (2 : ℝ) ^ m * ((1 - (tn : ℝ) / td) / (1 + (tn : ℝ) / td)))
    (hub : (m : ℝ) * (6931471808 / 10000000000 : ℝ) -
      2 * (((tn : ℝ) / td) + ((tn : ℝ) / td) ^ 3 / 3 +
        ((tn : ℝ) / td) ^ 5 / 5) ≤ ub) :
    Real.log ((p : ℝ) / q) ≤ ub := by
  have ht0 : 0 ≤ (tn : ℝ) / td := by positivity
  have ht1 : (tn : ℝ) / td < 1 := (div_lt_one (by positivity)).2 ht
  have h1 : 0 < (1 - (tn : ℝ) / td) / (1 + (tn : ℝ) / td) :=
    div_pos (by linarith) (by linarith)
  rw [hrel, Real.log_mul (by positivity) h1.ne', Real.log_pow]
  have hinv : Real.log ((1 - (tn : ℝ) / td) / (1 + (tn : ℝ) / td)) =
      -Real.log ((1 + (tn : ℝ) / td) / (1 - (tn : ℝ) / td)) := by
    rw [← Real.log_inv, inv_div]
  rw [hinv]
  have hlog2 : Real.log 2 ≤ (6931471808 / 10000000000 : ℝ) :=
    (Real.log_two_lt_d9).le.trans (by norm_num)
  have hlogt := log_one_add_div_one_sub_ge ht0 ht1
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  nlinarith

lemma log_rat_ge_neg (p q m tn td : ℕ) (lb : ℝ)
    (htd : 0 < td) (ht : (tn : ℝ) < td)
    (hrel : (p : ℝ) / q = (2 : ℝ) ^ m * ((1 - (tn : ℝ) / td) / (1 + (tn : ℝ) / td)))
    (hlb : lb ≤ (m : ℝ) * (6931471803 / 10000000000 : ℝ) -
      2 * (((tn : ℝ) / td) + ((tn : ℝ) / td) ^ 3 / 3 +
        ((tn : ℝ) / td) ^ 5 / (5 * (1 - ((tn : ℝ) / td) ^ 2)))) :
    lb ≤ Real.log ((p : ℝ) / q) := by
  have ht0 : 0 ≤ (tn : ℝ) / td := by positivity
  have ht1 : (tn : ℝ) / td < 1 := (div_lt_one (by positivity)).2 ht
  have h1 : 0 < (1 - (tn : ℝ) / td) / (1 + (tn : ℝ) / td) :=
    div_pos (by linarith) (by linarith)
  rw [hrel, Real.log_mul (by positivity) h1.ne', Real.log_pow]
  have hinv : Real.log ((1 - (tn : ℝ) / td) / (1 + (tn : ℝ) / td)) =
      -Real.log ((1 + (tn : ℝ) / td) / (1 - (tn : ℝ) / td)) := by
    rw [← Real.log_inv, inv_div]
  rw [hinv]
  have hlog2 : (6931471803 / 10000000000 : ℝ) ≤ Real.log 2 :=
    (by norm_num : (6931471803 / 10000000000 : ℝ) ≤ 0.6931471803).trans (Real.log_two_gt_d9).le
  have hlogt := log_one_add_div_one_sub_le ht0 ht1
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  nlinarith

/-! ## Euler-Mascheroni lower bound `0.57 < γ` -/

lemma eulerMascheroniConstant_gt_57_100 : (57 / 100 : ℝ) < Real.eulerMascheroniConstant := by
  have hseq := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant 69
  have hlog70 : Real.log (70 : ℝ) ≤ (42485 / 10000 : ℝ) := by
    have h := log_rat_le_pos 70 1 6 3 67 ((8497 : ℝ) / (2000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    push_cast at h
    linarith
  have hharm : (481855 / 100000 : ℝ) ≤ (harmonic 69 : ℝ) := by
    norm_num [harmonic_succ, harmonic_zero]
  unfold Real.eulerMascheroniSeq at hseq
  have h70 : ((69 : ℕ) : ℝ) + 1 = (70 : ℝ) := by norm_num
  rw [h70] at hseq
  linarith

/-! ## Monotonicity of log(F3Floor(e^u)) for u ≥ 8 -/

lemma hasDerivAt_F3FloorLog {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun t : ℝ => t - Real.log t + Real.log (1 + 1 / t + (9 / 5 : ℝ) / t ^ 2))
      (1 - 1 / u + (-(1 / u ^ 2) - (18 / 5 : ℝ) / u ^ 3) / (1 + 1 / u + (9 / 5 : ℝ) / u ^ 2)) u := by
  have hg_pos : 0 < 1 + 1 / u + (9 / 5 : ℝ) / u ^ 2 := by positivity
  have hinv : HasDerivAt (fun t : ℝ => 1 / t) (-(1 / u ^ 2)) u := by
    have h := (hasDerivAt_inv hu.ne').congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => (one_div t))
    exact h.congr_deriv (by field_simp [hu.ne'])
  have hinv2 : HasDerivAt (fun t : ℝ => (9 / 5 : ℝ) / t ^ 2) (-(18 / 5 : ℝ) / u ^ 3) u := by
    have hpow : HasDerivAt (fun t : ℝ => t ^ 2) (2 * u) u := by
      simpa using hasDerivAt_pow 2 u
    have h := (hasDerivAt_const u (9 / 5 : ℝ)).div hpow (pow_ne_zero 2 hu.ne')
    exact h.congr_deriv (by field_simp [hu.ne']; ring)
  have hg : HasDerivAt (fun t : ℝ => 1 + 1 / t + (9 / 5 : ℝ) / t ^ 2)
      (-(1 / u ^ 2) - (18 / 5 : ℝ) / u ^ 3) u := by
    have h := ((hasDerivAt_const u (1 : ℝ)).add hinv).add hinv2
    exact h.congr_deriv (by ring)
  have hsum := ((hasDerivAt_id u).sub (Real.hasDerivAt_log hu.ne')).add (hg.log hg_pos.ne')
  exact hsum.congr_deriv (by field_simp [hu.ne'])

lemma F3FloorLog_mono :
    MonotoneOn (fun t : ℝ => t - Real.log t + Real.log (1 + 1 / t + (9 / 5 : ℝ) / t ^ 2))
      (Set.Ici (8 : ℝ)) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici 8) ?_ ?_ ?_
  · intro u hu
    have hu0 : 0 < u := by linarith [Set.mem_Ici.1 hu]
    exact (hasDerivAt_F3FloorLog hu0).continuousAt.continuousWithinAt
  · intro u hu
    have hu0 : 8 < u := by simpa [interior_Ici] using hu
    exact (hasDerivAt_F3FloorLog (by linarith)).differentiableAt.differentiableWithinAt
  · intro u hu
    have hu0 : 8 < u := by simpa [interior_Ici] using hu
    rw [(hasDerivAt_F3FloorLog (by linarith)).deriv]
    have hg_pos : 0 < 1 + 1 / u + (9 / 5 : ℝ) / u ^ 2 := by positivity
    have hnum : 0 ≤ (1 - 1 / u) * (1 + 1 / u + (9 / 5 : ℝ) / u ^ 2) +
        (-(1 / u ^ 2) - (18 / 5 : ℝ) / u ^ 3) := by
      have : (1 - 1 / u) * (1 + 1 / u + (9 / 5 : ℝ) / u ^ 2) +
          (-(1 / u ^ 2) - (18 / 5 : ℝ) / u ^ 3) =
          (u ^ 3 - (1 / 5 : ℝ) * u - (27 / 5 : ℝ)) / u ^ 3 := by
        field_simp [show u ≠ 0 by linarith]; ring
      rw [this]
      exact div_nonneg (by nlinarith) (by positivity)
    rw [show 1 - 1 / u + (-(1 / u ^ 2) - (18 / 5 : ℝ) / u ^ 3) / (1 + 1 / u + (9 / 5 : ℝ) / u ^ 2) =
        ((1 - 1 / u) * (1 + 1 / u + (9 / 5 : ℝ) / u ^ 2) +
          (-(1 / u ^ 2) - (18 / 5 : ℝ) / u ^ 3)) / (1 + 1 / u + (9 / 5 : ℝ) / u ^ 2) by
      field_simp [hg_pos.ne']]
    exact div_nonneg hnum hg_pos.le

lemma F3Floor_step_log {n : ℕ} {u u' : ℝ} (hu : 8 ≤ u) (hlog : u ≤ Real.log (n : ℝ))
    (hbase : ∀ x : ℝ, 5143 ≤ x → F3 x ≤ li x)
    (hn : 5143 ≤ n)
    (hstep : u' ≤ u - Real.log u + Real.log (1 + 1 / u + (9 / 5 : ℝ) / u ^ 2)) :
    u' ≤ Real.log (liStep n : ℝ) := by
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  have hF3 : F3 (n : ℝ) ≤ li (n : ℝ) := hbase (n : ℝ) (by exact_mod_cast hn)
  have hmargin : 5 * (Real.log (n : ℝ)) ^ 3 ≤ (n : ℝ) := by
    have : ∀ t : ℝ, 8 ≤ t → 5 * t ^ 3 ≤ Real.exp t := by
      intro t ht
      have h1 : ∑ i ∈ Finset.range 12, t ^ i / (Nat.factorial i : ℝ) ≤ Real.exp t :=
        Real.sum_le_exp_of_nonneg (by linarith) 12
      have h2 : 5 * t ^ 3 ≤ ∑ i ∈ Finset.range 12, t ^ i / (Nat.factorial i : ℝ) := by
        have ht3 : 0 ≤ t ^ 3 := pow_nonneg (by linarith) 3
        have hterm : ∀ k : ℕ, t ^ 3 * (8 ^ k / (Nat.factorial (k + 3) : ℝ)) ≤
            t ^ (k + 3) / (Nat.factorial (k + 3) : ℝ) := by
          intro k
          rw [pow_add, mul_comm (t ^ k) (t ^ 3), mul_div_assoc]
          gcongr
        have hpos : ∀ i ∈ Finset.range 3, 0 ≤ t ^ i / (Nat.factorial i : ℝ) := fun i _ => by positivity
        have hsub : ∑ i ∈ Finset.Ico 3 12, t ^ i / (Nat.factorial i : ℝ) ≤
            ∑ i ∈ Finset.range 12, t ^ i / (Nat.factorial i : ℝ) := by
          have := Finset.sum_range_add_sum_Ico (fun i => t ^ i / (Nat.factorial i : ℝ)) (by norm_num : 3 ≤ 12)
          have h0 : 0 ≤ ∑ i ∈ Finset.range 3, t ^ i / (Nat.factorial i : ℝ) := Finset.sum_nonneg hpos
          linarith
        have hge : t ^ 3 * (∑ k ∈ Finset.range 9, (8 : ℝ) ^ k / (Nat.factorial (k + 3) : ℝ)) ≤
            ∑ i ∈ Finset.Ico 3 12, t ^ i / (Nat.factorial i : ℝ) := by
          rw [Finset.mul_sum]
          have hbij : ∑ i ∈ Finset.Ico 3 12, t ^ i / (Nat.factorial i : ℝ) =
              ∑ k ∈ Finset.range 9, t ^ (k + 3) / (Nat.factorial (k + 3) : ℝ) := by
            refine Finset.sum_bij (fun i _ => i - 3) ?_ ?_ ?_ ?_
            · intro i hi; simp only [Finset.mem_Ico] at hi; simp only [Finset.mem_range]; omega
            · intro a ha b hb h; simp only [Finset.mem_Ico] at ha hb; omega
            · intro k hk; simp only [Finset.mem_range] at hk; exact ⟨k + 3, by simp only [Finset.mem_Ico]; omega, by omega⟩
            · intro i hi; simp only [Finset.mem_Ico] at hi; rw [Nat.sub_add_cancel hi.1]
          rw [hbij]
          exact Finset.sum_le_sum fun k _ => hterm k
        have hnum : (5 : ℝ) ≤ ∑ k ∈ Finset.range 9, (8 : ℝ) ^ k / (Nat.factorial (k + 3) : ℝ) := by
          norm_num [Finset.sum_range_succ, Nat.factorial]
        nlinarith
      exact h2.trans h1
    have h := this (Real.log (n : ℝ)) (by linarith)
    rwa [Real.exp_log (by linarith)] at h
  have hfl : F3Floor (n : ℝ) ≤ (liStep n : ℝ) := by
    unfold liStep
    rw [if_neg (by omega)]
    exact F3Floor_le_floor_li hn1 hF3 hmargin
  have hF3_pos : 0 < F3Floor (n : ℝ) := by unfold F3Floor; positivity
  have hlog_F3 : Real.log (F3Floor (n : ℝ)) =
      Real.log (n : ℝ) - Real.log (Real.log (n : ℝ)) +
        Real.log (1 + 1 / Real.log (n : ℝ) + (9 / 5 : ℝ) / (Real.log (n : ℝ)) ^ 2) := by
    unfold F3Floor
    have hg_pos : 0 < 1 + 1 / Real.log (n : ℝ) + (9 / 5 : ℝ) / (Real.log (n : ℝ)) ^ 2 := by positivity
    rw [Real.log_mul (div_pos (by linarith) hlog_pos).ne' hg_pos.ne',
        Real.log_div (by linarith : (n : ℝ) ≠ 0) hlog_pos.ne']
  have hmono := F3FloorLog_mono hu (hu.trans hlog) hlog
  calc u' ≤ u - Real.log u + Real.log (1 + 1 / u + (9 / 5 : ℝ) / u ^ 2) := hstep
    _ ≤ Real.log (n : ℝ) - Real.log (Real.log (n : ℝ)) +
          Real.log (1 + 1 / Real.log (n : ℝ) + (9 / 5 : ℝ) / (Real.log (n : ℝ)) ^ 2) := hmono
    _ = Real.log (F3Floor (n : ℝ)) := hlog_F3.symm
    _ ≤ Real.log (liStep n : ℝ) := Real.log_le_log hF3_pos hfl

/-! ## Certified `li x ≥ F3 x` for `x ≥ 5143` -/

lemma li_partial_lower {n : ℕ} (hn : 2 ≤ n) (M : ℕ) (lu_lo ll_lo : ℝ)
    (h1 : lu_lo ≤ Real.log (n : ℝ))
    (h3 : ll_lo ≤ Real.log lu_lo)
    (hlu_pos : 0 < lu_lo) :
    (57 / 100 : ℝ) + ll_lo + ∑ k ∈ Finset.range M, liTerm lu_lo k ≤ li (n : ℝ) := by
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hpart := li_partial_le_li hn1 M
  have hgam := eulerMascheroniConstant_gt_57_100
  have hll : ll_lo ≤ Real.log (Real.log (n : ℝ)) := h3.trans (Real.log_le_log hlu_pos h1)
  have hsum : ∑ k ∈ Finset.range M, liTerm lu_lo k ≤
      ∑ k ∈ Finset.range M, liTerm (Real.log (n : ℝ)) k := by
    apply Finset.sum_le_sum
    intro k _
    unfold liTerm
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hlu_pos.le h1 (k + 1)) (by positivity)
  linarith

lemma log_5143_le_bound : Real.log (5143 : ℝ) ≤ (534087 : ℝ) / (62500 : ℝ) := by
  have h := log_rat_le_pos 5143 1 12 1047 9239 ((534087 : ℝ) / (62500 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  push_cast at h
  simpa using h

lemma ge_5143_of_log_ge {n : ℕ} (h : (534087 : ℝ) / (62500 : ℝ) ≤ Real.log (n : ℝ)) :
    5143 ≤ n := by
  have hpos : (0 : ℝ) < (n : ℝ) := by
    by_contra hnp; push Not at hnp
    have hz : n = 0 := by exact_mod_cast (le_antisymm hnp (Nat.cast_nonneg n))
    rw [hz] at h; norm_num at h
  have hle : Real.log (5143 : ℝ) ≤ Real.log (n : ℝ) := log_5143_le_bound.trans h
  exact_mod_cast (Real.log_le_log_iff (by norm_num) hpos).1 hle

lemma F3_le_li_5143 : F3 (5143 : ℝ) ≤ li (5143 : ℝ) := by
  have hl_lo : (85453 / 10000 : ℝ) ≤ Real.log (5143 : ℝ) := by
    have h := (by have h := log_rat_ge_pos 5143 1 12 1047 9239 ((85453 : ℝ) / (10000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num); push_cast at h; exact h)
    simpa using h
  have hll_lo : (21453 / 10000 : ℝ) ≤ Real.log (85453 / 10000 : ℝ) := by
    exact (by have h := log_rat_ge_pos 85453 10000 3 5453 165453 ((21453 : ℝ) / (10000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num); push_cast at h; exact h)
  have hli := li_partial_lower (n := 5143) (by norm_num) 14
    (85453 / 10000) (21453 / 10000) hl_lo hll_lo (by norm_num)
  have hsum : (689 : ℝ) ≤ (57 / 100 : ℝ) + (21453 / 10000 : ℝ) +
      ∑ k ∈ Finset.range 14, liTerm (85453 / 10000 : ℝ) k := by
    norm_num [Finset.sum_range_succ, liTerm, Nat.factorial]
  have hF3_ub : F3 (5143 : ℝ) ≤ 689 := by
    unfold F3
    have hd1 : (5143 : ℝ) / Real.log (5143 : ℝ) ≤ 5143 / (85453 / 10000) := by gcongr
    have hd2 : 1 / Real.log (5143 : ℝ) ≤ 1 / (85453 / 10000) := by gcongr
    have hd3 : 2 / (Real.log (5143 : ℝ)) ^ 2 ≤ 2 / (85453 / 10000) ^ 2 := by gcongr
    have hmul : (5143 : ℝ) / Real.log (5143 : ℝ) *
        (1 + 1 / Real.log (5143 : ℝ) + 2 / (Real.log (5143 : ℝ)) ^ 2) ≤
        5143 / (85453 / 10000) * (1 + 1 / (85453 / 10000) + 2 / (85453 / 10000) ^ 2) :=
      mul_le_mul hd1 (by linarith [hd2, hd3]) (by positivity) (by positivity)
    linarith [show (5143 : ℝ) / (85453 / 10000) *
      (1 + 1 / (85453 / 10000) + 2 / (85453 / 10000) ^ 2) ≤ 689 by norm_num]
  linarith

lemma F3_le_li_ge_5143 : ∀ x : ℝ, 5143 ≤ x → F3 x ≤ li x :=
  fun _ hx => F3_le_li_of_base (by norm_num) hx F3_le_li_5143

/-! ## Small `liStep` lower bounds -/

lemma liStep_2_ge_1 : 1 ≤ liStep 2 := by
  unfold liStep; rw [if_neg (by norm_num)]
  refine Nat.le_floor ?_
  have hl_lo : (34657 : ℝ) / (50000 : ℝ) ≤ Real.log (2 : ℝ) := by
    have h := (by have h := log_rat_ge_pos 2 1 1 0 2 ((34657 : ℝ) / (50000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num); push_cast at h; exact h)
    simpa using h
  have hll_lo : (-36653 : ℝ) / (100000 : ℝ) ≤ Real.log ((34657 : ℝ) / (50000 : ℝ)) := by
    exact (by have h := log_rat_le_neg 50000 34657 1 9657 59657 ((36653 : ℝ) / (100000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num); rw [show Real.log ((34657 : ℝ) / (50000 : ℝ)) = -Real.log ((50000 : ℝ) / (34657 : ℝ)) by rw [← Real.log_inv, inv_div]]; push_cast at h; linarith)
  have hli := li_partial_lower (n := 2) (by norm_num) 2
    ((34657 : ℝ) / (50000 : ℝ)) ((-36653 : ℝ) / (100000 : ℝ)) hl_lo hll_lo (by norm_num)
  have hnum : ((1 : ℕ) : ℝ) ≤ (57 / 100 : ℝ) + (-36653 : ℝ) / (100000 : ℝ) +
      ∑ k ∈ Finset.range 2, liTerm ((34657 : ℝ) / (50000 : ℝ)) k := by
    norm_num [Finset.sum_range_succ, liTerm, Nat.factorial]
  exact hnum.trans hli

lemma liStep_3_ge_2 : 2 ≤ liStep 3 := by
  unfold liStep; rw [if_neg (by norm_num)]
  refine Nat.le_floor ?_
  have hl_lo : (109861 : ℝ) / (100000 : ℝ) ≤ Real.log (3 : ℝ) := by
    have h := (by have h := log_rat_ge_neg 3 1 2 1 7 ((109861 : ℝ) / (100000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num); push_cast at h; exact h)
    simpa using h
  have hll_lo : (2351 : ℝ) / (25000 : ℝ) ≤ Real.log ((109861 : ℝ) / (100000 : ℝ)) := by
    exact (by have h := log_rat_ge_pos 109861 100000 0 9861 209861 ((2351 : ℝ) / (25000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num); push_cast at h; exact h)
  have hli := li_partial_lower (n := 3) (by norm_num) 2
    ((109861 : ℝ) / (100000 : ℝ)) ((2351 : ℝ) / (25000 : ℝ)) hl_lo hll_lo (by norm_num)
  have hnum : ((2 : ℕ) : ℝ) ≤ (57 / 100 : ℝ) + (2351 : ℝ) / (25000 : ℝ) +
      ∑ k ∈ Finset.range 2, liTerm ((109861 : ℝ) / (100000 : ℝ)) k := by
    norm_num [Finset.sum_range_succ, liTerm, Nat.factorial]
  exact hnum.trans hli

lemma liStep_5_ge_3 : 3 ≤ liStep 5 := by
  unfold liStep; rw [if_neg (by norm_num)]
  refine Nat.le_floor ?_
  have hl_lo : (160943 : ℝ) / (100000 : ℝ) ≤ Real.log (5 : ℝ) := by
    have h := (by have h := log_rat_ge_pos 5 1 2 1 9 ((160943 : ℝ) / (100000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num); push_cast at h; exact h)
    simpa using h
  have hll_lo : (11897 : ℝ) / (25000 : ℝ) ≤ Real.log ((160943 : ℝ) / (100000 : ℝ)) := by
    exact (by have h := log_rat_ge_neg 160943 100000 1 39057 360943 ((11897 : ℝ) / (25000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num); push_cast at h; exact h)
  have hli := li_partial_lower (n := 5) (by norm_num) 2
    ((160943 : ℝ) / (100000 : ℝ)) ((11897 : ℝ) / (25000 : ℝ)) hl_lo hll_lo (by norm_num)
  have hnum : ((3 : ℕ) : ℝ) ≤ (57 / 100 : ℝ) + (11897 : ℝ) / (25000 : ℝ) +
      ∑ k ∈ Finset.range 2, liTerm ((160943 : ℝ) / (100000 : ℝ)) k := by
    norm_num [Finset.sum_range_succ, liTerm, Nat.factorial]
  exact hnum.trans hli

lemma liStep_8_ge_5 : 5 ≤ liStep 8 := by
  unfold liStep; rw [if_neg (by norm_num)]
  refine Nat.le_floor ?_
  have hl_lo : (25993 : ℝ) / (12500 : ℝ) ≤ Real.log (8 : ℝ) := by
    have h := (by have h := log_rat_ge_pos 8 1 3 0 2 ((25993 : ℝ) / (12500 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num); push_cast at h; exact h)
    simpa using h
  have hll_lo : (73209 : ℝ) / (100000 : ℝ) ≤ Real.log ((25993 : ℝ) / (12500 : ℝ)) := by
    exact (by have h := log_rat_ge_pos 25993 12500 1 993 50993 ((73209 : ℝ) / (100000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num); push_cast at h; exact h)
  have hli := li_partial_lower (n := 8) (by norm_num) 4
    ((25993 : ℝ) / (12500 : ℝ)) ((73209 : ℝ) / (100000 : ℝ)) hl_lo hll_lo (by norm_num)
  have hnum : ((5 : ℕ) : ℝ) ≤ (57 / 100 : ℝ) + (73209 : ℝ) / (100000 : ℝ) +
      ∑ k ∈ Finset.range 4, liTerm ((25993 : ℝ) / (12500 : ℝ)) k := by
    norm_num [Finset.sum_range_succ, liTerm, Nat.factorial]
  exact hnum.trans hli

lemma liStep_15_ge_8 : 8 ≤ liStep 15 := by
  unfold liStep; rw [if_neg (by norm_num)]
  refine Nat.le_floor ?_
  have hl_lo : (54161 : ℝ) / (20000 : ℝ) ≤ Real.log (15 : ℝ) := by
    have h := (by have h := log_rat_ge_neg 15 1 4 1 31 ((54161 : ℝ) / (20000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num); push_cast at h; exact h)
    simpa using h
  have hll_lo : (49811 : ℝ) / (50000 : ℝ) ≤ Real.log ((54161 : ℝ) / (20000 : ℝ)) := by
    exact (by have h := log_rat_ge_pos 54161 20000 1 14161 94161 ((49811 : ℝ) / (50000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num); push_cast at h; exact h)
  have hli := li_partial_lower (n := 15) (by norm_num) 5
    ((54161 : ℝ) / (20000 : ℝ)) ((49811 : ℝ) / (50000 : ℝ)) hl_lo hll_lo (by norm_num)
  have hnum : ((8 : ℕ) : ℝ) ≤ (57 / 100 : ℝ) + (49811 : ℝ) / (50000 : ℝ) +
      ∑ k ∈ Finset.range 5, liTerm ((54161 : ℝ) / (20000 : ℝ)) k := by
    norm_num [Finset.sum_range_succ, liTerm, Nat.factorial]
  exact hnum.trans hli

lemma liStep_37_ge_15 : 15 ≤ liStep 37 := by
  unfold liStep; rw [if_neg (by norm_num)]
  refine Nat.le_floor ?_
  have hl_lo : (361091 : ℝ) / (100000 : ℝ) ≤ Real.log (37 : ℝ) := by
    have h := (by have h := log_rat_ge_pos 37 1 5 5 69 ((361091 : ℝ) / (100000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num); push_cast at h; exact h)
    simpa using h
  have hll_lo : (25679 : ℝ) / (20000 : ℝ) ≤ Real.log ((361091 : ℝ) / (100000 : ℝ)) := by
    exact (by have h := log_rat_ge_neg 361091 100000 2 38909 761091 ((25679 : ℝ) / (20000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num); push_cast at h; exact h)
  have hli := li_partial_lower (n := 37) (by norm_num) 10
    ((361091 : ℝ) / (100000 : ℝ)) ((25679 : ℝ) / (20000 : ℝ)) hl_lo hll_lo (by norm_num)
  have hnum : ((15 : ℕ) : ℝ) ≤ (57 / 100 : ℝ) + (25679 : ℝ) / (20000 : ℝ) +
      ∑ k ∈ Finset.range 10, liTerm ((361091 : ℝ) / (100000 : ℝ)) k := by
    norm_num [Finset.sum_range_succ, liTerm, Nat.factorial]
  exact hnum.trans hli

lemma liStep_133_ge_37 : 37 ≤ liStep 133 := by
  unfold liStep; rw [if_neg (by norm_num)]
  refine Nat.le_floor ?_
  have hl_lo : (244517 : ℝ) / (50000 : ℝ) ≤ Real.log (133 : ℝ) := by
    have h := (by have h := log_rat_ge_pos 133 1 7 5 261 ((244517 : ℝ) / (50000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num); push_cast at h; exact h)
    simpa using h
  have hll_lo : (79363 : ℝ) / (50000 : ℝ) ≤ Real.log ((244517 : ℝ) / (50000 : ℝ)) := by
    exact (by have h := log_rat_ge_pos 244517 50000 2 44517 444517 ((79363 : ℝ) / (50000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num); push_cast at h; exact h)
  have hli := li_partial_lower (n := 133) (by norm_num) 11
    ((244517 : ℝ) / (50000 : ℝ)) ((79363 : ℝ) / (50000 : ℝ)) hl_lo hll_lo (by norm_num)
  have hnum : ((37 : ℕ) : ℝ) ≤ (57 / 100 : ℝ) + (79363 : ℝ) / (50000 : ℝ) +
      ∑ k ∈ Finset.range 11, liTerm ((244517 : ℝ) / (50000 : ℝ)) k := by
    norm_num [Finset.sum_range_succ, liTerm, Nat.factorial]
  exact hnum.trans hli

lemma liStep_701_ge_133 : 133 ≤ liStep 701 := by
  unfold liStep; rw [if_neg (by norm_num)]
  refine Nat.le_floor ?_
  have hl_lo : (2621 : ℝ) / (400 : ℝ) ≤ Real.log (701 : ℝ) := by
    have h := (by have h := log_rat_ge_pos 701 1 9 189 1213 ((2621 : ℝ) / (400 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num); push_cast at h; exact h)
    simpa using h
  have hll_lo : (11749 : ℝ) / (6250 : ℝ) ≤ Real.log ((2621 : ℝ) / (400 : ℝ)) := by
    exact (by have h := log_rat_ge_neg 2621 400 3 579 5821 ((11749 : ℝ) / (6250 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num); push_cast at h; exact h)
  have hli := li_partial_lower (n := 701) (by norm_num) 14
    ((2621 : ℝ) / (400 : ℝ)) ((11749 : ℝ) / (6250 : ℝ)) hl_lo hll_lo (by norm_num)
  have hnum : ((133 : ℕ) : ℝ) ≤ (57 / 100 : ℝ) + (11749 : ℝ) / (6250 : ℝ) +
      ∑ k ∈ Finset.range 14, liTerm ((2621 : ℝ) / (400 : ℝ)) k := by
    norm_num [Finset.sum_range_succ, liTerm, Nat.factorial]
  exact hnum.trans hli

lemma liStep_5143_ge_701 : 701 ≤ liStep 5143 := by
  unfold liStep; rw [if_neg (by norm_num)]
  refine Nat.le_floor ?_
  have hl_lo : (854539 : ℝ) / (100000 : ℝ) ≤ Real.log (5143 : ℝ) := by
    have h := (by have h := log_rat_ge_pos 5143 1 12 1047 9239 ((854539 : ℝ) / (100000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num); push_cast at h; exact h)
    simpa using h
  have hll_lo : (214539 : ℝ) / (100000 : ℝ) ≤ Real.log ((854539 : ℝ) / (100000 : ℝ)) := by
    exact (by have h := log_rat_ge_pos 854539 100000 3 54539 1654539 ((214539 : ℝ) / (100000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num); push_cast at h; exact h)
  have hli := li_partial_lower (n := 5143) (by norm_num) 21
    ((854539 : ℝ) / (100000 : ℝ)) ((214539 : ℝ) / (100000 : ℝ)) hl_lo hll_lo (by norm_num)
  have hnum : ((701 : ℕ) : ℝ) ≤ (57 / 100 : ℝ) + (214539 : ℝ) / (100000 : ℝ) +
      ∑ k ∈ Finset.range 21, liTerm ((854539 : ℝ) / (100000 : ℝ)) k := by
    norm_num [Finset.sum_range_succ, liTerm, Nat.factorial]
  exact hnum.trans hli

/-! ## 45-step `F3Floor` lower bound on `liStep^[45] (10^88)` -/

private lemma liStep_u0 : (5065687 : ℝ) / (25000 : ℝ) ≤ Real.log ((liStep^[0] (10 ^ 88) : ℕ) : ℝ) := by
  have hlog10 : (460517 : ℝ) / (200000 : ℝ) ≤ Real.log (10 : ℝ) := by
    have h := (by have h := log_rat_ge_pos 10 1 3 1 9 ((460517 : ℝ) / (200000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num); push_cast at h; exact h)
    simpa using h
  simp only [Function.iterate_zero, id_eq, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  linarith

private lemma liStep_u1 : (49330269 : ℝ) / (250000 : ℝ) ≤ Real.log ((liStep^[1] (10 ^ 88) : ℕ) : ℝ) := by
  rw [Function.iterate_succ_apply']
  have hge : 5143 ≤ liStep^[0] (10 ^ 88) := by norm_num
  refine F3Floor_step_log (by norm_num) liStep_u0 F3_le_li_ge_5143 hge ?_
  have hlu : Real.log ((5065687 : ℝ) / (25000 : ℝ)) ≤ (531137 : ℝ) / (100000 : ℝ) := by
    have h := log_rat_le_neg 5065687 25000 8 1334313 11465687 ((531137 : ℝ) / (100000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    push_cast at h; exact h
  have hgl : (2483 : ℝ) / (500000 : ℝ) ≤ Real.log (1 + 1 / ((5065687 : ℝ) / (25000 : ℝ)) + (9 / 5 : ℝ) / ((5065687 : ℝ) / (25000 : ℝ)) ^ 2) := by
    have h1 : (1004979 : ℝ) / (1000000 : ℝ) ≤ 1 + 1 / ((5065687 : ℝ) / (25000 : ℝ)) + (9 / 5 : ℝ) / ((5065687 : ℝ) / (25000 : ℝ)) ^ 2 := by norm_num
    have h2 : (2483 : ℝ) / (500000 : ℝ) ≤ Real.log ((1004979 : ℝ) / (1000000 : ℝ)) := by
      exact (by have h := log_rat_ge_pos 1004979 1000000 0 4979 2004979 ((2483 : ℝ) / (500000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num); push_cast at h; exact h)
    exact h2.trans (Real.log_le_log (by norm_num) h1)
  linarith

private lemma liStep_u2 : (192041343 : ℝ) / (1000000 : ℝ) ≤ Real.log ((liStep^[2] (10 ^ 88) : ℕ) : ℝ) := by
  rw [Function.iterate_succ_apply']
  have hge : 5143 ≤ liStep^[1] (10 ^ 88) := ge_5143_of_log_ge (by linarith [liStep_u1])
  refine F3Floor_step_log (by norm_num) liStep_u1 F3_le_li_ge_5143 hge ?_
  have hlu : Real.log ((49330269 : ℝ) / (250000 : ℝ)) ≤ (5284833 : ℝ) / (1000000 : ℝ) := by
    have h := log_rat_le_neg 49330269 250000 8 14669731 113330269 ((5284833 : ℝ) / (1000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    push_cast at h; exact h
  have hgl : (51 : ℝ) / (10000 : ℝ) ≤ Real.log (1 + 1 / ((49330269 : ℝ) / (250000 : ℝ)) + (9 / 5 : ℝ) / ((49330269 : ℝ) / (250000 : ℝ)) ^ 2) := by
    have h1 : (502557 : ℝ) / (500000 : ℝ) ≤ 1 + 1 / ((49330269 : ℝ) / (250000 : ℝ)) + (9 / 5 : ℝ) / ((49330269 : ℝ) / (250000 : ℝ)) ^ 2 := by norm_num
    have h2 : (51 : ℝ) / (10000 : ℝ) ≤ Real.log ((502557 : ℝ) / (500000 : ℝ)) := by
      exact (by have h := log_rat_ge_pos 502557 500000 0 2557 1002557 ((51 : ℝ) / (10000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num); push_cast at h; exact h)
    exact h2.trans (Real.log_le_log (by norm_num) h1)
  linarith

private lemma liStep_u3 : (186788873 : ℝ) / (1000000 : ℝ) ≤ Real.log ((liStep^[3] (10 ^ 88) : ℕ) : ℝ) := by
  rw [Function.iterate_succ_apply']
  have hge : 5143 ≤ liStep^[2] (10 ^ 88) := ge_5143_of_log_ge (by linarith [liStep_u2])
  refine F3Floor_step_log (by norm_num) liStep_u2 F3_le_li_ge_5143 hge ?_
  have hlu : Real.log ((192041343 : ℝ) / (1000000 : ℝ)) ≤ (328607 : ℝ) / (62500 : ℝ) := by
    have h := log_rat_le_neg 192041343 1000000 8 63958657 448041343 ((328607 : ℝ) / (62500 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    push_cast at h; exact h
  have hgl : (2621 : ℝ) / (500000 : ℝ) ≤ Real.log (1 + 1 / ((192041343 : ℝ) / (1000000 : ℝ)) + (9 / 5 : ℝ) / ((192041343 : ℝ) / (1000000 : ℝ)) ^ 2) := by
    have h1 : (125657 : ℝ) / (125000 : ℝ) ≤ 1 + 1 / ((192041343 : ℝ) / (1000000 : ℝ)) + (9 / 5 : ℝ) / ((192041343 : ℝ) / (1000000 : ℝ)) ^ 2 := by norm_num
    have h2 : (2621 : ℝ) / (500000 : ℝ) ≤ Real.log ((125657 : ℝ) / (125000 : ℝ)) := by
      exact (by have h := log_rat_ge_pos 125657 125000 0 657 250657 ((2621 : ℝ) / (500000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num); push_cast at h; exact h)
    exact h2.trans (Real.log_le_log (by norm_num) h1)
  linarith

private lemma liStep_u4 : (181564283 : ℝ) / (1000000 : ℝ) ≤ Real.log ((liStep^[4] (10 ^ 88) : ℕ) : ℝ) := by
  rw [Function.iterate_succ_apply']
  have hge : 5143 ≤ liStep^[3] (10 ^ 88) := ge_5143_of_log_ge (by linarith [liStep_u3])
  refine F3Floor_step_log (by norm_num) liStep_u3 F3_le_li_ge_5143 hge ?_
  have hlu : Real.log ((186788873 : ℝ) / (1000000 : ℝ)) ≤ (261499 : ℝ) / (50000 : ℝ) := by
    have h := log_rat_le_neg 186788873 1000000 8 69211127 442788873 ((261499 : ℝ) / (50000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    push_cast at h; exact h
  have hgl : (539 : ℝ) / (100000 : ℝ) ≤ Real.log (1 + 1 / ((186788873 : ℝ) / (1000000 : ℝ)) + (9 / 5 : ℝ) / ((186788873 : ℝ) / (1000000 : ℝ)) ^ 2) := by
    have h1 : (201081 : ℝ) / (200000 : ℝ) ≤ 1 + 1 / ((186788873 : ℝ) / (1000000 : ℝ)) + (9 / 5 : ℝ) / ((186788873 : ℝ) / (1000000 : ℝ)) ^ 2 := by norm_num
    have h2 : (539 : ℝ) / (100000 : ℝ) ≤ Real.log ((201081 : ℝ) / (200000 : ℝ)) := by
      exact (by have h := log_rat_ge_pos 201081 200000 0 1081 401081 ((539 : ℝ) / (100000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num); push_cast at h; exact h)
    exact h2.trans (Real.log_le_log (by norm_num) h1)
  linarith

private lemma liStep_u5 : (88184109 : ℝ) / (500000 : ℝ) ≤ Real.log ((liStep^[5] (10 ^ 88) : ℕ) : ℝ) := by
  rw [Function.iterate_succ_apply']
  have hge : 5143 ≤ liStep^[4] (10 ^ 88) := ge_5143_of_log_ge (by linarith [liStep_u4])
  refine F3Floor_step_log (by norm_num) liStep_u4 F3_le_li_ge_5143 hge ?_
  have hlu : Real.log ((181564283 : ℝ) / (1000000 : ℝ)) ≤ (5201611 : ℝ) / (1000000 : ℝ) := by
    have h := log_rat_le_neg 181564283 1000000 8 74435717 437564283 ((5201611 : ℝ) / (1000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    push_cast at h; exact h
  have hgl : (2773 : ℝ) / (500000 : ℝ) ≤ Real.log (1 + 1 / ((181564283 : ℝ) / (1000000 : ℝ)) + (9 / 5 : ℝ) / ((181564283 : ℝ) / (1000000 : ℝ)) ^ 2) := by
    have h1 : (502781 : ℝ) / (500000 : ℝ) ≤ 1 + 1 / ((181564283 : ℝ) / (1000000 : ℝ)) + (9 / 5 : ℝ) / ((181564283 : ℝ) / (1000000 : ℝ)) ^ 2 := by norm_num
    have h2 : (2773 : ℝ) / (500000 : ℝ) ≤ Real.log ((502781 : ℝ) / (500000 : ℝ)) := by
      exact (by have h := log_rat_ge_pos 502781 500000 0 2781 1002781 ((2773 : ℝ) / (500000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num); push_cast at h; exact h)
    exact h2.trans (Real.log_le_log (by norm_num) h1)
  linarith

private lemma liStep_u6 : (171201353 : ℝ) / (1000000 : ℝ) ≤ Real.log ((liStep^[6] (10 ^ 88) : ℕ) : ℝ) := by
  rw [Function.iterate_succ_apply']
  have hge : 5143 ≤ liStep^[5] (10 ^ 88) := ge_5143_of_log_ge (by linarith [liStep_u5])
  refine F3Floor_step_log (by norm_num) liStep_u5 F3_le_li_ge_5143 hge ?_
  have hlu : Real.log ((88184109 : ℝ) / (500000 : ℝ)) ≤ (206903 : ℝ) / (40000 : ℝ) := by
    have h := log_rat_le_pos 88184109 500000 7 24184109 152184109 ((206903 : ℝ) / (40000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    push_cast at h; exact h
  have hgl : (571 : ℝ) / (100000 : ℝ) ≤ Real.log (1 + 1 / ((88184109 : ℝ) / (500000 : ℝ)) + (9 / 5 : ℝ) / ((88184109 : ℝ) / (500000 : ℝ)) ^ 2) := by
    have h1 : (1005727 : ℝ) / (1000000 : ℝ) ≤ 1 + 1 / ((88184109 : ℝ) / (500000 : ℝ)) + (9 / 5 : ℝ) / ((88184109 : ℝ) / (500000 : ℝ)) ^ 2 := by norm_num
    have h2 : (571 : ℝ) / (100000 : ℝ) ≤ Real.log ((1005727 : ℝ) / (1000000 : ℝ)) := by
      exact (by have h := log_rat_ge_pos 1005727 1000000 0 5727 2005727 ((571 : ℝ) / (100000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num); push_cast at h; exact h)
    exact h2.trans (Real.log_le_log (by norm_num) h1)
  linarith

private lemma liStep_u7 : (41516099 : ℝ) / (250000 : ℝ) ≤ Real.log ((liStep^[7] (10 ^ 88) : ℕ) : ℝ) := by
  rw [Function.iterate_succ_apply']
  have hge : 5143 ≤ liStep^[6] (10 ^ 88) := ge_5143_of_log_ge (by linarith [liStep_u6])
  refine F3Floor_step_log (by norm_num) liStep_u6 F3_le_li_ge_5143 hge ?_
  have hlu : Real.log ((171201353 : ℝ) / (1000000 : ℝ)) ≤ (5142841 : ℝ) / (1000000 : ℝ) := by
    have h := log_rat_le_pos 171201353 1000000 7 43201353 299201353 ((5142841 : ℝ) / (1000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    push_cast at h; exact h
  have hgl : (1471 : ℝ) / (250000 : ℝ) ≤ Real.log (1 + 1 / ((171201353 : ℝ) / (1000000 : ℝ)) + (9 / 5 : ℝ) / ((171201353 : ℝ) / (1000000 : ℝ)) ^ 2) := by
    have h1 : (502951 : ℝ) / (500000 : ℝ) ≤ 1 + 1 / ((171201353 : ℝ) / (1000000 : ℝ)) + (9 / 5 : ℝ) / ((171201353 : ℝ) / (1000000 : ℝ)) ^ 2 := by norm_num
    have h2 : (1471 : ℝ) / (250000 : ℝ) ≤ Real.log ((502951 : ℝ) / (500000 : ℝ)) := by
      exact (by have h := log_rat_ge_pos 502951 500000 0 2951 1002951 ((1471 : ℝ) / (250000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num); push_cast at h; exact h)
    exact h2.trans (Real.log_le_log (by norm_num) h1)
  linarith

private lemma liStep_u8 : (20119761 : ℝ) / (125000 : ℝ) ≤ Real.log ((liStep^[8] (10 ^ 88) : ℕ) : ℝ) := by
  rw [Function.iterate_succ_apply']
  have hge : 5143 ≤ liStep^[7] (10 ^ 88) := ge_5143_of_log_ge (by linarith [liStep_u7])
  refine F3Floor_step_log (by norm_num) liStep_u7 F3_le_li_ge_5143 hge ?_
  have hlu : Real.log ((41516099 : ℝ) / (250000 : ℝ)) ≤ (639047 : ℝ) / (125000 : ℝ) := by
    have h := log_rat_le_pos 41516099 250000 7 9516099 73516099 ((639047 : ℝ) / (125000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    push_cast at h; exact h
  have hgl : (1517 : ℝ) / (250000 : ℝ) ≤ Real.log (1 + 1 / ((41516099 : ℝ) / (250000 : ℝ)) + (9 / 5 : ℝ) / ((41516099 : ℝ) / (250000 : ℝ)) ^ 2) := by
    have h1 : (1006087 : ℝ) / (1000000 : ℝ) ≤ 1 + 1 / ((41516099 : ℝ) / (250000 : ℝ)) + (9 / 5 : ℝ) / ((41516099 : ℝ) / (250000 : ℝ)) ^ 2 := by norm_num
    have h2 : (1517 : ℝ) / (250000 : ℝ) ≤ Real.log ((1006087 : ℝ) / (1000000 : ℝ)) := by
      exact (by have h := log_rat_ge_pos 1006087 1000000 0 6087 2006087 ((1517 : ℝ) / (250000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num); push_cast at h; exact h)
    exact h2.trans (Real.log_le_log (by norm_num) h1)
  linarith

private lemma liStep_u9 : (31176641 : ℝ) / (200000 : ℝ) ≤ Real.log ((liStep^[9] (10 ^ 88) : ℕ) : ℝ) := by
  rw [Function.iterate_succ_apply']
  have hge : 5143 ≤ liStep^[8] (10 ^ 88) := ge_5143_of_log_ge (by linarith [liStep_u8])
  refine F3Floor_step_log (by norm_num) liStep_u8 F3_le_li_ge_5143 hge ?_
  have hlu : Real.log ((20119761 : ℝ) / (125000 : ℝ)) ≤ (1016229 : ℝ) / (200000 : ℝ) := by
    have h := log_rat_le_pos 20119761 125000 7 4119761 36119761 ((1016229 : ℝ) / (200000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    push_cast at h; exact h
  have hgl : (3131 : ℝ) / (500000 : ℝ) ≤ Real.log (1 + 1 / ((20119761 : ℝ) / (125000 : ℝ)) + (9 / 5 : ℝ) / ((20119761 : ℝ) / (125000 : ℝ)) ^ 2) := by
    have h1 : (503141 : ℝ) / (500000 : ℝ) ≤ 1 + 1 / ((20119761 : ℝ) / (125000 : ℝ)) + (9 / 5 : ℝ) / ((20119761 : ℝ) / (125000 : ℝ)) ^ 2 := by norm_num
    have h2 : (3131 : ℝ) / (500000 : ℝ) ≤ Real.log ((503141 : ℝ) / (500000 : ℝ)) := by
      exact (by have h := log_rat_ge_pos 503141 500000 0 3141 1003141 ((3131 : ℝ) / (500000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num); push_cast at h; exact h)
    exact h2.trans (Real.log_le_log (by norm_num) h1)
  linarith

private lemma liStep_u10 : (30168113 : ℝ) / (200000 : ℝ) ≤ Real.log ((liStep^[10] (10 ^ 88) : ℕ) : ℝ) := by
  rw [Function.iterate_succ_apply']
  have hge : 5143 ≤ liStep^[9] (10 ^ 88) := ge_5143_of_log_ge (by linarith [liStep_u9])
  refine F3Floor_step_log (by norm_num) liStep_u9 F3_le_li_ge_5143 hge ?_
  have hlu : Real.log ((31176641 : ℝ) / (200000 : ℝ)) ≤ (1262277 : ℝ) / (250000 : ℝ) := by
    have h := log_rat_le_pos 31176641 200000 7 5576641 56776641 ((1262277 : ℝ) / (250000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    push_cast at h; exact h
  have hgl : (1617 : ℝ) / (250000 : ℝ) ≤ Real.log (1 + 1 / ((31176641 : ℝ) / (200000 : ℝ)) + (9 / 5 : ℝ) / ((31176641 : ℝ) / (200000 : ℝ)) ^ 2) := by
    have h1 : (1006489 : ℝ) / (1000000 : ℝ) ≤ 1 + 1 / ((31176641 : ℝ) / (200000 : ℝ)) + (9 / 5 : ℝ) / ((31176641 : ℝ) / (200000 : ℝ)) ^ 2 := by norm_num
    have h2 : (1617 : ℝ) / (250000 : ℝ) ≤ Real.log ((1006489 : ℝ) / (1000000 : ℝ)) := by
      exact (by have h := log_rat_ge_pos 1006489 1000000 0 6489 2006489 ((1617 : ℝ) / (250000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num); push_cast at h; exact h)
    exact h2.trans (Real.log_le_log (by norm_num) h1)
  linarith

private lemma liStep_u11 : (72915513 : ℝ) / (500000 : ℝ) ≤ Real.log ((liStep^[11] (10 ^ 88) : ℕ) : ℝ) := by
  rw [Function.iterate_succ_apply']
  have hge : 5143 ≤ liStep^[10] (10 ^ 88) := ge_5143_of_log_ge (by linarith [liStep_u10])
  refine F3Floor_step_log (by norm_num) liStep_u10 F3_le_li_ge_5143 hge ?_
  have hlu : Real.log ((30168113 : ℝ) / (200000 : ℝ)) ≤ (156757 : ℝ) / (31250 : ℝ) := by
    have h := log_rat_le_pos 30168113 200000 7 4568113 55768113 ((156757 : ℝ) / (31250 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    push_cast at h; exact h
  have hgl : (1337 : ℝ) / (200000 : ℝ) ≤ Real.log (1 + 1 / ((30168113 : ℝ) / (200000 : ℝ)) + (9 / 5 : ℝ) / ((30168113 : ℝ) / (200000 : ℝ)) ^ 2) := by
    have h1 : (251677 : ℝ) / (250000 : ℝ) ≤ 1 + 1 / ((30168113 : ℝ) / (200000 : ℝ)) + (9 / 5 : ℝ) / ((30168113 : ℝ) / (200000 : ℝ)) ^ 2 := by norm_num
    have h2 : (1337 : ℝ) / (200000 : ℝ) ≤ Real.log ((251677 : ℝ) / (250000 : ℝ)) := by
      exact (by have h := log_rat_ge_pos 251677 250000 0 1677 501677 ((1337 : ℝ) / (200000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num); push_cast at h; exact h)
    exact h2.trans (Real.log_le_log (by norm_num) h1)
  linarith

private lemma liStep_u12 : (70427747 : ℝ) / (500000 : ℝ) ≤ Real.log ((liStep^[12] (10 ^ 88) : ℕ) : ℝ) := by
  rw [Function.iterate_succ_apply']
  have hge : 5143 ≤ liStep^[11] (10 ^ 88) := ge_5143_of_log_ge (by linarith [liStep_u11])
  refine F3Floor_step_log (by norm_num) liStep_u11 F3_le_li_ge_5143 hge ?_
  have hlu : Real.log ((72915513 : ℝ) / (500000 : ℝ)) ≤ (4982449 : ℝ) / (1000000 : ℝ) := by
    have h := log_rat_le_pos 72915513 500000 7 8915513 136915513 ((4982449 : ℝ) / (1000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    push_cast at h; exact h
  have hgl : (6917 : ℝ) / (1000000 : ℝ) ≤ Real.log (1 + 1 / ((72915513 : ℝ) / (500000 : ℝ)) + (9 / 5 : ℝ) / ((72915513 : ℝ) / (500000 : ℝ)) ^ 2) := by
    have h1 : (1006941 : ℝ) / (1000000 : ℝ) ≤ 1 + 1 / ((72915513 : ℝ) / (500000 : ℝ)) + (9 / 5 : ℝ) / ((72915513 : ℝ) / (500000 : ℝ)) ^ 2 := by norm_num
    have h2 : (6917 : ℝ) / (1000000 : ℝ) ≤ Real.log ((1006941 : ℝ) / (1000000 : ℝ)) := by
      exact (by have h := log_rat_ge_pos 1006941 1000000 0 6941 2006941 ((6917 : ℝ) / (1000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num); push_cast at h; exact h)
    exact h2.trans (Real.log_le_log (by norm_num) h1)
  linarith

private lemma liStep_u13 : (135914923 : ℝ) / (1000000 : ℝ) ≤ Real.log ((liStep^[13] (10 ^ 88) : ℕ) : ℝ) := by
  rw [Function.iterate_succ_apply']
  have hge : 5143 ≤ liStep^[12] (10 ^ 88) := ge_5143_of_log_ge (by linarith [liStep_u12])
  refine F3Floor_step_log (by norm_num) liStep_u12 F3_le_li_ge_5143 hge ?_
  have hlu : Real.log ((70427747 : ℝ) / (500000 : ℝ)) ≤ (989547 : ℝ) / (200000 : ℝ) := by
    have h := log_rat_le_pos 70427747 500000 7 6427747 134427747 ((989547 : ℝ) / (200000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    push_cast at h; exact h
  have hgl : (1791 : ℝ) / (250000 : ℝ) ≤ Real.log (1 + 1 / ((70427747 : ℝ) / (500000 : ℝ)) + (9 / 5 : ℝ) / ((70427747 : ℝ) / (500000 : ℝ)) ^ 2) := by
    have h1 : (100719 : ℝ) / (100000 : ℝ) ≤ 1 + 1 / ((70427747 : ℝ) / (500000 : ℝ)) + (9 / 5 : ℝ) / ((70427747 : ℝ) / (500000 : ℝ)) ^ 2 := by norm_num
    have h2 : (1791 : ℝ) / (250000 : ℝ) ≤ Real.log ((100719 : ℝ) / (100000 : ℝ)) := by
      exact (by have h := log_rat_ge_pos 100719 100000 0 719 200719 ((1791 : ℝ) / (250000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num); push_cast at h; exact h)
    exact h2.trans (Real.log_le_log (by norm_num) h1)
  linarith

private lemma liStep_u14 : (131010319 : ℝ) / (1000000 : ℝ) ≤ Real.log ((liStep^[14] (10 ^ 88) : ℕ) : ℝ) := by
  rw [Function.iterate_succ_apply']
  have hge : 5143 ≤ liStep^[13] (10 ^ 88) := ge_5143_of_log_ge (by linarith [liStep_u13])
  refine F3Floor_step_log (by norm_num) liStep_u13 F3_le_li_ge_5143 hge ?_
  have hlu : Real.log ((135914923 : ℝ) / (1000000 : ℝ)) ≤ (491203 : ℝ) / (100000 : ℝ) := by
    have h := log_rat_le_pos 135914923 1000000 7 7914923 263914923 ((491203 : ℝ) / (100000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    push_cast at h; exact h
  have hgl : (3713 : ℝ) / (500000 : ℝ) ≤ Real.log (1 + 1 / ((135914923 : ℝ) / (1000000 : ℝ)) + (9 / 5 : ℝ) / ((135914923 : ℝ) / (1000000 : ℝ)) ^ 2) := by
    have h1 : (503727 : ℝ) / (500000 : ℝ) ≤ 1 + 1 / ((135914923 : ℝ) / (1000000 : ℝ)) + (9 / 5 : ℝ) / ((135914923 : ℝ) / (1000000 : ℝ)) ^ 2 := by norm_num
    have h2 : (3713 : ℝ) / (500000 : ℝ) ≤ Real.log ((503727 : ℝ) / (500000 : ℝ)) := by
      exact (by have h := log_rat_ge_pos 503727 500000 0 3727 1003727 ((3713 : ℝ) / (500000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num); push_cast at h; exact h)
    exact h2.trans (Real.log_le_log (by norm_num) h1)
  linarith

private lemma liStep_u15 : (126142749 : ℝ) / (1000000 : ℝ) ≤ Real.log ((liStep^[15] (10 ^ 88) : ℕ) : ℝ) := by
  rw [Function.iterate_succ_apply']
  have hge : 5143 ≤ liStep^[14] (10 ^ 88) := ge_5143_of_log_ge (by linarith [liStep_u14])
  refine F3Floor_step_log (by norm_num) liStep_u14 F3_le_li_ge_5143 hge ?_
  have hlu : Real.log ((131010319 : ℝ) / (1000000 : ℝ)) ≤ (4875277 : ℝ) / (1000000 : ℝ) := by
    have h := log_rat_le_pos 131010319 1000000 7 3010319 259010319 ((4875277 : ℝ) / (1000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    push_cast at h; exact h
  have hgl : (7707 : ℝ) / (1000000 : ℝ) ≤ Real.log (1 + 1 / ((131010319 : ℝ) / (1000000 : ℝ)) + (9 / 5 : ℝ) / ((131010319 : ℝ) / (1000000 : ℝ)) ^ 2) := by
    have h1 : (1007737 : ℝ) / (1000000 : ℝ) ≤ 1 + 1 / ((131010319 : ℝ) / (1000000 : ℝ)) + (9 / 5 : ℝ) / ((131010319 : ℝ) / (1000000 : ℝ)) ^ 2 := by norm_num
    have h2 : (7707 : ℝ) / (1000000 : ℝ) ≤ Real.log ((1007737 : ℝ) / (1000000 : ℝ)) := by
      exact (by have h := log_rat_ge_pos 1007737 1000000 0 7737 2007737 ((7707 : ℝ) / (1000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num); push_cast at h; exact h)
    exact h2.trans (Real.log_le_log (by norm_num) h1)
  linarith

private lemma liStep_u16 : (121313341 : ℝ) / (1000000 : ℝ) ≤ Real.log ((liStep^[16] (10 ^ 88) : ℕ) : ℝ) := by
  rw [Function.iterate_succ_apply']
  have hge : 5143 ≤ liStep^[15] (10 ^ 88) := ge_5143_of_log_ge (by linarith [liStep_u15])
  refine F3Floor_step_log (by norm_num) liStep_u15 F3_le_li_ge_5143 hge ?_
  have hlu : Real.log ((126142749 : ℝ) / (1000000 : ℝ)) ≤ (967483 : ℝ) / (200000 : ℝ) := by
    have h := log_rat_le_neg 126142749 1000000 7 1857251 254142749 ((967483 : ℝ) / (200000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    push_cast at h; exact h
  have hgl : (8007 : ℝ) / (1000000 : ℝ) ≤ Real.log (1 + 1 / ((126142749 : ℝ) / (1000000 : ℝ)) + (9 / 5 : ℝ) / ((126142749 : ℝ) / (1000000 : ℝ)) ^ 2) := by
    have h1 : (25201 : ℝ) / (25000 : ℝ) ≤ 1 + 1 / ((126142749 : ℝ) / (1000000 : ℝ)) + (9 / 5 : ℝ) / ((126142749 : ℝ) / (1000000 : ℝ)) ^ 2 := by norm_num
    have h2 : (8007 : ℝ) / (1000000 : ℝ) ≤ Real.log ((25201 : ℝ) / (25000 : ℝ)) := by
      exact (by have h := log_rat_ge_pos 25201 25000 0 201 50201 ((8007 : ℝ) / (1000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num); push_cast at h; exact h)
    exact h2.trans (Real.log_le_log (by norm_num) h1)
  linarith

private lemma liStep_u17 : (58261647 : ℝ) / (500000 : ℝ) ≤ Real.log ((liStep^[17] (10 ^ 88) : ℕ) : ℝ) := by
  rw [Function.iterate_succ_apply']
  have hge : 5143 ≤ liStep^[16] (10 ^ 88) := ge_5143_of_log_ge (by linarith [liStep_u16])
  refine F3Floor_step_log (by norm_num) liStep_u16 F3_le_li_ge_5143 hge ?_
  have hlu : Real.log ((121313341 : ℝ) / (1000000 : ℝ)) ≤ (4798377 : ℝ) / (1000000 : ℝ) := by
    have h := log_rat_le_neg 121313341 1000000 7 6686659 249313341 ((4798377 : ℝ) / (1000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    push_cast at h; exact h
  have hgl : (833 : ℝ) / (100000 : ℝ) ≤ Real.log (1 + 1 / ((121313341 : ℝ) / (1000000 : ℝ)) + (9 / 5 : ℝ) / ((121313341 : ℝ) / (1000000 : ℝ)) ^ 2) := by
    have h1 : (201673 : ℝ) / (200000 : ℝ) ≤ 1 + 1 / ((121313341 : ℝ) / (1000000 : ℝ)) + (9 / 5 : ℝ) / ((121313341 : ℝ) / (1000000 : ℝ)) ^ 2 := by norm_num
    have h2 : (833 : ℝ) / (100000 : ℝ) ≤ Real.log ((201673 : ℝ) / (200000 : ℝ)) := by
      exact (by have h := log_rat_ge_pos 201673 200000 0 1673 401673 ((833 : ℝ) / (100000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num); push_cast at h; exact h)
    exact h2.trans (Real.log_le_log (by norm_num) h1)
  linarith

private lemma liStep_u18 : (55886939 : ℝ) / (500000 : ℝ) ≤ Real.log ((liStep^[18] (10 ^ 88) : ℕ) : ℝ) := by
  rw [Function.iterate_succ_apply']
  have hge : 5143 ≤ liStep^[17] (10 ^ 88) := ge_5143_of_log_ge (by linarith [liStep_u17])
  refine F3Floor_step_log (by norm_num) liStep_u17 F3_le_li_ge_5143 hge ?_
  have hlu : Real.log ((58261647 : ℝ) / (500000 : ℝ)) ≤ (1189523 : ℝ) / (250000 : ℝ) := by
    have h := log_rat_le_neg 58261647 500000 7 5738353 122261647 ((1189523 : ℝ) / (250000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    push_cast at h; exact h
  have hgl : (2169 : ℝ) / (250000 : ℝ) ≤ Real.log (1 + 1 / ((58261647 : ℝ) / (500000 : ℝ)) + (9 / 5 : ℝ) / ((58261647 : ℝ) / (500000 : ℝ)) ^ 2) := by
    have h1 : (504357 : ℝ) / (500000 : ℝ) ≤ 1 + 1 / ((58261647 : ℝ) / (500000 : ℝ)) + (9 / 5 : ℝ) / ((58261647 : ℝ) / (500000 : ℝ)) ^ 2 := by norm_num
    have h2 : (2169 : ℝ) / (250000 : ℝ) ≤ Real.log ((504357 : ℝ) / (500000 : ℝ)) := by
      exact (by have h := log_rat_ge_pos 504357 500000 0 4357 1004357 ((2169 : ℝ) / (250000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num); push_cast at h; exact h)
    exact h2.trans (Real.log_le_log (by norm_num) h1)
  linarith

private lemma liStep_u19 : (6691653 : ℝ) / (62500 : ℝ) ≤ Real.log ((liStep^[19] (10 ^ 88) : ℕ) : ℝ) := by
  rw [Function.iterate_succ_apply']
  have hge : 5143 ≤ liStep^[18] (10 ^ 88) := ge_5143_of_log_ge (by linarith [liStep_u18])
  refine F3Floor_step_log (by norm_num) liStep_u18 F3_le_li_ge_5143 hge ?_
  have hlu : Real.log ((55886939 : ℝ) / (500000 : ℝ)) ≤ (2358239 : ℝ) / (500000 : ℝ) := by
    have h := log_rat_le_neg 55886939 500000 7 8113061 119886939 ((2358239 : ℝ) / (500000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    push_cast at h; exact h
  have hgl : (1131 : ℝ) / (125000 : ℝ) ≤ Real.log (1 + 1 / ((55886939 : ℝ) / (500000 : ℝ)) + (9 / 5 : ℝ) / ((55886939 : ℝ) / (500000 : ℝ)) ^ 2) := by
    have h1 : (100909 : ℝ) / (100000 : ℝ) ≤ 1 + 1 / ((55886939 : ℝ) / (500000 : ℝ)) + (9 / 5 : ℝ) / ((55886939 : ℝ) / (500000 : ℝ)) ^ 2 := by norm_num
    have h2 : (1131 : ℝ) / (125000 : ℝ) ≤ Real.log ((100909 : ℝ) / (100000 : ℝ)) := by
      exact (by have h := log_rat_ge_pos 100909 100000 0 909 200909 ((1131 : ℝ) / (125000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num); push_cast at h; exact h)
    exact h2.trans (Real.log_le_log (by norm_num) h1)
  linarith

private lemma liStep_u20 : (2048049 : ℝ) / (20000 : ℝ) ≤ Real.log ((liStep^[20] (10 ^ 88) : ℕ) : ℝ) := by
  rw [Function.iterate_succ_apply']
  have hge : 5143 ≤ liStep^[19] (10 ^ 88) := ge_5143_of_log_ge (by linarith [liStep_u19])
  refine F3Floor_step_log (by norm_num) liStep_u19 F3_le_li_ge_5143 hge ?_
  have hlu : Real.log ((6691653 : ℝ) / (62500 : ℝ)) ≤ (93469 : ℝ) / (20000 : ℝ) := by
    have h := log_rat_le_neg 6691653 62500 7 1308347 14691653 ((93469 : ℝ) / (20000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    push_cast at h; exact h
  have hgl : (2363 : ℝ) / (250000 : ℝ) ≤ Real.log (1 + 1 / ((6691653 : ℝ) / (62500 : ℝ)) + (9 / 5 : ℝ) / ((6691653 : ℝ) / (62500 : ℝ)) ^ 2) := by
    have h1 : (1009497 : ℝ) / (1000000 : ℝ) ≤ 1 + 1 / ((6691653 : ℝ) / (62500 : ℝ)) + (9 / 5 : ℝ) / ((6691653 : ℝ) / (62500 : ℝ)) ^ 2 := by norm_num
    have h2 : (2363 : ℝ) / (250000 : ℝ) ≤ Real.log ((1009497 : ℝ) / (1000000 : ℝ)) := by
      exact (by have h := log_rat_ge_pos 1009497 1000000 0 9497 2009497 ((2363 : ℝ) / (250000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num); push_cast at h; exact h)
    exact h2.trans (Real.log_le_log (by norm_num) h1)
  linarith

private lemma liStep_u21 : (48891713 : ℝ) / (500000 : ℝ) ≤ Real.log ((liStep^[21] (10 ^ 88) : ℕ) : ℝ) := by
  rw [Function.iterate_succ_apply']
  have hge : 5143 ≤ liStep^[20] (10 ^ 88) := ge_5143_of_log_ge (by linarith [liStep_u20])
  refine F3Floor_step_log (by norm_num) liStep_u20 F3_le_li_ge_5143 hge ?_
  have hlu : Real.log ((2048049 : ℝ) / (20000 : ℝ)) ≤ (4628911 : ℝ) / (1000000 : ℝ) := by
    have h := log_rat_le_neg 2048049 20000 7 511951 4608049 ((4628911 : ℝ) / (1000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    push_cast at h; exact h
  have hgl : (9887 : ℝ) / (1000000 : ℝ) ≤ Real.log (1 + 1 / ((2048049 : ℝ) / (20000 : ℝ)) + (9 / 5 : ℝ) / ((2048049 : ℝ) / (20000 : ℝ)) ^ 2) := by
    have h1 : (1009937 : ℝ) / (1000000 : ℝ) ≤ 1 + 1 / ((2048049 : ℝ) / (20000 : ℝ)) + (9 / 5 : ℝ) / ((2048049 : ℝ) / (20000 : ℝ)) ^ 2 := by norm_num
    have h2 : (9887 : ℝ) / (1000000 : ℝ) ≤ Real.log ((1009937 : ℝ) / (1000000 : ℝ)) := by
      exact (by have h := log_rat_ge_pos 1009937 1000000 0 9937 2009937 ((9887 : ℝ) / (1000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num); push_cast at h; exact h)
    exact h2.trans (Real.log_le_log (by norm_num) h1)
  linarith

private lemma liStep_u22 : (9321103 : ℝ) / (100000 : ℝ) ≤ Real.log ((liStep^[22] (10 ^ 88) : ℕ) : ℝ) := by
  rw [Function.iterate_succ_apply']
  have hge : 5143 ≤ liStep^[21] (10 ^ 88) := ge_5143_of_log_ge (by linarith [liStep_u21])
  refine F3Floor_step_log (by norm_num) liStep_u21 F3_le_li_ge_5143 hge ?_
  have hlu : Real.log ((48891713 : ℝ) / (500000 : ℝ)) ≤ (1145689 : ℝ) / (250000 : ℝ) := by
    have h := log_rat_le_neg 48891713 500000 7 15108287 112891713 ((1145689 : ℝ) / (250000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    push_cast at h; exact h
  have hgl : (259 : ℝ) / (25000 : ℝ) ≤ Real.log (1 + 1 / ((48891713 : ℝ) / (500000 : ℝ)) + (9 / 5 : ℝ) / ((48891713 : ℝ) / (500000 : ℝ)) ^ 2) := by
    have h1 : (505207 : ℝ) / (500000 : ℝ) ≤ 1 + 1 / ((48891713 : ℝ) / (500000 : ℝ)) + (9 / 5 : ℝ) / ((48891713 : ℝ) / (500000 : ℝ)) ^ 2 := by norm_num
    have h2 : (259 : ℝ) / (25000 : ℝ) ≤ Real.log ((505207 : ℝ) / (500000 : ℝ)) := by
      exact (by have h := log_rat_ge_pos 505207 500000 0 5207 1005207 ((259 : ℝ) / (25000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num); push_cast at h; exact h)
    exact h2.trans (Real.log_le_log (by norm_num) h1)
  linarith

private lemma liStep_u23 : (44343519 : ℝ) / (500000 : ℝ) ≤ Real.log ((liStep^[23] (10 ^ 88) : ℕ) : ℝ) := by
  rw [Function.iterate_succ_apply']
  have hge : 5143 ≤ liStep^[22] (10 ^ 88) := ge_5143_of_log_ge (by linarith [liStep_u22])
  refine F3Floor_step_log (by norm_num) liStep_u22 F3_le_li_ge_5143 hge ?_
  have hlu : Real.log ((9321103 : ℝ) / (100000 : ℝ)) ≤ (4534867 : ℝ) / (1000000 : ℝ) := by
    have h := log_rat_le_neg 9321103 100000 7 3478897 22121103 ((4534867 : ℝ) / (1000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    push_cast at h; exact h
  have hgl : (87 : ℝ) / (8000 : ℝ) ≤ Real.log (1 + 1 / ((9321103 : ℝ) / (100000 : ℝ)) + (9 / 5 : ℝ) / ((9321103 : ℝ) / (100000 : ℝ)) ^ 2) := by
    have h1 : (202187 : ℝ) / (200000 : ℝ) ≤ 1 + 1 / ((9321103 : ℝ) / (100000 : ℝ)) + (9 / 5 : ℝ) / ((9321103 : ℝ) / (100000 : ℝ)) ^ 2 := by norm_num
    have h2 : (87 : ℝ) / (8000 : ℝ) ≤ Real.log ((202187 : ℝ) / (200000 : ℝ)) := by
      exact (by have h := log_rat_ge_pos 202187 200000 0 2187 402187 ((87 : ℝ) / (8000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num); push_cast at h; exact h)
    exact h2.trans (Real.log_le_log (by norm_num) h1)
  linarith

private lemma liStep_u24 : (84213361 : ℝ) / (1000000 : ℝ) ≤ Real.log ((liStep^[24] (10 ^ 88) : ℕ) : ℝ) := by
  rw [Function.iterate_succ_apply']
  have hge : 5143 ≤ liStep^[23] (10 ^ 88) := ge_5143_of_log_ge (by linarith [liStep_u23])
  refine F3Floor_step_log (by norm_num) liStep_u23 F3_le_li_ge_5143 hge ?_
  have hlu : Real.log ((44343519 : ℝ) / (500000 : ℝ)) ≤ (897023 : ℝ) / (200000 : ℝ) := by
    have h := log_rat_le_pos 44343519 500000 6 12343519 76343519 ((897023 : ℝ) / (200000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    push_cast at h; exact h
  have hgl : (5719 : ℝ) / (500000 : ℝ) ≤ Real.log (1 + 1 / ((44343519 : ℝ) / (500000 : ℝ)) + (9 / 5 : ℝ) / ((44343519 : ℝ) / (500000 : ℝ)) ^ 2) := by
    have h1 : (63219 : ℝ) / (62500 : ℝ) ≤ 1 + 1 / ((44343519 : ℝ) / (500000 : ℝ)) + (9 / 5 : ℝ) / ((44343519 : ℝ) / (500000 : ℝ)) ^ 2 := by norm_num
    have h2 : (5719 : ℝ) / (500000 : ℝ) ≤ Real.log ((63219 : ℝ) / (62500 : ℝ)) := by
      exact (by have h := log_rat_ge_pos 63219 62500 0 719 125719 ((5719 : ℝ) / (500000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num); push_cast at h; exact h)
    exact h2.trans (Real.log_le_log (by norm_num) h1)
  linarith

private lemma liStep_u25 : (39896031 : ℝ) / (500000 : ℝ) ≤ Real.log ((liStep^[25] (10 ^ 88) : ℕ) : ℝ) := by
  rw [Function.iterate_succ_apply']
  have hge : 5143 ≤ liStep^[24] (10 ^ 88) := ge_5143_of_log_ge (by linarith [liStep_u24])
  refine F3Floor_step_log (by norm_num) liStep_u24 F3_le_li_ge_5143 hge ?_
  have hlu : Real.log ((84213361 : ℝ) / (1000000 : ℝ)) ≤ (2216677 : ℝ) / (500000 : ℝ) := by
    have h := log_rat_le_pos 84213361 1000000 6 20213361 148213361 ((2216677 : ℝ) / (500000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    push_cast at h; exact h
  have hgl : (2411 : ℝ) / (200000 : ℝ) ≤ Real.log (1 + 1 / ((84213361 : ℝ) / (1000000 : ℝ)) + (9 / 5 : ℝ) / ((84213361 : ℝ) / (1000000 : ℝ)) ^ 2) := by
    have h1 : (31629 : ℝ) / (31250 : ℝ) ≤ 1 + 1 / ((84213361 : ℝ) / (1000000 : ℝ)) + (9 / 5 : ℝ) / ((84213361 : ℝ) / (1000000 : ℝ)) ^ 2 := by norm_num
    have h2 : (2411 : ℝ) / (200000 : ℝ) ≤ Real.log ((31629 : ℝ) / (31250 : ℝ)) := by
      exact (by have h := log_rat_ge_pos 31629 31250 0 379 62879 ((2411 : ℝ) / (200000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num); push_cast at h; exact h)
    exact h2.trans (Real.log_le_log (by norm_num) h1)
  linarith

private lemma liStep_u26 : (7542537 : ℝ) / (100000 : ℝ) ≤ Real.log ((liStep^[26] (10 ^ 88) : ℕ) : ℝ) := by
  rw [Function.iterate_succ_apply']
  have hge : 5143 ≤ liStep^[25] (10 ^ 88) := ge_5143_of_log_ge (by linarith [liStep_u25])
  refine F3Floor_step_log (by norm_num) liStep_u25 F3_le_li_ge_5143 hge ?_
  have hlu : Real.log ((39896031 : ℝ) / (500000 : ℝ)) ≤ (175177 : ℝ) / (40000 : ℝ) := by
    have h := log_rat_le_pos 39896031 500000 6 7896031 71896031 ((175177 : ℝ) / (40000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    push_cast at h; exact h
  have hgl : (12733 : ℝ) / (1000000 : ℝ) ≤ Real.log (1 + 1 / ((39896031 : ℝ) / (500000 : ℝ)) + (9 / 5 : ℝ) / ((39896031 : ℝ) / (500000 : ℝ)) ^ 2) := by
    have h1 : (202563 : ℝ) / (200000 : ℝ) ≤ 1 + 1 / ((39896031 : ℝ) / (500000 : ℝ)) + (9 / 5 : ℝ) / ((39896031 : ℝ) / (500000 : ℝ)) ^ 2 := by norm_num
    have h2 : (12733 : ℝ) / (1000000 : ℝ) ≤ Real.log ((202563 : ℝ) / (200000 : ℝ)) := by
      exact (by have h := log_rat_ge_pos 202563 200000 0 2563 402563 ((12733 : ℝ) / (1000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num); push_cast at h; exact h)
    exact h2.trans (Real.log_le_log (by norm_num) h1)
  linarith

private lemma liStep_u27 : (17778927 : ℝ) / (250000 : ℝ) ≤ Real.log ((liStep^[27] (10 ^ 88) : ℕ) : ℝ) := by
  rw [Function.iterate_succ_apply']
  have hge : 5143 ≤ liStep^[26] (10 ^ 88) := ge_5143_of_log_ge (by linarith [liStep_u26])
  refine F3Floor_step_log (by norm_num) liStep_u26 F3_le_li_ge_5143 hge ?_
  have hlu : Real.log ((7542537 : ℝ) / (100000 : ℝ)) ≤ (540393 : ℝ) / (125000 : ℝ) := by
    have h := log_rat_le_pos 7542537 100000 6 1142537 13942537 ((540393 : ℝ) / (125000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    push_cast at h; exact h
  have hgl : (6741 : ℝ) / (500000 : ℝ) ≤ Real.log (1 + 1 / ((7542537 : ℝ) / (100000 : ℝ)) + (9 / 5 : ℝ) / ((7542537 : ℝ) / (100000 : ℝ)) ^ 2) := by
    have h1 : (506787 : ℝ) / (500000 : ℝ) ≤ 1 + 1 / ((7542537 : ℝ) / (100000 : ℝ)) + (9 / 5 : ℝ) / ((7542537 : ℝ) / (100000 : ℝ)) ^ 2 := by norm_num
    have h2 : (6741 : ℝ) / (500000 : ℝ) ≤ Real.log ((506787 : ℝ) / (500000 : ℝ)) := by
      exact (by have h := log_rat_ge_pos 506787 500000 0 6787 1006787 ((6741 : ℝ) / (500000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num); push_cast at h; exact h)
    exact h2.trans (Real.log_le_log (by norm_num) h1)
  linarith

private lemma liStep_u28 : (66865713 : ℝ) / (1000000 : ℝ) ≤ Real.log ((liStep^[28] (10 ^ 88) : ℕ) : ℝ) := by
  rw [Function.iterate_succ_apply']
  have hge : 5143 ≤ liStep^[27] (10 ^ 88) := ge_5143_of_log_ge (by linarith [liStep_u27])
  refine F3Floor_step_log (by norm_num) liStep_u27 F3_le_li_ge_5143 hge ?_
  have hlu : Real.log ((17778927 : ℝ) / (250000 : ℝ)) ≤ (4264309 : ℝ) / (1000000 : ℝ) := by
    have h := log_rat_le_pos 17778927 250000 6 1778927 33778927 ((4264309 : ℝ) / (1000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    push_cast at h; exact h
  have hgl : (7157 : ℝ) / (500000 : ℝ) ≤ Real.log (1 + 1 / ((17778927 : ℝ) / (250000 : ℝ)) + (9 / 5 : ℝ) / ((17778927 : ℝ) / (250000 : ℝ)) ^ 2) := by
    have h1 : (1014417 : ℝ) / (1000000 : ℝ) ≤ 1 + 1 / ((17778927 : ℝ) / (250000 : ℝ)) + (9 / 5 : ℝ) / ((17778927 : ℝ) / (250000 : ℝ)) ^ 2 := by norm_num
    have h2 : (7157 : ℝ) / (500000 : ℝ) ≤ Real.log ((1014417 : ℝ) / (1000000 : ℝ)) := by
      exact (by have h := log_rat_ge_pos 1014417 1000000 0 14417 2014417 ((7157 : ℝ) / (500000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num); push_cast at h; exact h)
    exact h2.trans (Real.log_le_log (by norm_num) h1)
  linarith

private lemma liStep_u29 : (31339133 : ℝ) / (500000 : ℝ) ≤ Real.log ((liStep^[29] (10 ^ 88) : ℕ) : ℝ) := by
  rw [Function.iterate_succ_apply']
  have hge : 5143 ≤ liStep^[28] (10 ^ 88) := ge_5143_of_log_ge (by linarith [liStep_u28])
  refine F3Floor_step_log (by norm_num) liStep_u28 F3_le_li_ge_5143 hge ?_
  have hlu : Real.log ((66865713 : ℝ) / (1000000 : ℝ)) ≤ (4202687 : ℝ) / (1000000 : ℝ) := by
    have h := log_rat_le_pos 66865713 1000000 6 2865713 130865713 ((4202687 : ℝ) / (1000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    push_cast at h; exact h
  have hgl : (381 : ℝ) / (25000 : ℝ) ≤ Real.log (1 + 1 / ((66865713 : ℝ) / (1000000 : ℝ)) + (9 / 5 : ℝ) / ((66865713 : ℝ) / (1000000 : ℝ)) ^ 2) := by
    have h1 : (1015357 : ℝ) / (1000000 : ℝ) ≤ 1 + 1 / ((66865713 : ℝ) / (1000000 : ℝ)) + (9 / 5 : ℝ) / ((66865713 : ℝ) / (1000000 : ℝ)) ^ 2 := by norm_num
    have h2 : (381 : ℝ) / (25000 : ℝ) ≤ Real.log ((1015357 : ℝ) / (1000000 : ℝ)) := by
      exact (by have h := log_rat_ge_pos 1015357 1000000 0 15357 2015357 ((381 : ℝ) / (25000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num); push_cast at h; exact h)
    exact h2.trans (Real.log_le_log (by norm_num) h1)
  linarith

private lemma liStep_u30 : (58556529 : ℝ) / (1000000 : ℝ) ≤ Real.log ((liStep^[30] (10 ^ 88) : ℕ) : ℝ) := by
  rw [Function.iterate_succ_apply']
  have hge : 5143 ≤ liStep^[29] (10 ^ 88) := ge_5143_of_log_ge (by linarith [liStep_u29])
  refine F3Floor_step_log (by norm_num) liStep_u29 F3_le_li_ge_5143 hge ?_
  have hlu : Real.log ((31339133 : ℝ) / (500000 : ℝ)) ≤ (827603 : ℝ) / (200000 : ℝ) := by
    have h := log_rat_le_neg 31339133 500000 6 660867 63339133 ((827603 : ℝ) / (200000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    push_cast at h; exact h
  have hgl : (8139 : ℝ) / (500000 : ℝ) ≤ Real.log (1 + 1 / ((31339133 : ℝ) / (500000 : ℝ)) + (9 / 5 : ℝ) / ((31339133 : ℝ) / (500000 : ℝ)) ^ 2) := by
    have h1 : (254103 : ℝ) / (250000 : ℝ) ≤ 1 + 1 / ((31339133 : ℝ) / (500000 : ℝ)) + (9 / 5 : ℝ) / ((31339133 : ℝ) / (500000 : ℝ)) ^ 2 := by norm_num
    have h2 : (8139 : ℝ) / (500000 : ℝ) ≤ Real.log ((254103 : ℝ) / (250000 : ℝ)) := by
      exact (by have h := log_rat_ge_pos 254103 250000 0 4103 504103 ((8139 : ℝ) / (500000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num); push_cast at h; exact h)
    exact h2.trans (Real.log_le_log (by norm_num) h1)
  linarith

private lemma liStep_u31 : (3406499 : ℝ) / (62500 : ℝ) ≤ Real.log ((liStep^[31] (10 ^ 88) : ℕ) : ℝ) := by
  rw [Function.iterate_succ_apply']
  have hge : 5143 ≤ liStep^[30] (10 ^ 88) := ge_5143_of_log_ge (by linarith [liStep_u30])
  refine F3Floor_step_log (by norm_num) liStep_u30 F3_le_li_ge_5143 hge ?_
  have hlu : Real.log ((58556529 : ℝ) / (1000000 : ℝ)) ≤ (4069993 : ℝ) / (1000000 : ℝ) := by
    have h := log_rat_le_neg 58556529 1000000 6 5443471 122556529 ((4069993 : ℝ) / (1000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    push_cast at h; exact h
  have hgl : (2181 : ℝ) / (125000 : ℝ) ≤ Real.log (1 + 1 / ((58556529 : ℝ) / (1000000 : ℝ)) + (9 / 5 : ℝ) / ((58556529 : ℝ) / (1000000 : ℝ)) ^ 2) := by
    have h1 : (508801 : ℝ) / (500000 : ℝ) ≤ 1 + 1 / ((58556529 : ℝ) / (1000000 : ℝ)) + (9 / 5 : ℝ) / ((58556529 : ℝ) / (1000000 : ℝ)) ^ 2 := by norm_num
    have h2 : (2181 : ℝ) / (125000 : ℝ) ≤ Real.log ((508801 : ℝ) / (500000 : ℝ)) := by
      exact (by have h := log_rat_ge_pos 508801 500000 0 8801 1008801 ((2181 : ℝ) / (125000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num); push_cast at h; exact h)
    exact h2.trans (Real.log_le_log (by norm_num) h1)
  linarith

private lemma liStep_u32 : (10104897 : ℝ) / (200000 : ℝ) ≤ Real.log ((liStep^[32] (10 ^ 88) : ℕ) : ℝ) := by
  rw [Function.iterate_succ_apply']
  have hge : 5143 ≤ liStep^[31] (10 ^ 88) := ge_5143_of_log_ge (by linarith [liStep_u31])
  refine F3Floor_step_log (by norm_num) liStep_u31 F3_le_li_ge_5143 hge ?_
  have hlu : Real.log ((3406499 : ℝ) / (62500 : ℝ)) ≤ (1999137 : ℝ) / (500000 : ℝ) := by
    have h := log_rat_le_neg 3406499 62500 6 593501 7406499 ((1999137 : ℝ) / (500000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    push_cast at h; exact h
  have hgl : (751 : ℝ) / (40000 : ℝ) ≤ Real.log (1 + 1 / ((3406499 : ℝ) / (62500 : ℝ)) + (9 / 5 : ℝ) / ((3406499 : ℝ) / (62500 : ℝ)) ^ 2) := by
    have h1 : (1018953 : ℝ) / (1000000 : ℝ) ≤ 1 + 1 / ((3406499 : ℝ) / (62500 : ℝ)) + (9 / 5 : ℝ) / ((3406499 : ℝ) / (62500 : ℝ)) ^ 2 := by norm_num
    have h2 : (751 : ℝ) / (40000 : ℝ) ≤ Real.log ((1018953 : ℝ) / (1000000 : ℝ)) := by
      exact (by have h := log_rat_ge_pos 1018953 1000000 0 18953 2018953 ((751 : ℝ) / (40000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num); push_cast at h; exact h)
    exact h2.trans (Real.log_le_log (by norm_num) h1)
  linarith

private lemma liStep_u33 : (9324463 : ℝ) / (200000 : ℝ) ≤ Real.log ((liStep^[33] (10 ^ 88) : ℕ) : ℝ) := by
  rw [Function.iterate_succ_apply']
  have hge : 5143 ≤ liStep^[32] (10 ^ 88) := ge_5143_of_log_ge (by linarith [liStep_u32])
  refine F3Floor_step_log (by norm_num) liStep_u32 F3_le_li_ge_5143 hge ?_
  have hlu : Real.log ((10104897 : ℝ) / (200000 : ℝ)) ≤ (3922459 : ℝ) / (1000000 : ℝ) := by
    have h := log_rat_le_neg 10104897 200000 6 2695103 22904897 ((3922459 : ℝ) / (1000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    push_cast at h; exact h
  have hgl : (20289 : ℝ) / (1000000 : ℝ) ≤ Real.log (1 + 1 / ((10104897 : ℝ) / (200000 : ℝ)) + (9 / 5 : ℝ) / ((10104897 : ℝ) / (200000 : ℝ)) ^ 2) := by
    have h1 : (1020497 : ℝ) / (1000000 : ℝ) ≤ 1 + 1 / ((10104897 : ℝ) / (200000 : ℝ)) + (9 / 5 : ℝ) / ((10104897 : ℝ) / (200000 : ℝ)) ^ 2 := by norm_num
    have h2 : (20289 : ℝ) / (1000000 : ℝ) ≤ Real.log ((1020497 : ℝ) / (1000000 : ℝ)) := by
      exact (by have h := log_rat_ge_pos 1020497 1000000 0 20497 2020497 ((20289 : ℝ) / (1000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num); push_cast at h; exact h)
    exact h2.trans (Real.log_le_log (by norm_num) h1)
  linarith

private lemma liStep_u34 : (42802267 : ℝ) / (1000000 : ℝ) ≤ Real.log ((liStep^[34] (10 ^ 88) : ℕ) : ℝ) := by
  rw [Function.iterate_succ_apply']
  have hge : 5143 ≤ liStep^[33] (10 ^ 88) := ge_5143_of_log_ge (by linarith [liStep_u33])
  refine F3Floor_step_log (by norm_num) liStep_u33 F3_le_li_ge_5143 hge ?_
  have hlu : Real.log ((9324463 : ℝ) / (200000 : ℝ)) ≤ (24013 : ℝ) / (6250 : ℝ) := by
    have h := log_rat_le_neg 9324463 200000 6 3475537 22124463 ((24013 : ℝ) / (6250 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    push_cast at h; exact h
  have hgl : (1377 : ℝ) / (62500 : ℝ) ≤ Real.log (1 + 1 / ((9324463 : ℝ) / (200000 : ℝ)) + (9 / 5 : ℝ) / ((9324463 : ℝ) / (200000 : ℝ)) ^ 2) := by
    have h1 : (1022277 : ℝ) / (1000000 : ℝ) ≤ 1 + 1 / ((9324463 : ℝ) / (200000 : ℝ)) + (9 / 5 : ℝ) / ((9324463 : ℝ) / (200000 : ℝ)) ^ 2 := by norm_num
    have h2 : (1377 : ℝ) / (62500 : ℝ) ≤ Real.log ((1022277 : ℝ) / (1000000 : ℝ)) := by
      exact (by have h := log_rat_ge_pos 1022277 1000000 0 22277 2022277 ((1377 : ℝ) / (62500 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num); push_cast at h; exact h)
    exact h2.trans (Real.log_le_log (by norm_num) h1)
  linarith

private lemma liStep_u35 : (1220929 : ℝ) / (31250 : ℝ) ≤ Real.log ((liStep^[35] (10 ^ 88) : ℕ) : ℝ) := by
  rw [Function.iterate_succ_apply']
  have hge : 5143 ≤ liStep^[34] (10 ^ 88) := ge_5143_of_log_ge (by linarith [liStep_u34])
  refine F3Floor_step_log (by norm_num) liStep_u34 F3_le_li_ge_5143 hge ?_
  have hlu : Real.log ((42802267 : ℝ) / (1000000 : ℝ)) ≤ (234787 : ℝ) / (62500 : ℝ) := by
    have h := log_rat_le_pos 42802267 1000000 5 10802267 74802267 ((234787 : ℝ) / (62500 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    push_cast at h; exact h
  have hgl : (24053 : ℝ) / (1000000 : ℝ) ≤ Real.log (1 + 1 / ((42802267 : ℝ) / (1000000 : ℝ)) + (9 / 5 : ℝ) / ((42802267 : ℝ) / (1000000 : ℝ)) ^ 2) := by
    have h1 : (204869 : ℝ) / (200000 : ℝ) ≤ 1 + 1 / ((42802267 : ℝ) / (1000000 : ℝ)) + (9 / 5 : ℝ) / ((42802267 : ℝ) / (1000000 : ℝ)) ^ 2 := by norm_num
    have h2 : (24053 : ℝ) / (1000000 : ℝ) ≤ Real.log ((204869 : ℝ) / (200000 : ℝ)) := by
      exact (by have h := log_rat_ge_pos 204869 200000 0 4869 404869 ((24053 : ℝ) / (1000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num); push_cast at h; exact h)
    exact h2.trans (Real.log_le_log (by norm_num) h1)
  linarith

private lemma liStep_u36 : (35430801 : ℝ) / (1000000 : ℝ) ≤ Real.log ((liStep^[36] (10 ^ 88) : ℕ) : ℝ) := by
  rw [Function.iterate_succ_apply']
  have hge : 5143 ≤ liStep^[35] (10 ^ 88) := ge_5143_of_log_ge (by linarith [liStep_u35])
  refine F3Floor_step_log (by norm_num) liStep_u35 F3_le_li_ge_5143 hge ?_
  have hlu : Real.log ((1220929 : ℝ) / (31250 : ℝ)) ≤ (916337 : ℝ) / (250000 : ℝ) := by
    have h := log_rat_le_pos 1220929 31250 5 220929 2220929 ((916337 : ℝ) / (250000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    push_cast at h; exact h
  have hgl : (26421 : ℝ) / (1000000 : ℝ) ≤ Real.log (1 + 1 / ((1220929 : ℝ) / (31250 : ℝ)) + (9 / 5 : ℝ) / ((1220929 : ℝ) / (31250 : ℝ)) ^ 2) := by
    have h1 : (513387 : ℝ) / (500000 : ℝ) ≤ 1 + 1 / ((1220929 : ℝ) / (31250 : ℝ)) + (9 / 5 : ℝ) / ((1220929 : ℝ) / (31250 : ℝ)) ^ 2 := by norm_num
    have h2 : (26421 : ℝ) / (1000000 : ℝ) ≤ Real.log ((513387 : ℝ) / (500000 : ℝ)) := by
      exact (by have h := log_rat_ge_pos 513387 500000 0 13387 1013387 ((26421 : ℝ) / (1000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num); push_cast at h; exact h)
    exact h2.trans (Real.log_le_log (by norm_num) h1)
  linarith

private lemma liStep_u37 : (7973111 : ℝ) / (250000 : ℝ) ≤ Real.log ((liStep^[37] (10 ^ 88) : ℕ) : ℝ) := by
  rw [Function.iterate_succ_apply']
  have hge : 5143 ≤ liStep^[36] (10 ^ 88) := ge_5143_of_log_ge (by linarith [liStep_u36])
  refine F3Floor_step_log (by norm_num) liStep_u36 F3_le_li_ge_5143 hge ?_
  have hlu : Real.log ((35430801 : ℝ) / (1000000 : ℝ)) ≤ (1783791 : ℝ) / (500000 : ℝ) := by
    have h := log_rat_le_pos 35430801 1000000 5 3430801 67430801 ((1783791 : ℝ) / (500000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    push_cast at h; exact h
  have hgl : (1169 : ℝ) / (40000 : ℝ) ≤ Real.log (1 + 1 / ((35430801 : ℝ) / (1000000 : ℝ)) + (9 / 5 : ℝ) / ((35430801 : ℝ) / (1000000 : ℝ)) ^ 2) := by
    have h1 : (1029657 : ℝ) / (1000000 : ℝ) ≤ 1 + 1 / ((35430801 : ℝ) / (1000000 : ℝ)) + (9 / 5 : ℝ) / ((35430801 : ℝ) / (1000000 : ℝ)) ^ 2 := by norm_num
    have h2 : (1169 : ℝ) / (40000 : ℝ) ≤ Real.log ((1029657 : ℝ) / (1000000 : ℝ)) := by
      exact (by have h := log_rat_ge_pos 1029657 1000000 0 29657 2029657 ((1169 : ℝ) / (40000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num); push_cast at h; exact h)
    exact h2.trans (Real.log_le_log (by norm_num) h1)
  linarith

private lemma liStep_u38 : (14231331 : ℝ) / (500000 : ℝ) ≤ Real.log ((liStep^[38] (10 ^ 88) : ℕ) : ℝ) := by
  rw [Function.iterate_succ_apply']
  have hge : 5143 ≤ liStep^[37] (10 ^ 88) := ge_5143_of_log_ge (by linarith [liStep_u37])
  refine F3Floor_step_log (by norm_num) liStep_u37 F3_le_li_ge_5143 hge ?_
  have hlu : Real.log ((7973111 : ℝ) / (250000 : ℝ)) ≤ (346237 : ℝ) / (100000 : ℝ) := by
    have h := log_rat_le_neg 7973111 250000 5 26889 15973111 ((346237 : ℝ) / (100000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    push_cast at h; exact h
  have hgl : (8147 : ℝ) / (250000 : ℝ) ≤ Real.log (1 + 1 / ((7973111 : ℝ) / (250000 : ℝ)) + (9 / 5 : ℝ) / ((7973111 : ℝ) / (250000 : ℝ)) ^ 2) := by
    have h1 : (1653 : ℝ) / (1600 : ℝ) ≤ 1 + 1 / ((7973111 : ℝ) / (250000 : ℝ)) + (9 / 5 : ℝ) / ((7973111 : ℝ) / (250000 : ℝ)) ^ 2 := by norm_num
    have h2 : (8147 : ℝ) / (250000 : ℝ) ≤ Real.log ((1653 : ℝ) / (1600 : ℝ)) := by
      exact (by have h := log_rat_ge_pos 1653 1600 0 53 3253 ((8147 : ℝ) / (250000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num); push_cast at h; exact h)
    exact h2.trans (Real.log_le_log (by norm_num) h1)
  linarith

private lemma liStep_u39 : (12575371 : ℝ) / (500000 : ℝ) ≤ Real.log ((liStep^[39] (10 ^ 88) : ℕ) : ℝ) := by
  rw [Function.iterate_succ_apply']
  have hge : 5143 ≤ liStep^[38] (10 ^ 88) := ge_5143_of_log_ge (by linarith [liStep_u38])
  refine F3Floor_step_log (by norm_num) liStep_u38 F3_le_li_ge_5143 hge ?_
  have hlu : Real.log ((14231331 : ℝ) / (500000 : ℝ)) ≤ (1674297 : ℝ) / (500000 : ℝ) := by
    have h := log_rat_le_neg 14231331 500000 5 1768669 30231331 ((1674297 : ℝ) / (500000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    push_cast at h; exact h
  have hgl : (18337 : ℝ) / (500000 : ℝ) ≤ Real.log (1 + 1 / ((14231331 : ℝ) / (500000 : ℝ)) + (9 / 5 : ℝ) / ((14231331 : ℝ) / (500000 : ℝ)) ^ 2) := by
    have h1 : (207471 : ℝ) / (200000 : ℝ) ≤ 1 + 1 / ((14231331 : ℝ) / (500000 : ℝ)) + (9 / 5 : ℝ) / ((14231331 : ℝ) / (500000 : ℝ)) ^ 2 := by norm_num
    have h2 : (18337 : ℝ) / (500000 : ℝ) ≤ Real.log ((207471 : ℝ) / (200000 : ℝ)) := by
      exact (by have h := log_rat_ge_pos 207471 200000 0 7471 407471 ((18337 : ℝ) / (500000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num); push_cast at h; exact h)
    exact h2.trans (Real.log_le_log (by norm_num) h1)
  linarith

private lemma liStep_u40 : (2745947 : ℝ) / (125000 : ℝ) ≤ Real.log ((liStep^[40] (10 ^ 88) : ℕ) : ℝ) := by
  rw [Function.iterate_succ_apply']
  have hge : 5143 ≤ liStep^[39] (10 ^ 88) := ge_5143_of_log_ge (by linarith [liStep_u39])
  refine F3Floor_step_log (by norm_num) liStep_u39 F3_le_li_ge_5143 hge ?_
  have hlu : Real.log ((12575371 : ℝ) / (500000 : ℝ)) ≤ (403111 : ℝ) / (125000 : ℝ) := by
    have h := log_rat_le_neg 12575371 500000 5 3424629 28575371 ((403111 : ℝ) / (125000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    push_cast at h; exact h
  have hgl : (20861 : ℝ) / (500000 : ℝ) ≤ Real.log (1 + 1 / ((12575371 : ℝ) / (500000 : ℝ)) + (9 / 5 : ℝ) / ((12575371 : ℝ) / (500000 : ℝ)) ^ 2) := by
    have h1 : (208521 : ℝ) / (200000 : ℝ) ≤ 1 + 1 / ((12575371 : ℝ) / (500000 : ℝ)) + (9 / 5 : ℝ) / ((12575371 : ℝ) / (500000 : ℝ)) ^ 2 := by norm_num
    have h2 : (20861 : ℝ) / (500000 : ℝ) ≤ Real.log ((208521 : ℝ) / (200000 : ℝ)) := by
      exact (by have h := log_rat_ge_pos 208521 200000 0 8521 408521 ((20861 : ℝ) / (500000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num); push_cast at h; exact h)
    exact h2.trans (Real.log_le_log (by norm_num) h1)
  linarith

private lemma liStep_u41 : (4731521 : ℝ) / (250000 : ℝ) ≤ Real.log ((liStep^[41] (10 ^ 88) : ℕ) : ℝ) := by
  rw [Function.iterate_succ_apply']
  have hge : 5143 ≤ liStep^[40] (10 ^ 88) := ge_5143_of_log_ge (by linarith [liStep_u40])
  refine F3Floor_step_log (by norm_num) liStep_u40 F3_le_li_ge_5143 hge ?_
  have hlu : Real.log ((2745947 : ℝ) / (125000 : ℝ)) ≤ (96549 : ℝ) / (31250 : ℝ) := by
    have h := log_rat_le_pos 2745947 125000 4 745947 4745947 ((96549 : ℝ) / (31250 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    push_cast at h; exact h
  have hgl : (12019 : ℝ) / (250000 : ℝ) ≤ Real.log (1 + 1 / ((2745947 : ℝ) / (125000 : ℝ)) + (9 / 5 : ℝ) / ((2745947 : ℝ) / (125000 : ℝ)) ^ 2) := by
    have h1 : (1049251 : ℝ) / (1000000 : ℝ) ≤ 1 + 1 / ((2745947 : ℝ) / (125000 : ℝ)) + (9 / 5 : ℝ) / ((2745947 : ℝ) / (125000 : ℝ)) ^ 2 := by norm_num
    have h2 : (12019 : ℝ) / (250000 : ℝ) ≤ Real.log ((1049251 : ℝ) / (1000000 : ℝ)) := by
      exact (by have h := log_rat_ge_pos 1049251 1000000 0 49251 2049251 ((12019 : ℝ) / (250000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num); push_cast at h; exact h)
    exact h2.trans (Real.log_le_log (by norm_num) h1)
  linarith

private lemma liStep_u42 : (16041791 : ℝ) / (1000000 : ℝ) ≤ Real.log ((liStep^[42] (10 ^ 88) : ℕ) : ℝ) := by
  rw [Function.iterate_succ_apply']
  have hge : 5143 ≤ liStep^[41] (10 ^ 88) := ge_5143_of_log_ge (by linarith [liStep_u41])
  refine F3Floor_step_log (by norm_num) liStep_u41 F3_le_li_ge_5143 hge ?_
  have hlu : Real.log ((4731521 : ℝ) / (250000 : ℝ)) ≤ (1470271 : ℝ) / (500000 : ℝ) := by
    have h := log_rat_le_pos 4731521 250000 4 731521 8731521 ((1470271 : ℝ) / (500000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    push_cast at h; exact h
  have hgl : (56249 : ℝ) / (1000000 : ℝ) ≤ Real.log (1 + 1 / ((4731521 : ℝ) / (250000 : ℝ)) + (9 / 5 : ℝ) / ((4731521 : ℝ) / (250000 : ℝ)) ^ 2) := by
    have h1 : (528931 : ℝ) / (500000 : ℝ) ≤ 1 + 1 / ((4731521 : ℝ) / (250000 : ℝ)) + (9 / 5 : ℝ) / ((4731521 : ℝ) / (250000 : ℝ)) ^ 2 := by norm_num
    have h2 : (56249 : ℝ) / (1000000 : ℝ) ≤ Real.log ((528931 : ℝ) / (500000 : ℝ)) := by
      exact (by have h := log_rat_ge_pos 528931 500000 0 28931 1028931 ((56249 : ℝ) / (1000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num); push_cast at h; exact h)
    exact h2.trans (Real.log_le_log (by norm_num) h1)
  linarith

private lemma liStep_u43 : (6666813 : ℝ) / (500000 : ℝ) ≤ Real.log ((liStep^[43] (10 ^ 88) : ℕ) : ℝ) := by
  rw [Function.iterate_succ_apply']
  have hge : 5143 ≤ liStep^[42] (10 ^ 88) := ge_5143_of_log_ge (by linarith [liStep_u42])
  refine F3Floor_step_log (by norm_num) liStep_u42 F3_le_li_ge_5143 hge ?_
  have hlu : Real.log ((16041791 : ℝ) / (1000000 : ℝ)) ≤ (1387599 : ℝ) / (500000 : ℝ) := by
    have h := log_rat_le_pos 16041791 1000000 4 41791 32041791 ((1387599 : ℝ) / (500000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    push_cast at h; exact h
  have hgl : (67033 : ℝ) / (1000000 : ℝ) ≤ Real.log (1 + 1 / ((16041791 : ℝ) / (1000000 : ℝ)) + (9 / 5 : ℝ) / ((16041791 : ℝ) / (1000000 : ℝ)) ^ 2) := by
    have h1 : (1069331 : ℝ) / (1000000 : ℝ) ≤ 1 + 1 / ((16041791 : ℝ) / (1000000 : ℝ)) + (9 / 5 : ℝ) / ((16041791 : ℝ) / (1000000 : ℝ)) ^ 2 := by norm_num
    have h2 : (67033 : ℝ) / (1000000 : ℝ) ≤ Real.log ((1069331 : ℝ) / (1000000 : ℝ)) := by
      exact (by have h := log_rat_ge_pos 1069331 1000000 0 69331 2069331 ((67033 : ℝ) / (1000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num); push_cast at h; exact h)
    exact h2.trans (Real.log_le_log (by norm_num) h1)
  linarith

private lemma liStep_u44 : (2706257 : ℝ) / (250000 : ℝ) ≤ Real.log ((liStep^[44] (10 ^ 88) : ℕ) : ℝ) := by
  rw [Function.iterate_succ_apply']
  have hge : 5143 ≤ liStep^[43] (10 ^ 88) := ge_5143_of_log_ge (by linarith [liStep_u43])
  refine F3Floor_step_log (by norm_num) liStep_u43 F3_le_li_ge_5143 hge ?_
  have hlu : Real.log ((6666813 : ℝ) / (500000 : ℝ)) ≤ (259029 : ℝ) / (100000 : ℝ) := by
    have h := log_rat_le_neg 6666813 500000 4 1333187 14666813 ((259029 : ℝ) / (100000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    push_cast at h; exact h
  have hgl : (20423 : ℝ) / (250000 : ℝ) ≤ Real.log (1 + 1 / ((6666813 : ℝ) / (500000 : ℝ)) + (9 / 5 : ℝ) / ((6666813 : ℝ) / (500000 : ℝ)) ^ 2) := by
    have h1 : (542561 : ℝ) / (500000 : ℝ) ≤ 1 + 1 / ((6666813 : ℝ) / (500000 : ℝ)) + (9 / 5 : ℝ) / ((6666813 : ℝ) / (500000 : ℝ)) ^ 2 := by norm_num
    have h2 : (20423 : ℝ) / (250000 : ℝ) ≤ Real.log ((542561 : ℝ) / (500000 : ℝ)) := by
      exact (by have h := log_rat_ge_pos 542561 500000 0 42561 1042561 ((20423 : ℝ) / (250000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num); push_cast at h; exact h)
    exact h2.trans (Real.log_le_log (by norm_num) h1)
  linarith

private lemma liStep_u45 : (8545487 : ℝ) / (1000000 : ℝ) ≤ Real.log ((liStep^[45] (10 ^ 88) : ℕ) : ℝ) := by
  rw [Function.iterate_succ_apply']
  have hge : 5143 ≤ liStep^[44] (10 ^ 88) := ge_5143_of_log_ge (by linarith [liStep_u44])
  refine F3Floor_step_log (by norm_num) liStep_u44 F3_le_li_ge_5143 hge ?_
  have hlu : Real.log ((2706257 : ℝ) / (250000 : ℝ)) ≤ (1190931 : ℝ) / (500000 : ℝ) := by
    have h := log_rat_le_pos 2706257 250000 3 706257 4706257 ((1190931 : ℝ) / (500000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    push_cast at h; exact h
  have hgl : (102321 : ℝ) / (1000000 : ℝ) ≤ Real.log (1 + 1 / ((2706257 : ℝ) / (250000 : ℝ)) + (9 / 5 : ℝ) / ((2706257 : ℝ) / (250000 : ℝ)) ^ 2) := by
    have h1 : (1107739 : ℝ) / (1000000 : ℝ) ≤ 1 + 1 / ((2706257 : ℝ) / (250000 : ℝ)) + (9 / 5 : ℝ) / ((2706257 : ℝ) / (250000 : ℝ)) ^ 2 := by norm_num
    have h2 : (102321 : ℝ) / (1000000 : ℝ) ≤ Real.log ((1107739 : ℝ) / (1000000 : ℝ)) := by
      exact (by have h := log_rat_ge_pos 1107739 1000000 0 107739 2107739 ((102321 : ℝ) / (1000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num); push_cast at h; exact h)
    exact h2.trans (Real.log_le_log (by norm_num) h1)
  linarith

theorem liStep_54_pos : 1 ≤ liStep^[54] (10 ^ 88) := by
  have hstep : ∀ {k a b : ℕ}, b ≤ liStep^[k] a → liStep b ≤ liStep^[k + 1] a := by
    intro k a b h
    rw [Function.iterate_succ_apply']
    exact liStep_mono h
  have h45 : 5143 ≤ liStep^[45] (10 ^ 88) := ge_5143_of_log_ge (by linarith [liStep_u45])
  have h46 : 701 ≤ liStep^[46] (10 ^ 88) := liStep_5143_ge_701.trans (hstep h45)
  have h47 : 133 ≤ liStep^[47] (10 ^ 88) := liStep_701_ge_133.trans (hstep h46)
  have h48 : 37 ≤ liStep^[48] (10 ^ 88) := liStep_133_ge_37.trans (hstep h47)
  have h49 : 15 ≤ liStep^[49] (10 ^ 88) := liStep_37_ge_15.trans (hstep h48)
  have h50 : 8 ≤ liStep^[50] (10 ^ 88) := liStep_15_ge_8.trans (hstep h49)
  have h51 : 5 ≤ liStep^[51] (10 ^ 88) := liStep_8_ge_5.trans (hstep h50)
  have h52 : 3 ≤ liStep^[52] (10 ^ 88) := liStep_5_ge_3.trans (hstep h51)
  have h53 : 2 ≤ liStep^[53] (10 ^ 88) := liStep_3_ge_2.trans (hstep h52)
  exact liStep_2_ge_1.trans (hstep h53)

end OMA.S_oeis_a091984_Aux

namespace OMA.S_oeis_a091984_PiSmall

/-! ## Pure kernel geometric-series bitmask sieve for `Nat.primeCounting` -/

/-- `geomPow p j = ∑_{i=0}^{2^j - 1} 2^(p * i)` computed by squaring. -/
private def geomPow (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | j + 1 =>
    let g := geomPow p j
    g ||| (g <<< (p * 2 ^ j))

private lemma testBit_geomPow_dvd {p j m : ℕ} (h : (geomPow p j).testBit m = true) : p ∣ m := by
  induction j generalizing m with
  | zero =>
    simp only [geomPow] at h
    match m with
    | 0 => exact dvd_zero p
    | m + 1 =>
      have : (1 : ℕ).testBit (m + 1) = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have hlt : 1 / 2 ^ (m + 1) = 0 := Nat.div_eq_of_lt (by
          have : 2 ≤ 2 ^ (m + 1) := by
            simpa using Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega : 1 ≤ m + 1)
          omega)
        simp [hlt]
      simp [this] at h
  | succ j ih =>
    simp only [geomPow, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h1 | h2
    · exact ih h1
    · rw [Nat.testBit_shiftLeft] at h2
      have hge : p * 2 ^ j ≤ m := by
        by_contra hc
        simp [hc] at h2
      simp only [ge_iff_le, decide_eq_true_eq, Bool.and_eq_true] at h2
      have hdvd : p ∣ m - p * 2 ^ j := ih h2.2
      have : m = (m - p * 2 ^ j) + p * 2 ^ j := (Nat.sub_add_cancel hge).symm
      rw [this]
      exact Nat.dvd_add hdvd (dvd_mul_right p _)

/-- `geomTake p j k` has bits set only at multiples `p * i` with `0 ≤ i < k`. -/
private def geomTake (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | j + 1, k =>
    if k < 2 ^ j then
      geomTake p j k
    else
      geomPow p j ||| (geomTake p j (k - 2 ^ j) <<< (p * 2 ^ j))

private lemma testBit_geomTake_dvd {p j k m : ℕ} (h : (geomTake p j k).testBit m = true) : p ∣ m := by
  induction j generalizing k m with
  | zero =>
    simp [geomTake] at h
  | succ j ih =>
    simp only [geomTake] at h
    split_ifs at h with hk
    · exact ih h
    · simp only [Nat.testBit_or, Bool.or_eq_true] at h
      rcases h with h1 | h2
      · exact testBit_geomPow_dvd h1
      · rw [Nat.testBit_shiftLeft] at h2
        have hge : p * 2 ^ j ≤ m := by
          by_contra hc
          simp [hc] at h2
        simp only [ge_iff_le, decide_eq_true_eq, Bool.and_eq_true] at h2
        have hdvd : p ∣ m - p * 2 ^ j := ih h2.2
        have : m = (m - p * 2 ^ j) + p * 2 ^ j := (Nat.sub_add_cancel hge).symm
        rw [this]
        exact Nat.dvd_add hdvd (dvd_mul_right p _)

/-- Marks multiples `p * i` for `2 ≤ i ≤ N / p` (so every marked bit is strictly composite). -/
private def multMask (p N : ℕ) : ℕ :=
  if N / p < 2 then 0
  else (geomTake p 16 (N / p - 1)) <<< (2 * p)

private lemma testBit_multMask_not_prime {p N m : ℕ} (hp : 2 ≤ p)
    (h : (multMask p N).testBit m = true) : ¬ Nat.Prime m := by
  simp only [multMask] at h
  split_ifs at h with hk
  · simp at h
  · rw [Nat.testBit_shiftLeft] at h
    have hge : 2 * p ≤ m := by
      by_contra hc
      simp [hc] at h
    simp only [ge_iff_le, decide_eq_true_eq, Bool.and_eq_true] at h
    have hdvd : p ∣ m - 2 * p := testBit_geomTake_dvd h.2
    have hpdvd : p ∣ m := by
      have : m = (m - 2 * p) + 2 * p := (Nat.sub_add_cancel hge).symm
      rw [this]
      exact Nat.dvd_add hdvd ⟨2, by ring⟩
    intro hpr
    rcases hpr.eq_one_or_self_of_dvd p hpdvd with h1 | hs <;> omega

/-- 1-step primeCounting upper bound via composite certificate bitmask. -/
private lemma count_le_of_compMask (M N : ℕ)
    (hM : ∀ m, M.testBit m = true → ¬ Nat.Prime m) :
    Nat.primeCounting N ≤ Nat.count (fun m => !(M.testBit m)) (N + 1) := by
  rw [Nat.primeCounting, Nat.primeCounting']
  have hle : ∀ k, Nat.count Nat.Prime k ≤ Nat.count (fun m => !(M.testBit m)) k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.count_succ, Nat.count_succ]
      by_cases hp : Nat.Prime k
      · have hbit : M.testBit k = false := by
          cases hb : M.testBit k
          · rfl
          · exact (hM k hb hp).elim
        simp only [hp, hbit, Bool.not_false, ↓reduceIte]
        omega
      · simp only [hp, ↓reduceIte, add_zero]
        omega
  exact hle (N + 1)

/-- Combine `multMask p N` for a list of primes `p ≥ 2` and bits `0, 1`. -/
private def sieveMask (N : ℕ) (ps : List ℕ) : ℕ :=
  ps.foldl (fun acc p => acc ||| multMask p N) 3

private lemma testBit_sieveMask_not_prime {N : ℕ} {ps : List ℕ}
    (hps : ∀ p ∈ ps, 2 ≤ p) {m : ℕ}
    (h : (sieveMask N ps).testBit m = true) : ¬ Nat.Prime m := by
  unfold sieveMask at h
  suffices ∀ (init : ℕ) (ls : List ℕ),
      (∀ x, init.testBit x = true → ¬ Nat.Prime x) →
      (∀ p ∈ ls, 2 ≤ p) →
      (ls.foldl (fun acc p => acc ||| multMask p N) init).testBit m = true →
      ¬ Nat.Prime m by
    refine this 3 ps ?_ hps h
    intro x hx
    match x with
    | 0 => exact Nat.not_prime_zero
    | 1 => exact Nat.not_prime_one
    | x + 2 =>
      have : (3 : ℕ).testBit (x + 2) = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have : 3 / 2 ^ (x + 2) = 0 := by
          apply Nat.div_eq_of_lt
          calc 3 < 4 := by norm_num
            _ = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ (x + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
        simp [this]
      simp [this] at hx
  intro init ls
  induction ls generalizing init with
  | nil => intro hi _ h; exact hi m h
  | cons p ps ih =>
    intro hi hl h
    simp only [List.foldl_cons] at h
    refine ih (init ||| multMask p N) ?_ (fun q hq => hl q (by simp [hq])) h
    intro x hx
    simp only [Nat.testBit_or, Bool.or_eq_true] at hx
    rcases hx with hx1 | hx2
    · exact hi x hx1
    · exact testBit_multMask_not_prime (hl p (by simp)) hx2

private lemma count_add_eq {p : ℕ → Prop} [DecidablePred p] (a b : ℕ) :
    Nat.count p (a + b) = Nat.count p a + Nat.count (fun m => p (a + m)) b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.add_succ, Nat.count_succ, ih, Nat.count_succ]
    omega

/-- Count of `0`-bits among the lowest 8 bits of `b`. -/
private def zeroCount8 (b : ℕ) : ℕ :=
  (if b &&& 1 == 0 then 1 else 0) +
  (if b &&& 2 == 0 then 1 else 0) +
  (if b &&& 4 == 0 then 1 else 0) +
  (if b &&& 8 == 0 then 1 else 0) +
  (if b &&& 16 == 0 then 1 else 0) +
  (if b &&& 32 == 0 then 1 else 0) +
  (if b &&& 64 == 0 then 1 else 0) +
  (if b &&& 128 == 0 then 1 else 0)

private lemma testBit_eq_zero_iff_and_eq_zero (x j : ℕ) :
    (!(x.testBit j)) = (x &&& 2 ^ j == 0) := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq]
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases hij : j = i
    · subst hij
      simp at h
      simp [h]
    · simp [hij]
  · intro h
    have ht := congrArg (fun n => n.testBit j) h
    rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit] at ht
    simp at ht
    simp [ht]

private lemma count_zero_eight (M base : ℕ) :
    Nat.count (fun m => !(M.testBit (base + m))) 8 = zeroCount8 ((M >>> base) &&& 255) := by
  have hb : ∀ j < 8, (!(M.testBit (base + j))) = (((M >>> base) &&& 255) &&& 2 ^ j == 0) := by
    intro j hj
    have h1 := testBit_eq_zero_iff_and_eq_zero ((M >>> base) &&& 255) j
    have h255 : (255 : ℕ).testBit j = true := by interval_cases j <;> rfl
    rw [Nat.testBit_and, h255, Bool.and_true, Nat.testBit_shiftRight] at h1
    exact h1
  have h0 : (!(M.testBit base)) = (((M >>> base) &&& 255) &&& 1 == 0) := by
    simpa using hb 0 (by omega)
  have h1 : (!(M.testBit (base + 1))) = (((M >>> base) &&& 255) &&& 2 == 0) := by
    simpa using hb 1 (by omega)
  have h2 : (!(M.testBit (base + 2))) = (((M >>> base) &&& 255) &&& 4 == 0) := by
    simpa using hb 2 (by omega)
  have h3 : (!(M.testBit (base + 3))) = (((M >>> base) &&& 255) &&& 8 == 0) := by
    simpa using hb 3 (by omega)
  have h4 : (!(M.testBit (base + 4))) = (((M >>> base) &&& 255) &&& 16 == 0) := by
    simpa using hb 4 (by omega)
  have h5 : (!(M.testBit (base + 5))) = (((M >>> base) &&& 255) &&& 32 == 0) := by
    simpa using hb 5 (by omega)
  have h6 : (!(M.testBit (base + 6))) = (((M >>> base) &&& 255) &&& 64 == 0) := by
    simpa using hb 6 (by omega)
  have h7 : (!(M.testBit (base + 7))) = (((M >>> base) &&& 255) &&& 128 == 0) := by
    simpa using hb 7 (by omega)
  simp only [Nat.count_succ, Nat.count_zero, zeroCount8, zero_add]
  simp only [Nat.add_zero, h0, h1, h2, h3, h4, h5, h6, h7]

/-- Binary-tree count of `0`-bits among the lowest `8 * 2^d` bits of `x`. -/
private def countZerosTree (x : ℕ) : ℕ → ℕ
  | 0 => zeroCount8 (x &&& 255)
  | d + 1 => countZerosTree x d + countZerosTree (x >>> (8 * 2 ^ d)) d

private lemma count_eq_countZerosTree (M base d : ℕ) :
    Nat.count (fun m => !(M.testBit (base + m))) (8 * 2 ^ d) = countZerosTree (M >>> base) d := by
  induction d generalizing base with
  | zero =>
    simpa [countZerosTree] using count_zero_eight M base
  | succ d ih =>
    have hpow : 8 * 2 ^ (d + 1) = 8 * 2 ^ d + 8 * 2 ^ d := by ring
    rw [hpow, count_add_eq, ih base]
    simp only [countZerosTree]
    congr 1
    have hshift : (M >>> base) >>> (8 * 2 ^ d) = M >>> (base + 8 * 2 ^ d) := by
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
        Nat.div_div_eq_div_mul, ← pow_add]
    rw [hshift, ← ih (base + 8 * 2 ^ d)]
    congr 1
    ext m
    rw [show base + 8 * 2 ^ d + m = base + (8 * 2 ^ d + m) by omega]

private lemma primeCounting_le_tree (N d : ℕ) (ps : List ℕ)
    (hps : ∀ p ∈ ps, 2 ≤ p) (hN : N + 1 ≤ 8 * 2 ^ d) :
    Nat.primeCounting N ≤ countZerosTree (sieveMask N ps) d := by
  have h1 := count_le_of_compMask (sieveMask N ps) N (fun m hm => testBit_sieveMask_not_prime hps hm)
  have h2 := Nat.count_monotone (fun m => !((sieveMask N ps).testBit m)) hN
  have h3 : Nat.count (fun m => !((sieveMask N ps).testBit m)) (8 * 2 ^ d) =
      countZerosTree (sieveMask N ps) d := by
    simpa using count_eq_countZerosTree (sieveMask N ps) 0 d
  omega

/-- Exact small steps via `decide`. -/
private lemma pi_1 : Nat.primeCounting 1 ≤ 0 := by decide
private lemma pi_2 : Nat.primeCounting 2 ≤ 1 := by decide
private lemma pi_4 : Nat.primeCounting 4 ≤ 2 := by decide
private lemma pi_10 : Nat.primeCounting 10 ≤ 4 := by decide
private lemma pi_30 : Nat.primeCounting 30 ≤ 10 := by decide

/-- Tail-masked `sieveMask` sets all bits `m ≥ N + 1` to 1, giving exact `primeCounting` upper bound. -/
private def sieveMaskBounded (N d : ℕ) (ps : List ℕ) : ℕ :=
  sieveMask N ps ||| (((1 <<< (8 * 2 ^ d - (N + 1))) - 1) <<< (N + 1))

private lemma primeCounting_le_tree_exact (N d : ℕ) (ps : List ℕ)
    (hps : ∀ p ∈ ps, 2 ≤ p) (hN : N + 1 ≤ 8 * 2 ^ d) :
    Nat.primeCounting N ≤ countZerosTree (sieveMaskBounded N d ps) d := by
  rw [Nat.primeCounting, Nat.primeCounting']
  have hle : ∀ k ≤ N + 1, Nat.count Nat.Prime k ≤
      Nat.count (fun m => !((sieveMaskBounded N d ps).testBit m)) k := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.count_succ, Nat.count_succ]
      by_cases hp : Nat.Prime k
      · have hbit_sieve : (sieveMask N ps).testBit k = false := by
          cases hb : (sieveMask N ps).testBit k
          · rfl
          · exact (testBit_sieveMask_not_prime hps hb hp).elim
        have hbit_tail : (((1 <<< (8 * 2 ^ d - (N + 1))) - 1) <<< (N + 1)).testBit k = false := by
          rw [Nat.testBit_shiftLeft]
          have : ¬ (N + 1 ≤ k) := by omega
          simp [this]
        have hbit : (sieveMaskBounded N d ps).testBit k = false := by
          simp [sieveMaskBounded, Nat.testBit_or, hbit_sieve, hbit_tail]
        simp only [hp, hbit, Bool.not_false, ↓reduceIte]
        have := ih (by omega)
        omega
      · simp only [hp, ↓reduceIte, add_zero]
        have := ih (by omega)
        omega
  have h1 := hle (N + 1) le_rfl
  have h2 := Nat.count_monotone (fun m => !((sieveMaskBounded N d ps).testBit m)) hN
  have h3 : Nat.count (fun m => !((sieveMaskBounded N d ps).testBit m)) (8 * 2 ^ d) =
      countZerosTree (sieveMaskBounded N d ps) d := by
    simpa using count_eq_countZerosTree (sieveMaskBounded N d ps) 0 d
  omega

/-- Medium steps via pure kernel geometric-series bitmask sieve + binary tree popcount. -/
private lemma pi_126 : Nat.primeCounting 126 ≤ 30 := by
  have h := primeCounting_le_tree_exact 126 4 [2, 3, 5, 7, 11] (by decide) (by norm_num)
  have heq : countZerosTree (sieveMaskBounded 126 4 [2, 3, 5, 7, 11]) 4 = 30 := by rfl
  omega

private lemma pi_708 : Nat.primeCounting 708 ≤ 126 := by
  have h := primeCounting_le_tree_exact 708 7 [2, 3, 5, 7, 11, 13, 17, 19, 23] (by decide) (by norm_num)
  have heq : countZerosTree (sieveMaskBounded 708 7 [2, 3, 5, 7, 11, 13, 17, 19, 23]) 7 = 126 := by rfl
  omega

private lemma pi_5380 : Nat.primeCounting 5380 ≤ 708 := by
  have hps : ∀ p ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73] : List ℕ), 2 ≤ p := by decide
  have h := primeCounting_le_tree_exact 5380 10
    [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73]
    hps (by norm_num)
  have heq : countZerosTree (sieveMaskBounded 5380 10
    [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73]) 10 = 708 := by rfl
  omega

private lemma pi_52710 : Nat.primeCounting 52710 ≤ 5380 := by
  have hps : ∀ p ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229] : List ℕ), 2 ≤ p := by decide
  have h := primeCounting_le_tree_exact 52710 13
    [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229]
    hps (by norm_num)
  have heq : countZerosTree (sieveMaskBounded 52710 13
    [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229]) 13 = 5380 := by rfl
  omega

theorem primeCounting_9_52710 : Nat.primeCounting^[9] 52710 = 0 := by
  have hstep : ∀ {k a b : ℕ}, Nat.primeCounting^[k] a ≤ b →
      Nat.primeCounting^[k + 1] a ≤ Nat.primeCounting b := by
    intro k a b h
    rw [Function.iterate_succ_apply']
    exact Nat.monotone_primeCounting h
  have h1 : Nat.primeCounting^[1] 52710 ≤ 5380 := by simpa using pi_52710
  have h2 : Nat.primeCounting^[2] 52710 ≤ 708 := (hstep h1).trans pi_5380
  have h3 : Nat.primeCounting^[3] 52710 ≤ 126 := (hstep h2).trans pi_708
  have h4 : Nat.primeCounting^[4] 52710 ≤ 30 := (hstep h3).trans pi_126
  have h5 : Nat.primeCounting^[5] 52710 ≤ 10 := (hstep h4).trans pi_30
  have h6 : Nat.primeCounting^[6] 52710 ≤ 4 := (hstep h5).trans pi_10
  have h7 : Nat.primeCounting^[7] 52710 ≤ 2 := (hstep h6).trans pi_4
  have h8 : Nat.primeCounting^[8] 52710 ≤ 1 := (hstep h7).trans pi_2
  have h9 : Nat.primeCounting^[9] 52710 ≤ 0 := (hstep h8).trans pi_1
  omega

end OMA.S_oeis_a091984_PiSmall

open OMA.S_oeis_a091984

theorem OMA.disproof_of_pi44
    (hu : Nat.primeCounting^[44] (10 ^ 88) ≤ 52710) :
    ¬ (type_of% @OMA.S_oeis_a091984.main) := by
  intro h
  obtain ⟨k, hk, hli⟩ := h 88 (by decide)
  have hz : Nat.primeCounting^[53] (10 ^ 88) = 0 := by
    rw [show 53 = 9 + 44 by rfl, Function.iterate_add_apply]
    exact Nat.eq_zero_of_le_zero ((Nat.monotone_primeCounting.iterate 9 hu).trans
      OMA.S_oeis_a091984_PiSmall.primeCounting_9_52710.le)
  have hk53 : k ≤ 53 := le_of_not_gt fun hlt => hk.2 53 hlt hz
  have hs : liStep 0 = 0 := by simp [liStep]
  have h54 : liStep^[54] (10 ^ 88) = 0 := by
    rw [show 54 = (53 - k) + (k + 1) by omega, Function.iterate_add_apply, hli.1]
    exact Function.iterate_fixed hs _
  exact (Nat.ne_of_gt OMA.S_oeis_a091984_Aux.liStep_54_pos) h54

/-!
素数轨道的无条件上界。采用 N. Costa Pereira 的初等估计思路
（Acta Arithmetica 52 (1989), 307–337），这里独立选择截断和全部证书参数。
令 F(t) 为 weights 中两组 floor(t/i) 的和之差。
用有限个阶梯函数从上下夹住 F，利用 Λ 非负，将不等式对 t = floor(x/n)
求和，得到 log(floor(x/i)!) 的组合与 ψ(x/j) 的组合之间的比较。
阶梯函数的跳点与符号由列表给出。计算只用来检验不等式，无须预设系数是 Möbius 函数。
每个 65536 项的区间用 16 位一项的整数进行检查。再以已证的 ψ 界逐级估计更大的参数，
最后用 Abel 分部求和得到 π 的上界，余下三步用分段筛法。
-/

namespace CountCert
open Finset

/-- 二进制等比和。 -/
def geom (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | j+1, k =>
    let g := geom p j (k/2)
    let y := g + (g <<< (p*(k/2)))
    if k%2 = 0 then y else y + (1 <<< (p*(k-1)))

lemma geom_sum (p j k : ℕ) (hk : k < 2^j) :
    geom p j k = ∑ i ∈ range k, 2^(p*i) := by
  induction j generalizing k with
  | zero =>
    have : k = 0 := by simpa using hk
    simp [this,geom]
  | succ j ih =>
    rw [pow_succ] at hk
    have hh := ih (k/2) (by omega)
    have hd : (∑ i ∈ range (k/2+k/2), 2^(p*i)) =
        geom p j (k/2) + (geom p j (k/2) <<< (p*(k/2))) := by
      rw [sum_range_add, Nat.shiftLeft_eq, hh, sum_mul]
      congr 1
      apply sum_congr rfl
      intro i _
      rw [mul_add, pow_add, mul_comm]
    rw [geom]
    split
    · rw [← hd, show k/2+k/2=k by omega]
    · rw [← hd, Nat.shiftLeft_eq, one_mul, show k-1=k/2+k/2 by omega,
        ← sum_range_succ, show k/2+k/2+1=k by omega]

def powB (n : ℕ) := 1 <<< (16*n)
lemma powB_eq (n : ℕ) : powB n = 65536^n := by
  simp [powB, Nat.shiftLeft_eq, pow_mul]

def pack (f : ℕ → ℤ) (b n : ℕ) : ℤ :=
  ∑ j ∈ range n, f (b+j+1)*65536^j

def fl (i t : ℕ) : ℤ := ↑(t/i)
def st (i t : ℕ) : ℤ := if i ≤ t then 1 else 0

def pulse (b n i : ℕ) : ℕ :=
  geom (16*i) 21 ((b+n)/i-b/i) <<< (16*(i-b%i-1))

lemma pulse_sum {b n i : ℕ} (hi : 0 < i) (hn : n < 2^21) :
    pulse b n i = ∑ j ∈ range ((b+n)/i-b/i), 65536^(i*j+(i-b%i-1)) := by
  have h : (b+n)/i-b/i < 2^21 := by
    have h' : (b+n)/i ≤ b/i+n := by
      apply Nat.le_of_lt_succ
      rw [Nat.div_lt_iff_lt_mul hi]
      have := Nat.mod_add_div b i
      have := Nat.mod_lt b hi
      nlinarith [Nat.mul_le_mul_left n hi]
    omega
  rw [pulse, Nat.shiftLeft_eq, geom_sum _ _ _ h, sum_mul]
  apply sum_congr rfl
  intro j _
  rw [← pow_add, mul_assoc, ← mul_add, pow_mul]
  rfl

def ef (b n i : ℕ) : ℤ :=
  (↑((b+n)/i) : ℤ)*powB n - ↑(b/i) - ↑(pulse b n i)

lemma ef_eq {b n i : ℕ} (hi : 0 < i) (hn : n < 2^21) :
    ef b n i = 65535 * pack (fl i) b n := by
  induction n with
  | zero => simp [ef, pack, powB_eq, pulse_sum hi hn]
  | succ n ih =>
    have hn' : n < 2^21 := by omega
    specialize ih hn'
    simp only [ef, powB_eq, Nat.cast_pow, Nat.cast_ofNat] at ih ⊢
    rw [show pack (fl i) b (n+1) = pack (fl i) b n + ↑((b+n+1)/i) * 65536^n by
      rw [pack, sum_range_succ]; rfl, pow_succ, ← Nat.add_assoc]
    have hd := Nat.mod_add_div (b+n) i
    have hm := Nat.mod_lt (b+n) hi
    have hb := Nat.mod_add_div b i
    have hbi := Nat.mod_lt b hi
    have he := Nat.mod_add_div (b+n+1) i
    have hm' := Nat.mod_lt (b+n+1) hi
    have hd' : (b+n+1)/i ≤ (b+n)/i+1 := by
      by_contra! h
      have hh := Nat.mul_le_mul_left i (show (b+n)/i+1+1 ≤ (b+n+1)/i from h)
      simp only [mul_add, mul_one] at hh
      omega
    have hu := Nat.div_le_div_right (show b+n ≤ b+n+1 by omega) (c := i)
    rcases eq_or_lt_of_le hu with h | h
    · have hp : pulse b (n+1) i = pulse b n i := by
        rw [pulse, pulse, ← Nat.add_assoc, ← h]
      rw [← h,hp]
      linarith
    · have heq : (b+n+1)/i = (b+n)/i+1 := by omega
      have hmul : i*((b+n)/i+1) = b+n+1 := by
        rw [heq] at he
        rw [mul_add, mul_one] at he ⊢
        omega
      have hle := Nat.div_le_div_right (show b ≤ b+n by omega) (c := i)
      have ht : i*((b+n)/i-b/i)+(i-b%i-1) = n := by
        rw [Nat.mul_sub_left_distrib]
        have := Nat.mul_le_mul_left i hle
        rw [mul_add,mul_one] at hmul
        omega
      have hp : pulse b (n+1) i = pulse b n i + 65536^n := by
        rw [pulse_sum hi hn, pulse_sum hi hn', ← Nat.add_assoc, heq,
          show (b+n)/i+1-b/i=(b+n)/i-b/i+1 by omega, sum_range_succ, ht]
      rw [heq, hp]
      simp only [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] at ih ⊢
      linarith

def es (b n i : ℕ) : ℤ :=
  if i ≤ b then (powB n : ℤ) - 1
  else if i ≤ b+n then (powB n : ℤ) - powB (i-b-1) else 0

lemma es_eq (b n i : ℕ) : es b n i = 65535 * pack (st i) b n := by
  induction n with
  | zero => simp [es, pack, powB_eq]; omega
  | succ n ih =>
    rw [show pack (st i) b (n+1) = pack (st i) b n + st i (b+n+1)*65536^n by
      rw [pack, sum_range_succ]; rfl, mul_add, ← ih]
    simp only [es, st, powB_eq, Nat.cast_pow, Nat.cast_ofNat, pow_succ, ← Nat.add_assoc]
    push_cast
    split_ifs with h1 h2 h3 h4 h5 <;> try omega
    all_goals rw [show i-b-1=n by omega]; ring


def guardBits (n : ℕ) := geom 16 21 n <<< 15

lemma guardBits_succ {n : ℕ} (hn : n+1 < 2^21) :
    guardBits (n+1) = 2^16 * guardBits n + 32768 := by
  rw [guardBits, guardBits, Nat.shiftLeft_eq, Nat.shiftLeft_eq, geom_sum _ _ _ hn,
      geom_sum _ _ _ (show n < 2^21 by omega), sum_range_succ']
  simp only [mul_add, mul_one, pow_add, mul_zero, pow_zero, ← sum_mul]
  ring

def good (n : ℕ) (z : ℤ) : Bool :=
  decide (0 ≤ z) && (z.toNat &&& guardBits n == 0)

lemma good_pack {f : ℕ → ℤ} {b n : ℕ} (hn : n < 2^21)
    (habs : ∀ t, b < t → t ≤ b+n → -32768 ≤ f t ∧ f t < 32768)
    (hc : good n (pack f b n)) : ∀ t, b < t → t ≤ b+n → 0 ≤ f t := by
  induction n generalizing b with
  | zero => omega
  | succ n ih =>
    have hp : pack f b (n+1) = 65536 * pack f (b+1) n + f (b+1) := by
      rw [pack, pack, sum_range_succ', mul_sum]
      simp only [add_zero, pow_zero, mul_one]
      congr 1
      apply sum_congr rfl
      intro i _
      rw [show b+(i+1)=b+1+i by omega, pow_succ]; ring
    simp only [good, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    have hbit := congrArg (fun u : ℕ => u.testBit 15) hc.2
    simp only [Nat.testBit_and, guardBits_succ hn, Nat.testBit_two_pow_mul_add _
      (by decide : 32768 < 2^16), if_pos (by decide : 15 < 16),
      show (32768:ℕ).testBit 15 = true by rfl, Bool.and_true, Nat.zero_testBit] at hbit
    rw [Nat.testBit_eq_decide_div_mod_eq] at hbit
    have hb := habs (b+1) (by omega) (by omega)
    have hnn := hc.1
    have hmod : (pack f b (n+1)).toNat / 32768 % 2 ≠ 1 := of_decide_eq_false hbit
    have hh : 0 ≤ f (b+1) := by omega
    have hnext : good n (pack f (b+1) n) := by
      simp only [good, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      refine ⟨by omega, Nat.eq_of_testBit_eq fun i => ?_⟩
      have hx := congrArg (fun u : ℕ => u.testBit (i+16)) hc.2
      have hdiv : (pack f (b+1) n).toNat = (pack f b (n+1)).toNat / 2^16 := by omega
      rw [Nat.testBit_and, hdiv, Nat.testBit_div_two_pow, Nat.zero_testBit]
      simpa only [Nat.testBit_and, guardBits_succ hn, Nat.testBit_two_pow_mul_add _
        (by decide : 32768 < 2^16), if_neg (by omega : ¬i+16 < 16),
        Nat.add_sub_cancel, Nat.zero_testBit] using hx
    intro t ht hu
    rcases eq_or_lt_of_le (show b+1 ≤ t by omega) with ht'|ht'
    · exact ht' ▸ hh
    exact ih (by omega) (fun k hk hl => habs k (by omega) (by omega)) hnext t ht' (by omega)


structure PM where
  p : List ℕ
  m : List ℕ

def PM.rev (w : PM) : PM := ⟨w.m,w.p⟩
def PM.num (w : PM) := w.p.length + w.m.length
def PM.pos (w : PM) : Bool := w.p.all (· > 0) && w.m.all (· > 0)
def tot {A : Type} [AddMonoid A] (l : List ℕ) (f : ℕ → A) : A := (l.map f).sum
def val {A : Type} [AddCommGroup A] (w : PM) (f : ℕ → A) : A := tot w.p f - tot w.m f
def wt (w : PM) (f : ℕ → ℕ → ℤ) (t : ℕ) := val w (fun i => f i t)

lemma pos_iff (w : PM) :
    w.pos ↔ (∀ i ∈ w.p, 0 < i) ∧ (∀ i ∈ w.m, 0 < i) := by
  simp [PM.pos]

lemma rev_val {A : Type} [AddCommGroup A] (w : PM) (f : ℕ → A) :
    val w.rev f = -val w f := by simp [val,PM.rev]

lemma rev_wt (w : PM) (f : ℕ → ℕ → ℤ) (t : ℕ) :
    wt w.rev f t = -wt w f t := rev_val _ _

lemma tot_cons {A : Type} [AddMonoid A] (l : List ℕ) (f : ℕ → A) (i : ℕ) :
    tot (i::l) f = f i + tot l f := by simp [tot]

lemma pack_add (f g : ℕ → ℤ) (b n : ℕ) :
    pack (fun k => f k + g k) b n = pack f b n + pack g b n := by
  simp [pack,add_mul,sum_add_distrib]

lemma pack_sub (f g : ℕ → ℤ) (b n : ℕ) :
    pack (fun k => f k - g k) b n = pack f b n - pack g b n := by
  simp [pack,sub_mul,sum_sub_distrib]

lemma pack_val {f : ℕ → ℕ → ℤ} {u : ℕ → ℤ} {b n : ℕ}
    (h : ∀ i, 0 < i → u i = 65535 * pack (f i) b n) {w : PM} (hw : w.pos) :
    val w u = 65535 * pack (wt w f) b n := by
  have hl : ∀ l : List ℕ, (∀ i ∈ l, 0 < i) →
      tot l u = 65535 * pack (fun k => tot l (fun i => f i k)) b n := by
    intro l
    induction l with
    | nil => simp [tot,pack]
    | cons i l ih =>
      intro hp
      simp only [List.forall_mem_cons] at hp
      simp only [tot_cons,pack_add,h i hp.1,ih hp.2,mul_add]
  obtain ⟨hp,hm⟩ := (pos_iff w).mp hw
  unfold wt val
  rw [pack_sub, mul_sub, hl w.p hp, hl w.m hm]

def packedF (w : PM) (b n : ℕ) := val w (ef b n) / 65535
def packedS (g : PM) (b n : ℕ) := val g (es b n) / 65535

lemma packedF_eq {w : PM} {b n : ℕ} (hw : w.pos) (hn : n < 2^21) :
    packedF w b n = pack (wt w fl) b n := by
  rw [packedF, pack_val (fun i hi => ef_eq hi hn) hw, Int.mul_ediv_cancel_left _ (by decide)]

lemma packedS_eq {g : PM} {b n : ℕ} (hg : g.pos) :
    packedS g b n = pack (wt g st) b n := by
  rw [packedS, pack_val (fun i _ => es_eq b n i) hg, Int.mul_ediv_cancel_left _ (by decide)]

lemma boundS (g : PM) (t : ℕ) :
    - (g.num : ℤ) ≤ wt g st t ∧ wt g st t ≤ g.num := by
  have h : ∀ l : List ℕ, 0 ≤ tot l (fun i => st i t) ∧
      tot l (fun i => st i t) ≤ (l.length : ℤ) := by
    intro l
    induction l with
    | nil => simp [tot]
    | cons i l ih =>
      rw [tot_cons,List.length_cons]
      unfold st at *
      split <;> omega
  unfold wt val PM.num
  have := h g.p
  have := h g.m
  omega

def closeF (w : PM) (N : ℕ) := ∀ t, 0 < t → t ≤ N → -3000 ≤ wt w fl t ∧ wt w fl t ≤ 3000

def covers (w g : PM) (b n : ℕ) := ∀ t, b < t → t ≤ b+n → wt g st t ≤ wt w fl t

lemma covers_check {w g : PM} {b n N : ℕ} (hw : w.pos) (hg : g.pos)
    (hc : closeF w N) (hm : g.num ≤ 29000) (hn : n < 2^21) (hu : b+n ≤ N)
    (h : good n (packedF w b n - packedS g b n)) : covers w g b n := by
  rw [packedF_eq hw hn, packedS_eq hg, ← pack_sub] at h
  refine fun t ht hl => sub_nonneg.mp (good_pack hn ?_ h t ht hl)
  intro i hi hj
  have := hc i (by omega) (by omega)
  have := boundS g i
  omega

def sa (l : List ℕ) (f : ℕ → ℕ) := l.foldl (fun a i => a + f i) 0

lemma sa_eq (l : List ℕ) (f : ℕ → ℕ) :
    (sa l f : ℤ) = tot l (fun i => (f i : ℤ)) := by
  suffices ∀ a : ℕ, ((l.foldl (fun r i => r + f i) a : ℕ) : ℤ) =
      a + tot l (fun i => (f i : ℤ)) by simpa [sa] using this 0
  induction l with
  | nil => simp [tot]
  | cons i l ih =>
    intro a
    rw [List.foldl_cons, ih, tot_cons, Nat.cast_add, add_assoc]

def fastE (b n : ℕ) (l : List ℕ) :=
  (↑(sa l (fun i => (b+n)/i)) : ℤ)*powB n - ↑(sa l (fun i => b/i)) - ↑(sa l (pulse b n))

lemma fastE_eq (b n : ℕ) (l : List ℕ) :
    fastE b n l = tot l (ef b n) := by
  simp only [fastE,sa_eq]
  induction l with
  | nil => simp [tot]
  | cons i l ih =>
    simp only [tot_cons]
    rw [← ih, ef]
    ring

def fastS (b n : ℕ) (l : List ℕ) :=
  (↑(sa l (fun i => if i ≤ b+n then 1 else 0)) : ℤ)*powB n -
    ↑(sa l (fun i => if i ≤ b+n then powB (i-b-1) else 0))

lemma fastS_eq (b n : ℕ) (l : List ℕ) :
    fastS b n l = tot l (es b n) := by
  simp only [fastS,sa_eq]
  induction l with
  | nil => simp [tot]
  | cons i l ih =>
    simp only [tot_cons]
    rw [← ih, es]
    split_ifs <;> try omega
    all_goals try rw [show i-b-1 = 0 by omega, show powB 0 = 1 by rfl]
    all_goals push_cast; ring

def fastF (w : PM) (b n : ℕ) := (fastE b n w.p - fastE b n w.m) / 65535
def fastG (w : PM) (b n : ℕ) := (fastS b n w.p - fastS b n w.m) / 65535

lemma fastF_eq (w : PM) (b n : ℕ) : fastF w b n = packedF w b n := by
  simp only [fastF,fastE_eq,packedF,val]

lemma fastG_eq (w : PM) (b n : ℕ) : fastG w b n = packedS w b n := by
  simp only [fastG,fastS_eq,packedS,val]

open Real Chebyshev
open scoped ArithmeticFunction

noncomputable def T (x : ℝ) := Real.log (Nat.factorial ⌊x⌋₊)

lemma T_nat (m : ℕ) :
    Real.log (Nat.factorial m) = ∑ i ∈ Ioc 0 m, Λ i * (↑(m/i) : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity), ih,
      ← ArithmeticFunction.vonMangoldt_sum]
    have hset : (m+1).divisors = (Ioc 0 (m+1)).filter (· ∣ m+1) := by
      ext i
      simp only [Nat.mem_divisors,mem_filter,mem_Ioc]
      exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 (by omega),
        Nat.le_of_dvd (by omega) h.1⟩,h.1⟩, fun h => ⟨h.2,by omega⟩⟩
    have hup : (∑ i ∈ Ioc 0 m, Λ i * (↑(m/i) : ℝ)) =
        ∑ i ∈ Ioc 0 (m+1), Λ i * (↑(m/i) : ℝ) := by
      rw [sum_Ioc_succ_top (by omega : 0 ≤ m)]
      simp [Nat.div_eq_of_lt (by omega : m < m+1)]
    rw [hset, hup, sum_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have hip := (mem_Ioc.mp hi).1
    by_cases h : i ∣ m+1
    · rw [if_pos h, Nat.succ_div_of_dvd h, Nat.cast_add, Nat.cast_one]
      ring
    · rw [if_neg h, Nat.succ_div_of_not_dvd h,zero_add]

noncomputable def J (x : ℝ) (f : ℕ → ℤ) :=
  ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n * (f (⌊x⌋₊/n) : ℝ)

lemma J_fl (x : ℝ) {i : ℕ} (hi : 0 < i) : J x (fl i) = T (x/i) := by
  rw [J, T, Nat.floor_div_natCast,T_nat]
  simp only [fl, Int.cast_natCast, Nat.div_div_eq_div_mul, mul_comm i]
  symm
  apply sum_subset (Ioc_subset_Ioc le_rfl (Nat.div_le_self _ _))
  intro n hn hn'
  have hlt : ⌊x⌋₊/i < n := by
    have := mem_Ioc.mp hn
    simp only [mem_Ioc] at hn'
    omega
  rw [Nat.div_eq_of_lt (show ⌊x⌋₊ < n*i from (Nat.div_lt_iff_lt_mul hi).mp hlt)]
  simp

lemma J_st (x : ℝ) {i : ℕ} (hi : 0 < i) : J x (st i) = ψ (x/i) := by
  rw [J, psi, Nat.floor_div_natCast]
  have hset : Ioc 0 (⌊x⌋₊/i) = (Ioc 0 ⌊x⌋₊).filter (fun n => i ≤ ⌊x⌋₊/n) := by
    ext n
    simp only [mem_Ioc,mem_filter]
    by_cases h : 0 < n
    · rw [Nat.le_div_iff_mul_le hi,Nat.le_div_iff_mul_le h,mul_comm n]
      exact ⟨fun h' => ⟨⟨h,(Nat.le_mul_of_pos_left _ hi).trans h'.2⟩,h'.2⟩,
        fun h' => ⟨h,h'.2⟩⟩
    simp [h]
  rw [hset,sum_filter]
  simp [st,apply_ite]

lemma J_val (x : ℝ) (w : PM) (hw : w.pos) (f : ℕ → ℕ → ℤ) (u : ℝ → ℝ)
    (h : ∀ {i : ℕ}, 0 < i → J x (f i) = u (x/i)) :
    J x (wt w f) = val w (fun i => u (x/i)) := by
  have hl : ∀ l : List ℕ, (∀ i ∈ l, 0 < i) →
      J x (fun k => tot l (fun i => f i k)) = tot l (fun i => u (x/i)) := by
    intro l
    induction l with
    | nil => simp [J,tot]
    | cons i l ih =>
      intro hp
      simp only [List.forall_mem_cons] at hp
      rw [tot_cons, ← ih hp.2, ← h hp.1]
      simp [J,tot_cons,mul_add,sum_add_distrib]
  obtain ⟨hp,hm⟩ := (pos_iff w).mp hw
  rw [val, ← hl w.p hp, ← hl w.m hm]
  simp [J,wt,val,mul_sub,sum_sub_distrib]

def Dom (w g : PM) := ∀ t : ℕ, 0 < t →
  (wt g st t : ℝ) ≤ wt w fl t + t / 10^10

lemma dom_ineq {w g : PM} (hw : w.pos) (hg : g.pos) (h : Dom w g) (x : ℝ) :
    val g (fun i => ψ (x/i)) ≤ val w (fun i => T (x/i)) + T x / 10^10 := by
  rw [← J_val x w hw fl T (J_fl x), ← J_val x g hg st psi (J_st x),T,T_nat,
    J,J,Finset.sum_div, ← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  obtain ⟨hi,hu⟩ := mem_Ioc.mp hi
  have hh := mul_le_mul_of_nonneg_left (h (⌊x⌋₊/i) ((Nat.le_div_iff_mul_le hi).mpr
    (by simpa using hu : 1*i ≤ ⌊x⌋₊))) (ArithmeticFunction.vonMangoldt_nonneg (n:=i))
  linarith

noncomputable def H (x : ℝ) := x * Real.log x - x

lemma H_tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    H x - H y ≤ (x-y) * log x := by
  have h := log_le_sub_one_of_pos (div_pos hx hy)
  rw [log_div hx.ne' hy.ne'] at h
  unfold H
  have he : log x - log y + 1 ≤ x / y := by linarith
  have := (le_div_iff₀ hy).mp he
  linarith

lemma T_bounds_nat (m : ℕ) (hm : 1 ≤ m) :
    H m + 1 ≤ log (Nat.factorial m) ∧ log (Nat.factorial m) ≤ H m + 1 + log m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num [H]
  | succ n hn ih =>
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    have h1 := H_tangent (x := (n:ℝ)+1) (by positivity) hn'
    have h2 := H_tangent hn' (y := (n:ℝ)+1) (by positivity)
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, log_mul (by positivity) (by positivity)]
    constructor <;> linarith

lemma T_error {x y : ℝ} (hx : 1 ≤ x) (hy : 0 < y) (hyx : y ≤ x) :
    |T y - H y| ≤ log x + 1 := by
  rw [abs_le, T]
  have hx' := log_nonneg hx
  by_cases h : 1 ≤ y
  · have hm : 1 ≤ ⌊y⌋₊ := by rw [Nat.le_floor_iff hy.le,Nat.cast_one]; exact h
    have hp : 0 < (⌊y⌋₊ : ℝ) := by exact_mod_cast hm
    have hm' : 1 ≤ (⌊y⌋₊ : ℝ) := by exact_mod_cast hm
    have hmy := Nat.floor_le hy.le
    have hxy := log_le_log hy hyx
    have hlog := log_nonneg hm'
    have hlog' := log_le_log hp hmy
    have h1 := H_tangent hy hp
    have h2 := H_tangent hp hy
    obtain ⟨h3,h4⟩ := T_bounds_nat _ hm
    constructor
    · nlinarith [mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one y).le (log_nonneg h)]
    · nlinarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hmy) hlog]
  have hy' : y < 1 := by linarith
  rw [Nat.floor_eq_zero.mpr hy',Nat.factorial_zero,Nat.cast_one, log_one]
  have h1 := H_tangent (show (0:ℝ) < 1 by norm_num) hy
  have h2 := log_nonpos hy.le hy'.le
  simp [H] at h1 ⊢
  constructor <;> nlinarith

lemma val_error (w : PM) (f g : ℕ → ℝ) (B : ℝ)
    (h : ∀ i, 0 < i → |f i - g i| ≤ B) (hw : w.pos) :
    |val w f - val w g| ≤ w.num * B := by
  have aux : ∀ l : List ℕ, (∀ i ∈ l, 0 < i) →
      |tot l f - tot l g| ≤ l.length * B := by
    intro l
    induction l with
    | nil => simp [tot]
    | cons i l ih =>
      intro hp
      simp only [List.forall_mem_cons] at hp
      rw [tot_cons,tot_cons,add_sub_add_comm,List.length_cons,Nat.cast_add,Nat.cast_one,
        add_mul,one_mul,add_comm (_ * B)]
      exact (abs_add_le _ _).trans (add_le_add (h i hp.1) (ih hp.2))
  obtain ⟨hp,hm⟩ := (pos_iff w).mp hw
  rw [val,val,sub_sub_sub_comm,PM.num,Nat.cast_add,add_mul]
  exact (abs_sub _ _).trans (add_le_add (aux w.p hp) (aux w.m hm))

lemma val_lin (w : PM) (f g : ℕ → ℝ) (a b : ℝ) :
    val w (fun i => a * f i + b * g i) = a * val w f + b * val w g := by
  have aux : ∀ l, tot l (fun i => a * f i + b * g i) = a * tot l f + b * tot l g := by
    intro l
    induction l with
    | nil => simp [tot]
    | cons i l ih => rw [tot_cons, tot_cons l f, tot_cons l g,ih]; ring
  rw [val,aux,aux,val,val]; ring

noncomputable def slope (w : PM) := val w (fun i => (1:ℝ)/i)
noncomputable def intercept (w : PM) := val w (fun i => -log i/i)

lemma approx_T {w : PM} (hw : w.pos) {x : ℝ} (hx : 1 ≤ x) :
    |val w (fun i => T (x/i)) - (H x * slope w + x * intercept w)| ≤ w.num * (log x + 1) := by
  rw [slope,intercept,← val_lin]
  apply val_error _ _ _ _ _ hw
  intro i hi
  have hi' : (1:ℝ) ≤ i := by exact_mod_cast hi
  have hp : 0 < (i:ℝ) := by positivity
  have hx' : 0 < x := by linarith
  have he : H x * (1 / (i:ℝ)) + x * (-log i / i) = H (x/i) := by
    unfold H
    rw [log_div hx'.ne' hp.ne']; ring
  rw [he]
  exact T_error hx (by positivity) (div_le_self hx'.le hi')

def isum (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => isum f n + f n
lemma isum_cast (f : ℕ → ℕ) (n : ℕ) :
    (isum f n : ℝ) = ∑ i ∈ range n, (f i : ℝ) := by
  induction n with
  | zero => simp [isum]
  | succ n ih => rw [isum, Nat.cast_add, ih, sum_range_succ]

def lg (i : ℕ) :=
  let m := i.log2
  let q := 2^m
  m * 6931471803000 +
   2 * isum (fun j => 10^13 * (i-q)^(2*j+1) / ((i+q)^(2*j+1)*(2*j+1))) 11

lemma div_err (a b : ℕ) (hb : 0 < b) :
    0 ≤ (a:ℝ)/b - ↑(a/b) ∧ (a:ℝ)/b - ↑(a/b) ≤ 1 := by
  have hb' : (0:ℝ) < b := by positivity
  rw [sub_nonneg,le_div_iff₀ hb', sub_le_iff_le_add,div_le_iff₀ hb']
  constructor
  · exact_mod_cast Nat.div_mul_le_self a b
  · exact_mod_cast (show a ≤ (1+a/b)*b by
      have := Nat.mod_add_div a b
      have := Nat.mod_lt a hb
      rw [add_mul,one_mul,mul_comm (a/b)]
      omega)

lemma lg_spec {i : ℕ} (hi : 0 < i) :
    (lg i : ℝ) ≤ 10^13 * log i ∧ 10^13 * log i ≤ (lg i : ℝ) + 5000 * i.log2 + 450 := by
  let m := i.log2
  let q := 2^m
  obtain ⟨ha,hb⟩ := (Nat.log2_eq_iff hi.ne').mp (rfl : i.log2 = m)
  have hq : q ≤ i := ha
  have hq' : i ≤ q*2 := by unfold q; rw [← pow_succ]; exact hb.le
  have hq0 : 0 < q := by unfold q; positivity
  have h1 : (q:ℝ) ≤ i := by exact_mod_cast hq
  have h2 : (i:ℝ) ≤ q*2 := by exact_mod_cast hq'
  let t : ℝ := ((i:ℝ)-q)/(i+q)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr h1) (by positivity)
  have ht' : t ≤ 1/3 := by
    rw [show t = _ from rfl, div_le_iff₀ (by positivity)]
    linarith
  have ht1 : t < 1 := by linarith
  have hc : log ((1+t)/(1-t)) = log i - m * log 2 := by
    have hp : 0 < 1-t := by linarith
    rw [show (1+t)/(1-t) = (i:ℝ)/q by
      rw [div_eq_div_iff hp.ne' (by positivity)]
      unfold t
      field_simp
      ring,log_div (by positivity) (by positivity)]
    simp [q,log_pow]
  let g := fun j : ℕ => 10^13 * (i-q)^(2*j+1) / ((i+q)^(2*j+1)*(2*j+1))
  let v := fun j : ℕ => t^(2*j+1) / (2*(j:ℝ)+1)
  have hv : ∀ j, 0 ≤ 10^13 * v j - (g j:ℝ) ∧ 10^13 * v j - (g j:ℝ) ≤ 1 := by
    intro j
    have he : 10^13*v j =
        (↑(10^13 * (i-q)^(2*j+1) : ℕ) : ℝ) / ↑((i+q)^(2*j+1)*(2*j+1) : ℕ) := by
      simp only [v,t,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,
        Nat.cast_sub hq,div_pow]
      simp only [div_eq_mul_inv, mul_inv_rev]; ring
    rw [he]
    exact div_err _ _ (by positivity)
  have hsum : 0 ≤ 10^13 * (∑ j ∈ range 11, v j) - (isum g 11:ℝ) ∧
      10^13 * (∑ j ∈ range 11, v j) - (isum g 11:ℝ) ≤ 11 := by
    rw [isum_cast,mul_sum,← sum_sub_distrib]
    exact ⟨sum_nonneg fun j _ => (hv j).1,
      (sum_le_sum fun j (_ : j ∈ range 11) => (hv j).2).trans (by simp)⟩
  have htail : t^(2*11+1) / (1-t^2) ≤ 1/10^11*2 := by
    calc
      _ ≤ (1/3:ℝ)^23 / (1-(1/3:ℝ)^2) := by
        have : 0 < 1-(1/3:ℝ)^2 := by norm_num
        gcongr
      _ ≤ _ := by norm_num
  have hl := sum_range_le_log_div ht ht1 11
  have hu := log_div_le_sum_range_add ht ht1 11
  rw [hc] at hl hu
  change ((m * 6931471803000 + 2 * isum g 11 : ℕ) : ℝ) ≤ _ ∧
    _ ≤ ((m * 6931471803000 + 2 * isum g 11 : ℕ) : ℝ) + 5000*(m:ℝ)+450
  push_cast
  have hd := mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) m)
  have he := mul_le_mul_of_nonneg_left log_two_lt_d9.le (Nat.cast_nonneg (α:=ℝ) m)
  unfold v at hsum
  constructor <;> linarith

def comp (w : PM) (f : ℕ → ℕ) : ℤ := (sa w.p f : ℤ) - sa w.m f
lemma comp_eq (w : PM) (f : ℕ → ℕ) :
    (comp w f : ℝ) = val w (fun i => (f i:ℝ)) := by
  have e : ∀ l, (sa l f : ℝ) = tot l (fun i => (f i:ℝ)) := by
    intro l
    rw [← Int.cast_natCast,sa_eq]
    induction l with
    | nil => simp [tot]
    | cons i l ih => rw [tot_cons,tot_cons,Int.cast_add, Int.cast_natCast,ih]
  simp only [comp,Int.cast_sub,Int.cast_natCast,e,val]

lemma val_scale (w : PM) (a : ℝ) (f : ℕ → ℝ) :
    val w (fun i => a*f i) = a * val w f := by
  simpa using val_lin w f f a 0

def sl (w : PM) := comp w (fun i => 10^16/i)
def ct (w : PM) := comp w (fun i => lg i / i)

lemma sl_bounds {w : PM} (hw : w.pos) :
    |10^16 * slope w - (sl w:ℝ)| ≤ (w.num:ℝ) := by
  rw [slope,← val_scale,sl,comp_eq]
  refine le_trans (val_error _ _ _ 1 ?_ hw) (by simp)
  intro i hi
  have h := div_err (10^16) i hi
  simp only [Nat.cast_pow,Nat.cast_ofNat] at h
  rw [← mul_div_assoc,mul_one, abs_of_nonneg h.1]
  exact h.2

lemma ct_bounds {w : PM} (hw : w.pos) :
    |10^13 * intercept w + (ct w:ℝ)| ≤ (w.num:ℝ) * 5500 := by
  rw [intercept,ct,comp_eq, ← sub_neg_eq_add, ← neg_one_mul (val _ _),← val_scale,← val_scale]
  refine val_error _ _ _ _ ?_ hw
  intro i hi
  have h := lg_spec hi
  have hp : (1:ℝ) ≤ i := by exact_mod_cast hi
  have hm : (i.log2:ℝ) ≤ i := by
    have hh := (Nat.log2_eq_iff hi.ne').mp (rfl : i.log2 = i.log2)
    exact_mod_cast (Nat.lt_two_pow_self (n:=i.log2)).le.trans hh.1
  have hd := div_err (lg i) i hi
  have hb : 0 ≤ (10^13 * log i - (lg i : ℝ)) / i ∧
      (10^13 * log i - (lg i : ℝ)) / i ≤ 5499 := by
    constructor
    · exact div_nonneg (sub_nonneg.mpr h.1) (by positivity)
    · rw [div_le_iff₀ (by positivity : (0:ℝ) < i)]
      linarith
  rw [abs_le]
  simp only [div_eq_mul_inv] at hd hb ⊢
  constructor <;> linarith

def checkedW (w : PM) : Bool :=
  w.pos && decide (w.num ≤ 2204) && decide (w.p.length ≤ 1105) &&
  decide (w.m.length ≤ 1105) && decide (-990000 ≤ sl w) && decide (sl w ≤ 990000) &&
  decide (-10002330000000 ≤ ct w) && decide (ct w ≤ -10002320000000)

structure Valid (w : PM) : Prop where
  pos : w.pos
  num : w.num ≤ 2204
  plus : w.p.length ≤ 1105
  minus : w.m.length ≤ 1105
  slp : |slope w| ≤ 1/10^10
  offset : |intercept w - 1.000233| ≤ 0.000003

lemma checkedW_sound (w : PM) (hw : checkedW w) : Valid w := by
  simp only [checkedW, Bool.and_eq_true,decide_eq_true_eq] at hw
  obtain ⟨⟨⟨⟨⟨⟨⟨hp,hn⟩,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩ := hw
  have hn' : (w.num:ℝ) ≤ 2204 := by exact_mod_cast hn
  have h3' : (-990000:ℝ) ≤ sl w := by exact_mod_cast h3
  have h4' : (sl w:ℝ) ≤ 990000 := by exact_mod_cast h4
  have h5' : (-10002330000000:ℝ) ≤ ct w := by exact_mod_cast h5
  have h6' : (ct w:ℝ) ≤ -10002320000000 := by exact_mod_cast h6
  refine ⟨hp,hn,h1,h2,?_,?_⟩
  · have h := abs_le.mp (sl_bounds hp)
    rw [abs_le]; constructor <;> linarith
  · have h := abs_le.mp (ct_bounds hp)
    rw [abs_le]; constructor <;> linarith

lemma Valid.floorBound {w : PM} (hw : Valid w) (t : ℕ) :
    |(wt w fl t:ℝ)| ≤ 1105 + t / 10^10 := by
  have hl : ∀ l : List ℕ, (∀ i ∈ l, 0 < i) →
      0 ≤ t * tot l (fun i => (1:ℝ)/i) - (↑(tot l (fun i => fl i t) : ℤ):ℝ) ∧
      t * tot l (fun i => (1:ℝ)/i) - (↑(tot l (fun i => fl i t) : ℤ):ℝ) ≤ l.length := by
    intro l
    induction l with
    | nil => simp [tot]
    | cons i l ih =>
      intro hp
      simp only [List.forall_mem_cons] at hp
      specialize ih hp.2
      simp only [tot_cons,Int.cast_add,List.length_cons,Nat.cast_add,Nat.cast_one,
        fl,Int.cast_natCast] at ih ⊢
      have := div_err t i hp.1
      rw [mul_add,← mul_div_assoc, mul_one]
      constructor <;> linarith
  obtain ⟨hp,hm⟩ := (pos_iff w).mp hw.pos
  have h := abs_le.mp hw.slp
  have h1 := mul_le_mul_of_nonneg_left h.1 (Nat.cast_nonneg (α:=ℝ) t)
  have h2 := mul_le_mul_of_nonneg_left h.2 (Nat.cast_nonneg (α:=ℝ) t)
  simp only [wt,slope,val,Int.cast_sub,abs_le] at h1 h2 ⊢
  have h3 : (w.p.length:ℝ) ≤ 1105 := by exact_mod_cast hw.plus
  have h4 : (w.m.length:ℝ) ≤ 1105 := by exact_mod_cast hw.minus
  constructor <;> linarith [hl w.p hp,hl w.m hm]

lemma Valid.small {w : PM} (hw : Valid w) : closeF w 6815744 := by
  intro t ht hu
  have hh := abs_le.mp (hw.floorBound t)
  have hu' : (t:ℝ) ≤ 6815744 := by exact_mod_cast hu
  have : (-3000:ℝ) ≤ wt w fl t ∧ (wt w fl t:ℝ) ≤ 3000 := by constructor <;> linarith
  exact_mod_cast this

def stripe (w : PM) (b : ℕ) : Bool :=
  let u := fastF w b 65536
  let k := ((powB 65536 : ℤ)-1)/65535 * 50
  good 65536 (k - u) && good 65536 (k + u)

lemma stripe_sound {w : PM} (hw : Valid w) {b : ℕ} (hb : b + 65536 ≤ 6815744)
    (hs : stripe w b) : ∀ t, b < t → t ≤ b + 65536 → -50 ≤ wt w fl t ∧ wt w fl t ≤ 50 := by
  have hk : ((powB 65536 : ℤ)-1)/65535 * 50 = pack (fun _ => 50) b 65536 := by
    have h : ∀ n, (powB n : ℤ)-1 = 65535 * pack (fun _ => 1) b n := by
      intro n
      have he := es_eq b n b
      have hp : pack (st b) b n = pack (fun _ => 1) b n := by
        apply sum_congr rfl
        intro i _
        rw [st, if_pos (by omega : b ≤ b+i+1)]
      simpa [es,hp] using he
    rw [h, Int.mul_ediv_cancel_left _ (by decide), pack,pack,sum_mul]
    exact sum_congr rfl fun i _ => by ring
  simp only [stripe,Bool.and_eq_true, fastF_eq, packedF_eq hw.pos
    (by decide : 65536 < 2^21),hk,← pack_sub,← pack_add] at hs
  have he := fun t (ht : b < t) (hu : t ≤ b+65536) => hw.small t (by omega) (by omega)
  intro t ht hu
  have h1 := good_pack (by decide : 65536 < 2^21)
    (fun i hi hj => by have := he i hi hj; omega) hs.1 t ht hu
  have h2 := good_pack (by decide : 65536 < 2^21)
    (fun i hi hj => by have := he i hi hj; omega) hs.2 t ht hu
  omega

def Zone (w : PM) (a b : ℕ) := ∀ t, a < t → t ≤ b → -50 ≤ wt w fl t ∧ wt w fl t ≤ 50

lemma joinZ {w : PM} {a b c : ℕ} (h : Zone w a b) (k : Zone w b c) : Zone w a c := by
  intro t ht hu
  rcases le_or_gt t b with hl|hl
  · exact h t ht hl
  · exact k t hl hu

lemma oneZ {w : PM} (hw : Valid w) (b : ℕ) (hb : b + 65536 ≤ 6815744)
    (h : stripe w b) : Zone w b (b+65536) := stripe_sound hw hb h

structure FSpec (w : PM) : Prop where
  ok : w.pos
  close : closeF w 6815744
  zone : Zone w 262144 6815744
  large : ∀ t : ℕ, -1105 ≤ (wt w fl t:ℝ) + t / 10^10

lemma FSpec_mk {w : PM} (hw : Valid w) (hz : Zone w 262144 6815744) : FSpec w ∧ FSpec w.rev := by
  constructor
  · refine ⟨hw.pos,hw.small,hz,?_⟩
    intro t
    linarith [(abs_le.mp (hw.floorBound t)).1]
  · constructor
    · simpa [PM.rev,PM.pos,and_comm] using hw.pos
    · intro t ht hu
      rw [rev_wt]
      have := hw.small t ht hu
      omega
    · intro t ht hu
      rw [rev_wt]
      have := hz t ht hu
      omega
    · intro t
      rw [rev_wt, Int.cast_neg]
      linarith [(abs_le.mp (hw.floorBound t)).2]

def tally (l : List ℕ) (t : ℕ) := sa l (fun i => if i ≤ t then 1 else 0)

lemma tally_spec (l : List ℕ) (t : ℕ) :
    (tally l t : ℤ) = tot l (fun i => st i t) := by
  rw [tally,sa_eq]
  simp [st,apply_ite]

lemma tally_bounds (l : List ℕ) {t u : ℕ} (h : t ≤ u) :
    tally l t ≤ tally l u ∧ tally l u ≤ l.length := by
  suffices (tally l t:ℤ) ≤ tally l u ∧ (tally l u:ℤ) ≤ l.length by omega
  rw [tally_spec,tally_spec]
  induction l with
  | nil => simp [tot]
  | cons i l ih =>
    rw [tot_cons,tot_cons,List.length_cons]
    unfold st at *
    split_ifs <;> omega

def short (g : PM) : Bool :=
  g.pos && decide (g.num ≤ 29000) &&
  decide (tally g.p 6815744 + 50 ≤ tally g.m 262145) &&
  decide (g.p.length + 1105 ≤ tally g.m 6815745)

def early (w g : PM) (b : ℕ) :=
  good 65536 (fastF w b 65536 - fastG g b 65536)

def Early (w g : PM) (k : ℕ) := ∀ i < k, early w g (65536*i) = true

lemma early_add {w g : PM} {k : ℕ} (h : Early w g k)
    (c : early w g (65536*k) = true) : Early w g (k+1) := by
  intro i hi
  rcases Nat.lt_or_eq_of_le (show i ≤ k by omega) with lt|rfl
  · exact h i lt
  exact c

lemma dom_check {w g : PM} (hf : FSpec w) (hg : short g) (he : Early w g 4) :
    g.pos ∧ Dom w g := by
  simp only [short,Bool.and_eq_true,decide_eq_true_eq] at hg
  obtain ⟨⟨⟨hp,hn⟩,h1⟩,h2⟩ := hg
  refine ⟨hp,?_⟩
  intro t ht
  by_cases h : t ≤ 262144
  · let i := (t-1)/65536
    have hi : i < 4 := by unfold i; omega
    have h0 : 65536*i < t := by unfold i; omega
    have h3 : t ≤ 65536*i + 65536 := by unfold i; omega
    have hc := he i hi
    rw [early,fastF_eq,fastG_eq] at hc
    have hd := covers_check hf.ok hp hf.close hn (by decide : 65536 < 2^21)
      (show 65536*i+65536 ≤ 6815744 by omega) hc t h0 h3
    exact le_add_of_le_of_nonneg (by exact_mod_cast hd) (by positivity)
  have hw : wt g st t = (tally g.p t:ℤ) - tally g.m t := by
    rw [tally_spec,tally_spec]; rfl
  by_cases u : t ≤ 6815744
  · have hm : wt g st t ≤ -50 := by
      have := tally_bounds g.p u
      have := tally_bounds g.m (by omega : 262145 ≤ t)
      omega
    have hh := hm.trans (hf.zone t (by omega) u).1
    exact le_add_of_le_of_nonneg (by exact_mod_cast hh) (by positivity)
  · have hm : wt g st t ≤ -1105 := by
      have := tally_bounds g.p (le_refl t)
      have := tally_bounds g.m (by omega : 6815745 ≤ t)
      omega
    exact le_trans (by exact_mod_cast hm) (hf.large t)

lemma psi_add (m k : ℕ) (hkm : k ≤ m) :
    ψ (↑(m+k)) ≤ ψ (↑m) + log ((m+k).choose m) := by
  have aux : ∀ a : ℕ, a ≤ m+k →
      log (Nat.factorial a) =
      ∑ i ∈ Ioc 0 (m+k), Λ i * (↑(a/i):ℝ) := by
    intro a ha
    rw [T_nat]
    apply sum_subset (Ioc_subset_Ioc le_rfl ha)
    intro i hi hni
    simp only [mem_Ioc] at hi hni
    rw [Nat.div_eq_of_lt (by omega : a < i)]
    simp
  have ch : log (Nat.factorial (m+k)) =
      log ((m+k).choose m) + log (Nat.factorial m) + log (Nat.factorial k) := by
    have hp := Nat.choose_pos (show k ≤ m+k by omega)
    have hpp : (0:ℝ) < (m+k).choose k := by exact_mod_cast hp
    rw [← Nat.add_choose_mul_factorial_mul_factorial m k, Nat.choose_symm_add, Nat.cast_mul, Nat.cast_mul,
      log_mul (mul_ne_zero hpp.ne' (by positivity)) (by positivity), log_mul hpp.ne' (by positivity)]
  have hps : ψ (↑m) = ∑ i ∈ Ioc 0 (m+k), if i ≤ m then Λ i else 0 := by
    rw [psi,Nat.floor_natCast,← sum_filter]
    congr 1
    ext i
    simp only [mem_filter,mem_Ioc]
    omega
  rw [hps,psi,Nat.floor_natCast,show log ((m+k).choose m) =
    log (Nat.factorial (m+k)) - log (Nat.factorial m) - log (Nat.factorial k) by linarith,
    aux _ le_rfl,aux m (by omega),aux k (by omega),
    ← sum_sub_distrib,← sum_sub_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  have hp := ArithmeticFunction.vonMangoldt_nonneg (n:=i)
  obtain ⟨hi,hu⟩ := mem_Ioc.mp hi
  by_cases h : i ≤ m
  · rw [if_pos h]
    have h1 : (↑(m/i):ℝ) + ↑(k/i) ≤ ↑((m+k)/i) := by
      exact_mod_cast (show m/i+k/i ≤ (m+k)/i from Nat.div_add_div_le_add_div)
    nlinarith [mul_le_mul_of_nonneg_left h1 hp]
  · have h1 : (1:ℝ) ≤ ↑((m+k)/i) := by exact_mod_cast Nat.div_pos hu hi
    rw [if_neg h, Nat.div_eq_of_lt (by omega : m < i), Nat.div_eq_of_lt (by omega : k < i)]
    simp only [Nat.cast_zero,mul_zero,sub_zero,zero_add]
    exact le_mul_of_one_le_right hp h1

lemma psi_basic (n : ℕ) : ψ (↑n) ≤ (1.4:ℝ) * n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n ≤ 1
    · rw [psi_eq_zero_of_le_one (by exact_mod_cast hn : (n:ℝ) ≤ 1)]
      positivity
    let k := n/2
    let m := n-k
    have hmk : m+k=n := by unfold m k; omega
    have ha := psi_add m k (by unfold m k; omega)
    rw [hmk] at ha
    have hl : log (n.choose m) ≤ ↑(n-1) * log 2 := by
      rw [← log_pow]
      apply log_le_log
      · exact_mod_cast Nat.choose_pos (by omega : m ≤ n)
      exact_mod_cast (show n.choose m ≤ 2^(n-1) by
        simpa only [Nat.sub_add_cancel (show 1 ≤ n by omega)] using Nat.choose_succ_le_two_pow (n-1) m)
    have hb := ih m (by unfold m k; omega)
    have hm : 2*(m:ℝ) ≤ n+1 := by exact_mod_cast (by unfold m k; omega : 2*m ≤ n+1)
    have hc := mul_le_mul_of_nonneg_left (show log 2 ≤ 0.7 by linarith [log_two_lt_d9])
      (Nat.cast_nonneg (α:=ℝ) (n-1))
    rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one] at hl hc
    linarith

lemma psi_top {x : ℝ} (hx : 0 ≤ x) : ψ x ≤ 1.4*x := by
  rw [psi_eq_psi_coe_floor]
  exact (psi_basic _).trans (by gcongr; exact Nat.floor_le hx)

lemma psi_bottom {x : ℝ} (hx : 100 ≤ x) : 0.6*x ≤ ψ x := by
  apply le_trans _ (psi_ge' (by linarith : 0 ≤ x))
  have ht := log_le_sub_one_of_pos (show 0 < (x+2)/2^7 by linarith)
  rw [log_div (by linarith) (by norm_num),log_pow] at ht
  push_cast at ht
  nlinarith [log_two_lt_d9,log_two_gt_d9]

def lookup : List (ℕ × ℕ) → ℕ → ℕ → ℕ
  | [], _, _ => 10000000
  | (t,e)::l, a, i => if t*i ≤ a then e else lookup l a i

def Estimate (a e : ℕ) := e ≤ 10000000 ∧ ∀ x : ℝ, a ≤ x → x ≤ 10^90 →
  |ψ x - x| * 10000000 ≤ e * x

def Correct (l : List (ℕ × ℕ)) := ∀ z ∈ l, Estimate z.1 z.2

lemma base_est : Estimate 0 10000000 ∧ Estimate 100 4000000 := by
  constructor
  · refine ⟨le_rfl,?_⟩
    intro x hx _
    rw [Nat.cast_zero] at hx
    have hh : |ψ x - x| ≤ x := by
      rw [abs_le]
      constructor <;> linarith [psi_top hx,psi_nonneg x]
    push_cast
    linarith
  · refine ⟨by decide,?_⟩
    intro x hx _
    norm_num at hx
    have hh : |ψ x - x| ≤ 0.4*x := by
      rw [abs_le]
      constructor <;> linarith [psi_top (show 0 ≤ x by linarith),psi_bottom hx]
    push_cast
    linarith

lemma lookup_est {l : List (ℕ × ℕ)} (hc : Correct l) {a i : ℕ} (hi : 0 < i)
    {x : ℝ} (hx : a ≤ x) (hu : x ≤ 10^90) :
    lookup l a i ≤ 10000000 ∧
    |ψ (x/i) - x/i| * 10000000 ≤ lookup l a i * (x/i) := by
  have hi' : (1:ℝ) ≤ i := by exact_mod_cast hi
  have hx' := (Nat.cast_nonneg a).trans hx
  have hy := (div_le_self hx' hi').trans hu
  induction l with
  | nil => exact ⟨le_rfl,base_est.1.2 _ (by simp; positivity) hy⟩
  | cons z l ih =>
    rcases z with ⟨t,e⟩
    rw [lookup]
    split
    next h =>
      have he : Estimate t e := hc (t,e) (by simp)
      have ht : (t:ℝ)*i ≤ a := by exact_mod_cast h
      exact ⟨he.1,he.2 _ ((le_div_iff₀ (by positivity)).mpr (ht.trans hx)) hy⟩
    next => exact ih (fun z hz => hc z (List.mem_cons_of_mem _ hz))

def loP (l : List (ℕ × ℕ)) (a i : ℕ) := (10000000 - lookup l a i)*1000000000/i
def hiP (l : List (ℕ × ℕ)) (a i : ℕ) := (10000000 + lookup l a i)*1000000000/i + 1

lemma piece_cost {l : List (ℕ × ℕ)} (hc : Correct l) {a i : ℕ} (hi : 0 < i)
    {x : ℝ} (hx : a ≤ x) (hu : x ≤ 10^90) :
    loP l a i * x ≤ ψ (x/i) * 10^16 ∧ ψ (x/i) * 10^16 ≤ hiP l a i * x := by
  obtain ⟨hh,h⟩ := lookup_est hc hi hx hu
  have h1 := div_err ((10000000-lookup l a i)*1000000000) i hi
  have h2 := div_err ((10000000+lookup l a i)*1000000000) i hi
  have h3 := mul_le_mul_of_nonneg_right (sub_nonneg.mp h1.1) ((Nat.cast_nonneg a).trans hx)
  have h4 := mul_le_mul_of_nonneg_right (sub_le_iff_le_add.mp h2.2) ((Nat.cast_nonneg a).trans hx)
  rw [← show |(10000000:ℝ)| = 10000000 from by norm_num, ← abs_mul,abs_le] at h
  simp only [loP, hiP, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_sub hh,
    Nat.cast_ofNat, div_eq_mul_inv] at h3 h4 h ⊢
  constructor <;> linarith

lemma list_cost {l : List (ℕ × ℕ)} (hc : Correct l) {a : ℕ}
    {x : ℝ} (hx : a ≤ x) (hu : x ≤ 10^90)
    (p : List ℕ) (hp : ∀ i ∈ p, 0 < i) :
    sa p (loP l a) * x ≤ tot p (fun i => ψ (x/i)) * 10^16 ∧
    tot p (fun i => ψ (x/i)) * 10^16 ≤ sa p (hiP l a) * x := by
  have hsa (f : ℕ → ℕ) : (sa p f:ℝ) = tot p (fun i => (f i:ℝ)) := by
    rw [← Int.cast_natCast,sa_eq]
    clear hp
    induction p with
    | nil => simp [tot]
    | cons i p ih => rw [tot_cons,tot_cons,Int.cast_add,Int.cast_natCast,ih]
  rw [hsa,hsa]
  clear hsa
  induction p with
  | nil => simp [tot]
  | cons i p ih =>
    simp only [List.forall_mem_cons] at hp
    simp only [tot_cons]
    have := piece_cost hc hp.1 hx hu
    simp only [add_mul]
    exact ⟨add_le_add this.1 (ih hp.2).1,add_le_add this.2 (ih hp.2).2⟩

def err (a : ℕ) :=
  33 + 2204 * (2 + lg a / 10^13) * 10000000 / a

lemma small_log {x : ℝ} (hx : 1 ≤ x) (hu : x ≤ 10^90) : 0 ≤ log x ∧ log x ≤ 300 := by
  refine ⟨log_nonneg hx,?_⟩
  have h := log_le_log (by linarith : 0 < x) (hu.trans (by exact_mod_cast (by decide : (10:ℕ)^90 ≤ 2^360) : (10:ℝ)^90 ≤ 2^360))
  rw [log_pow] at h
  push_cast at h
  linarith [log_two_lt_d9]

lemma err_spec {a : ℕ} (ha0 : 100000 ≤ a) (ha' : a ≤ 10^90) {x : ℝ}
    (hx : a ≤ x) : 2204 * (log x + 1) + 0.0000031*x ≤ err a * x / 10000000 := by
  have ha : 1 ≤ a := by omega
  have hp : (1:ℝ) ≤ a := by exact_mod_cast ha
  have hp' : (0:ℝ) < a := by linarith
  have hx' : 0 < x := by linarith
  have hh := (lg_spec ha).2
  have hm : a.log2 ≤ 360 := by
    have h0 := (Nat.log2_eq_iff (by omega : a ≠ 0)).mp (rfl : a.log2 = a.log2)
    by_contra! hn
    have := (Nat.pow_le_pow_right (by decide : 0 < 2) hn).trans (h0.1.trans ha')
    exact (by decide : ¬(2:ℕ)^361 ≤ 10^90) this
  have hmi : (a.log2:ℝ) ≤ 360 := by exact_mod_cast hm
  have hn := (div_err (lg a) (10^13) (by decide)).2
  simp only [Nat.cast_pow,Nat.cast_ofNat] at hn
  have hl : log a + 1 ≤ 2 + (↑(lg a/10^13:ℕ):ℝ) + 0.000001 := by linarith
  have hs := log_le_sub_one_of_pos (div_pos hx' hp')
  rw [log_div hx'.ne' hp'.ne'] at hs
  have hr : 1 ≤ x / a := (one_le_div hp').mpr hx
  have hj : log x + 1 ≤ (2 + (↑(lg a/10^13:ℕ):ℝ) + 0.000001) * (x/a) := by
    nlinarith [mul_le_mul_of_nonneg_right hl (show (0:ℝ) ≤ x/a by positivity),log_nonneg hp]
  have hd := (div_err (2204*(2+lg a/10^13)*10000000) a ha).2
  have hhx := mul_le_mul_of_nonneg_right hd hx'.le
  simp only [err,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hhx ⊢
  simp only [div_eq_mul_inv] at hhx hj
  have hr' : x * (a:ℝ)⁻¹ ≤ x / 100000 := by
    rw [← div_eq_mul_inv]; exact div_le_div_of_nonneg_left hx'.le (by norm_num) (by exact_mod_cast ha0)
  linarith

lemma total_est {w : PM} (hw : Valid w) {a : ℕ} (ha : 100000 ≤ a) (ha' : a ≤ 10^90)
    {x : ℝ} (hx : a ≤ x) (hu : x ≤ 10^90) :
    |val w (fun i => T (x/i)) - 1.000233*x| + T x / 10^10 ≤ err a * x / 10000000 := by
  have hx1 : 1 ≤ x := le_trans (by exact_mod_cast (by omega : 1 ≤ a) : (1:ℝ) ≤ a) hx
  have hx0 : 0 ≤ x := by linarith
  have hl := small_log hx1 hu
  have he := abs_le.mp (approx_T hw.pos hx1)
  have hn : (w.num:ℝ) ≤ 2204 := by exact_mod_cast hw.num
  have hn1 := mul_le_mul_of_nonneg_right hn (show 0 ≤ log x + 1 by linarith)
  have hT := (abs_le.mp (T_error hx1 (by linarith : 0 < x) le_rfl)).2
  have hh : |H x| ≤ 300*x := by
    unfold H; rw [abs_le]; constructor <;> nlinarith
  have hs := mul_le_mul hh hw.slp (abs_nonneg _) (by positivity)
  rw [← abs_mul,abs_le] at hs
  have ho := mul_le_mul_of_nonneg_left hw.offset hx0
  rw [← abs_of_nonneg hx0] at ho
  rw [← abs_mul, abs_le, abs_of_nonneg hx0] at ho
  apply le_trans _ (err_spec ha ha' hx)
  rw [← le_sub_iff_add_le,abs_le]
  constructor <;> linarith [abs_le.mp hh]

def PM.head (u : PM) : PM := ⟨1::u.p,u.m⟩
def PairOK (w u v : PM) :=
  u.head.pos ∧ v.head.rev.pos ∧ Dom w u.head ∧ Dom w.rev v.head.rev

def okCost (l : List (ℕ × ℕ)) (a e : ℕ) (u v : PM) : Bool :=
  decide (100000 ≤ a) && decide (a ≤ 10^90) && decide (e ≤ 10000000) &&
  decide ((2330 + err a)*1000000000 + sa u.m (hiP l a) ≤ e*1000000000 + sa u.p (loP l a)) &&
  decide (err a*1000000000 + sa v.p (hiP l a) ≤ (2330+e)*1000000000 + sa v.m (loP l a))

lemma step_sound {w u v : PM} (hw : Valid w) (hpair : PairOK w u v)
    {l : List (ℕ × ℕ)} (hc : Correct l) (a e : ℕ) (hk : okCost l a e u v) :
    Estimate a e := by
  simp only [okCost,Bool.and_eq_true,decide_eq_true_eq] at hk
  obtain ⟨⟨⟨⟨ha,ha'⟩,he⟩,hu⟩,hv⟩ := hk
  refine ⟨he,?_⟩
  intro x hx hx'
  have hx0 := (Nat.cast_nonneg a).trans hx
  obtain ⟨hup,hvp,h1,h2⟩ := hpair
  have hwr : w.rev.pos := by simpa [PM.rev,PM.pos,and_comm] using hw.pos
  have h3 := dom_ineq hw.pos hup h1 x
  have h4 := dom_ineq hwr hvp h2 x
  rw [rev_val,rev_val] at h4
  simp only [PM.head,val,tot_cons,Nat.cast_one,div_one] at h3 h4
  have hb := total_est hw ha ha' hx hx'
  rw [← le_sub_iff_add_le,abs_le,val] at hb
  simp only [PM.head,PM.rev,pos_iff,List.forall_mem_cons] at hup hvp
  rw [← show |(10000000:ℝ)| = 10000000 from by norm_num, ← abs_mul,abs_le]
  constructor
  · have hk : (err a:ℝ)*1000000000 + sa v.p (hiP l a) ≤
        (2330+(e:ℝ))*1000000000 + sa v.m (loP l a) := by exact_mod_cast hv
    linarith only [mul_le_mul_of_nonneg_right hk hx0,h4,hb.1,
      (list_cost hc hx hx' v.p hvp.2.2).2,(list_cost hc hx hx' v.m hvp.1).1]
  · have hk : (2330+(err a:ℝ))*1000000000 + sa u.m (hiP l a) ≤
        (e:ℝ)*1000000000 + sa u.p (loP l a) := by exact_mod_cast hu
    linarith only [mul_le_mul_of_nonneg_right hk hx0,h3,hb.2,
      (list_cost hc hx hx' u.p hup.1.2).1,(list_cost hc hx hx' u.m hup.2).2]

lemma early_zero (w g : PM) : Early w g 0 := by intro i hi; omega

lemma pair_check {w u v : PM} (hf : FSpec w ∧ FSpec w.rev)
    (hu : short u.head) (hv : short v.head.rev)
    (h1 : Early w u.head 4) (h2 : Early w.rev v.head.rev 4) :
    PairOK w u v := by
  have h := dom_check hf.1 hu h1
  have k := dom_check hf.2 hv h2
  exact ⟨h.1,k.1,h.2,k.2⟩

lemma extendTable {t : List (ℕ × ℕ)} (h : Correct t) {a e : ℕ} (he : Estimate a e) :
    Correct ((a,e)::t) := by
  intro z hz
  rcases List.mem_cons.mp hz with rfl|hz
  · exact he
  exact h z hz

lemma startTable : Correct [(100,4000000)] := by
  intro z hz
  rw [List.mem_singleton.mp hz]
  exact base_est.2

open MeasureTheory
noncomputable def R (u : ℝ) := 1/u^2 + 2/u^3 + 10/u^4
noncomputable def primitive (x : ℝ) := x * R (log x)
noncomputable def rate (x : ℝ) := 1/log x ^ 2 + (4 * log x - 40) / log x ^ 5
noncomputable def kernelFn (x : ℝ) := θ x / (x * log x ^ 2)
noncomputable def area (x : ℝ) := ∫ t in (2:ℝ)..x, kernelFn t

lemma log_big {x : ℝ} (h : 32768 ≤ x) : 10 ≤ log x := by
  have hh := log_le_log (by norm_num : 0 < (2:ℝ)^15)
    (show (2:ℝ)^15 ≤ x by norm_num; exact h)
  rw [log_pow] at hh
  push_cast at hh
  linarith [log_two_gt_d9]

lemma primitive_deriv {x : ℝ} (h : 32768 ≤ x) :
    HasDerivAt primitive (rate x) x := by
  have hx : 0 < x := by linarith
  have hh : 0 < log x := by linarith [log_big h]
  have hl := hasDerivAt_log hx.ne'
  have powTerm (p : ℕ) (a : ℝ) := (hasDerivAt_const x a).div (hl.pow p) (pow_ne_zero p hh.ne')
  have ht := (hasDerivAt_id' x).mul (((powTerm 2 1).add (powTerm 3 2)).add (powTerm 4 10))
  refine ht.congr_deriv ?_
  unfold rate
  norm_num
  field_simp
  ring

lemma kint {a b : ℝ} (ha : 2 ≤ a) (hb : a ≤ b) :
    IntervalIntegrable kernelFn volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb]
  exact (integrableOn_theta_div_id_mul_log_sq b).mono_set
    (fun _ ht => ⟨ha.trans ht.1.le,ht.2⟩)

lemma area_diff {a b c : ℝ} (ha : 32768 ≤ a) (hb : a ≤ b) (hc : 0 ≤ c)
    (ht : ∀ x ∈ Set.Icc a b, θ x ≤ c*x) :
    area b ≤ area a + c*(primitive b-primitive a) := by
  have he : area b = area a + ∫ x in a..b, kernelFn x :=
    (intervalIntegral.integral_add_adjacent_intervals (kint le_rfl (by linarith))
      (kint (by linarith) hb)).symm
  have hi : IntervalIntegrable rate volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hb]
    intro x hx
    have hn : 0 < x := by linarith [hx.1]
    have hl : 0 < log x := by linarith [log_big (ha.trans hx.1)]
    apply ContinuousAt.continuousWithinAt
    unfold rate
    fun_prop (disch := positivity)
  have hd : (∫ t in a..b, rate t) = primitive b - primitive a := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hi
    rw [Set.uIcc_of_le hb]
    exact fun x hx => primitive_deriv (ha.trans hx.1)
  rw [he,← hd,← intervalIntegral.integral_const_mul]
  apply add_le_add le_rfl
  apply intervalIntegral.integral_mono_on hb (kint (by linarith) hb) (hi.const_mul c)
  intro x hx
  have hl := log_big (ha.trans hx.1)
  have hn : 0 < x := by linarith [hx.1]
  have hp : 0 < log x := by linarith
  calc
    kernelFn x ≤ (c*x) / (x*log x ^ 2) := div_le_div_of_nonneg_right (ht x hx) (by positivity)
    _ = c * (1 / log x ^ 2) := by field_simp
    _ ≤ c * rate x := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (div_nonneg (by linarith) (by positivity))) hc

lemma area_base : area 32768 ≤ 32768 := by
  have he := primeCounting_eq_theta_div_log_add_integral (by norm_num : (2:ℝ) ≤ 32768)
  change (Nat.primeCounting ⌊(32768:ℝ)⌋₊:ℝ) = θ 32768 / log 32768 + area 32768 at he
  have h : Nat.primeCounting 32768 ≤ 32768 := by
    exact (Nat.primeCounting_add_le (by decide : 2 ≠ 0) (by decide : 2 ≤ 2) 32766).trans (by decide)
  have hl : 0 ≤ θ 32768 / log 32768 := div_nonneg (theta_nonneg _) (by positivity)
  have h' : (Nat.primeCounting 32768:ℝ) ≤ 32768 := by exact_mod_cast h
  rw [show ⌊(32768:ℝ)⌋₊ = 32768 by norm_num] at he
  linarith

lemma R_mono {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : R b ≤ R a := by
  unfold R
  gcongr

lemma upper_theta {a e : ℕ} (he : Estimate a e) {x : ℝ} (hx : a ≤ x) (hu : x ≤ 10^90) :
    θ x ≤ (1+(e:ℝ)/10000000)*x := by
  apply (theta_le_psi _).trans
  linarith [le_abs_self (ψ x - x), he.2 x hx hu]

lemma pi_approx {a e c d n : ℕ} (he : Estimate a e) (hd : Estimate c d)
    (ha : a ≤ n) (hc : 32768 ≤ c) (hn : c ≤ n) (hu : n ≤ 10^90)
    {u : ℝ} (hl : 0 < u) (hlog : u ≤ log n) :
    (Nat.primeCounting n:ℝ) ≤
    (1+(e:ℝ)/10000000)*n/u + (1+(d:ℝ)/10000000)*n*R u + 32768 + 0.006*c := by
  have h1 : (32768:ℝ) ≤ c := by exact_mod_cast hc
  have h2 : (c:ℝ) ≤ n := by exact_mod_cast hn
  have h3 : (a:ℝ) ≤ n := by exact_mod_cast ha
  have h4 : (n:ℝ) ≤ 10^90 := by exact_mod_cast hu
  have heq := primeCounting_eq_theta_div_log_add_integral (by linarith : (2:ℝ) ≤ n)
  rw [Nat.floor_natCast] at heq
  change (Nat.primeCounting n:ℝ) = θ n / log n + area n at heq
  have h5 := area_diff le_rfl h1 (by norm_num : (0:ℝ) ≤ 1.4)
    (fun x hx => (theta_le_psi _).trans (psi_top (by linarith [hx.1])))
  have h6 := area_diff h1 h2 (show (0:ℝ) ≤ 1+(d:ℝ)/10000000 by positivity)
    (fun x hx => upper_theta hd hx.1 (hx.2.trans h4))
  have h7 : θ n / log n ≤ (1+(e:ℝ)/10000000)*n / u :=
    (div_le_div_of_nonneg_right (upper_theta he h3 h4) (hl.trans_le hlog).le).trans
      (div_le_div_of_nonneg_left (by positivity) hl hlog)
  have hp : 0 ≤ primitive 32768 := by
    unfold primitive R
    positivity
  have hp' : 0 ≤ primitive c := by
    unfold primitive R
    positivity
  have h8 : primitive c ≤ c * (0.015:ℝ) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (R_mono (by norm_num) (log_big h1)).trans (by norm_num [R])
  have h9 := mul_le_mul_of_nonneg_left (R_mono hl hlog)
    (show (0:ℝ) ≤ (1+(d:ℝ)/10000000)*n by positivity)
  have h10 := mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) hp'
  unfold primitive at h6 h5 h10 h8 hp
  linarith [area_base]

/-- 清除分母后只需计算自然数不等式。 -/
def piCheck (n m e c d : ℕ) : Bool :=
  let u := lg n
  let q := 10^13
  decide (0 < u) && decide (
    (10000000 + e)*n*q*u^3 +
    (10000000 + d)*n*(q^2*u^2+2*q^3*u+10*q^4) +
    (32768*10000000+60000*c)*u^4 ≤ m*10000000*u^4)

lemma pi_checked {a e c d : ℕ} (he : Estimate a e) (hd : Estimate c d) (n m : ℕ)
    (ha : a ≤ n) (hc : 32768 ≤ c) (hn : c ≤ n) (hu : n ≤ 10^90)
    (h : piCheck n m e c d) : Nat.primeCounting n ≤ m := by
  simp only [piCheck,Bool.and_eq_true, decide_eq_true_eq] at h
  have hx : 0 < n := by omega
  have hl0 : (0:ℝ) < lg n := by exact_mod_cast h.1
  have hl : (lg n:ℝ)/10^13 ≤ log n := (div_le_iff₀ (by norm_num : (0:ℝ)<10^13)).mpr
    (by linarith [(lg_spec hx).1])
  have hpi := pi_approx he hd ha hc hn hu (by positivity) hl
  suffices (Nat.primeCounting n:ℝ) ≤ m by exact_mod_cast this
  apply hpi.trans
  have hnum : (10000000+(e:ℝ))*n*10^13*(lg n:ℝ)^3 +
      (10000000+(d:ℝ))*n*((10^13:ℝ)^2 * (lg n:ℝ)^2 +
      2*(10^13:ℝ)^3*lg n+10*(10^13:ℝ)^4) +
      (32768*10000000+60000*(c:ℝ))*(lg n:ℝ)^4 ≤ (m:ℝ)*10000000*(lg n:ℝ)^4 := by
    exact_mod_cast h.2
  unfold R
  field_simp
  linarith only [hnum]

def bit (z i : ℕ) : ℕ := if z.testBit i then 1 else 0

lemma geom_bit (p j k : ℕ) (hk : k < 2^j) (hp : 0 < p) (i : ℕ) :
    (geom p j k).testBit i = true ↔ p ∣ i ∧ i < p*k := by
  rw [geom_sum _ _ _ hk]
  clear hk
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ', show (∑ a ∈ range k, (2:ℕ)^(p*(a+1))) =
      2^p * ∑ a ∈ range k, (2:ℕ)^(p*a) by
        rw [mul_sum]; exact sum_congr rfl fun i _ => by rw [mul_add,mul_one,pow_add,mul_comm]]
    simp only [mul_zero,pow_zero,mul_add,mul_one]
    rw [Nat.testBit_two_pow_mul_add _ (by exact Nat.one_lt_two_pow hp.ne' : 1 < 2^p)]
    split
    next h =>
      by_cases hz : i=0
      · subst i; simp [hp]
      · have hn : ¬p ∣ i := fun hd => (Nat.le_of_dvd (by omega) hd).not_gt h
        have ht : (1:ℕ).testBit i = false := Nat.testBit_eq_false_of_lt (Nat.one_lt_two_pow hz)
        simp [ht,hn]
    next h =>
      rw [ih,Nat.dvd_sub_iff_left (by omega : p ≤ i) (dvd_refl p)]
      omega

def ones (z : ℕ) (n : ℕ) := ∑ i ∈ range n, bit z i
def lane (z m r : ℕ) := ((z >>> r) &&& geom 24 22 m) % 16777215

lemma lane_le (z m r : ℕ) (hm : m < 2^22) :
    lane z m r ≤ ∑ j ∈ range m, bit z (24*j+r) := by
  have ha : (z >>> r) &&& geom 24 22 m =
      ∑ j ∈ range m, 2^(24*j) * bit z (24*j+r) := by
    induction m generalizing r with
    | zero => rw [geom_sum 24 22 0 hm]; simp
    | succ m ih =>
      rw [sum_range_succ', show (∑ j ∈ range m, 2^(24*(j+1)) * bit z (24*(j+1)+r)) =
          2^24 * ∑ j ∈ range m, 2^(24*j) * bit z (24*j+(r+24)) by
          rw [mul_sum]
          apply sum_congr rfl
          intro i _
          rw [mul_add,mul_one,pow_add,show 24*i+24+r=24*i+(r+24) by omega];ring,
        ← ih (r+24) (by omega)]
      simp only [mul_zero,pow_zero,one_mul,zero_add]
      apply Nat.eq_of_testBit_eq
      intro i
      have hb : bit z r < 2^24 := by unfold bit; split <;> decide
      rw [Nat.testBit_two_pow_mul_add _ hb, Nat.testBit_and, Nat.testBit_shiftRight]
      apply Bool.eq_iff_iff.mpr
      rw [Bool.and_eq_true,geom_bit _ _ _ hm (by decide)]
      split
      next hi =>
        by_cases h : i=0
        · subst i; cases h : z.testBit r <;> simp [bit,h]
        · have h0 : (bit z r).testBit i = false := by
            apply Nat.testBit_eq_false_of_lt
            apply lt_of_le_of_lt _ (Nat.one_lt_two_pow h)
            unfold bit; split <;> decide
          rw [h0]
          have : ¬24 ∣ i := by omega
          simp [this]
      next hi =>
        rw [Nat.testBit_and,Nat.testBit_shiftRight,Bool.and_eq_true,
            geom_bit _ _ _ (by omega) (by decide), show r+24+(i-24)=r+i by omega]
        rw [Nat.dvd_sub_iff_left (by omega : 24 ≤ i) (dvd_refl 24)]
        apply and_congr_right; intro _
        apply and_congr_right; intro _
        omega
  rw [lane,ha]
  have h : (∑ j ∈ range m, 2^(24*j) * bit z (24*j+r)) ≡
      ∑ j ∈ range m, bit z (24*j+r) [MOD 16777215] := by
    apply Nat.ModEq.sum
    intro i _
    rw [pow_mul]
    have h1 : 2^24 ≡ 1 [MOD 16777215] := by decide
    simpa using (h1.pow i).mul_right (bit z (24*i+r))
  exact (show _ = _ from h).le.trans (Nat.mod_le _ _)

def pop (z m : ℕ) := isum (lane z m) 24

lemma pop_le (z m : ℕ) (hm : m < 2^22) : pop z m ≤ ones z (24*m) := by
  have he : ∀ k, isum (lane z m) k = ∑ i ∈ range k, lane z m i := by
    intro k
    induction k with
    | zero => simp [isum]
    | succ k ih => rw [isum,ih,sum_range_succ]
  rw [pop,he]
  refine (sum_le_sum fun r (_ : r ∈ range 24) => lane_le z m r hm).trans ?_
  rw [sum_comm,ones]
  clear hm he
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ,mul_add,mul_one,sum_range_add]; exact Nat.add_le_add_right ih _

def gp (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | j+1 =>
    let z := gp p j
    z + (z <<< (p * 2^j))

lemma gp_eq (p j : ℕ) : gp p j = geom p (j+1) (2^j) := by
  induction j with
  | zero => simp [gp,geom]
  | succ j ih =>
    rw [gp,ih]
    conv_rhs => rw [geom,pow_succ]
    simp

def offset (b p : ℕ) :=
  let d := (b+1)%p
  (p - d) * ((p+1)/2) % p

def flag (b p : ℕ) := gp p (21-p.log2) <<< offset b p

lemma flag_ok {b p i : ℕ} (hp : 2 ≤ p) (ho : p%2=1) (hb : p ≤ b)
    (h : (flag b p).testBit i = true) : ¬ Nat.Prime (b+2*i+1) := by
  rw [flag, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,gp_eq] at h
  have hd := ((geom_bit _ _ _ (by rw [pow_succ]; have := Nat.two_pow_pos (21-p.log2); omega)
    (by omega : 0 < p) _).mp h.2).1
  have h0 : p ∣ b+1+2*offset b p := by
    let d := (b+1)%p
    have hh : 2*((p+1)/2) = p+1 := by omega
    have ht : (b+1+2*offset b p) % p = (b+1+2*((p-d)*((p+1)/2))) % p := by
      rw [Nat.add_mod, Nat.add_mod (b+1) (2*((p-d)*((p+1)/2))) p, Nat.mul_mod 2,
        Nat.mul_mod 2 ((p-d)*((p+1)/2)),offset,Nat.mod_mod]
    rw [Nat.dvd_iff_mod_eq_zero,ht,show 2*((p-d)*((p+1)/2)) = (p-d)*(p+1) by
      rw [mul_left_comm,hh]]
    have hx : d ≤ p := (Nat.mod_lt _ (by omega : 0 < p)).le
    have hy : d+p*((b+1)/p)=b+1 := Nat.mod_add_div _ _
    rw [← Nat.dvd_iff_mod_eq_zero]
    refine ⟨(b+1)/p+(p-d)+1,?_⟩
    rw [mul_add,mul_one, mul_add p, mul_one, mul_add p, mul_comm p (p-d)]
    omega
  have hd' := dvd_add h0 (dvd_mul_of_dvd_right hd 2)
  rw [show b+1+2*offset b p+2*(i-offset b p)=b+2*i+1 by omega] at hd'
  intro hpr
  rcases hpr.eq_one_or_self_of_dvd p hd' with h1|h1 <;> omega

def composite (l : List ℕ) (b : ℕ) := l.foldl (fun a p => a ||| flag b p) 0

def validSieve (l : List ℕ) := l.all (fun p => decide (2 ≤ p ∧ p%2=1 ∧ p ≤ 52710))

lemma composite_ok {l : List ℕ} (h : validSieve l) {b : ℕ} (hb : 52710 ≤ b) (i : ℕ)
    (hbit : (composite l b).testBit i = true) : ¬ Nat.Prime (b+2*i+1) := by
  by_contra hp
  suffices ∀ a : ℕ, a.testBit i = false →
      (List.foldl (fun z p => z ||| flag b p) a l).testBit i = false by
    have := this 0 (by simp)
    rw [composite,this] at hbit
    contradiction
  clear hbit
  simp only [validSieve,List.all_eq_true,decide_eq_true_eq] at h
  induction l with
  | nil => exact fun _ ha => ha
  | cons p l ih =>
    intro z hz
    simp only [List.forall_mem_cons] at h
    rw [List.foldl_cons]
    apply ih h.2
    rw [Nat.testBit_or,hz,Bool.false_or]
    exact Bool.eq_false_iff.mpr fun ht =>
      flag_ok h.1.1 h.1.2.1 (h.1.2.2.trans hb) ht hp

lemma pi_growth {z b : ℕ} (hb : 52710 ≤ b) (he : 2 ∣ b)
    (h : ∀ i, z.testBit i = true → ¬ Nat.Prime (b+2*i+1)) (n : ℕ) :
    Nat.primeCounting (b+2*n) + ones z n ≤ Nat.primeCounting b + n := by
  induction n with
  | zero => simp [ones]
  | succ n ih =>
    have hn : ¬ Nat.Prime (b+2*n+2) := by
      intro hp
      have := hp.eq_one_or_self_of_dvd 2 (by omega)
      omega
    rw [ones,sum_range_succ,show b+2*(n+1)=b+2*n+2 by omega]
    unfold ones at ih
    unfold Nat.primeCounting Nat.primeCounting' at ih ⊢
    rw [Nat.count_succ,Nat.count_succ,if_neg hn]
    unfold bit at ih ⊢
    by_cases ht : z.testBit n = true
    · rw [if_neg (h n ht), if_pos ht]; omega
    · rw [if_neg ht]; split <;> omega

lemma block {l : List ℕ} (hl : validSieve l) (b m k : ℕ) (hb : 52710 ≤ b) (he : 2 ∣ b)
    (hm : m < 2^22) (hc : pop (composite l b) m + k = 24*m) :
    Nat.primeCounting (b+48*m) ≤ Nat.primeCounting b + k := by
  have h := pi_growth hb he (composite_ok hl hb) (24*m)
  have := pop_le (composite l b) m hm
  rw [show b+48*m=b+2*(24*m) by omega]
  omega
def weightspx0 : List ℕ := [1,6,10,14,15,21,22,26,33,34,35,38,39,46,51,55,57,58,62,65,69,74,77,82,85,86,87,91,93,94,95,106,111,115,118,119,122,123,129,133,134,141,142,143,145,146,155,158,159,161,166,177,178,183,185,187,194,201,202,203,205,206,209,210,213,214,215,217,218,219,221,226,235,237,247,249,253,254,259,262,265,267,274,278,287,291,295,298,299,301,302,303,305,309,314,319,321,323,326,327,329,330,334,335,339,341,346,355,358,362,365,371,377,381,382,386,390,391,393,394,395,398,403,407,411,413,415,417,422,427,437,445,446,447,451,453,454,458,462,466,469,471,473,478,481,482,485,489,493,497,501,502,505,510,511,514,515,517,519,526,527,533,535,537,538,542,543,545,546,551,553,554,559,562,565,566,570,573,579,581,583,586,589,591,597,611,614,622,623,626,629,633,634,635,649,655,662,667,669,671]
def weightspx1 : List ℕ := [674,679,681,685,687,689,690,694,695,697,698,699,703,706,707,713,714,717,718,721,723,731,734,737,745,746,749,753,755,758,763,766,767,770,771,778,779,781,785,789,791,793,794,798,799,802,803,807,813,815,817,818,831,835,838,842,843,849,851,858,862,865,866,869,870,871,878,879,886,889,893,895,898,899,901,905,910,913,914,917,921,922,923,926,930,933,934,939,943,949,951,955,958,959,965,966,973,974,979,982,985,989,993,995,998,1003,1006,1007,1011,1018,1027,1037,1041,1042,1043,1046,1047,1055,1057,1059,1067,1073,1077,1079,1081,1082,1094,1099,1101,1110,1111,1114,1115,1119,1121,1122,1126,1133,1135,1137,1138,1139,1141,1142,1145,1147,1149,1154,1155,1157,1159,1165,1167,1169,1174,1177,1186,1189,1190,1191,1195,1198,1199,1202,1203,1205,1207,1211,1214,1218,1219,1226,1227,1230,1234,1238,1241,1243,1247,1253,1254,1255,1257,1261,1262,1263,1267,1271,1273,1282,1285,1286,1290,1293,1294,1299,1302,1306,1313,1315]
def weightspx2 : List ℕ := [1317,1318,1322,1326,1329,1330,1333,1337,1339,1343,1345,1346,1347,1349,1351,1354,1355,1357,1363,1365,1366,1371,1379,1382,1383,1385,1387,1389,1391,1393,1397,1401,1402,1403,1405,1410,1411,1415,1417,1418,1430,1437,1438,1441,1454,1457,1461,1465,1466,1469,1473,1477,1478,1482,1486,1497,1501,1502,1507,1509,1513,1514,1517,1518,1522,1527,1529,1535,1537,1538,1541,1546,1554,1555,1561,1563,1565,1569,1574,1577,1585,1589,1590,1591,1594,1603,1610,1618,1622,1623,1631,1633,1639,1641,1642,1643,1646,1649,1651,1654,1655,1658,1661,1671,1673,1678,1679,1685,1687,1689,1691,1703,1706,1707,1711,1713,1714,1717,1718,1722,1726,1727,1731,1735,1739,1745,1751,1754,1757,1761,1762,1763,1765,1766,1769,1770,1774,1779,1781,1785,1793,1794,1795,1797,1799,1803,1806,1807,1814,1817,1819,1821,1822,1829,1830,1835,1837,1838,1839,1841,1843,1851,1853,1857,1858,1865,1870,1874,1882,1883,1891,1893,1894,1895,1897,1903,1906,1909,1914,1915,1919,1921,1923,1927,1929,1934,1937,1938,1939,1941,1942,1943,1945,1954,1957,1959,1961,1963,1966,1967]
def weightspx3 : List ℕ := [1969,1974,1977,1981,1982,1983,1985,1991,1994,1995,2002,2005,2010,2018,2019,2021,2026,2030,2031,2033,2038,2041,2042,2045,2046,2047,2049,2051,2059,2062,2066,2071,2073,2077,2078,2090,2095,2098,2101,2102,2103,2105,2117,2119,2122,2123,2126,2127,2130,2138,2145,2147,2149,2155,2157,2159,2165,2167,2170,2171,2173,2174,2177,2181,2182,2183,2186,2189,2190,2191,2194,2195,2199,2201,2206,2210,2215,2217,2218,2219,2226,2227,2229,2231,2234,2245,2246,2249,2253,2257,2258,2262,2263,2271,2279,2283,2285,2291,2302,2305,2306,2307,2315,2317,2319,2321,2323,2326,2327,2329,2335,2342,2346,2353,2359,2361,2362,2363,2369,2370,2374,2386,2391,2395,2402,2407,2413,2415,2418,2419,2426,2427,2429,2433,2434,2435,2442,2443,2446,2449,2453,2455,2458,2461,2462,2463,2469,2470,2471,2474,2478,2479,2481,2483,2487,2489,2490,2491,2495,2497,2498,2501,2507,2509,2513,2515,2517,2518,2519,2530,2533,2537,2545,2554,2558,2559,2561,2562,2563,2566,2567,2569,2571,2573,2577,2578,2581,2582,2587,2589,2590,2594,2599,2602,2603,2605,2606,2611,2614,2615]
def weightspx4 : List ℕ := [2618,2622,2623,2627,2629,2631,2638,2641,2642,2643,2649,2651,2653,2654,2661,2669,2670,2681,2701,2705,2706,2721,2722,2723,2733,2734,2735,2743,2746,2747,2757,2759,2761,2762,2771,2773,2779,2785,2787,2798,2805,2807,2811,2813,2814,2815,2818,2823,2827,2831,2838,2839,2841,2845,2846,2854,2855,2858,2859,2863,2866,2867,2869,2870,2878,2881,2885,2886,2893,2894,2899,2901,2902,2906,2910,2911,2913,2918,2921,2923,2926,2929,2931,2933,2935,2941,2942,2947,2949,2951,2958,2959,2962,2965,2966,2973,2974,2977,2978,2981,2982,2983,2986,2987,2990,2991,2993,2995,2998,3003,3005,3007,3010,3013,3017,3022,3027,3029,3030,3031,3035,3039,3043,3045,3046,3047,3053,3057,3062,3063,3065,3066,3071,3073,3077,3085,3086,3090,3091,3093,3094,3095,3097,3098,3099,3101,3102,3103,3106,3107,3113,3117,3118,3127,3131,3133,3134,3135,3139,3142,3143,3147,3149,3151,3153,3155,3158,3161,3162,3166,3173,3183,3189,3190,3193,3194,3197,3198,3199,3202,3205,3207,3210,3214,3215,3218,3223,3226,3227,3230,3233,3235,3238,3239,3241,3242,3247,3254,3255,3261]
def weightspx5 : List ℕ := [3263,3265,3269,3270,3273,3274,3277,3279,3281,3287,3290,3291,3293,3295,3305,3306,3309,3314,3315,3317,3318,3326,3327,3334,3337,3338,3341,3349,3351,3353,3354,3365,3369,3377,3379,3383,3385,3386,3387,3390,3394,3397,3398,3401,3403,3409,3410,3415,3418,3419,3421,3427,3431,3437,3439,3442,3443,3446,3453,3455,3458,3459,3466,3473,3482,3486,3487,3489,3493,3494,3497,3498,3503,3505,3506,3513,3518,3521,3523,3534,3542,3543,3545,3551,3554,3561,3563,3566,3569,3574,3578,3579,3587,3589,3595,3599,3601,3602,3603,3611,127029]
def weightsp := weightspx0 ++ weightspx1 ++ weightspx2 ++ weightspx3 ++ weightspx4 ++ weightspx5
def weightsmx0 : List ℕ := [2,3,5,7,11,13,17,19,23,29,30,31,37,41,42,43,47,53,59,61,66,67,70,71,73,78,79,83,89,97,101,102,103,105,107,109,110,113,114,127,130,131,137,138,139,149,151,154,157,163,165,167,170,173,174,179,181,182,186,190,191,193,195,197,199,211,222,223,227,229,230,231,233,238,239,241,246,251,255,257,258,263,266,269,271,273,277,281,282,283,285,286,290,293,307,310,311,313,317,318,322,331,337,345,347,349,353,354,357,359,366,367,370,373,374,379,383,385,389,397,399,401,402,406,409,410,418,419,421,426,429,430,431,433,434,435,438,439,442,443,449,455,457,461,463,465,467,470,474,479,483,487,491,494,498,499,503,506,509,518,521,523,530,534,541,547,555,557,561,563,569,571,574,577,582,587,590,593,595,598,599,601,602,606,607,609,610,613,615,617,618,619,627,631,638,641,642,643,645,646]
def weightsmx1 : List ℕ := [647,651,653,654,658,659,661,663,665,670,673,677,678,682,683,691,701,705,709,710,715,719,727,730,733,739,741,742,743,751,754,757,759,761,762,769,773,777,782,786,787,790,795,797,805,806,809,811,814,821,822,823,826,827,829,830,834,839,853,854,857,859,861,863,874,877,881,883,885,887,890,894,897,902,903,906,907,911,915,919,929,935,937,938,941,942,946,947,953,957,962,967,969,970,971,977,978,983,986,987,991,994,997,1001,1002,1005,1009,1010,1013,1015,1019,1021,1022,1023,1030,1031,1033,1034,1038,1039,1045,1049,1051,1054,1061,1063,1065,1066,1069,1070,1074,1085,1086,1087,1090,1091,1093,1095,1097,1102,1103,1105,1106,1109,1113,1117,1118,1123,1129,1130,1131,1146,1151,1153,1158,1162,1163,1166,1171,1173,1178,1181,1182,1185,1187,1193,1194,1201,1209,1213,1217,1221,1222,1223,1229,1231,1235,1237,1239,1245,1246,1249,1258,1259,1265,1266,1270,1277,1279,1281,1283,1289,1291,1295,1297,1298,1301,1303,1307,1309]
def weightsmx2 : List ℕ := [1310,1311,1319,1321,1327,1334,1335,1338,1342,1353,1358,1361,1362,1367,1370,1373,1374,1378,1381,1390,1394,1398,1399,1406,1407,1409,1414,1419,1423,1426,1427,1429,1433,1434,1435,1439,1442,1443,1446,1447,1451,1453,1455,1459,1462,1463,1471,1474,1479,1481,1483,1487,1489,1490,1491,1493,1495,1498,1499,1505,1506,1510,1511,1515,1523,1526,1531,1533,1534,1542,1543,1545,1547,1549,1551,1553,1558,1559,1562,1567,1570,1571,1578,1579,1581,1582,1583,1586,1595,1597,1598,1599,1601,1605,1606,1607,1609,1613,1614,1615,1619,1621,1626,1627,1630,1634,1635,1637,1645,1653,1657,1659,1662,1663,1667,1669,1670,1677,1686,1693,1695,1697,1698,1699,1702,1705,1709,1721,1723,1729,1730,1733,1738,1741,1742,1743,1747,1749,1753,1758,1759,1767,1771,1777,1778,1783,1786,1787,1789,1790,1798,1801,1802,1810,1811,1823,1826,1831,1833,1834,1842,1846,1847,1855,1861,1866,1867,1869,1871,1873,1877,1878,1879,1885,1886,1887,1889,1898,1901,1902,1905,1907,1910,1913,1918,1930,1931,1933,1946,1947,1949,1951,1955,1958,1965,1970,1973,1978,1979,1986]
def weightsmx3 : List ℕ := [1987,1990,1993,1997,1999,2001,2003,2006,2011,2013,2014,2015,2017,2022,2027,2029,2035,2037,2039,2053,2054,2055,2063,2065,2067,2069,2074,2081,2082,2083,2085,2086,2087,2089,2091,2093,2094,2099,2109,2110,2111,2113,2114,2118,2121,2129,2131,2134,2135,2137,2139,2141,2143,2146,2153,2154,2158,2161,2162,2163,2179,2185,2193,2198,2202,2203,2207,2211,2213,2221,2222,2230,2233,2235,2237,2238,2239,2242,2243,2247,2251,2255,2261,2265,2266,2267,2269,2270,2273,2274,2278,2281,2282,2287,2289,2290,2293,2294,2297,2298,2301,2309,2310,2311,2314,2318,2330,2333,2334,2337,2338,2339,2341,2343,2345,2347,2351,2354,2355,2357,2365,2371,2373,2377,2378,2379,2381,2382,2383,2387,2389,2390,2393,2397,2398,2399,2405,2406,2409,2410,2411,2414,2417,2422,2423,2431,2437,2438,2441,2445,2447,2451,2454,2459,2465,2467,2473,2477,2482,2485,2486,2494,2503,2505,2506,2510,2514,2521,2522,2526,2531,2534,2539,2542,2543,2546,2549,2551,2553,2555,2557,2570,2579,2585,2586,2591,2593,2595,2598,2607,2609,2613,2617,2621,2626,2630,2633,2634,2635,2639]
def weightsmx4 : List ℕ := [2647,2657,2658,2659,2663,2665,2666,2667,2671,2674,2677,2678,2679,2683,2685,2686,2687,2689,2690,2693,2694,2697,2698,2699,2702,2703,2707,2710,2711,2713,2714,2715,2717,2719,2726,2729,2730,2731,2737,2739,2741,2742,2749,2751,2753,2755,2758,2765,2766,2767,2769,2770,2774,2777,2778,2782,2786,2789,2791,2794,2795,2797,2801,2802,2803,2806,2810,2819,2821,2822,2829,2830,2833,2834,2837,2843,2847,2849,2851,2857,2861,2865,2874,2877,2879,2882,2887,2895,2897,2903,2905,2909,2914,2915,2917,2919,2922,2927,2930,2937,2938,2939,2945,2946,2953,2954,2955,2957,2963,2967,2969,2971,2985,2994,2999,3001,3002,3009,3011,3014,3018,3019,3021,3023,3026,3034,3037,3041,3049,3054,3055,3058,3059,3061,3067,3070,3074,3079,3081,3082,3083,3089,3109,3110,3111,3115,3119,3121,3122,3126,3129,3130,3137,3138,3145,3154,3157,3163,3165,3167,3169,3170,3171,3178,3181,3182,3187,3191,3201,3203,3206,3209,3217,3219,3221,3229,3237,3243,3245,3246,3251,3253,3257,3259,3262,3266,3271,3278,3282,3286,3289,3297,3298,3299,3301,3302,3307,3310,3311,3313]
def weightsmx5 : List ℕ := [3319,3322,3323,3329,3331,3333,3335,3342,3343,3345,3346,3347,3355,3358,3359,3361,3363,3367,3370,3371,3373,3374,3378,3382,3389,3391,3395,3399,3405,3406,3407,3413,3414,3417,3422,3423,3426,3433,3434,3435,3441,3445,3449,3451,3454,3457,3461,3462,3463,3467,3469,3470,3471,3477,3478,3485,3490,3491,3495,3499,3502,3507,3511,3514,3515,3517,3522,3526,3527,3529,3530,3531,3533,3535,3538,3539,3541,3547,3553,3557,3558,3559,3562,3565,3567,3570,3571,3581,3583,3585,3586,3590,3593,3594,3597,3598,3605,3606,3607,3613,3614,3615,3617]
def weightsm := weightsmx0 ++ weightsmx1 ++ weightsmx2 ++ weightsmx3 ++ weightsmx4 ++ weightsmx5
def weights : PM := ⟨weightsp,weightsm⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma wOK : Valid weights := checkedW_sound weights (by decide +kernel)
def g00px0 : List ℕ := [3619,3621,3633,3634,3638,3691,3730,3731,3733,3858,3926,3934,3945,4091,4093,4094,4099,6311,6323,6366,6367,6369,6986,6987,7013,7021,10295,10311,10313,10331,10333,13180,13183,13185,13187,15928,32768,55933,55935,69502,69510,69513,72269,72277,72313,72314,72314,131072,131072,131072,131072,131072,131072,180511,180525,180557,180557,180563,180565,180569,180570,182970,182990,182999,262144,262144,262144,262145,262145,262145,262145,262145,262145,262145,262145,262145,262145,262145,262145,262145,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745]
def g00px1 : List ℕ := [6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745]
def g00px2 : List ℕ := [6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745]
def g00px3 : List ℕ := [6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745]
def g00px4 : List ℕ := [6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745]
def g00px5 : List ℕ := [6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745]
def g00p := g00px0 ++ g00px1 ++ g00px2 ++ g00px3 ++ g00px4 ++ g00px5
def g00mx0 : List ℕ := [15929,15931,15939,15941,15942,15943,15976,15977,18463,18465,18470,24152,24156,24161,72343,72345,72345,72349,72504,72505,72509,93293,93299,93324,183075,183094,189551,189563,189565,189569,189571]
def g00m := g00mx0
def g00 : PM := ⟨g00p,g00m⟩
def g01px0 : List ℕ := [4898,4903,4919,4921,14536,14539,14696,14697,14712,14713,14717,14723,14728,14729,19379,19387,19390,19391,19393,19395,19397,19410,19410,19411,19416,19417,43877,43888,43945,43961,92107,92111,166584,181844]
def g01p := g01px0
def g01mx0 : List ℕ := [3667,3669,4579,4602,4633,4713,4714,4758,4763,4765,4766,4771,4777,4778,4781,4843,4845,4846,4847,4849,4853,4857,4863,4885,8192,8192,8192,8192,8553,8557,8561,8572,11761,11763,14311,14373,14377,14382,14383,14394,14395,14513,14517,14527,14531,32291,32293,32295,32768,32768,32768,32768,32768,32768,65536,65536,65536,65536,73429,92101,92103,131072,131072,157029,166537,166539,166553,166556,166559,262145,262145,262145,262145,262145,262145,262145,262145,262145,262145,262145,262145,262145,262145,262145,262145,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745]
def g01mx1 : List ℕ := [6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745]
def g01mx2 : List ℕ := [6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745]
def g01mx3 : List ℕ := [6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745]
def g01mx4 : List ℕ := [6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745]
def g01mx5 : List ℕ := [6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745]
def g01m := g01mx0 ++ g01mx1 ++ g01mx2 ++ g01mx3 ++ g01mx4 ++ g01mx5
def g01 : PM := ⟨g01p,g01m⟩
def g20px0 : List ℕ := [3619,3621,3633,3634,3638,3691,3730,3731,3733,3857,3858,3926,3934,3945,4091,4093,4094,4099,4993,4994,5003,5019,5021,5023,5026,5037,5038,5039,5309,5745,5829,5846,5851,5862,5863,5867,5869,5870,5871,5883,5885,5889,5902,5903,6151,6153,6154,6235,6271,6278,6301,6302,6303,6305,6306,6307,6310,6311,6323,6366,6367,6369,6863,6874,6878,6977,6978,6985,6986,6987,7013,7021,7567,7573,7577,7579,7580,7583,7585,7588,7589,7591,7701,7703,7705,7707,7708,7885,7887,7953,7955,7964,8805,8807,8827,8839,8841,8868,9015,9052,9285,9293,9319,9321,9323,9341,9343,9443,9444,9455,9463,9465,9467,9479,9833,9835,9844,9845,9852,9859,9885,9887,9889,9931,9932,10295,10311,10313,10331,10333,11971,11972,11977,11980,11981,12161,12265,12267,12270,12281,12282,12292,12306,12426,12428,12457,12467,12468,12491,12497,12508,12539,12540,12541,12545,12553,12556,12577,12604,12612,12613,12617,12618,12619,12620,12645,12647,12649,13003,13009,13044,13055,13116,13127,13148,13151,13180,13183,13185,13187,13938,14751,14753,14759,14771,14773,14783,14824,14826,14827,14831,14833,14879,14886,14887,14897,14898,14929,14935,14947]
def g20px1 : List ℕ := [14949,14951,15198,15199,15227,15272,15281,15283,15287,15289,15365,15366,15368,15377,15378,15384,15385,15402,15414,15433,15439,15443,15457,15461,15462,15528,15535,15543,15544,15666,15667,15672,15695,15749,15755,15761,15762,15774,15809,15919,15921,15923,15928,17539,17599,17608,17609,17610,17615,18234,18239,18241,18275,18280,18287,18289,18290,18426,18427,18430,18440,18443,18456,18457,18459,18461,18462,19763,19768,19770,19777,20056,20075,20106,20107,20117,20118,20119,20120,20123,20129,20552,20565,23057,23059,23063,23067,23069,23070,23071,23075,23076,23081,23203,23210,23909,23910,23911,24083,24101,24103,24104,24109,24130,25802,25803,26053,26111,26113,26119,26120,26203,26273,26361,26362,26417,26429,26430,26431,26733,26737,27096,27107,27109,29225,29231,29233,29429,29437,29445,29488,29493,29505,30871,30876,30879,30881,31075,31079,31081,31088,31253,31255,31257,31259,31260,31391,31393,31545,31547,31548,31550,32768,32768,32768,32768,34762,34763,34775,34897,34903,34905,34937,34938,34939,34963,39830,39831,39841,39857,39870,42409,42416,42448,42451,42460,42461,42462,42463,42465,42467,44658,44659,44707,44715,47809,47810,47820,47821,47920,49757,53093,53095,53130,53161,53163,53173,53284,55215,55219]
def g20px2 : List ℕ := [55220,55230,55344,55351,55374,55386,55814,55817,55818,55819,55823,55824,55854,55903,55933,55935,58245,58248,58260,58261,59671,63105,63135,63667,63671,63672,63675,63697,63712,63719,63810,63810,63812,65536,65536,65536,65536,65536,65536,65536,65963,69499,69502,69510,69513,72269,72277,72313,72314,72314,77723,77724,77787,87594,87633,87641,87643,87691,87701,87703,87703,92832,92834,92867,92874,93251,93253,93257,93262,93263,93264,100529,100530,100537,100549,102451,102453,102543,102547,102550,102551,102555,102559,102560,106801,106877,106894,106896,106907,107119,108297,111815,113820,113828,113848,123091,123121,123144,126236,129122,132763,143833,143836,146454,147557,147559,147690,149161,149424,149441,151681,151683,151693,167627,167629,167633,167637,167650,167650,180420,180455,180482,180488,180503,180504,180511,180525,180557,180557,180563,180565,180569,180570,182970,182990,182999,204631,204631,204638,204641,208502,208505,208511,208513,208520,208530,214790,214853,227593,227600,227603,227611,227627,227629,237291,246941,246950,246961,246962,248867,248869,248870,248903,252472,256181,256189,256190,256199,262144,262144,262144,262144,262144,262144,262144,262144,262144,262144,262145,262145,262145,262145,262145,262145,262145,262145,262145,262145,262145,262145,262145,262145,262145,262145,262145,262145,262145,262145,6815745,6815745]
def g20px3 : List ℕ := [6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745]
def g20px4 : List ℕ := [6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745]
def g20px5 : List ℕ := [6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745]
def g20px6 : List ℕ := [6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745]
def g20px7 : List ℕ := [6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745]
def g20px8 : List ℕ := [6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745]
def g20p := g20px0 ++ g20px1 ++ g20px2 ++ g20px3 ++ g20px4 ++ g20px5 ++ g20px6 ++ g20px7 ++ g20px8
def g20mx0 : List ℕ := [3734,4103,4262,4265,4267,4278,4279,4281,4303,4466,4467,4469,4529,4674,4677,4681,4685,4686,4699,4735,4739,4741,4746,4747,4757,5062,5311,5313,5314,5315,5317,5326,5327,5339,5353,5905,5909,5910,5911,5914,6401,6587,6593,6594,6611,6613,7030,7031,7033,7051,7061,7062,7063,7066,7070,7091,7093,7094,7111,7113,7130,7131,7133,7134,7141,7142,7143,7145,7147,7161,7165,7223,7230,7231,7233,7261,7967,7969,7971,7977,7981,7985,7988,7989,7995,7996,7997,8021,8023,8044,8045,8047,8049,8051,8060,8247,8324,8331,8332,10345,10361,10363,10371,10379,10380,10401,10403,10405,10532,10533,10537,10636,10641,10645,10659,10668,10669,10671,10677,10679,10695,10713,10740,10741,10747,10748,10805,10807,10811,10812,10916,10917,10951,11179,11180,11183,11188,11201,11202,11203,11204,11207,11209,11331,11507,13188,13195,13196,13199,13271,13273,13315,13316,13324,13369,13372,13379,13383,13422,13423,13427,13434,13435,13436,13939,13940,13941,13951,14015,14021,14022,14023,14058,14093,14095,14099,14101,14103,14105,14108,14111,14113,14116,14119,14123,14124,14129,14183,14185,14188,14209,14211,14212,14215,14226,14227,14233,14236,14255,14257]
def g20mx1 : List ℕ := [14260,14261,14262,14267,14268,14269,14273,15929,15931,15939,15941,15942,15943,15976,15977,15978,15989,15992,16002,16008,16009,16074,16079,16098,16099,16265,16277,16278,16279,16280,16283,16290,16291,16422,16494,16589,16590,16591,16595,18463,18465,18470,18619,18621,18647,18653,18654,18664,18689,18707,18709,18710,18726,18727,18728,18735,18737,18744,18760,18763,18799,18808,18811,18827,20569,20573,20595,20597,20603,21233,21234,21239,21241,21281,21285,21331,21336,21337,21342,24152,24156,24161,24163,24170,24173,24183,24191,24193,24253,24257,24259,24263,24271,24283,24285,24287,24291,24293,24296,24313,24397,24399,24553,24555,27110,27111,27119,27128,27130,27131,27132,27149,27157,27160,27970,29507,29539,29675,29676,29677,29797,29799,29805,29806,29883,29890,29893,29895,29899,29903,31568,31589,31596,31613,31620,31630,31650,31651,31731,31733,31738,31743,31861,31867,31908,34965,35173,35231,37936,37937,37954,39911,39943,40041,40245,40259,40260,40278,42475,42518,42733,42799,42801,42803,42804,42811,44717,44719,45019,45020,45025,45029,45037,45199,49798,49813,49859,53293,53295,53295,53296,53300,53303,53304,53305,53311,53328,53329,53334,53339,53340,55939,55961,55962,55963,55965,55969,55972,55973,55975]
def g20mx2 : List ℕ := [55998,56010,56011,56020,56023,59675,59749,59763,59780,60799,63843,63846,63866,63868,63870,63871,63881,72343,72345,72345,72349,72504,72505,72509,72510,72511,72514,72517,77789,77803,77873,77879,77947,77953,77960,81060,81102,82931,87705,87707,87817,87818,87821,88091,88094,93293,93299,93324,93324,93330,95805,95827,95829,95831,95844,96023,96073,96075,96090,96119,96124,102561,102631,102645,102648,102685,102687,102688,102689,102690,102703,102709,102714,113855,113857,113861,113867,116939,116940,116971,132767,132769,132776,132779,135470,151713,151714,155898,158081,158255,167653,167657,167669,167693,167716,167721,183075,183094,189551,189563,189565,189569,189571,189647,189680,189715,189718,189719,189769,189777,189779,189780,189781,189782,189787,189788,189789,189802,189803,217501,217505,227631,227633,227760,227761,227762,227766,227766,227767,237298,237299,237334,237336,237349,237355,237384,237387,237388,237389,256200,256202,256203,256229,256230,256231,256237,256240,260015,260033]
def g20m := g20mx0 ++ g20mx1 ++ g20mx2
def g20 : PM := ⟨g20p,g20m⟩
def g21px0 : List ℕ := [3670,3671,3673,3759,3818,3911,3913,3999,4010,4011,4047,4898,4903,4919,4921,4922,4937,4942,4943,4947,4957,4958,4965,4966,4973,4982,4990,4991,5011,5014,5379,5646,5647,5649,5651,5678,5681,5682,5779,5781,5795,5811,5821,6053,6054,6055,6061,6062,6089,6197,6198,6199,6202,6203,6211,6262,6263,6265,6269,6285,6546,6547,6673,7457,7485,7521,7523,7527,7532,7535,7537,7545,7557,7559,7564,7565,7667,7673,7681,7683,7684,7685,8580,8588,8668,8669,8671,8677,8679,8684,8687,8692,8693,8695,8719,8723,8729,8753,8779,8783,9127,9132,9185,9255,9268,9273,9276,9277,9391,9676,9677,9695,9708,9715,9781,9785,9789,9805,9811,9815,11764,11777,11795,11801,11802,11803,11804,11886,12095,12097,12105,12107,12108,12239,12251,12252,12253,12257,12259,12372,12373,12379,12391,12395,12409,12411,12412,12451,12452,12462,12465,12467,12524,12527,12535,12537,12539,12540,12565,12569,12572,12889,12892,12899,12901,12905,12919,12932,14536,14539,14696,14697,14712,14713,14717,14723,14728,14729,14730,14735,14737,14744,14747,14751,14766,14807,14813,14819,14821,15053,15057,15061,15064,15065,15073,15128,15137,15144,15145,15160]
def g21px1 : List ℕ := [15169,15259,15263,15265,15269,15270,15271,15349,15354,15355,15359,15361,15365,15366,15373,15377,15383,15399,15401,15426,15432,15451,15615,15617,15618,15629,16878,16879,17317,17327,17329,17341,17347,17351,17383,17384,17387,17389,17416,17917,17919,17921,17922,17923,17927,19379,19387,19390,19391,19393,19395,19397,19410,19410,19411,19416,19417,19427,19429,19430,19431,19432,19681,19686,19687,19688,19690,19695,19697,19699,19701,19703,19704,22440,22561,22563,22613,22616,23528,23530,23531,25576,25577,25579,25583,25589,25592,25665,25730,25740,25759,25867,25880,25990,25997,25998,26083,26103,26104,28537,28541,28543,28549,28550,28552,28557,28573,28589,28590,29007,29017,29021,30069,30630,30643,30703,30704,30705,30707,30727,30756,30763,30765,30770,30803,30814,30839,30849,30930,31010,31010,31013,32297,32298,32299,32301,32303,32321,32323,32341,32350,32351,32355,32357,32359,32361,32371,32491,36420,36420,36451,36467,36468,36469,36470,36523,36527,36528,36540,36558,38593,38608,38629,38639,38646,38693,38699,38703,40812,40819,40823,40825,40894,40915,41006,41011,41017,41019,41020,41021,41022,41023,41123,41124,43877,43888,43945,43961,43969,43979,43987,43989,44086,44087,44088,44089,44091,44101,44110,46049]
def g21px2 : List ℕ := [46051,46056,46073,46074,48370,48405,48405,48409,48461,48730,51119,51127,51131,51133,51135,51135,51180,51193,51194,51197,51199,51340,51341,51402,51405,54287,54306,54416,54419,54420,54437,54460,54483,54483,56472,56473,56474,56477,56681,56682,56687,56693,58884,58907,58909,61291,61331,62458,62458,62459,62467,62472,62491,62497,64540,64545,64779,64779,64780,64781,64876,64877,64911,65098,65099,65141,65147,65163,65167,73476,73483,73502,73521,73547,73549,73556,73560,77160,77190,77213,77214,78690,78696,87009,87030,87103,87115,92107,92111,92112,92143,92177,92179,92189,92190,92190,92191,94282,94327,94331,94332,94341,95257,95260,96737,96747,96756,103385,103387,103389,107670,107687,107692,107693,107695,107695,107706,107965,107965,107967,107970,107971,107973,107981,112901,112902,112905,112917,112919,112920,112930,112944,112955,112955,112996,112997,117650,117656,117671,117675,117684,117762,121280,121283,134591,134592,134600,148135,148367,148368,148370,148379,148393,157036,157046,157049,157150,157150,157157,157176,157207,157209,157217,157251,157251,166584,166590,166595,166595,166597,166601,166603,166609,166611,166643,166657,166679,166680,166703,166704,166719,166739,181844,181913,181919,181926,181927,181929,181930,181951,184149,184153,184157,190520,190523,190528,190529,190530,190573,190577]
def g21px3 : List ℕ := [190607,190610,222836,222836,222852,222882,222913,222915,232791,238150,253423,253425,253427,253428,253481,253487,253487,253487,254646,254659,254660,254663,257853,257857]
def g21p := g21px0 ++ g21px1 ++ g21px2 ++ g21px3
def g21mx0 : List ℕ := [3667,3669,4096,4096,4096,4096,4197,4198,4322,4429,4487,4502,4538,4579,4602,4633,4713,4714,4758,4763,4765,4766,4771,4777,4778,4781,4843,4845,4846,4847,4849,4853,4857,4863,4885,5269,5270,5357,5358,5359,5361,5367,5371,5374,5377,5378,5609,5613,5617,5619,5638,6051,6518,6545,7118,7135,7142,7143,7145,7147,7149,7157,7166,7167,7169,7170,7171,7235,7271,7273,7279,7295,7324,7327,7409,7423,7427,7444,7445,7447,8005,8035,8049,8051,8052,8061,8063,8065,8067,8068,8079,8141,8143,8149,8151,8153,8157,8159,8372,8373,8403,8409,8411,8417,8511,8551,8553,8557,8561,8572,10588,10684,10685,10716,10717,10721,10749,10751,10757,10779,10813,10815,10817,10819,10823,10828,10851,10852,11015,11017,11020,11021,11209,11212,11215,11219,11233,11237,11238,11348,11389,11406,11668,11669,11673,11676,11708,11709,11761,11763,13435,13436,13437,13439,13445,13455,13459,13507,13565,13566,13585,13590,13596,13603,13609,13645,13663,13667,13668,14116,14117,14123,14124,14129,14130,14131,14132,14139,14140,14141,14142,14219,14227,14228,14236,14237,14238,14239,14261,14262,14263,14268,14269,14273,14274,14285,14286,14299,14311,14373]
def g21mx1 : List ℕ := [14377,14382,14383,14394,14395,14513,14517,14527,14531,16105,16109,16110,16122,16123,16182,16291,16295,16296,16297,16299,16309,16312,16313,16314,16507,16536,16537,16667,16669,16727,16728,16734,16735,16739,16751,16753,16757,16781,16782,16783,16793,16795,16799,16801,16803,16805,16806,16865,16873,16877,18881,18885,18891,18893,19016,19017,19019,19021,19025,19026,19027,19048,19049,19050,19127,19155,19179,19193,19254,19288,19336,19337,19351,19361,19367,19369,21427,21429,21430,21431,21432,21443,21447,21457,21461,21464,21479,21480,21486,24471,24472,24667,24669,24670,24675,25570,25572,25573,25575,27204,27207,27229,27319,27323,27325,27343,27345,27372,27373,27384,27390,27719,27721,27725,27732,28536,29993,29995,29999,30001,30002,30007,30009,30010,30025,30041,30043,30045,30064,30065,30067,31935,31937,31943,31949,31951,31952,31980,31984,31987,32017,32018,32025,32046,32047,32048,32201,32210,32225,32247,32290,32291,32293,32295,32768,32768,32768,32768,32768,32768,32768,32768,32768,32768,34229,34230,34230,34247,34249,35830,36413,36419,38430,38441,38443,38519,38529,38531,38551,38575,38576,38587,40670,40673,40675,40681,40727,40741,40755,40757,40785,40797,40811,43260,43297,43362,43363,43365,43367,43369]
def g21mx2 : List ℕ := [43376,43380,43469,43472,43752,43843,43847,43849,43860,43861,43871,43873,46037,46043,46046,46046,48325,48329,48330,48331,48335,48336,48368,50719,50731,50733,50736,50737,50739,50749,50761,50927,51101,53564,53565,53579,53580,53744,53745,53749,53753,53755,54259,54260,54262,54264,56323,56329,56351,56429,56466,56471,58649,58650,58651,58656,58859,58863,58871,58877,58878,58879,61279,64380,64392,64394,64397,64407,64409,64415,64416,64417,64420,64428,64429,64519,64523,64531,65536,65536,65536,65536,65536,65536,65536,65536,65536,70820,73301,73321,73349,73350,73359,73385,73389,73391,73393,73429,83977,84023,84025,84028,84030,84042,84043,86967,91862,91865,91908,91913,91916,91917,91937,92074,92092,92092,92101,92103,101045,101047,101049,103373,103375,103377,103381,107551,107552,107560,107588,107590,107594,107597,107627,107629,107633,107664,107667,107668,107669,112567,112735,112746,112750,112751,112753,112770,112871,112873,112875,112883,112891,117349,117350,117480,117481,117493,117647,117648,127201,134579,134580,134589,134589,145340,145367,145375,145380,145405,148057,148115,148117,148118,148129,148133,148134,156998,157001,157003,157006,157009,157010,157012,157014,157015,157029,166264,166265,166266,166269,166279,166281,166293,166397,166512,166513,166530,166531,166537,166539,166553]
def g21mx3 : List ℕ := [166556,166559,175590,175591,175751,175752,179490,179492,181564,181566,181568,181569,181579,181583,181585,181589,181591,181840,199307,205378,205380,205380,205411,209352,216443,216450,216457,216480,222835,232787,247682,247684,251030,253315,253320,253330,253331,253339,253345,253411,262144,262144,262144,262144,262144,262144,262145,262145,262145,262145,262145,262145,262145,262145,262145,262145,262145,262145,262145,262145,262145,262145,262145,262145,262145,262145,262145,262145,262145,262145,262145,262145,262145,262145,262145,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745]
def g21mx4 : List ℕ := [6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745]
def g21mx5 : List ℕ := [6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745]
def g21mx6 : List ℕ := [6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745]
def g21mx7 : List ℕ := [6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745]
def g21mx8 : List ℕ := [6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745]
def g21m := g21mx0 ++ g21mx1 ++ g21mx2 ++ g21mx3 ++ g21mx4 ++ g21mx5 ++ g21mx6 ++ g21mx7 ++ g21mx8
def g21 : PM := ⟨g21p,g21m⟩
def g40px0 : List ℕ := [3619,3621,3633,3634,3638,3659,3677,3678,3686,3691,3727,3729,3730,3731,3733,3766,3767,3769,3794,3821,3823,3853,3854,3855,3857,3858,3878,3881,3882,3890,3914,3917,3918,3919,3923,3926,3934,3945,3970,4011,4013,4015,4017,4019,4021,4051,4053,4082,4090,4091,4093,4094,4099,4155,4157,4159,4161,4210,4211,4217,4241,4245,4246,4254,4255,4261,4346,4349,4357,4366,4403,4457,4458,4463,4465,4507,4519,4521,4526,4567,4643,4651,4654,4657,4658,4673,4733,4801,4809,4817,4906,4910,4922,4926,4933,4943,4945,4951,4953,4962,4966,4967,4969,4978,4991,4993,4994,5003,5019,5021,5023,5026,5037,5038,5039,5147,5153,5154,5237,5286,5291,5298,5303,5307,5309,5397,5410,5419,5421,5451,5453,5521,5522,5523,5527,5529,5573,5574,5653,5654,5662,5683,5685,5690,5691,5693,5719,5743,5745,5802,5826,5827,5829,5846,5851,5862,5863,5867,5869,5870,5871,5883,5885,5889,5902,5903,5957,6062,6063,6070,6091,6094,6095,6097,6101,6142,6143,6149,6151,6153,6154,6202,6203,6205,6206,6214,6215,6217,6235,6266,6270,6271,6278,6301,6302,6303,6305,6306,6307,6310]
def g40px1 : List ℕ := [6311,6323,6359,6361,6366,6367,6369,6478,6479,6481,6482,6530,6531,6565,6567,6569,6571,6573,6574,6577,6582,6586,6661,6693,6702,6703,6706,6781,6794,6833,6842,6855,6857,6863,6874,6878,6918,6919,6961,6963,6965,6967,6969,6977,6978,6985,6986,6987,7013,7021,7193,7213,7348,7349,7351,7372,7489,7491,7529,7535,7537,7539,7547,7553,7561,7565,7567,7573,7577,7579,7580,7583,7585,7588,7589,7591,7683,7684,7685,7687,7689,7691,7692,7701,7703,7705,7707,7708,7759,7761,7843,7844,7845,7847,7877,7879,7881,7883,7885,7887,7931,7932,7933,7937,7951,7953,7955,7964,8089,8093,8103,8115,8171,8179,8180,8237,8239,8241,8243,8245,8313,8319,8439,8447,8449,8539,8599,8601,8636,8681,8687,8689,8693,8695,8697,8699,8701,8708,8732,8733,8763,8764,8789,8805,8807,8827,8839,8841,8868,8971,9001,9013,9015,9052,9141,9215,9220,9221,9228,9277,9281,9283,9284,9285,9293,9319,9321,9323,9341,9343,9417,9419,9433,9437,9439,9443,9444,9455,9463,9465,9467,9479,9631,9635,9716,9717,9719,9721,9723,9740,9741,9743,9812,9817,9820,9821,9823,9831,9833,9835]
def g40px2 : List ℕ := [9844,9845,9852,9859,9885,9887,9889,9931,9932,10069,10105,10153,10155,10165,10255,10257,10259,10268,10271,10273,10276,10284,10289,10293,10295,10311,10313,10331,10333,10509,10515,10516,10613,10615,10621,10635,10804,10891,10892,10915,11059,11095,11161,11261,11455,11457,11476,11501,11503,11635,11802,11803,11804,11807,11814,11815,11817,11833,11835,11836,11837,11933,11953,11971,11972,11977,11980,11981,12041,12043,12052,12119,12121,12124,12126,12161,12260,12263,12265,12267,12270,12281,12282,12292,12306,12401,12412,12413,12426,12428,12457,12467,12468,12491,12497,12508,12539,12540,12541,12545,12553,12556,12577,12604,12612,12613,12617,12618,12619,12620,12645,12647,12649,12721,12735,12739,12743,12763,12908,12911,12941,12942,12971,13002,13003,13009,13044,13055,13109,13116,13127,13148,13151,13180,13183,13185,13187,13268,13684,13697,13698,13699,13711,13715,13717,13721,13724,13727,13729,13763,13842,13902,13903,13907,13933,13937,13938,14178,14329,14348,14427,14447,14449,14552,14555,14557,14561,14562,14563,14633,14669,14717,14718,14728,14729,14730,14731,14737,14741,14747,14751,14753,14759,14771,14773,14783,14824,14826,14827,14831,14833,14879,14886,14887,14897,14898,14929,14935,14947,14949]
def g40px3 : List ℕ := [14951,15064,15065,15067,15077,15078,15091,15145,15149,15161,15173,15176,15183,15198,15199,15227,15272,15281,15283,15287,15289,15365,15366,15368,15377,15378,15384,15385,15402,15414,15433,15439,15443,15457,15461,15462,15527,15528,15535,15543,15544,15635,15649,15651,15665,15666,15667,15672,15695,15743,15745,15749,15755,15761,15762,15774,15809,15881,15889,15919,15921,15923,15928,16193,16231,16264,16349,16363,16371,16421,16585,16587,16937,16938,16952,17034,17046,17047,17055,17189,17192,17195,17207,17209,17215,17353,17359,17368,17389,17393,17394,17423,17437,17449,17451,17467,17471,17478,17479,17485,17487,17489,17501,17509,17512,17539,17599,17608,17609,17610,17615,17946,17960,17963,17970,17971,17987,17989,18059,18061,18078,18191,18193,18217,18221,18233,18234,18239,18241,18275,18280,18287,18289,18290,18401,18405,18426,18427,18430,18440,18443,18456,18457,18459,18461,18462,18606,19410,19411,19416,19417,19421,19429,19430,19431,19432,19433,19434,19446,19447,19469,19477,19480,19482,19483,19485,19597,19703,19704,19709,19719,19722,19725,19727,19759,19763,19768,19770,19777,19981,19995,19997,20050,20051,20056,20075,20106,20107,20117,20118,20119,20120,20123,20129,20360,20369,20389,20509,20510,20511]
def g40px4 : List ℕ := [20521,20552,20565,20754,20759,20909,20951,20959,20961,20963,21023,21030,21031,21032,21192,21193,21197,21203,21208,21229,21230,21231,21570,21571,21606,21607,21608,21613,21615,21617,21618,21793,21804,21828,21861,21863,21864,22044,22056,22057,22068,22079,22092,22093,22095,22116,22157,22159,22283,22284,22291,22619,22630,22631,22639,22643,22649,22721,22728,22729,22741,22764,22769,23049,23050,23051,23052,23053,23055,23057,23059,23063,23067,23069,23070,23071,23075,23076,23081,23203,23210,23316,23603,23604,23607,23608,23609,23610,23621,23623,23628,23629,23630,23633,23639,23671,23672,23690,23693,23820,23821,23835,23865,23877,23879,23887,23896,23903,23909,23910,23911,24071,24077,24083,24101,24103,24104,24109,24130,24533,24547,24550,24551,24849,24852,24859,24977,24979,24983,24989,25150,25176,25185,25192,25193,25207,25208,25261,25263,25466,25469,25471,25603,25605,25606,25619,25746,25747,25767,25774,25789,25795,25799,25801,25802,25803,25919,25925,25929,26041,26050,26053,26111,26113,26119,26120,26203,26273,26361,26362,26417,26429,26430,26431,26717,26724,26728,26729,26731,26733,26737,26953,26955,26959,27006,27047,27067,27077,27084,27096,27107,27109,27281,27283,27285,27431,27435,27437,27693,27697]
def g40px5 : List ℕ := [27790,27791,27793,27795,27799,27804,27809,27828,27852,27855,27876,27941,27943,27944,27947,27948,28447,28449,28450,28579,28591,28595,28619,28621,28623,28627,28630,28631,28632,28633,28635,28661,28663,28690,28697,28714,29127,29129,29130,29131,29137,29147,29148,29209,29210,29211,29225,29231,29233,29363,29411,29421,29423,29424,29425,29429,29437,29445,29488,29493,29505,29650,29666,29669,29789,29796,30139,30141,30177,30181,30187,30204,30315,30319,30320,30323,30495,30497,30708,30710,30713,30736,30765,30771,30773,30786,30821,30850,30851,30852,30853,30864,30869,30871,30876,30879,30881,31030,31033,31070,31075,31079,31081,31088,31183,31253,31255,31257,31259,31260,31391,31393,31525,31527,31531,31535,31537,31541,31542,31543,31545,31547,31548,31550,31859,32336,32351,32353,32357,32359,32361,32363,32377,32381,32383,32385,32412,32413,32503,32505,32507,32509,32611,32623,32653,32655,32655,32656,32797,32801,32813,32835,32839,32843,32944,33530,33533,33617,33619,33629,33871,33872,34362,34365,34367,34369,34370,34370,34371,34503,34519,34523,34544,34591,34594,34607,34703,34706,34730,34736,34739,34755,34757,34762,34763,34775,34897,34903,34905,34937,34938,34939,34963,35159,35167,35172,35450,35451,35994,35999]
def g40px6 : List ℕ := [36007,36010,36011,36025,36030,36037,36048,36049,36099,36112,36113,36528,36529,36541,36551,36560,36564,36569,36571,36599,36610,36781,36791,36793,36795,36809,36810,36846,36847,36859,36860,36877,36880,36907,36913,36915,36917,36918,36919,36923,36924,36925,36929,36931,37273,37278,37369,37379,37668,37699,37861,37871,37881,37897,38707,38713,38715,38724,38737,38753,38832,38833,38861,38862,38868,38909,38921,38923,38928,39184,39186,39235,39239,39241,39367,39371,39372,39373,39376,39382,39383,39405,39409,39410,39457,39827,39830,39831,39841,39857,39870,40215,40240,40241,40535,40549,40854,40961,40963,41022,41023,41025,41028,41039,41041,41047,41051,41052,41177,41179,41180,41181,41183,41189,41195,41232,41233,41243,41244,41249,41257,41258,41283,41286,41287,41526,41648,41651,41916,41968,41969,41975,42032,42070,42071,42073,42101,42107,42406,42407,42409,42416,42448,42451,42460,42461,42462,42463,42465,42467,42732,43649,43651,43656,43661,43995,43995,43997,44027,44029,44041,44111,44112,44115,44121,44123,44129,44131,44135,44136,44137,44159,44161,44165,44171,44183,44184,44187,44189,44190,44205,44207,44213,44225,44254,44257,44267,44269,44281,44562,44563,44580,44583,44591,44592,44651,44655,44658,44659,44707]
def g40px7 : List ℕ := [44715,44980,44990,45013,45700,45707,46101,46102,46103,46104,46155,46327,46573,46574,46576,46589,46591,46601,46602,46619,46631,46632,46633,46774,47287,47294,47297,47306,47311,47329,47346,47363,47389,47390,47441,47640,47642,47726,47728,47763,47777,47779,47795,47797,47807,47809,47810,47820,47821,47920,48481,48491,48496,48497,48503,48504,48540,48541,48755,48757,48761,48763,48773,48774,48781,48783,49035,49037,49038,49039,49040,49042,49043,49059,49060,49177,49179,49199,49201,49224,49225,49663,49698,49711,49712,49714,49741,49755,49757,50129,50130,50131,50154,50160,50417,50442,50466,50893,50971,51047,51048,51219,51220,51221,51229,51239,51419,51420,51421,51429,51431,51439,51440,51479,51480,51481,51545,51555,51558,51568,51585,51606,51607,51610,51613,51647,52579,52580,52583,52584,52697,52724,52747,52751,52973,52975,53077,53089,53093,53095,53130,53161,53163,53173,53284,53658,53899,53907,53909,53910,53911,53917,53927,54015,54015,54448,54449,54497,54499,54503,54504,54544,54547,54582,54583,54630,54631,54635,54640,54660,54717,54721,54725,54727,54919,55209,55209,55213,55215,55219,55220,55230,55344,55351,55374,55386,55639,55661,55663,55673,55674,55675,55681,55697,55700,55710,55711,55713,55813,55814]
def g40px8 : List ℕ := [55817,55818,55819,55823,55824,55854,55903,55933,55935,56503,56540,56543,56620,56720,56721,56730,56731,56782,56783,56790,56791,56821,56823,56898,56914,56921,56923,56924,57195,57251,57255,57260,57269,57270,57271,57275,57285,57287,57294,57709,57715,57719,57793,57794,58179,58194,58199,58201,58208,58211,58225,58230,58230,58231,58233,58245,58248,58260,58261,59010,59011,59015,59021,59022,59023,59059,59059,59064,59069,59075,59077,59083,59085,59149,59169,59179,59180,59183,59185,59239,59281,59369,59510,59513,59567,59671,60169,60170,60172,60354,60357,60360,60367,60645,60647,60649,60676,60698,60700,60704,60705,60727,60733,60737,60743,60757,60761,60786,60791,60792,60793,60795,61409,61410,61417,61420,61470,61471,61472,61487,61511,61512,61525,61530,61540,61541,61542,61543,61545,61547,61559,61561,61728,61729,62139,62139,62140,62141,62143,62194,62540,62651,62653,62659,62660,62662,62667,62975,62989,63079,63085,63090,63096,63097,63100,63103,63105,63135,63427,63427,63443,63463,63470,63473,63609,63609,63611,63665,63665,63667,63671,63672,63675,63697,63712,63719,63810,63810,63812,64601,64602,64609,64621,64679,64702,64702,64710,64714,64717,64922,64922,64923,64997,64998,65003,65011,65195,65195,65247,65406]
def g40px9 : List ℕ := [65407,65413,65455,65521,65537,65539,65540,65580,65581,65582,65583,65587,65599,65620,65632,65633,65651,65719,65729,65730,65731,65929,65951,65962,65963,67493,67499,67512,67527,67545,67547,67567,67577,67579,67580,68213,68220,68222,68266,68749,68768,68771,68783,68794,68799,68813,68817,68909,68917,68927,69163,69165,69197,69198,69201,69203,69207,69210,69240,69468,69472,69473,69475,69483,69493,69497,69499,69502,69510,69513,70452,70501,70507,70981,70983,70991,70994,70997,70999,71021,71445,71453,71463,71473,71483,71850,71879,71880,71881,71900,72019,72020,72047,72053,72060,72063,72065,72073,72077,72091,72096,72098,72103,72182,72221,72223,72224,72227,72229,72251,72253,72254,72269,72277,72313,72314,72314,73597,73606,73606,73607,73610,73612,73613,73645,73651,73681,73682,73709,73720,73721,73722,73758,73760,73766,73883,74232,74336,74338,74357,74359,74366,74377,74381,74383,74445,74451,74471,74472,74475,74525,74527,74528,74531,74575,74594,74597,74600,75394,75407,75431,75432,75621,75621,75629,75725,75740,75743,75746,75780,75781,75786,75787,75789,75825,76831,76835,76837,76840,76847,76849,76857,77367,77369,77419,77525,77527,77531,77560,77573,77591,77592,77617,77621,77622,77647,77649,77649,77652,77662]
def g40px10 : List ℕ := [77665,77691,77711,77713,77715,77717,77719,77720,77723,77724,77787,78803,78804,78806,78809,78810,78823,78913,78914,78914,79090,79287,79290,79425,79427,79443,80449,80780,80782,80783,80789,80803,80811,80825,80826,80833,80849,80863,80865,81048,81049,81055,81056,82021,82030,82031,82039,82040,82042,82042,82044,82050,82051,82056,82272,82279,82797,82799,82852,82914,82915,82917,82920,82929,83447,83459,83468,83470,83471,83565,83590,83591,83639,84513,84513,84524,84756,84767,84768,84778,84788,84798,84925,85213,85238,85259,85260,85371,85371,86432,86457,86478,87223,87255,87255,87257,87262,87281,87299,87317,87325,87427,87435,87509,87523,87525,87538,87539,87541,87549,87555,87556,87557,87559,87560,87590,87594,87633,87641,87643,87691,87701,87703,87703,89119,89120,89123,89124,89136,89137,89145,89231,89235,89243,89243,89244,89318,89849,89850,89980,89983,90001,90013,90015,90016,90017,90019,90020,90022,90022,90023,90025,90298,90298,90313,91195,91195,91205,91373,91375,91381,91385,91387,91388,91463,92205,92219,92221,92227,92230,92269,92297,92311,92313,92320,92323,92345,92347,92358,92557,92576,92582,92586,92637,92638,92639,92650,92652,92655,92657,92659,92667,92667,92669,92681,92683,92829,92831,92832,92834]
def g40px11 : List ℕ := [92867,92874,93239,93241,93251,93253,93257,93262,93263,93264,94545,94547,94556,94556,94559,94563,94572,94573,94575,94582,94583,94588,94590,94597,94693,94727,95287,95419,95420,95443,95471,95485,95490,95494,95497,95542,95549,95557,95569,95570,95571,95581,95584,95646,95717,95718,95723,95788,95788,95789,95790,95791,97008,97055,97073,97083,97173,97177,97549,97561,97565,97651,98011,98016,98017,98021,98467,98475,98899,98914,98945,98947,98956,98963,99268,99833,100363,100419,100452,100521,100523,100529,100529,100530,100537,100549,101209,101916,101917,101921,101934,101935,102083,102149,102235,102238,102241,102251,102253,102255,102276,102438,102442,102442,102451,102453,102543,102547,102550,102551,102555,102559,102560,103110,103116,103583,103591,103619,103687,104113,104115,104118,104119,104120,104123,104208,104210,104750,104759,104761,104790,104805,105495,105501,105501,105502,105502,105503,105545,105546,105660,106279,106326,106329,106331,106357,106359,106363,106367,106373,106375,106379,106760,106787,106788,106799,106801,106877,106894,106896,106907,107119,107898,108011,108013,108015,108024,108031,108031,108040,108041,108079,108089,108090,108108,108109,108110,108141,108185,108191,108193,108200,108203,108205,108205,108238,108271,108273,108273,108289,108293,108295,108297,109135,109135,109139,109140,109141,109155,109159]
def g40px12 : List ℕ := [109917,109919,109937,110597,110623,110629,110639,110640,110641,110647,110649,110751,110751,110754,111540,111555,111639,111642,111644,111659,111758,111762,111767,111776,111777,111779,111781,111791,111792,111795,111799,111815,111815,112259,112280,113035,113036,113039,113091,113091,113093,113113,113118,113124,113126,113130,113131,113147,113148,113149,113150,113153,113155,113157,113169,113171,113173,113175,113176,113177,113183,113206,113212,113213,113594,113645,113645,113779,113781,113781,113783,113815,113815,113820,113828,113848,114835,114848,115284,115301,115303,115304,115331,115335,115337,115343,115345,115345,115380,115414,115785,115786,115787,115805,115807,115811,115831,115837,115843,115849,115850,115851,115855,115855,115859,115933,116113,116520,116531,116535,116539,116544,116545,116545,116556,116935,116935,117787,117798,117809,117810,117811,117833,117838,117839,117840,117841,118066,118085,118085,118128,118131,118169,118171,118297,118371,118373,118465,118473,118473,118476,118895,118898,118901,118903,118907,119737,119738,119738,119757,119759,119760,119783,119797,119800,119812,119813,119814,119831,119833,119833,119860,120709,120713,120745,120745,120749,120750,120833,121453,121506,121507,121510,121560,121562,121571,121572,121578,121579,121581,121582,121637,122150,122170,122176,122299,122562,122609,122611,122941,122944,122946,123075,123077,123080,123082,123083,123084,123091,123121]
def g40px13 : List ℕ := [123144,123551,123553,123556,124337,124341,124343,124350,124351,124352,124780,124781,124785,125659,125718,125720,125741,125742,125743,125753,126019,126021,126023,126027,126034,126035,126035,126037,126040,126041,126227,126229,126233,126236,127348,127363,127687,127717,127739,127897,127974,127985,127985,128527,128557,128557,128730,128947,128969,128971,128983,128987,128991,128993,128996,129012,129015,129113,129114,129116,129119,129121,129122,129640,129641,129645,129648,130482,130483,130492,130494,130628,130631,130633,130645,130682,130686,130687,130699,130713,132414,132549,132550,132553,132639,132689,132696,132697,132701,132709,132710,132715,132717,132753,132753,132759,132763,134089,134938,135050,135054,135389,135391,135394,135403,135407,135430,135431,135433,135461,135463,135464,135467,135469,136399,136501,136515,136521,136523,136541,138322,138323,138349,138403,138407,138417,138417,138427,139439,139734,139759,140237,140239,140321,140322,140339,140351,140898,140904,141773,141831,141833,141834,141834,142072,142074,142223,142237,143528,143530,143572,143572,143573,143577,143625,143633,143634,143653,143654,143664,143682,143682,143833,143836,144625,144628,144628,144629,146070,146073,146073,146077,146167,146173,146197,146203,146216,146217,146265,146276,146299,146319,146319,146320,146322,146323,146389,146395,146452,146454,147212,147212,147227,147229,147409,147430,147551,147557,147559,147690]
def g40px14 : List ℕ := [148725,148727,148732,148860,148861,148869,148873,148875,148876,148878,148890,148891,148928,148931,148933,148940,148941,148949,148957,148961,149017,149021,149028,149059,149069,149073,149073,149077,149079,149087,149093,149094,149099,149119,149121,149159,149161,149424,149441,150926,150929,150990,150990,150991,150995,150995,150997,150997,151009,151020,151248,151249,151249,151249,151253,151256,151344,151350,151385,151386,151397,151398,151480,151483,151487,151487,151492,151579,151616,151620,151631,151643,151681,151683,151693,153520,153521,153525,153650,153657,153663,153663,153692,153698,153698,153701,153946,153947,153949,155622,155624,155627,155694,155699,155701,155703,155703,155705,155705,155707,155710,155723,155724,155733,155733,155741,155863,155891,155892,155893,157435,157509,157513,157522,157523,157528,157561,157563,157573,157573,157575,157579,157640,157641,157642,157650,157686,157818,157826,157828,157828,157833,157842,157845,158079,158079,159853,159857,159873,160655,160655,160678,160681,160687,160758,160789,160841,160862,160863,160877,160879,161563,161564,161569,161573,161755,161755,162060,163064,163959,163959,163966,163973,163980,163981,163987,163989,163993,164051,164057,164058,164065,164147,164149,164183,164197,164198,164201,164208,164209,164217,164437,164439,164445,164447,164449,165594,165597,165713,165715,165715,165721,165722,165722,165767,165851,165857,165858,166861,167017]
def g40px15 : List ℕ := [167018,167021,167022,167023,167025,167033,167050,167051,167099,167100,167113,167117,167119,167125,167127,167127,167130,167130,167177,167178,167181,167277,167346,167348,167370,167376,167381,167472,167623,167627,167629,167633,167637,167650,167650,169259,169733,169736,169850,169855,169859,170370,170370,170371,170375,170391,170393,170520,170607,170609,170612,170632,170632,170633,170755,170755,170759,170761,170767,171882,172607,172645,172645,172650,172663,172678,172759,172760,172767,172787,172805,172807,172809,172809,172830,172867,172877,172898,174149,174160,174165,174168,174169,174335,174337,174340,174350,174455,174455,174469,174471,174629,174631,174637,174650,174653,174680,174705,174737,174767,174777,174931,176207,176214,176227,176237,176330,176337,176341,176341,176357,176375,176386,176389,176390,176396,176407,176407,176415,176417,176419,176421,176813,176813,176820,176934,176940,176958,177011,177013,177016,177021,178290,178307,178321,178321,178333,178636,178639,178647,178653,178653,178931,178939,178940,179745,179746,179750,179835,179970,180042,180043,180044,180044,180047,180053,180233,180235,180235,180239,180240,180241,180245,180327,180331,180337,180420,180455,180482,180488,180503,180504,180511,180525,180557,180557,180563,180565,180569,180570,182248,182259,182259,182260,182261,182262,182266,182309,182342,182343,182350,182353,182358,182373,182436,182455,182457,182471,182473,182664]
def g40px16 : List ℕ := [182665,182676,182681,182682,182685,182687,182688,182689,182701,182706,182713,182714,182793,182803,182820,182821,182830,182839,182840,182845,182929,182931,182932,182933,182937,182965,182965,182965,182970,182990,182999,184577,184607,184608,184609,184625,184626,184627,184630,184631,184635,184642,184649,184651,184652,184667,184667,184667,184669,184671,184705,186271,186277,186310,186311,186312,186397,186434,186481,186485,186500,189012,189017,189019,189041,189042,189043,189051,189069,189069,189164,189175,189176,189288,189300,189300,189306,189307,189311,189315,189316,189329,189353,189354,189361,189363,189365,189366,189377,189405,189407,189497,189500,189501,189514,189517,189520,189529,189534,189543,189543,189547,190829,190834,190837,190840,190883,190889,190901,190912,190913,190914,191537,192355,192395,192634,192637,192677,192814,192831,192832,192833,193095,193813,193859,193861,193874,193874,194106,194106,194142,195393,195396,195401,195402,196139,196140,196140,196159,196160,196171,196174,196175,196177,196181,196201,196206,197374,197379,197381,197383,197610,197718,197779,197795,198510,198520,199784,199785,199801,199804,199807,199815,199815,199819,200018,200039,200041,200087,200088,200090,200664,200668,200671,200903,200904,201923,201927,201961,201973,202072,202089,202089,202109,203364,203387,203388,203435,203435,203463,203897,204023,204047,204166,204173,204521,204599,204601,204608,204611]
def g40px17 : List ℕ := [204631,204631,204638,204641,206195,206197,206203,206209,206221,206237,206238,206241,206245,206245,206249,206251,206273,206274,206290,206291,206415,206416,206435,206435,206435,206440,207521,207523,207547,207550,207551,207593,207594,207625,207629,207630,207644,207655,208416,208420,208425,208468,208469,208472,208481,208493,208495,208499,208502,208505,208511,208513,208520,208530,210191,210193,210197,210197,210197,210198,210210,210220,210247,210350,210361,210500,210527,210533,210535,210535,211265,211265,211271,211275,211276,211283,211291,211297,211314,211320,211323,213367,213375,213397,213407,213538,213539,213557,213568,214045,214051,214054,214225,214226,214226,214226,214491,214500,214506,214507,214517,214519,214526,214541,214559,214673,214674,214733,214742,214785,214787,214790,214853,216726,216731,216733,216733,216746,216751,216757,216761,216762,216766,216770,216787,216790,216791,216803,216931,216954,216975,216975,216982,217003,217224,217227,217229,217230,217396,217396,217397,217411,217419,217421,217425,217429,217470,217474,217476,218875,219763,219799,219965,219968,219971,219972,219975,219975,219977,219980,219983,220019,220792,220792,220793,220794,220796,220805,220807,220811,220818,220873,220879,220880,220881,220913,220913,220915,220915,220919,220920,220934,220935,220939,223100,223103,223130,223133,223138,223138,223138,223278,223284,223286,223288,223291,223295,223295,223296,223307]
def g40px18 : List ℕ := [223307,223314,223335,223337,223339,223342,223485,223491,223493,223496,223516,223535,223543,223549,223552,223589,225630,225637,225654,225671,226296,226300,226848,226872,227469,227471,227472,227473,227475,227476,227497,227501,227513,227533,227535,227535,227537,227563,227563,227565,227567,227569,227593,227600,227603,227611,227627,227629,228887,228890,228935,228988,228988,228989,228990,229777,229779,229781,229805,229805,229805,229806,229881,229897,229903,229905,230375,230389,230391,230393,230479,230480,230505,230507,230547,230551,230566,230567,230568,230571,230597,231631,231634,231642,231643,231648,231663,231663,232963,233026,233026,233071,233083,233085,233088,233090,233113,233117,233145,233159,233160,233161,233167,233174,233189,233226,233233,233233,233247,233251,233298,233355,233357,233358,233359,233359,233359,234872,234987,234987,234989,234990,234990,235009,235013,235014,235094,235117,235214,235220,235221,235231,236715,236716,236716,236720,236723,236726,236729,236730,236730,236739,236739,236742,236786,236790,236807,236813,236817,237137,237163,237173,237177,237179,237185,237195,237220,237281,237283,237287,237290,237291,238275,238340,238877,238879,238883,238884,238887,238887,238901,238901,238921,238931,238931,238943,238944,238998,241327,241337,241338,241345,241363,241367,241921,241927,241927,241941,241947,241955,241981,241982,243161,243168,244475,244475,244481,244570,244589,244597]
def g40px19 : List ℕ := [244603,244605,244606,244615,244637,244639,245895,245897,245898,245899,245910,245911,245917,245949,246319,246941,246950,246961,246962,248171,248177,248178,248179,248199,248201,248203,248299,248300,248302,248304,248556,248583,248626,248627,248685,248707,248749,248751,248755,248760,248776,248787,248789,248805,248813,248835,248839,248861,248867,248869,248870,248903,251181,251197,251198,251199,251199,251201,251203,251206,251440,251443,251475,251477,251484,251485,251500,251501,251503,251503,251503,251517,251535,252293,252296,252297,252329,252330,252330,252333,252336,252343,252343,252472,253763,253770,253773,253777,253787,253789,253790,253823,253824,253825,253825,253827,253828,253828,253840,253879,253880,253895,253897,253897,254080,255149,255191,255193,255197,255240,255240,255248,255251,255253,255983,255983,255989,256050,256113,256133,256139,256139,256139,256151,256151,256151,256152,256157,256168,256169,256181,256189,256190,256199,257404,257407,257460,257460,258245,258280,258283,258285,258423,258426,258430,258437,258521,258527,258613,258617,258640,258648,258659,258660,258707,258726,258737,259780,259781,259783,259785,259787,259800,259801,259813,259829,259831,259837,259841,260011,260013,261105,261569,261587,261606,261609,261637,261641,261643,261648,262145,262145,262145,262145,262145,262145,262145,262145,262145,262145,262145,262145,262145,262145,262145,262145,262145,262145,262145,262145]
def g40px20 : List ℕ := [262145,262145,262145,262145,262145,262145,262145,262145,262145,262145,262145,262145,262145,262145,262145,262145,262145,262145,262145,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745]
def g40px21 : List ℕ := [6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745]
def g40px22 : List ℕ := [6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745]
def g40px23 : List ℕ := [6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745]
def g40px24 : List ℕ := [6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745]
def g40px25 : List ℕ := [6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745]
def g40p := g40px0 ++ g40px1 ++ g40px2 ++ g40px3 ++ g40px4 ++ g40px5 ++ g40px6 ++ g40px7 ++ g40px8 ++ g40px9 ++ g40px10 ++ g40px11 ++ g40px12 ++ g40px13 ++ g40px14 ++ g40px15 ++ g40px16 ++ g40px17 ++ g40px18 ++ g40px19 ++ g40px20 ++ g40px21 ++ g40px22 ++ g40px23 ++ g40px24 ++ g40px25
def g40mx0 : List ℕ := [3646,3647,3661,3662,3710,3711,3734,3742,3746,3747,3749,3754,3770,3774,3809,3826,3859,3865,3866,3867,3891,3893,3898,3899,3901,3957,3973,3974,3977,3979,3983,3991,4030,4031,4033,4054,4103,4105,4106,4109,4115,4162,4163,4166,4169,4170,4181,4182,4183,4186,4262,4265,4267,4278,4279,4281,4303,4305,4306,4307,4315,4367,4379,4411,4413,4414,4466,4467,4469,4470,4471,4474,4485,4529,4530,4531,4533,4571,4573,4574,4593,4674,4677,4681,4685,4686,4699,4701,4735,4739,4741,4746,4747,4757,4762,4763,4765,4769,4774,4818,4819,4834,4835,4839,4841,4843,4845,4846,4847,4849,4881,4882,5062,5091,5093,5095,5155,5182,5186,5241,5242,5263,5311,5313,5314,5315,5317,5326,5327,5339,5353,5354,5357,5358,5359,5366,5370,5371,5374,5426,5458,5459,5533,5534,5578,5582,5583,5585,5597,5599,5601,5602,5606,5627,5753,5754,5758,5905,5909,5910,5911,5914,5933,5934,5959,5963,5991,5997,5998,6017,6018,6038,6103,6107,6155,6157,6158,6159,6161,6178,6179,6238,6239,6330,6331,6401,6402,6403,6405,6415,6431,6433,6434,6483,6485,6486,6497,6502,6503,6505]
def g40mx1 : List ℕ := [6506,6587,6593,6594,6611,6613,6621,6622,6623,6626,6662,6710,6739,6797,6798,6807,6809,6879,6887,6890,6926,6927,6931,6933,7030,7031,7033,7051,7061,7062,7063,7066,7070,7091,7093,7094,7111,7113,7130,7131,7133,7134,7141,7142,7143,7145,7147,7161,7165,7166,7167,7223,7230,7231,7233,7261,7289,7291,7311,7313,7373,7387,7388,7395,7397,7419,7420,7421,7439,7441,7613,7615,7617,7619,7627,7651,7652,7729,7735,7765,7769,7781,7783,7795,7799,7801,7855,7891,7892,7895,7897,7909,7967,7969,7971,7977,7981,7985,7988,7989,7995,7996,7997,8021,8023,8044,8045,8047,8049,8051,8060,8061,8063,8065,8067,8129,8133,8135,8137,8139,8140,8141,8148,8247,8249,8251,8324,8331,8332,8333,8339,8340,8341,8345,8347,8356,8357,8452,8457,8471,8483,8484,8485,8495,8497,8545,8547,8548,8549,8551,8879,8881,8899,9053,9068,9069,9071,9073,9165,9167,9233,9235,9345,9347,9353,9355,9356,9487,9505,9507,9523,9524,9553,9556,9557,9561,9565,9569,9636,9637,9745,9753,9755,9933,9957,9959,9977,9983,9985,9989,9991,9993,9995,10015,10019,10183,10212,10213,10345,10361]
def g40mx2 : List ℕ := [10363,10371,10379,10380,10401,10403,10405,10407,10409,10465,10532,10533,10537,10540,10541,10543,10545,10636,10641,10645,10659,10668,10669,10671,10677,10679,10695,10713,10740,10741,10747,10748,10749,10805,10807,10811,10812,10813,10815,10839,10916,10917,10951,10996,10997,10998,11179,11180,11183,11188,11201,11202,11203,11204,11207,11209,11214,11331,11332,11333,11371,11385,11387,11507,11508,11531,11545,11647,11659,11660,11663,11665,11693,11705,11747,11755,11851,11871,11982,11989,11993,11994,11995,12053,12055,12174,12217,12311,12313,12316,12654,12660,12666,12676,12677,12764,12773,12774,12833,12836,12861,13067,13188,13195,13196,13199,13223,13271,13273,13315,13316,13324,13369,13372,13379,13383,13422,13423,13427,13434,13435,13436,13437,13482,13491,13529,13555,13564,13579,13580,13589,13637,13638,13639,13764,13765,13777,13779,13843,13844,13939,13940,13941,13951,14015,14021,14022,14023,14058,14093,14095,14099,14101,14103,14105,14108,14111,14113,14116,14119,14123,14124,14129,14130,14183,14185,14188,14209,14211,14212,14215,14226,14227,14233,14236,14255,14257,14260,14261,14262,14267,14268,14269,14273,14284,14285,14351,14353,14358,14371,14452,14453,14454,14459,14468,14471,14481,14501,14507,14509]
def g40mx3 : List ℕ := [14579,14581,14584,14585,14586,14670,14952,14959,14971,14984,14987,14995,14999,15001,15003,15007,15018,15019,15474,15545,15546,15553,15592,15697,15701,15829,15831,15929,15931,15939,15941,15942,15943,15976,15977,15978,15989,15992,16002,16008,16009,16074,16079,16098,16099,16104,16105,16145,16265,16277,16278,16279,16280,16283,16290,16291,16295,16296,16297,16307,16422,16494,16495,16499,16589,16590,16591,16595,16597,16609,16711,16712,16715,16717,16723,16727,16733,16734,16735,16769,16770,16771,16777,16781,16789,16792,16793,16835,16853,17057,17058,17059,17082,17083,17217,17243,17245,17249,17261,17262,17263,17617,17634,17635,17651,17765,17767,17768,17771,17773,17795,17801,17802,17855,18079,18085,18293,18315,18463,18465,18470,18472,18619,18621,18647,18653,18654,18664,18689,18707,18709,18710,18726,18727,18728,18735,18737,18744,18760,18763,18799,18808,18811,18827,18920,18923,18967,18975,18977,18983,18984,18989,18990,18991,19002,19014,19016,19017,19019,19091,19099,19109,19111,19144,19146,19169,19240,19277,19279,19325,19605,19611,19781,19782,19783,19784,19897,20130,20150,20153,20154,20413,20415,20419,20569,20573,20595,20597,20603,20630,20646,20650,20669,20777,20778,20779,20781,20810,20813,20814]
def g40mx4 : List ℕ := [20819,21037,21064,21069,21071,21079,21080,21102,21233,21234,21239,21241,21281,21285,21331,21336,21337,21342,21389,21402,21403,21409,21421,21425,21426,21427,21429,21430,21431,21439,21443,21451,21457,21619,21623,21624,21688,21690,21691,21697,21876,21896,21919,21923,22175,22177,22199,22312,22327,22328,22330,22331,22332,22333,22357,22387,22403,22404,22411,22421,22457,22792,22843,22879,22949,23211,23231,23317,23329,23341,23377,23381,23388,23389,23401,23407,23410,23411,23412,23449,23450,23460,23477,23481,23501,23503,23697,23699,23701,23704,23707,23710,23913,23921,24152,24156,24161,24163,24170,24173,24183,24191,24193,24253,24257,24259,24263,24271,24283,24285,24287,24291,24293,24296,24313,24397,24399,24425,24431,24433,24444,24553,24555,24557,24575,24632,24633,24636,24637,24641,24712,24991,24993,24996,24997,25001,25019,25020,25021,25351,25352,25368,25379,25473,25481,25483,25485,25496,25497,25499,25507,25634,25644,25649,25807,25825,25829,25944,25956,26563,26565,26565,26567,26613,26739,26743,26744,26749,26770,26773,26835,26850,27110,27111,27119,27128,27130,27131,27132,27149,27157,27160,27161,27163,27165,27169,27170,27180,27187,27192,27286,27287,27289,27290,27301,27304,27310,27317,27321,27439]
def g40mx5 : List ℕ := [27441,27489,27490,27545,27549,27587,27970,27977,27979,27986,27989,28035,28116,28120,28127,28136,28153,28154,28185,28207,28210,28212,28312,28467,28470,28471,28481,28763,28827,28936,28937,28938,28939,28963,28965,28966,29039,29244,29257,29259,29261,29270,29273,29507,29539,29543,29549,29550,29675,29676,29677,29680,29685,29797,29799,29805,29806,29883,29890,29893,29895,29899,29903,29951,29955,29967,29968,29977,29985,29990,29993,29995,29999,30001,30002,30015,30031,30205,30219,30353,30357,30405,30407,30511,30512,30581,30585,30587,30588,30599,30890,30896,30897,31099,31395,31399,31402,31403,31409,31411,31417,31439,31568,31589,31596,31613,31620,31630,31650,31651,31731,31733,31738,31743,31745,31861,31867,31908,31909,31910,31921,31923,31933,31934,31935,31937,31943,31975,31977,31997,32010,32085,32101,32148,32161,32165,32167,32196,32239,32415,32515,32517,32519,32525,32951,33097,33157,33183,33193,33194,33217,33227,33228,33233,33360,33907,33913,33947,33948,33973,33979,33983,33985,33989,33990,33991,33993,34160,34163,34164,34167,34187,34965,34975,34987,34990,35173,35231,35233,35239,35546,35549,35551,35553,35599,35611,35621,35633,35637,35639,35641,35647,35650,35652,35653,35655,35665,35667,35679,35681]
def g40mx6 : List ℕ := [35683,35699,35701,35713,35714,35735,35737,35741,35760,35766,36119,36121,36139,36165,36167,36170,36173,36175,36176,36220,36227,36233,36272,36274,36301,36345,36937,36944,36948,36949,36954,37067,37380,37380,37420,37456,37936,37937,37954,38004,38009,38020,38021,38023,38027,38028,38029,38031,38032,38033,38034,38041,38043,38063,38064,38085,38089,38099,38341,38473,38477,38480,38486,38489,38491,38502,38508,38934,38980,38987,38999,39911,39943,40041,40047,40048,40049,40245,40259,40260,40278,40279,40291,40300,40301,40302,40305,40306,40307,40308,40309,40311,40315,40319,40321,40325,40326,40327,40331,40332,40355,40363,40621,40631,40633,40642,40661,40665,40668,40669,40670,40673,41291,41292,41294,41300,41303,41317,41325,41335,41337,41338,41339,41340,41707,41711,42109,42475,42518,42521,42733,42799,42801,42803,42804,42811,42817,42851,42854,42855,42864,43073,43074,43079,43081,43111,43146,43152,43162,43163,43217,43225,43227,43243,43246,43247,43333,43343,43349,43351,43356,43361,43362,43663,43693,43694,43806,43807,43811,43817,43823,43824,43825,43827,44282,44286,44287,44304,44309,44323,44327,44328,44717,44719,44730,44813,44814,45019,45020,45025,45029,45037,45199,45203,45206,45378,45379,45380,45509,45711]
def g40mx7 : List ℕ := [45712,45719,45768,45774,45775,45780,45781,45873,45882,45907,46157,46331,46343,46775,46776,46777,46820,46909,46920,46925,46961,46969,46970,46970,46973,46975,47445,47460,47461,47463,47465,47471,47472,47473,47921,47987,47989,48001,48006,48007,48009,48133,48135,48141,48143,48147,48211,48227,48229,48230,48230,48233,48235,48275,48283,48286,48287,48303,48314,48315,48542,48546,48547,48551,48553,48790,49237,49238,49241,49243,49434,49460,49798,49813,49859,49863,49879,49901,49904,49944,49963,50161,50182,50184,50189,50232,50238,50243,50247,50249,50467,50470,50505,50563,50565,50608,50610,50616,50617,50620,50621,50638,50663,50674,50675,50687,50689,50693,50712,50725,50726,51049,51697,51722,51735,51753,51781,51915,52001,52075,52325,52331,52332,52333,53293,53295,53295,53296,53300,53303,53304,53305,53311,53328,53329,53334,53339,53340,53340,53341,53385,53459,53461,53467,53475,53477,53659,53660,53687,53688,53689,53700,53701,54017,54021,54023,54065,54068,54105,54195,54197,54198,54203,54209,54210,54220,54221,54224,54985,54990,55031,55387,55395,55403,55405,55408,55409,55412,55416,55421,55422,55423,55445,55462,55939,55961,55962,55963,55965,55969,55972,55973,55975,55998,56010,56011,56020,56023,56057,56059]
def g40mx8 : List ℕ := [56060,56117,56141,56142,56143,56153,56155,56176,56183,56210,56213,56227,56232,56240,56241,56272,56308,56315,56931,56934,56970,56977,57002,57005,57018,57019,57020,57023,57295,57296,57307,57351,57353,57390,57398,57432,57451,57461,57477,57481,57805,57813,57820,57861,58273,58275,58297,58457,58465,58487,58488,58489,58492,58493,58498,58513,58517,58518,58519,58523,58545,58584,58626,58780,58795,58801,58811,58813,58815,58833,59675,59749,59763,59780,59785,59814,59815,59818,59892,59893,59909,59910,59933,59958,59963,59967,60173,60177,60180,60377,60379,60384,60385,60399,60459,60460,60461,60462,60478,60479,60799,60967,60970,60980,60995,61002,61021,61157,61163,61170,61175,61176,61180,61180,61181,61189,61199,61201,61207,61213,61215,61215,61241,61765,61783,61792,61793,61794,61795,61889,61890,61891,61903,62220,62280,62283,62287,62317,62329,62341,62357,62368,62669,62670,62767,63136,63139,63155,63157,63161,63206,63207,63217,63251,63259,63260,63843,63846,63866,63868,63870,63871,63881,63883,63886,63930,63953,64026,64027,64043,64049,64087,64090,64092,64110,64155,64158,64170,64204,64206,64207,64209,64213,64247,64340,64345,64367,64379,64391,64392,64394,64405,64407,64411,64415,64721,64723,64727,64728,64729]
def g40mx9 : List ℕ := [64739,65967,65971,66181,66193,66195,66197,66198,66198,66208,66209,66217,66220,66223,66233,66242,66247,66388,66389,66390,66607,66609,66611,66645,66891,67075,67080,67082,67091,67093,68267,68269,68271,68293,68303,68313,68315,68317,68320,68333,68337,68339,69516,69527,69528,69531,69540,69545,69559,69571,69577,69578,69580,69583,69599,69602,69607,69611,69613,69631,69633,69637,69699,69700,69701,69711,69717,70511,70513,70515,70517,70519,70521,70530,70538,70539,70642,71026,71045,71047,71091,71092,71484,71507,72343,72345,72345,72349,72504,72505,72509,72510,72511,72514,72517,72521,72534,72539,72563,72566,72571,72573,72578,72579,72581,72585,72587,72721,72722,72777,72781,72787,72789,72799,72826,73147,73151,73153,73157,73163,73164,73175,73176,73184,73197,73201,73202,73230,73247,73248,73251,73260,73885,73887,73888,73892,74877,74879,74899,74935,74945,74951,74969,74974,74975,74976,74979,74981,74983,74987,74999,75001,75005,75038,75055,75059,75060,75062,75837,75872,75873,75877,75886,75893,75894,75917,76007,76008,76011,76020,76033,76049,76051,76056,76113,76114,76262,76337,76859,76860,76972,76975,76977,76978,76979,76981,77789,77803,77873,77879,77947,77953,77960,77984,77985,77987,78013,78019,78024,78025]
def g40mx10 : List ℕ := [78037,78209,78210,78343,78373,78389,78390,78391,78409,78414,78421,78428,78429,78457,78461,78469,79458,79458,79459,79483,79909,79915,79949,79950,79991,81060,81102,81111,81113,81241,81247,81325,81329,81333,81336,81337,81376,81383,81390,81391,81447,81449,81450,81469,81565,81566,81576,82283,82931,82949,82957,82964,82966,82967,82968,82973,82975,83097,83105,83107,83109,83112,83640,83743,83744,83847,83849,83850,83874,83878,83879,83880,83881,83941,85372,85387,85681,85693,85704,85913,85917,85943,85944,85949,86039,86048,86049,86051,86054,86492,86606,86609,86610,86615,86695,86699,86701,86785,86791,86801,86870,87705,87707,87817,87818,87821,88091,88094,88096,88132,88133,88137,88139,88157,88341,88343,88350,88381,88517,88520,88524,88525,88527,88539,88549,88564,88572,88620,88673,88675,89319,89320,89327,89331,89418,89460,89461,89463,89471,89480,90317,90319,90321,90550,90717,90719,90721,90755,90859,91501,91517,91533,91536,91537,91547,91548,91549,91550,91557,91560,91595,91641,91649,91650,91650,91652,91655,91657,91661,91663,91665,91678,91679,91680,91720,91817,91828,91829,91846,91851,91853,91858,92879,92881,93293,93299,93324,93324,93330,93334,93339,93341,93343,93344,93602,93609,93610,93640,93641,93645]
def g40mx11 : List ℕ := [93647,93648,93649,93653,93659,93660,93661,93670,94010,94013,94017,94019,94037,94038,94040,94042,94171,94172,94177,94732,94859,94875,94890,94891,94892,94909,94920,94943,94944,94945,94955,95805,95827,95829,95831,95844,96023,96073,96075,96090,96119,96124,96125,96339,96409,96413,96433,96435,96482,96499,96528,96529,96603,96617,97659,97661,97667,98023,98025,98093,98095,98097,98528,98531,98534,99281,99443,99457,99476,99477,99834,99841,100617,100619,100623,100627,100628,100631,100637,100639,100750,100836,100855,100861,100863,101211,101213,101219,101231,101237,102561,102631,102645,102648,102685,102687,102688,102689,102690,102703,102709,102714,102714,102718,102719,102721,102765,102765,103127,103153,103155,103157,103193,103199,103201,103223,103227,103701,103705,104249,104267,104807,104809,104819,104837,104880,104963,104965,105101,105112,105661,105662,105706,105729,105734,105773,105793,105795,105799,105803,105804,105805,105807,105820,105833,107125,107280,107297,107298,107299,107360,107363,107375,107380,107393,107394,107399,107400,107411,107413,107415,107415,107430,107475,107480,107481,107487,107488,107489,107501,107502,107519,107533,107537,107539,108303,108307,108316,108323,108324,108389,108396,108397,108403,108473,108481,108510,108511,108518,108659,109939,109951,109957,109963,109969,109991,109998,110053,110055,110055]
def g40mx12 : List ℕ := [110055,110057,110086,110106,110111,110779,110783,110797,110801,111071,111072,111161,111163,111173,111823,111837,111839,111901,111924,112281,112350,112351,112352,112366,112367,112368,112372,112379,112380,112381,112385,112387,112417,112420,112421,112431,112451,112464,112470,112471,112476,112477,112508,112629,112698,112699,113248,113249,113250,113251,113254,113257,113259,113261,113855,113857,113861,113867,113868,113940,113959,113960,113960,114036,114037,114047,114049,114050,114060,114061,114271,114288,114300,114307,114333,114335,114849,114850,114853,114917,114923,114927,114949,114953,115423,115424,115430,115439,115440,115441,115445,115449,116116,116116,116117,116174,116178,116559,116595,116939,116940,116971,116976,116994,116994,116996,116999,117047,117049,117060,117078,117080,117087,117093,117107,117121,117137,117138,117139,117243,117247,117249,117252,117253,117254,117289,117379,117381,117382,118477,118482,118483,118910,118915,118921,118932,118937,119186,119195,119268,119269,119273,119333,119335,119369,119370,119391,119893,119896,119897,119899,119901,119911,120007,120013,120122,120123,120128,120834,120838,120878,120955,120956,120957,120961,120962,121091,121095,121097,121103,121111,121118,121651,121653,121655,121663,121713,121729,121732,121737,121737,121740,121805,123160,123161,123163,123165,123173,123557,123559,123560,123565,123566,123584,123587,123588,123589,123591,123749,123779]
def g40mx13 : List ℕ := [123865,123869,123875,123876,123881,124355,124355,124355,124355,124794,124795,124828,125120,125263,125267,126548,126555,126557,126563,126565,126587,126588,126589,126593,126840,126840,126867,126869,126871,126877,126927,126950,126952,126975,126991,127987,127991,128034,128035,128051,128057,128058,128059,129129,129133,129143,129145,129146,129155,129217,129295,129650,129651,129653,129659,129674,129675,129675,129676,129677,129681,129683,129690,129691,129720,129780,129999,130061,130715,131025,131037,131050,131053,131082,131083,131389,132767,132769,132776,132779,132780,132802,132809,132810,132821,132823,132825,134095,134100,134102,134147,134149,134156,134159,134179,134182,134183,135470,135470,135489,135491,135630,135650,135655,136625,137017,137020,137020,137021,137023,137032,137050,137205,137485,138429,138473,138474,138476,138487,138501,138503,138515,138520,140910,140910,140921,140925,140926,140931,140932,140941,140950,140953,140959,140970,140992,140998,142255,142279,142333,142335,142341,142379,142397,142405,142804,143845,143847,143850,143850,144631,144637,144643,144646,144660,144670,144677,144679,144680,144681,144683,144685,144687,145073,145075,145142,145145,145145,145145,145147,145150,146455,146459,146460,146465,146467,146471,146473,147714,147715,147729,147733,147745,147746,147747,147750,147784,147796,147801,147836,147839,147841,147884,147887,147888,147893,147899,147900,147901,147904]
def g40mx14 : List ℕ := [147923,147941,147943,147967,147971,147972,147972,147982,147983,147984,147985,147989,148005,148005,149568,149569,149573,149581,149589,149590,149773,149775,149783,149804,149805,149819,149821,149879,149901,149912,149914,149925,149947,149948,149998,150003,150007,150009,150013,150017,150101,150111,150113,150120,150172,150253,150255,151713,151714,151843,151844,151844,151859,151872,151905,151913,151914,151915,151973,151979,151981,151987,151989,152007,152033,152050,152095,152099,152101,152105,152112,152116,152117,152136,152137,153954,153959,154450,154451,154454,154455,154463,154480,154481,155898,155922,155924,155927,155933,155948,155962,155968,155969,155983,155993,155999,156001,156009,156009,156013,156015,156047,156048,156281,156287,156293,156762,156763,156765,156767,156773,158081,158255,158262,158263,158265,158267,158270,158272,158281,158282,158286,158286,158286,158461,158545,158665,158669,158671,158676,158785,158885,158886,158887,159029,159875,159881,159883,160885,162072,162131,162167,162173,162179,162180,162225,162231,162232,162307,162313,162315,162316,162318,162319,162320,162393,162393,162397,162401,163183,163213,163215,163218,164753,164783,164784,164790,164795,164824,164841,164850,164850,164851,164853,164867,164869,164871,164873,164875,165859,165909,165911,165915,165917,165928,165936,165945,165950,165952,165965,165970,165971,165973,166045,166056,166057,166060,166107,166110,166127]
def g40mx15 : List ℕ := [166133,166139,166140,166170,166191,166195,167653,167657,167669,167693,167716,167721,167732,167737,167739,167739,167741,167748,168149,168163,168164,168171,168180,168187,168201,168319,168324,168336,168341,168349,168350,168350,168355,168493,168534,168545,170783,170802,170935,170940,171054,171059,171060,171071,171095,171105,171107,171108,171109,171113,171120,171120,171134,171137,171885,172907,172909,172913,172918,172919,172920,172935,173101,173102,173108,173109,173110,173111,173220,173277,173279,173286,173311,173315,173316,173323,173325,173387,173390,173391,173399,174947,174949,174950,174951,175140,175157,175163,175168,175171,175182,175183,175189,175191,175195,175213,175218,175219,175223,175339,175350,175369,175396,175398,175417,175423,175424,175425,175435,177031,177045,177045,177048,177050,177053,177294,177311,177349,177350,177351,177352,177353,177557,177559,177565,177570,177576,177581,177583,177593,177595,177597,178943,178957,178960,178963,178966,179043,179044,179058,179059,179061,179070,180571,180577,180581,180583,180589,180630,180633,180650,180652,180803,180804,180817,180821,180823,180824,180825,180827,180829,180833,180839,180849,180850,180851,180852,180873,180875,180889,180895,180897,180901,180902,180903,180911,180913,181344,181359,181369,181370,181373,181374,181403,181429,181441,181443,181463,181466,181471,181477,183075,183094,183095,183096,183097,183100,183101,183103,183106]
def g40mx16 : List ℕ := [183106,183120,183121,183124,183128,183141,183143,183147,183205,183206,183209,183330,183330,183333,183394,183395,183539,183597,183598,183599,183603,183627,183631,183639,183641,183643,183645,183645,183647,183716,183723,183724,183767,183769,183770,183782,183787,184712,184717,185375,185376,185377,185380,186533,186536,186884,186894,187241,187242,187253,187279,187280,187282,187289,187900,188005,188007,188009,188013,188033,188034,188051,188076,188080,189551,189563,189565,189569,189571,189647,189680,189715,189718,189719,189769,189777,189779,189780,189781,189782,189787,189788,189789,189802,189803,189805,189805,189805,189839,189882,189888,190003,190007,190008,190013,190033,190039,190043,190079,190081,190086,190095,190095,190099,190107,191590,191590,193100,193103,193105,193108,193109,193110,193115,194168,194171,194180,194184,194209,194212,194216,194217,194271,194273,194276,194277,194291,194376,194381,195405,196219,196363,196365,196392,196405,196409,196420,196455,196456,196525,196553,196554,196562,196571,196581,197840,198542,198547,198549,198961,198962,198968,198978,199053,199055,199057,199079,199085,199111,200949,201012,201013,201015,201032,201033,201053,201057,201076,201125,201133,201135,201217,201234,201239,201254,202111,202130,202421,202422,202478,202521,202523,202681,204668,204671,204675,204686,204689,204799,204823,204825,204826,204827,204829,204841,204889,204918,204925,204935,204937]
def g40mx17 : List ℕ := [204938,204939,204984,205269,205272,206469,206553,206571,206573,206604,206609,206611,206629,206644,206656,206671,206675,206682,206707,206710,206711,206719,206722,206753,207732,207735,207737,208543,208547,208555,208556,208560,208561,208564,208593,208599,208603,208611,208613,208633,208635,208637,208731,208747,208748,208751,208754,208754,208757,208763,208764,208813,208817,209097,209100,210539,210541,210545,210558,210559,211324,211327,211329,211344,211387,211950,211957,211959,211963,211970,211973,211980,211981,211987,212603,212604,212612,212615,212616,212617,212621,212653,212685,212705,214860,214861,214862,214901,214914,214915,214954,214960,214968,214995,214997,215003,215004,215009,215010,215035,215041,215043,215047,215053,215069,215071,215094,215100,215526,215527,215537,215539,215542,215543,215593,215609,215703,215710,215807,215809,217501,217505,217527,217529,217698,217719,217721,217729,217751,217755,217757,217761,217763,217770,217783,217787,217799,217807,217809,217812,217830,217831,217833,217866,218890,218891,218892,218892,218893,219046,219047,219072,220037,220038,220039,220043,220047,220942,220943,220947,220957,221339,221341,221357,221360,221363,221369,221370,221416,221624,221632,221633,221635,221640,221749,221754,221759,221761,221763,221843,221845,221850,221851,221958,221958,221959,221969,221970,221970,223600,223601,223643,223650,223651,223652,223652,223655,223661,223664,223686]
def g40mx18 : List ℕ := [223805,223860,223871,224364,224365,224369,224373,224561,224564,224565,224566,224630,224700,224704,224705,227631,227633,227760,227761,227762,227766,227766,227767,227769,227772,227773,227774,227775,227790,227803,227807,227857,227879,227880,227883,227886,227905,227920,227957,227959,227963,228017,228018,228033,228055,228993,229007,229011,229013,229043,229045,229051,229057,229061,229066,229067,229068,229069,230599,230835,230837,230869,230875,230880,230885,230887,230899,230900,230910,230930,230943,230945,230945,230947,230953,231675,231679,232110,232113,232114,232115,232121,232133,232135,232229,232231,232232,232232,232237,232240,232247,232279,233363,233444,233501,233520,233520,233521,233561,233573,233603,233618,233618,233625,233633,233637,233699,233700,233782,233797,233816,233942,233943,233947,233952,233987,233988,233995,235235,235282,235284,235379,235382,235686,235687,235717,235719,235726,235727,235831,235955,235961,235969,235980,235989,235998,237298,237299,237334,237336,237349,237355,237384,237387,237388,237389,237390,237391,237402,237405,237405,237407,237419,237421,237423,237435,237437,237462,237463,237499,237510,237511,239727,239743,239785,239972,239982,239982,240013,240014,240019,240023,240061,240636,240651,240652,240653,242071,242133,242149,242244,242251,242310,242321,242330,243270,243271,243280,243289,243739,243742,243789,243791,244693,244695,244698,244715,245213,245219,246964]
def g40mx19 : List ℕ := [246972,247020,247021,247023,247089,247093,247101,247127,247146,247147,247168,247170,247170,247173,247176,247181,247184,247204,247205,247211,247236,247294,247397,247399,247410,247411,247416,247422,248904,248905,248917,249288,249288,249289,249321,249323,249334,249335,249336,249451,249454,249547,249567,250161,250173,250174,250177,250178,250184,250272,250277,250283,250289,250297,250302,250362,250457,250461,251569,252486,252487,252490,252516,252519,252521,252525,252525,252535,252544,252547,252560,252560,252638,252742,252743,252751,252754,252756,252792,252799,252801,252997,253021,253022,253027,253037,254085,254087,254088,254097,254107,254163,254171,254173,254175,254183,254293,254302,254309,254310,255255,255255,255264,255270,255271,256200,256202,256203,256229,256230,256231,256237,256240,256243,256245,256247,256614,256615,256619,256620,256620,256625,256627,256630,256662,256667,256673,256677,256679,256680,256680,256689,257475,257478,257520,257521,257542,257573,258746,258749,258754,258757,258857,258865,259022,259025,259026,259028,259029,259035,260015,260033,260051,260069,260119,260121,260123,260125,260130,260130,260149,260215,260216,260233,260249,260251,260256,260276,260283,260286]
def g40m := g40mx0 ++ g40mx1 ++ g40mx2 ++ g40mx3 ++ g40mx4 ++ g40mx5 ++ g40mx6 ++ g40mx7 ++ g40mx8 ++ g40mx9 ++ g40mx10 ++ g40mx11 ++ g40mx12 ++ g40mx13 ++ g40mx14 ++ g40mx15 ++ g40mx16 ++ g40mx17 ++ g40mx18 ++ g40mx19
def g40 : PM := ⟨g40p,g40m⟩
def g41px0 : List ℕ := [3619,3631,3633,3655,3670,3671,3673,3674,3677,3697,3723,3727,3729,3759,3765,3766,3782,3793,3818,3846,3851,3853,3854,3855,3874,3877,3878,3911,3913,3914,3917,3918,3922,3923,3938,3965,3966,3999,4010,4011,4013,4015,4017,4047,4049,4079,4081,4089,4090,4091,4093,4146,4199,4201,4202,4229,4231,4233,4238,4243,4334,4337,4345,4354,4390,4430,4431,4445,4503,4505,4542,4547,4634,4637,4638,4642,4649,4651,4654,4718,4721,4787,4789,4799,4898,4903,4919,4921,4922,4937,4942,4943,4947,4957,4958,4965,4966,4973,4982,4990,4991,5011,5014,5018,5019,5021,5034,5035,5037,5073,5117,5133,5134,5146,5227,5279,5281,5282,5285,5295,5379,5395,5407,5441,5442,5466,5518,5519,5555,5557,5646,5647,5649,5651,5653,5678,5681,5682,5683,5689,5709,5734,5735,5737,5779,5781,5795,5811,5821,5839,5842,5843,5857,5858,5861,5862,5866,5867,5879,5881,5882,5943,6053,6054,6055,6061,6062,6089,6090,6091,6123,6130,6131,6141,6197,6198,6199,6202,6203,6211,6213,6214,6215,6262,6263,6265,6269,6285,6298,6299,6301,6302,6303,6305,6306,6307,6351,6353,6355,6357]
def g41px1 : List ℕ := [6359,6365,6446,6465,6469,6470,6519,6546,6547,6549,6551,6562,6563,6565,6567,6569,6571,6573,6673,6679,6681,6691,6701,6754,6758,6770,6827,6829,6851,6853,6854,6855,6906,6907,6945,6946,6947,6955,6959,6961,6963,6965,6967,6974,6977,6983,6985,7005,7010,7202,7205,7329,7345,7347,7348,7457,7485,7521,7523,7527,7532,7535,7537,7545,7557,7559,7564,7565,7572,7573,7577,7579,7580,7583,7585,7588,7667,7673,7681,7683,7684,7685,7687,7689,7691,7699,7701,7703,7756,7828,7841,7867,7868,7873,7876,7877,7919,7923,7924,7927,7931,7932,7933,7949,8007,8084,8087,8099,8111,8161,8164,8165,8167,8169,8177,8269,8283,8287,8291,8419,8420,8421,8423,8429,8431,8580,8588,8668,8669,8671,8677,8679,8684,8687,8692,8693,8695,8719,8723,8729,8753,8779,8783,8785,8803,8819,8821,8961,8963,8965,9007,9011,9127,9132,9133,9185,9205,9255,9268,9273,9276,9277,9281,9283,9308,9309,9391,9397,9412,9413,9415,9429,9431,9436,9437,9439,9452,9453,9461,9463,9579,9613,9676,9677,9695,9708,9715,9716,9717,9781,9785,9789,9805,9811,9815,9817,9820,9821,9829,9831]
def g41px2 : List ℕ := [9833,9871,9876,9877,9905,9915,10036,10131,10132,10137,10148,10149,10243,10244,10245,10252,10253,10255,10257,10267,10268,10271,10281,10283,10284,10292,10301,10308,10499,10501,10589,10591,10595,10596,10607,10612,10879,10883,10884,11027,11033,11036,11116,11117,11243,11285,11436,11467,11468,11604,11621,11713,11764,11777,11795,11801,11802,11803,11804,11813,11814,11821,11831,11886,11891,11897,11923,11924,11948,12019,12095,12097,12105,12107,12108,12109,12113,12140,12141,12239,12251,12252,12253,12257,12259,12260,12263,12265,12269,12372,12373,12379,12391,12395,12409,12411,12412,12451,12452,12462,12465,12467,12524,12527,12535,12537,12539,12540,12565,12569,12572,12595,12601,12611,12612,12613,12617,12618,12685,12689,12697,12713,12732,12733,12889,12892,12899,12901,12905,12919,12932,12953,12967,12983,13037,13038,13091,13092,13098,13099,13113,13145,13170,13171,13669,13674,13676,13679,13687,13693,13708,13709,13710,13711,13715,13717,13869,13871,13889,13892,13901,13902,14143,14147,14396,14401,14404,14405,14411,14536,14539,14549,14627,14696,14697,14712,14713,14717,14723,14728,14729,14730,14735,14737,14744,14747,14751,14766,14807,14813,14819,14821,14824,14826,14827,14867,14874,14885,14886,14922]
def g41px3 : List ℕ := [14923,14927,14934,15053,15057,15061,15064,15065,15073,15128,15137,15144,15145,15160,15169,15173,15211,15259,15263,15265,15269,15270,15271,15349,15354,15355,15359,15361,15365,15366,15373,15377,15383,15399,15401,15426,15432,15451,15453,15511,15512,15521,15522,15615,15617,15618,15629,15643,15647,15655,15661,15665,15727,15731,15733,15736,15737,15738,15739,15743,15745,15786,15787,15846,15858,15864,15877,15885,16183,16187,16315,16333,16338,16360,16878,16879,16883,16927,16979,16981,17011,17154,17167,17181,17183,17317,17327,17329,17341,17347,17351,17383,17384,17387,17389,17416,17433,17435,17464,17465,17466,17467,17477,17478,17483,17485,17487,17569,17573,17574,17917,17919,17921,17922,17923,17927,17957,17958,17959,18041,18042,18043,18045,18161,18168,18169,18189,18210,18210,18211,18217,18232,18251,18264,18367,18369,18377,18378,18389,18390,18410,18423,18425,18510,18517,18894,18904,18906,19379,19387,19390,19391,19393,19395,19397,19410,19410,19411,19416,19417,19427,19429,19430,19431,19432,19433,19459,19463,19681,19686,19687,19688,19690,19695,19697,19699,19701,19703,19704,19746,19751,19960,19971,19975,19976,19991,20043,20046,20047,20063,20071,20101,20104,20106,20322,20443,20479,20483,20503,20507]
def g41px4 : List ℕ := [20707,20712,20717,20873,20879,20881,20895,20999,21010,21011,21013,21015,21138,21139,21187,21190,21191,21555,21559,21587,21593,21594,21599,21601,21767,21770,21771,21784,21799,21973,21975,22035,22037,22041,22043,22051,22056,22072,22088,22091,22092,22225,22440,22441,22447,22561,22563,22613,22616,22617,22691,22697,22709,22712,22716,22717,22727,22739,22904,22905,23017,23025,23027,23039,23048,23049,23050,23051,23052,23053,23055,23057,23059,23063,23067,23150,23268,23269,23283,23287,23288,23290,23528,23530,23531,23556,23575,23592,23599,23603,23604,23607,23608,23609,23617,23621,23627,23628,23629,23772,23773,23775,23813,23816,23819,23851,23857,23864,23873,23877,24017,24019,24021,24056,24060,24070,24073,24077,24473,24475,24495,24497,24504,24677,24679,24808,24809,24817,24824,24904,24915,25109,25111,25163,25169,25170,25175,25189,25236,25237,25243,25404,25576,25577,25579,25583,25589,25592,25665,25730,25740,25759,25763,25770,25867,25880,25883,25884,25990,25997,25998,26083,26103,26104,26171,26248,26249,26289,26292,26339,26355,26393,26397,26410,26681,26683,26685,26690,26691,26693,26699,26711,26920,26921,26922,26937,26947,26978,26985,26993,27031,27043,27391,27396,27397,27398,27733,27737,27749,27761]
def g41px5 : List ℕ := [27762,27763,27773,27775,27779,27790,27790,27791,27793,27795,27803,27847,27850,27907,27917,28387,28390,28391,28425,28537,28541,28543,28549,28550,28552,28557,28573,28589,28590,28591,28613,28619,28621,28623,28630,28630,28631,28632,28657,28669,28686,28807,28808,29007,29017,29021,29097,29123,29124,29127,29129,29130,29191,29383,29387,29388,29392,29399,29401,29414,29419,29421,29423,29424,29425,29711,29715,29715,29722,30069,30070,30071,30084,30103,30169,30170,30259,30269,30270,30630,30643,30703,30704,30705,30707,30727,30756,30763,30765,30770,30803,30814,30839,30849,30930,31010,31010,31013,31024,31063,31065,31120,31170,31229,31319,31321,31325,31465,31469,31472,31486,31510,31511,31515,31524,31525,31530,31531,31535,31537,31541,32057,32059,32297,32298,32299,32301,32303,32321,32323,32341,32350,32351,32355,32357,32359,32361,32371,32491,32561,32606,32609,32630,32778,32909,32910,32911,33026,33029,33503,33507,33561,33565,33749,33756,33767,33769,33770,34251,34259,34260,34261,34293,34297,34351,34352,34356,34357,34428,34463,34469,34470,34480,34482,34511,34512,34513,34583,34671,34672,34693,34695,34721,34725,34729,34734,34747,34866,34870,34874,35050,35051,35052,35098,35105,35111,35120,35837,35851,35892]
def g41px6 : List ℕ := [35897,35910,35911,35989,35990,35991,35993,35994,35999,36007,36420,36420,36451,36467,36468,36469,36470,36523,36527,36528,36540,36558,36559,36738,36739,36749,36778,36779,36780,36780,36787,36791,36820,36833,36834,36839,36846,36857,36871,36897,37136,37489,37555,37571,37572,37788,37789,37808,37811,37825,37843,37847,38149,38593,38608,38629,38639,38646,38693,38699,38703,38704,38779,38790,38820,38820,38821,38831,38857,39088,39103,39132,39156,39161,39339,39340,39341,39345,39347,39348,39353,39354,39359,39367,39371,39503,39655,39765,39774,39775,39779,39820,39821,39824,40082,40086,40122,40123,40482,40493,40812,40819,40823,40825,40894,40915,41006,41011,41017,41019,41020,41021,41022,41023,41123,41124,41130,41131,41141,41172,41174,41177,41179,41180,41584,41601,41602,41607,41874,41879,41941,41943,41957,42017,42019,42181,42378,42379,42380,42384,42385,42391,42403,42433,42434,42437,42438,42441,42641,42642,42649,43568,43877,43888,43945,43961,43969,43979,43987,43989,44086,44087,44088,44089,44091,44101,44110,44111,44119,44121,44121,44123,44129,44131,44135,44142,44154,44159,44161,44176,44179,44183,44184,44449,44462,44472,44483,44497,44517,44523,44525,44537,44540,44543,44549,44551,44560,44577,44579,44620]
def g41px7 : List ℕ := [44879,45119,45121,45413,46049,46051,46056,46073,46074,46090,46091,46093,46270,46271,46438,46499,46531,46563,46566,46567,46573,46574,46584,47110,47111,47112,47214,47275,47277,47278,47278,47285,47286,47293,47294,47303,47513,47515,47699,47701,47705,47710,47711,47717,47718,47725,47762,47762,47784,47791,48370,48405,48405,48409,48461,48475,48477,48730,48731,48733,48741,48744,48751,48752,48755,48757,48945,48945,48973,48977,48978,48980,48989,49003,49014,49025,49031,49033,49035,49035,49037,49038,49103,49523,49525,49595,49613,49616,49623,49626,49627,49633,49639,49667,49681,49704,49707,50260,50928,50929,50930,51119,51127,51131,51133,51135,51135,51180,51193,51194,51197,51199,51340,51341,51402,51405,51415,51415,51419,51420,51427,51460,51461,51511,51513,51539,51540,51548,51555,51555,51593,51856,51865,51867,52176,52489,52515,52525,52535,52540,52543,52567,52687,52688,52689,52806,52944,52947,53040,53046,53047,53051,53066,53072,53086,53087,53116,53757,53781,53835,53874,53878,53880,53887,53889,53897,53898,54287,54306,54416,54419,54420,54437,54460,54483,54483,54495,54497,54538,54539,54575,54623,54626,54629,54630,54702,54773,54829,54831,55103,55132,55163,55195,55198,55198,55207,55209,55209,55579,55580]
def g41px8 : List ℕ := [55589,55603,55615,55619,55637,55638,55656,55671,55671,55673,55674,55675,55691,55709,55710,55792,55807,55811,55813,56472,56473,56474,56477,56479,56485,56681,56682,56687,56693,56694,56706,56711,56712,56718,56745,56773,56779,56780,56782,56805,57104,57107,57114,57119,57159,57163,57173,57221,57239,57241,57247,57259,57584,57585,57587,57590,57629,57687,58006,58013,58014,58023,58144,58146,58169,58170,58189,58191,58193,58194,58199,58657,58884,58907,58909,58940,58975,58976,58979,59007,59009,59010,59011,59020,59041,59045,59058,59059,59063,59064,59073,59075,59112,59141,59166,59167,59219,59221,59357,59539,59605,59619,59620,60091,60099,60123,60126,60249,60570,60615,60617,60620,60620,60630,60631,60637,60640,60642,60645,60659,60679,60697,60698,60703,60723,61291,61331,61379,61381,61383,61386,61460,61460,61463,61469,61470,61470,61493,61507,61519,61523,61523,61525,61627,61628,62119,62123,62129,62130,62131,62132,62135,62136,62137,62458,62458,62459,62467,62472,62491,62497,62581,62590,62594,62617,62620,62643,62921,62927,62965,63048,63054,63353,63391,63392,63393,63409,63576,63587,63588,63595,63597,63599,63646,63647,63649,63659,63660,63665,63665,63687,63689,64540,64545,64553,64558,64566,64779,64779,64780]
def g41px9 : List ℕ := [64781,64876,64877,64911,64919,64920,65098,65099,65141,65147,65163,65167,65171,65371,65373,65373,65380,65390,65437,65442,65447,65504,65518,65519,65556,65563,65575,65579,65580,65581,65582,65807,67343,67349,67353,67360,67363,67399,67405,67405,67421,67477,67678,67683,67730,67732,67740,67927,68701,68704,68705,68711,68712,68713,68714,68715,68729,68740,68743,68761,68767,69109,69143,69144,69146,69147,69333,69991,69997,70001,70003,70099,70111,70841,70843,70849,70851,70877,70879,71316,71317,71327,71328,71707,71708,71784,71785,71786,71799,71807,71809,71820,71821,71840,71841,71876,71978,71980,71981,71983,72006,72043,72046,72046,72051,72053,72060,72161,72163,72165,72167,72168,72210,73476,73483,73502,73521,73547,73549,73556,73560,73560,73561,73563,73571,73573,73589,73605,73606,73606,73609,74118,74143,74159,74165,74165,74167,74195,74195,74201,74293,74294,74305,74305,74311,74333,74334,74347,74419,74424,74425,74426,74430,74441,74442,74449,75323,75325,75327,75327,75361,75361,75367,75533,75539,75541,75552,75553,75565,75576,75614,76536,76713,77160,77190,77213,77214,77259,77261,77263,77265,77267,77269,77273,77275,77285,77462,77463,77477,77479,77509,77513,77539,77557,77558,77558,77605,77605,77611,77640]
def g41px10 : List ℕ := [77640,77641,77644,77647,77649,77649,77659,78690,78696,78697,78774,78775,78778,78787,78791,78793,78793,78795,78797,79811,80145,80147,80164,80172,80173,80177,80184,80619,80626,80627,80629,80665,80665,80668,80674,80760,80760,80761,80766,80769,80775,80777,80779,80780,81001,81003,81919,81925,81926,81937,81960,81965,81966,82009,82012,82124,82721,82722,82723,82726,82727,83202,83203,83204,83339,83340,83352,83356,83360,83369,83370,83407,83412,83425,83549,84045,84047,84051,84053,84389,84401,84405,84421,84422,84422,84429,84431,84435,84436,84449,84649,84653,84665,84686,84690,84708,84747,84751,84753,85021,85025,85091,85146,85223,86239,86241,86241,86242,86351,86371,87009,87030,87103,87115,87115,87119,87121,87129,87164,87175,87178,87234,87251,87252,87253,87255,87291,87403,87407,87414,87421,87481,87490,87505,87517,87520,87523,87535,87538,87539,87547,87553,87555,87575,87587,88789,88873,88877,88893,88910,89083,89087,89101,89102,89102,89115,89119,89120,89778,89779,89783,89790,89794,89794,89796,89809,89815,89815,89819,89820,89889,89913,89947,89959,89975,89977,90197,90793,91124,91126,91127,91139,92107,92111,92112,92143,92177,92179,92189,92190,92190,92191,92192,92196,92203,92204,92208,92219,92251,92253]
def g41px11 : List ℕ := [92295,92295,92529,92530,92540,92547,92550,92550,92551,92567,92569,92620,92627,92631,92637,92638,92647,92760,92767,92785,93051,93075,94282,94327,94331,94332,94341,94419,94421,94468,94529,94531,94535,94543,94545,94550,94556,94556,94561,94563,94572,95257,95260,95261,95264,95265,95358,95364,95381,95381,95382,95392,95436,95438,95467,95469,95524,95524,95527,95535,95539,95701,95703,95703,96737,96747,96756,96810,96979,96985,96989,97359,97367,97373,97841,97842,97843,98343,98345,98345,98362,98364,98369,98711,98713,98729,98760,99078,99083,99085,99667,99707,99708,99750,100142,100183,100189,100191,100275,100297,100391,100393,100415,101050,101081,101101,101477,101479,101480,101863,101864,101868,101869,101873,101878,102011,102018,102043,102048,102197,102201,102222,102229,102233,102235,102235,102397,103385,103387,103389,103389,103391,103409,103446,103549,103550,103560,103963,103967,103969,103979,103991,104013,104085,104087,104089,104593,104595,104681,105357,105359,105360,105366,105367,105373,105374,105375,105378,105386,105386,105434,105440,105444,106079,106120,106120,106121,106260,106261,106267,106267,106318,106319,106320,106349,106440,106530,106531,106645,106661,106662,106853,106855,106858,106861,107670,107687,107692,107693,107695,107695,107706,107965,107965,107967,107970,107971,107973,107981,107999]
def g41px12 : List ℕ := [108004,108007,108011,108020,108023,108030,108061,108064,108069,108075,108079,108089,108127,108170,108171,108179,108185,108187,108875,108940,108943,108945,108946,108953,108955,109063,109356,109363,109383,110501,110556,110557,110560,110561,110563,110567,110569,110572,110917,110920,111337,111341,111439,111441,111443,111486,111487,111491,111623,111625,111628,111731,111733,112901,112902,112905,112917,112919,112920,112930,112944,112955,112955,112996,112997,113004,113080,113081,113083,113085,113085,113089,113091,113111,113113,113117,113123,113124,113126,113354,113355,113529,113537,113557,113560,113712,113717,114593,114595,114632,114641,115123,115125,115588,115597,115598,115630,115657,115763,115764,115765,115771,115777,115781,115782,115783,115785,115804,115805,115805,115823,115830,115831,116435,116435,116437,116440,116443,116460,116460,116461,116478,116676,116698,117650,117656,117671,117675,117684,117762,117773,117774,117777,118033,118035,118040,118043,118044,118057,118059,118059,118061,118081,118082,118082,118343,119033,119035,119659,119662,119665,119665,119669,119677,119687,119699,119700,119714,119715,119718,119723,119735,119735,119737,120276,120277,120645,120645,120647,121280,121283,121303,121303,121308,121321,121327,121429,121439,121842,121909,121946,122026,122027,122029,122031,122471,122474,122475,122485,122485,122816,122819,122832,122833,122839,123372,123377,123379,124085,124085]
def g41px13 : List ℕ := [124117,124120,124131,124693,125507,125509,125904,125905,125911,125918,125921,126001,126004,126005,126005,126011,126013,126015,126016,126019,126199,127289,127579,127583,127585,127591,127655,127657,127658,127658,127803,128370,128467,128469,128470,128473,128819,128833,128835,128835,128903,128905,128908,128939,128940,128941,128961,128964,130169,130196,130199,130200,130220,130423,130424,130455,130457,130468,130473,130587,130611,130619,130620,130621,130624,130626,131670,131687,131698,131700,132257,132258,132328,132329,133271,133276,133276,133277,133279,134591,134592,134600,134602,134603,134681,134685,134691,134694,134695,134730,135173,135209,136207,136213,136303,136305,136306,136319,136325,136333,136337,136338,136340,137802,137849,137867,137883,137885,137907,137907,137909,139230,139241,139272,139273,139297,139309,139332,139333,139339,139361,139591,141209,141667,141677,141679,141687,143107,143261,143329,143350,143352,143460,143461,143463,143480,143483,143501,143503,143507,143507,143509,143519,143567,143568,143569,143570,145417,145423,145425,145431,145856,145860,145963,145964,145965,146011,146047,146050,146051,146055,146059,146063,146148,146150,146160,146161,147062,147073,147095,147095,147105,147114,147117,147117,147120,148135,148367,148368,148370,148379,148393,148403,148625,148627,148667,148691,148850,148852,148852,148853,148857,148859,148860,148867,148869,148873,148913,148915,148921]
def g41px14 : List ℕ := [148925,148927,148928,148931,148933,148940,149011,149016,149050,149053,149055,149056,149057,149059,150833,150864,150865,150881,150883,150885,150887,150889,150892,150893,150961,151151,151151,151152,151157,151169,151201,151213,151232,151235,151237,151241,151242,151242,151247,151248,151272,151279,153244,153254,153353,153405,153405,153414,153437,153439,153439,153439,153443,153444,153476,153487,153511,154571,155298,155324,155327,155363,155363,155568,157036,157046,157049,157150,157150,157157,157176,157207,157209,157217,157251,157251,157253,157263,157263,157267,157271,157273,157274,157279,157291,157294,157302,157335,157358,157360,157476,157482,157483,157504,157505,157508,157519,157543,157548,157550,157559,157571,157619,157619,157635,159094,159113,159114,159115,159119,159120,160341,160341,160343,160344,160347,160356,160357,160367,160453,160488,160531,160591,160599,160603,160605,160637,160645,161453,161458,161469,161483,161503,161510,161520,161520,161521,163725,163733,163734,163771,163835,163845,163847,163850,163878,163878,163898,163904,163920,163950,163955,163959,163959,164021,164021,164021,164023,164032,164034,164084,164088,164112,164115,164173,165443,165510,166584,166590,166595,166595,166597,166601,166603,166609,166611,166643,166657,166679,166680,166703,166704,166719,166739,166740,166740,166779,166781,166909,166911,166914,166915,166967,166985,166987,167013,167013,167017,167018,167021]
def g41px15 : List ℕ := [167022,167023,167071,167077,167098,167098,167107,167112,167113,167117,167124,167238,168899,168900,168935,169003,169470,169477,170021,170177,170179,170181,170183,170184,170187,170187,170259,170335,170335,170341,170345,170351,170353,170366,170369,171467,171469,172147,172150,172152,172198,172205,172205,172213,172259,172279,172305,172312,172321,172329,172553,172560,172560,172561,172568,172589,172596,172597,172601,173641,173646,173647,173650,173992,173993,173994,174017,174045,174047,174067,174251,174251,174257,174279,174281,174405,174406,174406,174407,174431,174432,174443,174524,174525,175753,175827,175827,175909,176008,176013,176015,176017,176041,176042,176111,176150,176153,176154,176179,176201,176297,176317,176327,176328,176329,176333,176351,176352,176353,176369,176383,176386,176389,176544,177739,177785,177787,177788,177795,178066,178069,178087,178087,178089,178089,178437,178439,178450,179493,179493,179515,179519,179571,179573,179579,179586,179588,179588,179591,179592,179623,179645,179657,179658,179659,179660,179662,179687,179689,179690,179717,179718,179945,179945,179950,179951,180115,180125,180159,180170,180177,180177,180179,180211,181844,181913,181919,181926,181927,181929,181930,181951,181957,182001,182001,182009,182011,182077,182099,182100,182100,182107,182111,182229,182233,182234,182239,182243,182245,182252,182259,182259,182260,182261,182339,182413,182413,182417,182423,182614]
def g41px16 : List ℕ := [182637,182637,182639,182640,182641,182642,182657,182659,182664,182665,182676,182681,182682,184149,184153,184157,184161,184186,184187,184189,184191,184224,184230,184314,184333,184485,184485,184509,184520,184522,184553,185518,185519,185526,185531,185536,185538,185542,185651,185664,185677,185693,185735,186095,186103,186144,186147,186225,186227,186228,188298,188649,188677,188790,188820,188827,188911,188914,188925,188939,188940,188983,188985,189006,189007,189007,189010,189011,189012,189135,189138,189144,189145,189145,189223,189267,190520,190523,190528,190529,190530,190573,190577,190607,190610,190610,190613,190617,190645,191424,191429,191429,191429,191430,191430,191436,192097,192225,192229,192300,192577,193597,193599,193601,193619,193660,193674,193695,193741,193743,193749,193751,193757,194713,195887,195907,195908,195912,195913,195929,195965,195967,196724,196725,196726,196991,196993,197253,197257,197520,197547,197550,198251,198387,198390,199308,199580,199595,199598,199600,199601,199614,199669,199745,199753,199758,199777,200361,200363,200371,200381,200382,200569,201683,201757,201761,201761,201761,201881,201885,201900,201900,201903,202973,202981,202982,203016,203207,203220,203278,203290,203504,203606,203609,203609,203754,204248,205817,205920,205933,205933,205947,205949,205957,206021,206039,206047,206051,206052,206057,206153,206154,206170,206177,207424,207441,207920,207931,207941,207944]
def g41px17 : List ℕ := [207947,207966,207971,207973,208032,208034,208034,208046,209370,209374,209393,209401,209409,209415,209780,209797,209797,210084,210097,210098,210143,210144,210145,210145,210150,210169,210184,210187,211187,211190,213091,213092,213094,213095,213173,213174,213180,213187,213319,213323,213713,213788,213855,213943,213947,213948,213949,213969,213973,213984,213989,214007,214363,214380,214399,216500,216504,216505,216530,216540,216543,216545,216546,216562,216566,216568,216640,216641,216645,216649,216717,216717,216717,216719,216726,216731,216743,216744,216746,216901,216905,216905,217161,217163,217165,217168,219356,219360,219361,219384,219407,219433,219564,219582,219613,219619,219625,219721,220663,220665,220667,220673,220680,220680,220709,220710,220719,220742,220745,220747,220748,220782,220783,220785,220789,220792,220792,222836,222836,222852,222882,222913,222915,222918,222919,222941,222953,222955,222977,222979,222981,223002,223049,223051,223217,223223,223241,223253,223256,223258,223262,223272,223273,223275,223277,223278,225285,225503,225509,227066,227120,227124,227125,227153,227154,227159,227160,227160,227167,227217,227217,227219,227220,227222,227251,227254,227255,227371,227375,228195,228197,228199,228201,228280,228294,228299,228300,228400,228409,228416,229487,229691,229711,229712,229716,229749,229753,229759,229763,229767,229768,229771,230253,230253,230299,230299,230299,230325,230336,230338]
def g41px18 : List ℕ := [231268,231268,231269,231270,231271,231287,231287,231323,231347,231349,231350,231357,232791,232798,232841,232841,232841,232861,232870,232871,232877,232919,232920,232920,232921,232921,232947,232959,232961,233021,233035,233069,233070,233073,233083,233085,233088,233112,233151,233155,234311,234710,234710,234713,234938,236282,236448,236460,236461,236641,236645,236645,236659,236699,236701,236713,236715,236716,236716,236720,236723,236726,236729,238150,238151,238157,238159,238625,238627,238639,238673,238680,238691,238693,238702,239383,239387,239395,239423,239428,239429,239431,239436,240491,240492,241248,241249,241251,241251,241251,241253,241254,241281,241281,241290,241290,241291,241293,241298,241310,242971,243073,243075,243087,243109,243110,244154,244217,244218,244237,244283,244283,244290,244291,244297,244300,244311,244311,244313,244320,244377,245511,245513,245514,245519,245521,245747,245752,245759,245771,246119,247687,247918,247974,247975,248041,248077,248094,248095,248130,248161,248166,248167,248170,248171,248431,248441,248444,248533,248535,248535,248537,248542,248577,248616,248620,248677,251040,251043,251045,251045,251057,251063,251120,251140,251143,251149,251159,251171,251174,251175,251177,251808,251831,251833,251937,251939,251940,251941,251971,252001,252008,252139,253423,253425,253427,253428,253481,253487,253487,253487,253526,253528,253531,253536,253537,253550,253553,253561,253598]
def g41px19 : List ℕ := [253607,253609,253611,253633,253635,253639,253644,253751,253759,253759,253759,253769,254646,254659,254660,254663,254665,254670,254670,254676,254688,254694,254695,254696,254762,254771,254771,254771,255589,255590,255594,255649,255659,255667,255668,255841,255847,255851,255852,255900,255905,255906,255917,255918,255918,255944,255947,255961,255969,255970,255970,255971,256873,256877,256882,256886,256887,256887,256900,257853,257857,257861,257863,257981,257987,257989,258013,258100,258101,258104,258107,258109,258218,258225,258401,258403,258407,258419,259116,259577,259581,259583,259602,259619,259621,259623,259624,260964,261337,261345,261347,261352,261353,261520,261520,261971,261973,261975,262015,262016]
def g41p := g41px0 ++ g41px1 ++ g41px2 ++ g41px3 ++ g41px4 ++ g41px5 ++ g41px6 ++ g41px7 ++ g41px8 ++ g41px9 ++ g41px10 ++ g41px11 ++ g41px12 ++ g41px13 ++ g41px14 ++ g41px15 ++ g41px16 ++ g41px17 ++ g41px18 ++ g41px19
def g41mx0 : List ℕ := [3649,3651,3653,3666,3667,3669,3713,3747,3749,3754,3755,3758,3777,3778,3810,3811,3866,3867,3869,3873,3899,3901,3902,3903,3959,3961,3977,3979,3981,3985,3986,3998,4033,4034,4045,4061,4096,4096,4096,4117,4121,4145,4182,4183,4186,4187,4189,4197,4198,4281,4282,4286,4287,4307,4309,4317,4321,4322,4386,4387,4389,4417,4427,4429,4474,4478,4479,4487,4502,4535,4537,4538,4577,4578,4579,4602,4633,4682,4686,4687,4690,4702,4710,4711,4713,4714,4747,4749,4758,4763,4765,4766,4771,4777,4778,4781,4822,4837,4841,4843,4845,4846,4847,4849,4853,4857,4863,4885,5065,5071,5095,5097,5098,5106,5115,5170,5191,5195,5226,5267,5269,5270,5318,5321,5330,5331,5354,5357,5358,5359,5361,5367,5371,5374,5377,5378,5434,5435,5465,5545,5587,5590,5601,5602,5603,5609,5613,5617,5619,5638,5677,5731,5759,5761,5773,5774,5777,5917,5921,5935,5937,5938,5942,5971,5999,6001,6002,6005,6023,6046,6051,6118,6119,6167,6169,6189,6193,6242,6243,6245,6334,6341,6342,6405,6406,6407,6433,6434,6437,6438,6439,6443,6445,6503,6505,6506,6509,6515,6518,6542]
def g41mx1 : List ℕ := [6545,6598,6614,6617,6623,6626,6629,6639,6641,6671,6729,6751,6753,6801,6810,6814,6821,6893,6902,6905,6934,6938,6941,6942,6943,7033,7034,7035,7037,7063,7066,7067,7071,7073,7082,7095,7097,7099,7115,7117,7118,7135,7142,7143,7145,7147,7149,7157,7166,7167,7169,7170,7171,7233,7234,7235,7271,7273,7279,7295,7324,7327,7391,7397,7401,7403,7409,7423,7427,7444,7445,7447,7617,7619,7620,7628,7629,7631,7633,7665,7739,7783,7787,7788,7801,7804,7813,7863,7905,7915,7916,7917,7979,7985,7988,7989,7991,7996,7997,7999,8003,8004,8005,8033,8035,8049,8051,8052,8061,8063,8065,8067,8068,8079,8135,8137,8139,8140,8141,8143,8149,8151,8153,8157,8159,8192,8213,8335,8340,8341,8345,8347,8348,8351,8359,8372,8373,8403,8409,8411,8417,8484,8485,8489,8491,8499,8507,8511,8551,8553,8557,8561,8572,8921,8948,9073,9076,9077,9079,9083,9123,9124,9179,9253,9364,9365,9388,9389,9508,9509,9527,9529,9532,9561,9563,9569,9571,9572,9573,9577,9667,9668,9673,9763,9764,9985,9987,9991,9993,9995,9997,10001,10003,10021,10031,10033,10124,10219,10220,10221]
def g41mx2 : List ℕ := [10231,10372,10380,10381,10383,10405,10407,10409,10411,10417,10447,10451,10452,10497,10545,10547,10553,10555,10556,10583,10588,10660,10661,10671,10673,10679,10681,10684,10685,10716,10717,10721,10749,10751,10757,10779,10813,10815,10817,10819,10823,10828,10851,10852,10964,10967,10969,11015,11017,11020,11021,11189,11202,11203,11204,11207,11209,11212,11215,11219,11233,11237,11238,11335,11345,11348,11389,11406,11548,11591,11603,11663,11665,11668,11669,11673,11676,11708,11709,11759,11761,11763,11876,11879,11884,11885,12006,12079,12083,12084,12085,12092,12210,12234,12235,12236,12319,12335,12367,12371,12678,12679,12681,12683,12684,12786,12787,12847,12851,12876,12877,12881,12884,13084,13085,13213,13253,13285,13289,13333,13355,13361,13385,13388,13391,13393,13435,13436,13437,13439,13445,13455,13459,13507,13565,13566,13585,13590,13596,13603,13609,13645,13663,13667,13668,13804,13819,13828,13853,13854,13961,13980,13987,13993,14041,14044,14046,14047,14103,14105,14106,14111,14113,14116,14117,14123,14124,14129,14130,14131,14132,14139,14140,14141,14142,14191,14213,14219,14227,14228,14236,14237,14238,14239,14261,14262,14263,14268,14269,14273,14274,14285,14286,14299,14311,14373,14377,14382,14383,14394]
def g41mx3 : List ℕ := [14395,14471,14473,14477,14485,14488,14513,14517,14527,14531,14623,14693,14981,14989,14999,15001,15003,15005,15011,15019,15021,15023,15049,15253,15256,15510,15576,15577,15611,15613,15713,15720,15721,15723,15726,15834,15835,15839,15944,15947,15949,15955,15990,15993,16003,16009,16013,16019,16021,16024,16026,16105,16109,16110,16122,16123,16182,16283,16285,16291,16295,16296,16297,16299,16309,16312,16313,16314,16384,16445,16446,16506,16507,16536,16537,16667,16669,16727,16728,16734,16735,16739,16751,16753,16757,16781,16782,16783,16793,16795,16799,16801,16803,16805,16806,16865,16873,16877,17112,17113,17153,17267,17269,17279,17281,17285,17288,17699,17701,17705,17778,17779,17803,17811,17813,17814,17826,17880,17896,17897,17915,18138,18157,18349,18359,18659,18666,18667,18670,18677,18712,18727,18728,18729,18730,18739,18747,18761,18770,18775,18776,18779,18781,18783,18847,18850,18851,18853,18857,18871,18881,18885,18891,18893,18991,18999,19003,19016,19017,19019,19021,19025,19026,19027,19048,19049,19050,19127,19155,19179,19193,19254,19288,19336,19337,19351,19361,19367,19369,19651,19657,19679,19909,19933,20203,20321,20440,20610,20633,20651,20653,20670,20671,20673,20675,20701,20706,20803,20819,20821]
def g41mx4 : List ℕ := [20827,20830,20831,20833,20863,20872,20997,21105,21113,21135,21137,21293,21339,21343,21345,21350,21354,21368,21370,21426,21427,21429,21430,21431,21432,21443,21447,21457,21461,21464,21479,21480,21486,21699,21703,21704,21705,21709,21959,21969,21971,21972,22210,22216,22217,22219,22223,22339,22376,22408,22417,22423,22424,22425,22427,22428,22429,22430,22553,22559,22823,22888,22889,22890,22891,22897,22991,23243,23261,23263,23265,23267,23383,23389,23390,23407,23410,23411,23412,23413,23423,23425,23430,23470,23483,23496,23505,23507,23513,23519,23521,23525,23527,23713,23715,23717,23736,23737,24012,24175,24184,24193,24195,24201,24209,24227,24269,24275,24277,24287,24289,24293,24296,24301,24307,24323,24324,24349,24405,24437,24449,24450,24453,24461,24463,24468,24471,24472,24607,24641,24643,24650,24653,24667,24669,24670,24675,24780,24804,25007,25009,25027,25030,25044,25050,25381,25389,25390,25395,25397,25399,25510,25511,25529,25530,25533,25570,25572,25573,25575,25858,25859,25975,25979,26577,26584,26587,26590,26653,26655,26664,26667,26670,26671,26805,26807,26870,26872,26916,26917,27137,27151,27161,27163,27165,27169,27170,27171,27173,27190,27193,27195,27204,27207,27229,27319,27323,27325,27343,27345]
def g41mx5 : List ℕ := [27372,27373,27384,27390,27510,27563,27564,27608,27719,27721,27725,27732,28009,28010,28013,28014,28095,28141,28157,28159,28210,28213,28216,28243,28261,28264,28273,28275,28339,28385,28520,28521,28523,28524,28531,28536,28770,28781,28783,28788,28920,28945,28966,28967,28969,28970,28993,28997,28999,29001,29296,29302,29329,29552,29554,29597,29604,29609,29694,29699,29707,29709,29710,29825,29850,29861,29904,29907,29909,29968,29969,29979,29987,29993,29995,29999,30001,30002,30007,30009,30010,30025,30041,30043,30045,30064,30065,30067,30255,30387,30439,30590,30607,30608,30612,30619,30623,31421,31429,31452,31453,31457,31458,31459,31463,31631,31637,31639,31654,31669,31670,31673,31681,31711,31764,31766,31822,31888,31925,31934,31935,31937,31943,31949,31951,31952,31980,31984,31987,32017,32018,32025,32046,32047,32048,32170,32171,32201,32210,32225,32247,32290,32291,32293,32295,32768,33222,33230,33237,33239,33241,33243,33246,33259,33451,33456,33731,33747,33959,33989,33990,33991,33993,33996,34002,34003,34005,34009,34050,34051,34109,34117,34118,34121,34229,34230,34230,34247,34249,35041,35042,35046,35047,35049,35315,35347,35350,35376,35377,35628,35647,35650,35652,35653,35655,35657,35667,35669,35670,35683]
def g41mx6 : List ℕ := [35686,35687,35689,35714,35715,35723,35728,35742,35743,35745,35770,35783,35789,35813,35821,35824,35825,35829,35830,36183,36199,36203,36240,36257,36259,36289,36306,36311,36331,36368,36371,36409,36413,36419,36733,37481,37488,37740,37759,37763,37773,37775,38027,38028,38029,38031,38032,38033,38034,38038,38043,38045,38052,38066,38075,38093,38100,38111,38131,38137,38140,38141,38147,38413,38419,38430,38441,38443,38519,38529,38531,38551,38575,38576,38587,39037,39059,39073,39074,39337,40029,40054,40057,40060,40069,40080,40081,40297,40301,40302,40303,40306,40307,40308,40309,40311,40315,40319,40321,40325,40326,40327,40331,40332,40333,40336,40365,40367,40374,40379,40409,40477,40668,40669,40670,40673,40675,40681,40727,40741,40755,40757,40785,40797,40811,41347,41370,41380,41488,41559,41563,41567,41575,42372,42609,42633,42636,42640,42820,42827,42857,42858,42871,42877,42878,42881,42893,42894,43033,43163,43164,43169,43171,43185,43230,43231,43248,43249,43259,43260,43260,43297,43362,43363,43365,43367,43369,43376,43380,43469,43472,43751,43752,43843,43847,43849,43860,43861,43871,43873,44374,44377,44413,44415,44429,44431,44432,44437,44441,44445,44837,44860,44861,45049,45071,45097,45100,45109,45111,45113]
def g41mx7 : List ℕ := [45115,45401,45402,45584,45611,45616,45623,45624,45626,45629,45913,45914,45915,45919,45923,45931,45940,46037,46043,46046,46046,46940,46970,46973,46975,46977,46979,46987,46992,47021,47023,47024,47026,47034,47039,47474,47477,47479,47481,47483,47487,47489,47505,48022,48045,48047,48062,48067,48070,48071,48072,48233,48235,48237,48243,48246,48253,48255,48295,48315,48317,48319,48325,48329,48330,48331,48335,48336,48368,48725,48726,48931,48936,48939,48940,48941,48942,48943,48944,49320,49335,49337,49338,49349,49351,49357,49885,49907,49909,49910,49969,49985,49986,50006,50009,50015,50258,50259,50512,50523,50620,50621,50622,50622,50640,50641,50645,50681,50693,50699,50704,50719,50731,50733,50736,50737,50739,50749,50761,50927,51096,51097,51100,51101,51765,51765,51811,51822,51823,51855,52035,52037,52045,52048,52115,52139,52140,52141,52343,52481,52483,52485,52487,53305,53306,53313,53319,53321,53339,53340,53340,53341,53351,53357,53369,53405,53406,53423,53425,53427,53430,53433,53493,53495,53563,53564,53565,53579,53580,53744,53745,53749,53753,53755,54081,54159,54162,54211,54215,54224,54227,54230,54233,54256,54259,54260,54262,54264,55020,55041,55067,55100,55422,55423,55427,55431,55459,55464,55483,55494]
def g41mx8 : List ℕ := [55495,55497,55510,55577,55979,56001,56020,56023,56027,56028,56029,56067,56070,56070,56071,56075,56078,56159,56166,56184,56186,56187,56190,56191,56241,56245,56257,56279,56280,56281,56322,56323,56329,56351,56429,56466,56471,56675,56679,57023,57025,57030,57046,57049,57051,57053,57057,57057,57057,57067,57438,57439,57479,57483,57484,57486,57486,57540,57553,57555,57580,57581,57932,57942,57971,57997,58001,58005,58507,58518,58519,58523,58525,58526,58530,58561,58597,58630,58637,58641,58643,58649,58650,58651,58656,58853,58859,58863,58871,58877,58878,58879,59537,59790,59818,59819,59825,59826,59827,59829,59849,59927,59967,59969,59970,59977,59980,60004,60005,60007,60023,60034,60082,60469,60479,60481,60491,60508,60517,60523,60563,60564,60566,60567,60569,61113,61180,61181,61182,61199,61201,61207,61209,61215,61215,61216,61220,61245,61247,61249,61273,61277,61279,61802,61807,61809,61811,61913,61925,61951,61958,62114,62118,62305,62334,62368,62369,62371,62373,62374,62397,62399,62411,62432,62437,62439,62442,62443,62447,62449,63233,63270,63270,63275,63294,63305,63306,63886,63887,63893,63895,63960,63961,63967,63968,64051,64062,64093,64096,64133,64147,64170,64179,64180,64209,64213,64215,64219,64249,64261]
def g41mx9 : List ℕ := [64291,64380,64392,64394,64397,64407,64409,64415,64416,64417,64420,64428,64429,64519,64523,64531,64775,64776,64777,65093,65097,65370,66235,66247,66251,66259,66260,66261,66330,66331,66425,66427,66430,66444,66461,66462,66495,66497,66507,66784,67011,67013,67015,67019,67283,67284,67286,67287,67298,67342,68339,68340,68341,68348,68377,68425,68429,68430,68436,68441,68442,68442,68461,69674,69718,69720,69721,69725,69727,69728,69729,69791,69795,69802,69982,69983,69990,70541,70565,70581,70595,70598,70711,70719,70723,70727,70767,70791,70811,70817,70818,70820,71214,71219,71225,71315,72549,72573,72575,72579,72581,72585,72587,72590,72593,72597,72601,72603,72604,72605,72608,72807,72831,72833,72835,72839,72845,72847,72849,72851,72855,72857,72863,73203,73211,73215,73217,73255,73261,73267,73281,73282,73301,73321,73349,73350,73359,73385,73389,73391,73393,73429,73993,74003,74025,74117,74983,74987,74988,75001,75005,75007,75009,75025,75060,75062,75067,75073,75077,75089,75090,75091,75096,75104,75105,75121,75124,75143,75204,75306,75957,75960,75961,75962,75964,76128,76142,76143,76200,76201,76280,76459,76499,76501,77107,77113,77117,77123,77129,77140,77146,77148,77149,77152,78024,78025,78026,78040,78065,78071]
def g41mx10 : List ℕ := [78072,78073,78097,78098,78107,78115,78117,78119,78299,78430,78431,78432,78433,78435,78474,78494,78503,78504,78505,78506,78639,78671,78677,78688,79526,79529,79534,79753,79762,79772,79775,79798,79799,80535,80553,80556,80564,80597,80610,80614,80616,81345,81391,81393,81396,81397,81400,81427,81434,81455,81480,81480,81487,81493,81495,81498,81503,81795,81797,81865,81917,82697,83124,83131,83132,83133,83135,83159,83163,83193,83195,83196,83197,83198,83881,83885,83887,83899,83917,83919,83958,83959,83960,83963,83965,83967,83972,83973,83975,83976,83977,84023,84025,84028,84030,84042,84043,84385,84387,85560,85561,85563,85569,85573,85759,85763,85789,86066,86097,86101,86105,86189,86226,86227,86231,86232,86237,86710,86731,86734,86803,86809,86811,86812,86816,86895,86897,86898,86899,86910,86918,86955,86967,87945,87947,87951,87953,88162,88163,88181,88183,88189,88201,88396,88409,88447,88457,88567,88577,88578,88579,88582,88585,88639,88706,88709,88710,88727,88739,88740,88767,88769,89485,89489,89495,89497,89509,89551,89570,89575,89581,89583,89721,89726,89727,89729,89746,90766,90767,90773,90782,91609,91613,91655,91657,91661,91663,91665,91667,91679,91680,91685,91689,91699,91702,91740,91795,91799,91858,91859]
def g41mx11 : List ℕ := [91861,91862,91865,91908,91913,91916,91917,91937,92074,92092,92092,92101,92103,93449,93450,93450,93451,93456,93661,93663,93664,93671,93673,93675,93676,93677,93733,93735,93737,93755,93786,93795,93799,93800,93850,93853,94197,94200,94247,94250,94267,94271,94281,94944,94945,94948,94957,94959,94992,95019,95060,95098,95099,95130,95172,95172,95174,96135,96135,96139,96140,96143,96144,96449,96510,96511,96541,96551,96563,96572,96630,96631,96634,96642,96660,96675,96677,96689,97356,97751,97753,97759,97760,97763,98217,98239,98309,98341,98701,98702,98705,98709,99650,99652,99653,99659,99660,100099,100128,100130,100135,100141,100765,100783,100879,100883,100890,100921,100926,100947,100947,100947,101014,101024,101045,101047,101049,101459,101461,101475,101855,102739,102743,102749,102750,102857,102865,102866,102867,102870,102905,102908,102917,103021,103031,103268,103277,103278,103283,103355,103365,103373,103375,103377,103381,103911,103935,103948,104453,104465,104592,105127,105133,105139,105146,105147,105215,105221,105222,105223,105224,105292,105293,105805,105807,105810,105820,105824,105841,105857,105859,105870,105880,105881,105882,106065,106069,106077,107383,107399,107400,107404,107413,107415,107415,107417,107431,107445,107445,107447,107488,107489,107490,107502,107502,107503,107505,107539,107542,107550]
def g41mx12 : List ℕ := [107551,107552,107560,107588,107590,107594,107597,107627,107629,107633,107664,107667,107668,107669,108520,108523,108524,108525,108527,108528,108548,108549,108570,108601,108839,108845,108847,108849,108853,109777,110093,110112,110115,110125,110141,110200,110211,110213,110353,110354,110357,110389,110390,110393,110906,110913,110915,110916,111251,111293,111297,111300,112150,112176,112434,112438,112439,112471,112476,112477,112480,112487,112489,112531,112550,112553,112557,112562,112567,112735,112746,112750,112751,112753,112770,112871,112873,112875,112883,112891,114061,114065,114071,114072,114092,114093,114095,114096,114097,114102,114119,114139,114187,114189,114192,114449,114450,114514,114516,114517,114565,114569,114976,115009,115010,115115,115566,115567,116215,116219,116223,116227,116235,116323,116324,116325,116327,117051,117052,117083,117093,117095,117096,117125,117131,117139,117145,117147,117150,117151,117154,117179,117208,117260,117263,117301,117305,117312,117348,117349,117350,117480,117481,117493,117647,117648,119007,119009,119011,119015,119029,119031,119401,119411,119479,119488,119510,119510,119605,119609,119629,119650,119652,119655,120073,120075,120076,120162,120179,120180,120195,120207,120217,120993,120995,120996,121132,121135,121211,121212,121213,121217,121220,121223,121227,121770,121830,121836,121836,121837,121839,122431,122432,122463,122465,123354,123354,123357,123359,123363]
def g41mx13 : List ℕ := [123365,123900,123907,123938,123947,124020,124027,124038,124062,124063,124080,124081,124677,125161,126600,126629,126630,126677,126680,126689,126701,126730,126911,127003,127009,127013,127019,127023,127027,127028,127101,127110,127111,127116,127117,127201,128143,128185,128284,128310,128310,128316,128317,129377,129391,129393,129394,129397,129703,129791,129809,129821,129839,129857,129869,129870,129875,130133,130134,130135,130138,130139,130140,131072,131072,131072,131072,131072,131072,131072,131147,131208,131573,131580,131594,131602,131603,131607,131609,131613,131615,133952,133957,134026,134027,134038,134255,134256,134567,134568,134571,134572,134574,134575,134579,134580,134589,134589,135954,135959,135960,135966,135973,135975,136022,136085,136185,136206,137324,137325,137327,137328,137329,137347,137793,137801,138660,138705,138709,138712,138713,138769,138773,138781,139211,139213,140579,140580,141078,141143,141149,141205,142447,142450,142450,142451,142488,142489,142512,142515,142519,143091,143106,144690,144690,144690,144691,144697,144716,144725,144729,144945,144960,145169,145171,145181,145183,145187,145206,145241,145244,145250,145339,145340,145367,145375,145380,145405,146832,146981,147888,147889,147895,147900,147901,147904,147906,147907,147910,147911,147947,147959,147960,147975,147983,147984,147985,147989,147994,148005,148005,148007,148020,148039,148044,148045,148053,148057,148115,148117]
def g41mx14 : List ℕ := [148118,148129,148133,148134,149833,149835,149917,149927,149929,149930,149951,149952,149989,150010,150017,150018,150024,150029,150035,150037,150049,150050,150146,150149,150195,150195,150278,150281,150283,150341,150349,150360,150361,150550,150553,150825,152071,152108,152116,152117,152122,152125,152128,152129,152153,152161,152175,152177,152178,152208,152284,152353,152355,152357,152359,152766,152771,152775,153239,154514,154517,154527,154535,154570,155287,155295,155295,155297,156337,156341,156345,156399,156400,156407,156411,156413,156426,156450,156450,156479,156480,156525,156573,156618,156995,156996,156998,157001,157003,157006,157009,157010,157012,157014,157015,157029,158340,158345,158350,158353,158355,158616,158620,158717,158725,158730,158737,158746,159040,159041,159042,159043,159050,159052,159053,159055,159063,159065,159067,159068,159068,159069,159077,159087,159093,160281,160284,160290,160291,160299,161450,162245,162247,162250,162254,162337,162341,162373,162403,162412,162427,162429,162435,162454,162477,162479,162487,162521,162660,162667,162680,162794,162797,162800,162803,163392,163723,164875,164879,164880,164903,164945,164950,164951,164970,164971,165125,165127,165129,165242,165242,165300,165307,165308,166195,166198,166199,166205,166211,166213,166214,166215,166217,166218,166231,166232,166236,166264,166265,166266,166269,166279,166281,166293,166397,166512,166513,166530,166531,166537]
def g41mx15 : List ℕ := [166539,166553,166556,166559,167963,168003,168217,168223,168225,168245,168363,168366,168367,168373,168374,168552,168563,168570,168583,168587,168593,168616,168723,168797,168799,168815,168816,168825,168843,168891,171127,171143,171144,171145,171150,171150,171153,171281,171288,171289,171290,171390,171397,171398,171419,171420,171421,171432,171433,171437,171443,171445,171451,171456,172132,172141,172146,173325,173327,173333,173337,173339,173345,173411,173414,173419,173420,173420,173421,173423,173424,173425,173461,173462,173468,173632,173633,173639,175218,175219,175223,175224,175230,175234,175245,175249,175355,175387,175424,175425,175427,175439,175440,175444,175469,175471,175476,175477,175479,175505,175507,175517,175578,175583,175590,175591,175751,175752,177375,177377,177378,177378,177389,177391,177393,177395,177420,177619,177630,177641,177643,177650,177652,177653,177661,177667,177684,177728,177730,177731,177733,177735,177738,179138,179140,179141,179166,179171,179177,179191,179258,179265,179265,179265,179267,179310,179377,179449,179452,179455,179457,179459,179490,179492,180880,180881,180901,180902,180903,180906,180913,180915,180919,180923,180931,180933,180957,180974,180978,180979,180999,181013,181015,181018,181177,181481,181482,181483,181487,181489,181494,181512,181516,181520,181530,181532,181545,181545,181546,181547,181564,181566,181568,181569,181579,181583,181585,181589,181591,181840]
def g41mx16 : List ℕ := [183358,183360,183369,183371,183493,183635,183641,183643,183645,183645,183647,183648,183649,183657,183660,183673,183686,183751,183787,183789,183791,183804,183807,183820,183821,183857,183865,183870,183893,183899,183931,183957,183967,183995,183997,184129,184132,184141,184142,184145,184148,185465,185473,185475,185490,185497,185500,185501,185516,186979,186983,186997,187002,187320,187326,187328,187329,187342,187440,188094,188096,188099,188104,188105,188123,188129,188131,188136,188220,188232,188297,189943,189945,190060,190086,190087,190091,190095,190100,190109,190115,190120,190141,190144,190145,190164,190168,190170,190365,190447,190449,190451,190453,190458,190459,190465,190468,190469,190483,190517,190519,191401,191417,191419,193251,193253,193260,193269,193279,193344,193347,193351,193354,193361,193378,193489,193503,194449,194459,194607,194624,194627,194649,194651,195868,196630,196632,196638,196639,196650,196651,196655,196683,196720,196723,198220,198240,198246,198246,199117,199134,199137,199139,199140,199141,199177,199231,199295,199299,199300,199304,199307,201246,201259,201277,201280,201285,201293,201300,201300,201381,201383,201384,201395,201516,201529,201530,201541,202590,202711,202791,202802,202805,202816,202904,202944,202945,204951,204997,204999,205003,205011,205013,205021,205027,205045,205051,205059,205296,205301,205304,205309,205344,205351,205378,205380,205380,205411,206849,206850]
def g41mx17 : List ℕ := [206851,206857,206859,206861,206864,206873,206878,207423,208783,208824,208851,208853,208865,209053,209107,209109,209110,209113,209115,209116,209137,209138,209151,209154,209182,209184,209325,209329,209352,209352,211038,211120,211121,211123,211173,212130,212135,212137,212154,212157,212819,212820,212849,212850,212862,212863,212971,212975,212977,213089,215084,215107,215118,215118,215119,215120,215177,215213,215215,215215,215217,215219,215221,215232,215233,215237,215266,215267,215269,215328,215336,215339,215346,215349,216006,216353,216357,216443,216450,216457,216480,217835,217836,217875,217877,217889,217891,217930,217976,218011,218027,218038,218039,218054,218063,218064,218694,218698,219179,219201,219214,219215,219236,219239,219245,219249,219345,219347,220661,220662,221476,221667,221694,221697,221699,221787,221791,221794,221803,221865,221867,221869,221870,221889,221974,221976,221977,221979,221983,221995,222040,222225,222229,222251,222307,222309,222310,222473,222475,222479,222481,222491,222833,222835,223992,223993,223996,224714,224732,224733,224736,224748,224753,224862,225063,225127,225213,225215,225240,226964,226983,227008,227009,227040,227042,227043,227044,227052,228072,228073,228075,228076,228091,228094,228101,228119,228120,228121,228162,228165,228167,228168,228169,228179,228184,228185,228186,228187,228191,228192,229307,229429,229431,229454,229457,229464,229482,229482,231049,231061]
def g41mx18 : List ℕ := [231065,231071,231077,231078,231084,231089,231101,231117,231127,231137,231146,231147,231151,231157,231158,231159,231252,231254,231265,232329,232330,232348,232349,232351,232353,232356,232361,232405,232483,232484,232485,232489,232783,232787,233817,233819,233827,233833,233834,233849,233893,233900,234004,234005,234013,234059,234062,234078,234079,234100,234101,234102,234107,234135,236061,236123,236127,236277,236278,236281,237465,237466,237481,237512,237513,237520,237521,237528,237529,237533,237534,237552,237554,237930,237930,237931,237932,237935,237937,237943,237951,237953,238147,238148,239381,240161,240162,240163,240313,240318,240328,240366,240367,240370,240391,240403,240405,240414,240427,240461,240465,240487,240489,242431,242437,242440,242765,242770,242771,242788,242970,243861,243982,243983,243991,243999,244001,244013,244017,244019,244020,244037,244039,244051,245059,245063,245065,245363,245365,245399,245404,245490,245491,245495,245497,245509,247321,247325,247327,247335,247361,247425,247427,247431,247543,247590,247590,247595,247678,247679,247681,247682,247684,249396,249401,249409,249637,249658,249680,249683,249713,249720,249725,249787,249789,249791,249795,249842,250557,250559,250567,250569,250571,250573,250603,250631,250635,250635,250731,251030,252803,252809,252836,252837,252845,252847,252858,252859,252863,252867,253091,253143,253151,253169,253181,253190,253191,253194,253200,253211]
def g41mx19 : List ℕ := [253219,253223,253224,253225,253298,253303,253315,253320,253330,253331,253339,253345,253411,254488,254520,254521,254523,254533,254541,254549,254556,254561,254562,254563,254564,254567,254569,254572,254576,254603,254610,254614,254619,254639,255436,255449,255450,255455,255464,255566,255581,255583,255585,255586,256633,256635,256637,256680,256680,256681,256691,256693,256696,256708,256709,256710,256714,256716,256720,256795,256795,256827,256829,256838,256847,256849,256855,256858,256859,256861,257665,257669,257771,257830,257832,257833,257851,259083,259089,259090,259092,259093,259103,259104,259109,259110,259111,259115,260297,260309,260311,260312,260351,260353,260357,260386,260390,260436,260437,260449,260963,262144,262144,262144,262144,262144,262145,262145,262145,262145,262145,262145,262145,262145,262145,262145,262145,262145,262145,262145,262145,262145,262145,262145,262145,262145,262145,262145,262145,262145,262145,262145,262145,262145,262145,262145,262145,262145,262145,262145,262145,262145,262145,262145,262145,262145,262145,262145,262145,262145,262145,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745]
def g41mx20 : List ℕ := [6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745]
def g41mx21 : List ℕ := [6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745]
def g41mx22 : List ℕ := [6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745]
def g41mx23 : List ℕ := [6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745]
def g41mx24 : List ℕ := [6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745,6815745]
def g41mx25 : List ℕ := [6815745,6815745,6815745,6815745,6815745,6815745]
def g41m := g41mx0 ++ g41mx1 ++ g41mx2 ++ g41mx3 ++ g41mx4 ++ g41mx5 ++ g41mx6 ++ g41mx7 ++ g41mx8 ++ g41mx9 ++ g41mx10 ++ g41mx11 ++ g41mx12 ++ g41mx13 ++ g41mx14 ++ g41mx15 ++ g41mx16 ++ g41mx17 ++ g41mx18 ++ g41mx19 ++ g41mx20 ++ g41mx21 ++ g41mx22 ++ g41mx23 ++ g41mx24 ++ g41mx25
def g41 : PM := ⟨g41p,g41m⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma z4 : Zone weights 262144 327680 := oneZ wOK 262144 (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma z5 : Zone weights 327680 393216 := oneZ wOK 327680 (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma z6 : Zone weights 393216 458752 := oneZ wOK 393216 (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma z7 : Zone weights 458752 524288 := oneZ wOK 458752 (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma z8 : Zone weights 524288 589824 := oneZ wOK 524288 (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma z9 : Zone weights 589824 655360 := oneZ wOK 589824 (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma z10 : Zone weights 655360 720896 := oneZ wOK 655360 (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma z11 : Zone weights 720896 786432 := oneZ wOK 720896 (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma z12 : Zone weights 786432 851968 := oneZ wOK 786432 (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma z13 : Zone weights 851968 917504 := oneZ wOK 851968 (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma z14 : Zone weights 917504 983040 := oneZ wOK 917504 (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma z15 : Zone weights 983040 1048576 := oneZ wOK 983040 (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma z16 : Zone weights 1048576 1114112 := oneZ wOK 1048576 (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma z17 : Zone weights 1114112 1179648 := oneZ wOK 1114112 (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma z18 : Zone weights 1179648 1245184 := oneZ wOK 1179648 (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma z19 : Zone weights 1245184 1310720 := oneZ wOK 1245184 (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma z20 : Zone weights 1310720 1376256 := oneZ wOK 1310720 (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma z21 : Zone weights 1376256 1441792 := oneZ wOK 1376256 (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma z22 : Zone weights 1441792 1507328 := oneZ wOK 1441792 (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma z23 : Zone weights 1507328 1572864 := oneZ wOK 1507328 (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma z24 : Zone weights 1572864 1638400 := oneZ wOK 1572864 (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma z25 : Zone weights 1638400 1703936 := oneZ wOK 1638400 (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma z26 : Zone weights 1703936 1769472 := oneZ wOK 1703936 (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma z27 : Zone weights 1769472 1835008 := oneZ wOK 1769472 (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma z28 : Zone weights 1835008 1900544 := oneZ wOK 1835008 (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma z29 : Zone weights 1900544 1966080 := oneZ wOK 1900544 (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma z30 : Zone weights 1966080 2031616 := oneZ wOK 1966080 (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma z31 : Zone weights 2031616 2097152 := oneZ wOK 2031616 (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma z32 : Zone weights 2097152 2162688 := oneZ wOK 2097152 (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma z33 : Zone weights 2162688 2228224 := oneZ wOK 2162688 (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma z34 : Zone weights 2228224 2293760 := oneZ wOK 2228224 (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma z35 : Zone weights 2293760 2359296 := oneZ wOK 2293760 (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma z36 : Zone weights 2359296 2424832 := oneZ wOK 2359296 (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma z37 : Zone weights 2424832 2490368 := oneZ wOK 2424832 (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma z38 : Zone weights 2490368 2555904 := oneZ wOK 2490368 (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma z39 : Zone weights 2555904 2621440 := oneZ wOK 2555904 (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma z40 : Zone weights 2621440 2686976 := oneZ wOK 2621440 (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma z41 : Zone weights 2686976 2752512 := oneZ wOK 2686976 (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma z42 : Zone weights 2752512 2818048 := oneZ wOK 2752512 (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma z43 : Zone weights 2818048 2883584 := oneZ wOK 2818048 (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma z44 : Zone weights 2883584 2949120 := oneZ wOK 2883584 (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma z45 : Zone weights 2949120 3014656 := oneZ wOK 2949120 (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma z46 : Zone weights 3014656 3080192 := oneZ wOK 3014656 (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma z47 : Zone weights 3080192 3145728 := oneZ wOK 3080192 (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma z48 : Zone weights 3145728 3211264 := oneZ wOK 3145728 (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma z49 : Zone weights 3211264 3276800 := oneZ wOK 3211264 (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma z50 : Zone weights 3276800 3342336 := oneZ wOK 3276800 (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma z51 : Zone weights 3342336 3407872 := oneZ wOK 3342336 (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma z52 : Zone weights 3407872 3473408 := oneZ wOK 3407872 (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma z53 : Zone weights 3473408 3538944 := oneZ wOK 3473408 (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma z54 : Zone weights 3538944 3604480 := oneZ wOK 3538944 (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma z55 : Zone weights 3604480 3670016 := oneZ wOK 3604480 (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma z56 : Zone weights 3670016 3735552 := oneZ wOK 3670016 (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma z57 : Zone weights 3735552 3801088 := oneZ wOK 3735552 (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma z58 : Zone weights 3801088 3866624 := oneZ wOK 3801088 (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma z59 : Zone weights 3866624 3932160 := oneZ wOK 3866624 (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma z60 : Zone weights 3932160 3997696 := oneZ wOK 3932160 (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma z61 : Zone weights 3997696 4063232 := oneZ wOK 3997696 (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma z62 : Zone weights 4063232 4128768 := oneZ wOK 4063232 (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma z63 : Zone weights 4128768 4194304 := oneZ wOK 4128768 (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma z64 : Zone weights 4194304 4259840 := oneZ wOK 4194304 (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma z65 : Zone weights 4259840 4325376 := oneZ wOK 4259840 (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma z66 : Zone weights 4325376 4390912 := oneZ wOK 4325376 (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma z67 : Zone weights 4390912 4456448 := oneZ wOK 4390912 (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma z68 : Zone weights 4456448 4521984 := oneZ wOK 4456448 (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma z69 : Zone weights 4521984 4587520 := oneZ wOK 4521984 (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma z70 : Zone weights 4587520 4653056 := oneZ wOK 4587520 (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma z71 : Zone weights 4653056 4718592 := oneZ wOK 4653056 (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma z72 : Zone weights 4718592 4784128 := oneZ wOK 4718592 (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma z73 : Zone weights 4784128 4849664 := oneZ wOK 4784128 (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma z74 : Zone weights 4849664 4915200 := oneZ wOK 4849664 (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma z75 : Zone weights 4915200 4980736 := oneZ wOK 4915200 (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma z76 : Zone weights 4980736 5046272 := oneZ wOK 4980736 (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma z77 : Zone weights 5046272 5111808 := oneZ wOK 5046272 (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma z78 : Zone weights 5111808 5177344 := oneZ wOK 5111808 (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma z79 : Zone weights 5177344 5242880 := oneZ wOK 5177344 (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma z80 : Zone weights 5242880 5308416 := oneZ wOK 5242880 (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma z81 : Zone weights 5308416 5373952 := oneZ wOK 5308416 (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma z82 : Zone weights 5373952 5439488 := oneZ wOK 5373952 (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma z83 : Zone weights 5439488 5505024 := oneZ wOK 5439488 (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma z84 : Zone weights 5505024 5570560 := oneZ wOK 5505024 (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma z85 : Zone weights 5570560 5636096 := oneZ wOK 5570560 (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma z86 : Zone weights 5636096 5701632 := oneZ wOK 5636096 (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma z87 : Zone weights 5701632 5767168 := oneZ wOK 5701632 (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma z88 : Zone weights 5767168 5832704 := oneZ wOK 5767168 (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma z89 : Zone weights 5832704 5898240 := oneZ wOK 5832704 (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma z90 : Zone weights 5898240 5963776 := oneZ wOK 5898240 (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma z91 : Zone weights 5963776 6029312 := oneZ wOK 5963776 (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma z92 : Zone weights 6029312 6094848 := oneZ wOK 6029312 (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma z93 : Zone weights 6094848 6160384 := oneZ wOK 6094848 (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma z94 : Zone weights 6160384 6225920 := oneZ wOK 6160384 (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma z95 : Zone weights 6225920 6291456 := oneZ wOK 6225920 (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma z96 : Zone weights 6291456 6356992 := oneZ wOK 6291456 (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma z97 : Zone weights 6356992 6422528 := oneZ wOK 6356992 (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma z98 : Zone weights 6422528 6488064 := oneZ wOK 6422528 (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma z99 : Zone weights 6488064 6553600 := oneZ wOK 6488064 (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma z100 : Zone weights 6553600 6619136 := oneZ wOK 6553600 (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma z101 : Zone weights 6619136 6684672 := oneZ wOK 6619136 (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma z102 : Zone weights 6684672 6750208 := oneZ wOK 6684672 (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma z103 : Zone weights 6750208 6815744 := oneZ wOK 6750208 (by decide) (by decide +kernel)
lemma fOK : FSpec weights ∧ FSpec weights.rev := FSpec_mk wOK (joinZ (joinZ (joinZ (joinZ (joinZ (joinZ z4 (joinZ z5 z6)) (joinZ z7 (joinZ z8 z9))) (joinZ (joinZ z10 (joinZ z11 z12)) (joinZ z13 (joinZ z14 z15)))) (joinZ (joinZ (joinZ z16 (joinZ z17 z18)) (joinZ z19 (joinZ z20 z21))) (joinZ (joinZ z22 (joinZ z23 z24)) (joinZ (joinZ z25 z26) (joinZ z27 z28))))) (joinZ (joinZ (joinZ (joinZ z29 (joinZ z30 z31)) (joinZ z32 (joinZ z33 z34))) (joinZ (joinZ z35 (joinZ z36 z37)) (joinZ z38 (joinZ z39 z40)))) (joinZ (joinZ (joinZ z41 (joinZ z42 z43)) (joinZ z44 (joinZ z45 z46))) (joinZ (joinZ z47 (joinZ z48 z49)) (joinZ (joinZ z50 z51) (joinZ z52 z53)))))) (joinZ (joinZ (joinZ (joinZ (joinZ z54 (joinZ z55 z56)) (joinZ z57 (joinZ z58 z59))) (joinZ (joinZ z60 (joinZ z61 z62)) (joinZ z63 (joinZ z64 z65)))) (joinZ (joinZ (joinZ z66 (joinZ z67 z68)) (joinZ z69 (joinZ z70 z71))) (joinZ (joinZ z72 (joinZ z73 z74)) (joinZ (joinZ z75 z76) (joinZ z77 z78))))) (joinZ (joinZ (joinZ (joinZ z79 (joinZ z80 z81)) (joinZ z82 (joinZ z83 z84))) (joinZ (joinZ z85 (joinZ z86 z87)) (joinZ z88 (joinZ z89 z90)))) (joinZ (joinZ (joinZ z91 (joinZ z92 z93)) (joinZ z94 (joinZ z95 z96))) (joinZ (joinZ z97 (joinZ z98 z99)) (joinZ (joinZ z100 z101) (joinZ z102 z103)))))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma b010 : early weights g01.head (65536*0) = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma b011 : early weights g01.head (65536*1) = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma b012 : early weights g01.head (65536*2) = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma b013 : early weights g01.head (65536*3) = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma b000 : early weights.rev g00.head.rev (65536*0) = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma b001 : early weights.rev g00.head.rev (65536*1) = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma b002 : early weights.rev g00.head.rev (65536*2) = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma b003 : early weights.rev g00.head.rev (65536*3) = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma h0 : PairOK weights g01 g00 :=
  pair_check fOK (by decide +kernel) (by decide +kernel)
    (early_add (early_add (early_add (early_add (early_zero _ _) b010) b011) b012) b013)
    (early_add (early_add (early_add (early_add (early_zero _ _) b000) b001) b002) b003)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma b210 : early weights g21.head (65536*0) = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma b211 : early weights g21.head (65536*1) = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma b212 : early weights g21.head (65536*2) = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma b213 : early weights g21.head (65536*3) = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma b200 : early weights.rev g20.head.rev (65536*0) = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma b201 : early weights.rev g20.head.rev (65536*1) = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma b202 : early weights.rev g20.head.rev (65536*2) = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma b203 : early weights.rev g20.head.rev (65536*3) = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma h2 : PairOK weights g21 g20 :=
  pair_check fOK (by decide +kernel) (by decide +kernel)
    (early_add (early_add (early_add (early_add (early_zero _ _) b210) b211) b212) b213)
    (early_add (early_add (early_add (early_add (early_zero _ _) b200) b201) b202) b203)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma b410 : early weights g41.head (65536*0) = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma b411 : early weights g41.head (65536*1) = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma b412 : early weights g41.head (65536*2) = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma b413 : early weights g41.head (65536*3) = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma b400 : early weights.rev g40.head.rev (65536*0) = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma b401 : early weights.rev g40.head.rev (65536*1) = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma b402 : early weights.rev g40.head.rev (65536*2) = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma b403 : early weights.rev g40.head.rev (65536*3) = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma h4 : PairOK weights g41 g40 :=
  pair_check fOK (by decide +kernel) (by decide +kernel)
    (early_add (early_add (early_add (early_add (early_zero _ _) b410) b411) b412) b413)
    (early_add (early_add (early_add (early_add (early_zero _ _) b400) b401) b402) b403)
def t0 : List (ℕ × ℕ) := [(100,4000000)]
lemma tc0 : Correct t0 := startTable
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma est0 : Estimate 400000 924097 := step_sound wOK h0 tc0 400000 924097 (by decide +kernel)
def t1 := (400000,924097)::t0
lemma tc1 : Correct t1 := extendTable tc0 est0
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma est1 : Estimate 1000000 445033 := step_sound wOK h0 tc1 1000000 445033 (by decide +kernel)
def t2 := (1000000,445033)::t1
lemma tc2 : Correct t2 := extendTable tc1 est1
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma est2 : Estimate 5000000 173773 := step_sound wOK h0 tc2 5000000 173773 (by decide +kernel)
def t3 := (5000000,173773)::t2
lemma tc3 : Correct t3 := extendTable tc2 est2
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma est3 : Estimate 30000000 111341 := step_sound wOK h0 tc3 30000000 111341 (by decide +kernel)
def t4 := (30000000,111341)::t3
lemma tc4 : Correct t4 := extendTable tc3 est3
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma est4 : Estimate 160000000 100138 := step_sound wOK h0 tc4 160000000 100138 (by decide +kernel)
def t5 := (160000000,100138)::t4
lemma tc5 : Correct t5 := extendTable tc4 est4
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma est5 : Estimate 3000000000 78268 := step_sound wOK h0 tc5 3000000000 78268 (by decide +kernel)
def t6 := (3000000000,78268)::t5
lemma tc6 : Correct t6 := extendTable tc5 est5
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma est6 : Estimate 80000000000 39898 := step_sound wOK h2 tc6 80000000000 39898 (by decide +kernel)
def t7 := (80000000000,39898)::t6
lemma tc7 : Correct t7 := extendTable tc6 est6
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma est7 : Estimate 2000000000000 28035 := step_sound wOK h2 tc7 2000000000000 28035 (by decide +kernel)
def t8 := (2000000000000,28035)::t7
lemma tc8 : Correct t8 := extendTable tc7 est7
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma est8 : Estimate 70000000000000 25684 := step_sound wOK h2 tc8 70000000000000 25684 (by decide +kernel)
def t9 := (70000000000000,25684)::t8
lemma tc9 : Correct t9 := extendTable tc8 est8
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma est9 : Estimate 2000000000000000 23093 := step_sound wOK h2 tc9 2000000000000000 23093 (by decide +kernel)
def t10 := (2000000000000000,23093)::t9
lemma tc10 : Correct t10 := extendTable tc9 est9
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma est10 : Estimate 90000000000000000 15701 := step_sound wOK h4 tc10 90000000000000000 15701 (by decide +kernel)
def t11 := (90000000000000000,15701)::t10
lemma tc11 : Correct t11 := extendTable tc10 est10
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma est11 : Estimate 3000000000000000000 14609 := step_sound wOK h4 tc11 3000000000000000000 14609 (by decide +kernel)
def t12 := (3000000000000000000,14609)::t11
lemma tc12 : Correct t12 := extendTable tc11 est11
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma est12 : Estimate 170000000000000000000 13842 := step_sound wOK h4 tc12 170000000000000000000 13842 (by decide +kernel)
def t13 := (170000000000000000000,13842)::t12
lemma tc13 : Correct t13 := extendTable tc12 est12
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma est13 : Estimate 8000000000000000000000 11917 := step_sound wOK h4 tc13 8000000000000000000000 11917 (by decide +kernel)
def t14 := (8000000000000000000000,11917)::t13
lemma tc14 : Correct t14 := extendTable tc13 est13
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma est14 : Estimate 1000000000000000000000000 11394 := step_sound wOK h4 tc14 1000000000000000000000000 11394 (by decide +kernel)
def t15 := (1000000000000000000000000,11394)::t14
lemma tc15 : Correct t15 := extendTable tc14 est14
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma est15 : Estimate 1000000000000000000000000000 10734 := step_sound wOK h4 tc15 1000000000000000000000000000 10734 (by decide +kernel)
def t16 := (1000000000000000000000000000,10734)::t15
lemma tc16 : Correct t16 := extendTable tc15 est15
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma est16 : Estimate 1000000000000000000000000000000 10563 := step_sound wOK h4 tc16 1000000000000000000000000000000 10563 (by decide +kernel)
def t17 := (1000000000000000000000000000000,10563)::t16
lemma tc17 : Correct t17 := extendTable tc16 est16
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma est17 : Estimate 1000000000000000000000000000000000 10382 := step_sound wOK h4 tc17 1000000000000000000000000000000000 10382 (by decide +kernel)
def t18 := (1000000000000000000000000000000000,10382)::t17
lemma tc18 : Correct t18 := extendTable tc17 est17
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma est18 : Estimate 1000000000000000000000000000000000000 10335 := step_sound wOK h4 tc18 1000000000000000000000000000000000000 10335 (by decide +kernel)
def t19 := (1000000000000000000000000000000000000,10335)::t18
lemma tc19 : Correct t19 := extendTable tc18 est18
def trialPsx0 : List ℕ := [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153]
def trialPsx1 : List ℕ := [1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381,1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,1523,1531,1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,1607,1609,1613,1619,1621,1627,1637,1657,1663,1667,1669,1693,1697,1699,1709,1721,1723,1733,1741,1747,1753,1759,1777,1783,1787,1789,1801,1811,1823,1831,1847,1861,1867,1871,1873,1877,1879,1889,1901,1907,1913,1931,1933,1949,1951,1973,1979,1987,1993,1997,1999,2003,2011,2017,2027,2029,2039,2053,2063,2069,2081,2083,2087,2089,2099,2111,2113,2129,2131,2137,2141,2143,2153,2161,2179,2203,2207,2213,2221,2237,2239,2243,2251,2267,2269,2273,2281,2287,2293,2297,2309,2311,2333,2339,2341,2347,2351,2357,2371,2377,2381,2383,2389,2393,2399,2411,2417,2423,2437,2441,2447,2459,2467,2473,2477,2503,2521,2531,2539,2543,2549,2551,2557,2579,2591,2593,2609,2617,2621]
def trialPsx2 : List ℕ := [2633,2647,2657,2659,2663,2671,2677,2683,2687,2689,2693,2699,2707,2711,2713,2719,2729,2731,2741,2749,2753,2767,2777,2789,2791,2797,2801,2803,2819,2833,2837,2843,2851,2857,2861,2879,2887,2897,2903,2909,2917,2927,2939,2953,2957,2963,2969,2971,2999,3001,3011,3019,3023,3037,3041,3049,3061,3067,3079,3083,3089,3109,3119,3121,3137,3163,3167,3169,3181,3187,3191,3203,3209,3217,3221,3229,3251,3253,3257,3259,3271,3299,3301,3307,3313,3319,3323,3329,3331,3343,3347,3359,3361,3371,3373,3389,3391,3407,3413,3433,3449,3457,3461,3463,3467,3469,3491,3499,3511,3517,3527,3529,3533,3539,3541,3547,3557,3559,3571,3581,3583,3593,3607,3613,3617,3623,3631,3637,3643,3659,3671,3673,3677,3691,3697,3701,3709,3719,3727,3733,3739,3761,3767,3769,3779,3793,3797,3803,3821,3823,3833,3847,3851,3853,3863,3877,3881,3889,3907,3911,3917,3919,3923,3929,3931,3943,3947,3967,3989,4001,4003,4007,4013,4019,4021,4027,4049,4051,4057,4073,4079,4091,4093,4099,4111,4127,4129,4133,4139,4153]
def trialPsx3 : List ℕ := [4157,4159,4177,4201,4211,4217,4219,4229,4231,4241,4243,4253,4259,4261,4271,4273,4283,4289,4297,4327,4337,4339,4349,4357,4363,4373,4391,4397,4409,4421,4423,4441,4447,4451,4457,4463,4481,4483,4493,4507,4513,4517,4519,4523,4547,4549,4561,4567,4583,4591,4597,4603,4621,4637,4639,4643,4649,4651,4657,4663,4673,4679,4691,4703,4721,4723,4729,4733,4751,4759,4783,4787,4789,4793,4799,4801,4813,4817,4831,4861,4871,4877,4889,4903,4909,4919,4931,4933,4937,4943,4951,4957,4967,4969,4973,4987,4993,4999,5003,5009,5011,5021,5023,5039,5051,5059,5077,5081,5087,5099,5101,5107,5113,5119,5147,5153,5167,5171,5179,5189,5197,5209,5227,5231,5233,5237,5261,5273,5279,5281,5297,5303,5309,5323,5333,5347,5351,5381,5387,5393,5399,5407,5413,5417,5419,5431,5437,5441,5443,5449,5471,5477,5479,5483,5501,5503,5507,5519,5521,5527,5531,5557,5563,5569,5573,5581,5591,5623,5639,5641,5647,5651,5653,5657,5659,5669,5683,5689,5693,5701,5711,5717,5737,5741,5743,5749,5779,5783,5791,5801]
def trialPsx4 : List ℕ := [5807,5813,5821,5827,5839,5843,5849,5851,5857,5861,5867,5869,5879,5881,5897,5903,5923,5927,5939,5953,5981,5987,6007,6011,6029,6037,6043,6047,6053,6067,6073,6079,6089,6091,6101,6113,6121,6131,6133,6143,6151,6163,6173,6197,6199,6203,6211,6217,6221,6229,6247,6257,6263,6269,6271,6277,6287,6299,6301,6311,6317,6323,6329,6337,6343,6353,6359,6361,6367,6373,6379,6389,6397,6421,6427,6449,6451,6469,6473,6481,6491,6521,6529,6547,6551,6553,6563,6569,6571,6577,6581,6599,6607,6619,6637,6653,6659,6661,6673,6679,6689,6691,6701,6703,6709,6719,6733,6737,6761,6763,6779,6781,6791,6793,6803,6823,6827,6829,6833,6841,6857,6863,6869,6871,6883,6899,6907,6911,6917,6947,6949,6959,6961,6967,6971,6977,6983,6991,6997,7001,7013,7019,7027,7039,7043,7057,7069,7079,7103,7109,7121,7127,7129,7151,7159,7177,7187,7193,7207,7211,7213,7219,7229,7237,7243,7247,7253,7283,7297,7307,7309,7321,7331,7333,7349,7351,7369,7393,7411,7417,7433,7451,7457,7459,7477,7481,7487,7489,7499,7507]
def trialPsx5 : List ℕ := [7517,7523,7529,7537,7541,7547,7549,7559,7561,7573,7577,7583,7589,7591,7603,7607,7621,7639,7643,7649,7669,7673,7681,7687,7691,7699,7703,7717,7723,7727,7741,7753,7757,7759,7789,7793,7817,7823,7829,7841,7853,7867,7873,7877,7879,7883,7901,7907,7919,7927,7933,7937,7949,7951,7963,7993,8009,8011,8017,8039,8053,8059,8069,8081,8087,8089,8093,8101,8111,8117,8123,8147,8161,8167,8171,8179,8191,8209,8219,8221,8231,8233,8237,8243,8263,8269,8273,8287,8291,8293,8297,8311,8317,8329,8353,8363,8369,8377,8387,8389,8419,8423,8429,8431,8443,8447,8461,8467,8501,8513,8521,8527,8537,8539,8543,8563,8573,8581,8597,8599,8609,8623,8627,8629,8641,8647,8663,8669,8677,8681,8689,8693,8699,8707,8713,8719,8731,8737,8741,8747,8753,8761,8779,8783,8803,8807,8819,8821,8831,8837,8839,8849,8861,8863,8867,8887,8893,8923,8929,8933,8941,8951,8963,8969,8971,8999,9001,9007,9011,9013,9029,9041,9043,9049,9059,9067,9091,9103,9109,9127,9133,9137,9151,9157,9161,9173,9181,9187,9199,9203]
def trialPsx6 : List ℕ := [9209,9221,9227,9239,9241,9257,9277,9281,9283,9293,9311,9319,9323,9337,9341,9343,9349,9371,9377,9391,9397,9403,9413,9419,9421,9431,9433,9437,9439,9461,9463,9467,9473,9479,9491,9497,9511,9521,9533,9539,9547,9551,9587,9601,9613,9619,9623,9629,9631,9643,9649,9661,9677,9679,9689,9697,9719,9721,9733,9739,9743,9749,9767,9769,9781,9787,9791,9803,9811,9817,9829,9833,9839,9851,9857,9859,9871,9883,9887,9901,9907,9923,9929,9931,9941,9949,9967,9973,10007,10009,10037,10039,10061,10067,10069,10079,10091,10093,10099,10103,10111,10133,10139,10141,10151,10159,10163,10169,10177,10181,10193,10211,10223,10243,10247,10253,10259,10267,10271,10273,10289,10301,10303,10313,10321,10331,10333,10337,10343,10357,10369,10391,10399,10427,10429,10433,10453,10457,10459,10463,10477,10487,10499,10501,10513,10529,10531,10559,10567,10589,10597,10601,10607,10613,10627,10631,10639,10651,10657,10663,10667,10687,10691,10709,10711,10723,10729,10733,10739,10753,10771,10781,10789,10799,10831,10837,10847,10853,10859,10861,10867,10883,10889,10891,10903,10909,10937,10939,10949,10957]
def trialPsx7 : List ℕ := [10973,10979,10987,10993,11003,11027,11047,11057,11059,11069,11071,11083,11087,11093,11113,11117,11119,11131,11149,11159,11161,11171,11173,11177,11197,11213,11239,11243,11251,11257,11261,11273,11279,11287,11299,11311,11317,11321,11329,11351,11353,11369,11383,11393,11399,11411,11423,11437,11443,11447,11467,11471,11483,11489,11491,11497,11503,11519,11527,11549,11551,11579,11587,11593,11597,11617,11621,11633,11657,11677,11681,11689,11699,11701,11717,11719,11731,11743,11777,11779,11783,11789,11801,11807,11813,11821,11827,11831,11833,11839,11863,11867,11887,11897,11903,11909,11923,11927,11933,11939,11941,11953,11959,11969,11971,11981,11987,12007,12011,12037,12041,12043,12049,12071,12073,12097,12101,12107,12109,12113,12119,12143,12149,12157,12161,12163,12197,12203,12211,12227,12239,12241,12251,12253,12263,12269,12277,12281,12289,12301,12323,12329,12343,12347,12373,12377,12379,12391,12401,12409,12413,12421,12433,12437,12451,12457,12473,12479,12487,12491,12497,12503,12511,12517,12527,12539,12541,12547,12553,12569,12577,12583,12589,12601,12611,12613,12619,12637,12641,12647,12653,12659,12671,12689,12697,12703,12713,12721,12739,12743]
def trialPsx8 : List ℕ := [12757,12763,12781,12791,12799,12809,12821,12823,12829,12841,12853,12889,12893,12899,12907,12911,12917,12919,12923,12941,12953,12959,12967,12973,12979,12983,13001,13003,13007,13009,13033,13037,13043,13049,13063,13093,13099,13103,13109,13121,13127,13147,13151,13159,13163,13171,13177,13183,13187]
def trialPs := trialPsx0 ++ trialPsx1 ++ trialPsx2 ++ trialPsx3 ++ trialPsx4 ++ trialPsx5 ++ trialPsx6 ++ trialPsx7 ++ trialPsx8
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma primesValid : validSieve trialPs := by decide +kernel

lemma apply_inc {a b c d : ℕ} (h : Nat.primeCounting a ≤ Nat.primeCounting b + c)
    (hu : Nat.primeCounting b ≤ d) : Nat.primeCounting a ≤ d + c :=
  h.trans (Nat.add_le_add_right hu c)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma pr0 : Nat.primeCounting 648390 ≤ Nat.primeCounting 52710 + 47330 :=
  block primesValid 52710 12410 47330 (by decide) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma pr1 : Nat.primeCounting 4584390 ≤ Nat.primeCounting 648390 + 268722 :=
  block primesValid 648390 82000 268722 (by decide) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma pr2 : Nat.primeCounting 8520390 ≤ Nat.primeCounting 4584390 + 250982 :=
  block primesValid 4584390 82000 250982 (by decide) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma pr3 : Nat.primeCounting 9737286 ≤ Nat.primeCounting 8520390 + 75975 :=
  block primesValid 8520390 25352 75975 (by decide) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma pr4 : Nat.primeCounting 13673286 ≤ Nat.primeCounting 9737286 + 241837 :=
  block primesValid 9737286 82000 241837 (by decide) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma pr5 : Nat.primeCounting 17609286 ≤ Nat.primeCounting 13673286 + 237720 :=
  block primesValid 13673286 82000 237720 (by decide) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma pr6 : Nat.primeCounting 21545286 ≤ Nat.primeCounting 17609286 + 234306 :=
  block primesValid 17609286 82000 234306 (by decide) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma pr7 : Nat.primeCounting 25481286 ≤ Nat.primeCounting 21545286 + 231851 :=
  block primesValid 21545286 82000 231851 (by decide) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma pr8 : Nat.primeCounting 29417286 ≤ Nat.primeCounting 25481286 + 229831 :=
  block primesValid 25481286 82000 229831 (by decide) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma pr9 : Nat.primeCounting 33353286 ≤ Nat.primeCounting 29417286 + 228152 :=
  block primesValid 29417286 82000 228152 (by decide) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma pr10 : Nat.primeCounting 37289286 ≤ Nat.primeCounting 33353286 + 226173 :=
  block primesValid 33353286 82000 226173 (by decide) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma pr11 : Nat.primeCounting 41225286 ≤ Nat.primeCounting 37289286 + 225377 :=
  block primesValid 37289286 82000 225377 (by decide) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma pr12 : Nat.primeCounting 45161286 ≤ Nat.primeCounting 41225286 + 223703 :=
  block primesValid 41225286 82000 223703 (by decide) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma pr13 : Nat.primeCounting 49097286 ≤ Nat.primeCounting 45161286 + 222683 :=
  block primesValid 45161286 82000 222683 (by decide) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma pr14 : Nat.primeCounting 53033286 ≤ Nat.primeCounting 49097286 + 221892 :=
  block primesValid 49097286 82000 221892 (by decide) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma pr15 : Nat.primeCounting 56969286 ≤ Nat.primeCounting 53033286 + 220815 :=
  block primesValid 53033286 82000 220815 (by decide) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma pr16 : Nat.primeCounting 60905286 ≤ Nat.primeCounting 56969286 + 220004 :=
  block primesValid 56969286 82000 220004 (by decide) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma pr17 : Nat.primeCounting 64841286 ≤ Nat.primeCounting 60905286 + 219016 :=
  block primesValid 60905286 82000 219016 (by decide) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma pr18 : Nat.primeCounting 68777286 ≤ Nat.primeCounting 64841286 + 218609 :=
  block primesValid 64841286 82000 218609 (by decide) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma pr19 : Nat.primeCounting 72713286 ≤ Nat.primeCounting 68777286 + 217847 :=
  block primesValid 68777286 82000 217847 (by decide) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma pr20 : Nat.primeCounting 76649286 ≤ Nat.primeCounting 72713286 + 217028 :=
  block primesValid 72713286 82000 217028 (by decide) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma pr21 : Nat.primeCounting 80585286 ≤ Nat.primeCounting 76649286 + 216333 :=
  block primesValid 76649286 82000 216333 (by decide) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma pr22 : Nat.primeCounting 84521286 ≤ Nat.primeCounting 80585286 + 216041 :=
  block primesValid 80585286 82000 216041 (by decide) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma pr23 : Nat.primeCounting 88457286 ≤ Nat.primeCounting 84521286 + 215332 :=
  block primesValid 84521286 82000 215332 (by decide) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma pr24 : Nat.primeCounting 92393286 ≤ Nat.primeCounting 88457286 + 214687 :=
  block primesValid 88457286 82000 214687 (by decide) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma pr25 : Nat.primeCounting 96329286 ≤ Nat.primeCounting 92393286 + 214392 :=
  block primesValid 92393286 82000 214392 (by decide) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma pr26 : Nat.primeCounting 100265286 ≤ Nat.primeCounting 96329286 + 213880 :=
  block primesValid 96329286 82000 213880 (by decide) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma pr27 : Nat.primeCounting 104201286 ≤ Nat.primeCounting 100265286 + 213531 :=
  block primesValid 100265286 82000 213531 (by decide) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma pr28 : Nat.primeCounting 108137286 ≤ Nat.primeCounting 104201286 + 212991 :=
  block primesValid 104201286 82000 212991 (by decide) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma pr29 : Nat.primeCounting 112073286 ≤ Nat.primeCounting 108137286 + 212628 :=
  block primesValid 108137286 82000 212628 (by decide) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma pr30 : Nat.primeCounting 116009286 ≤ Nat.primeCounting 112073286 + 212028 :=
  block primesValid 112073286 82000 212028 (by decide) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma pr31 : Nat.primeCounting 119945286 ≤ Nat.primeCounting 116009286 + 211658 :=
  block primesValid 116009286 82000 211658 (by decide) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma pr32 : Nat.primeCounting 123881286 ≤ Nat.primeCounting 119945286 + 211349 :=
  block primesValid 119945286 82000 211349 (by decide) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma pr33 : Nat.primeCounting 127817286 ≤ Nat.primeCounting 123881286 + 211139 :=
  block primesValid 123881286 82000 211139 (by decide) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma pr34 : Nat.primeCounting 131753286 ≤ Nat.primeCounting 127817286 + 210879 :=
  block primesValid 127817286 82000 210879 (by decide) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma pr35 : Nat.primeCounting 135689286 ≤ Nat.primeCounting 131753286 + 210090 :=
  block primesValid 131753286 82000 210090 (by decide) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma pr36 : Nat.primeCounting 139625286 ≤ Nat.primeCounting 135689286 + 209963 :=
  block primesValid 135689286 82000 209963 (by decide) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma pr37 : Nat.primeCounting 143561286 ≤ Nat.primeCounting 139625286 + 209933 :=
  block primesValid 139625286 82000 209933 (by decide) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma pr38 : Nat.primeCounting 147497286 ≤ Nat.primeCounting 143561286 + 209399 :=
  block primesValid 143561286 82000 209399 (by decide) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma pr39 : Nat.primeCounting 151433286 ≤ Nat.primeCounting 147497286 + 208878 :=
  block primesValid 147497286 82000 208878 (by decide) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma pr40 : Nat.primeCounting 155369286 ≤ Nat.primeCounting 151433286 + 208760 :=
  block primesValid 151433286 82000 208760 (by decide) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma pr41 : Nat.primeCounting 159305286 ≤ Nat.primeCounting 155369286 + 208507 :=
  block primesValid 155369286 82000 208507 (by decide) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma pr42 : Nat.primeCounting 163241286 ≤ Nat.primeCounting 159305286 + 208239 :=
  block primesValid 159305286 82000 208239 (by decide) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma pr43 : Nat.primeCounting 167177286 ≤ Nat.primeCounting 163241286 + 208072 :=
  block primesValid 163241286 82000 208072 (by decide) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma pr44 : Nat.primeCounting 171113286 ≤ Nat.primeCounting 167177286 + 207914 :=
  block primesValid 167177286 82000 207914 (by decide) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma pr45 : Nat.primeCounting 174438966 ≤ Nat.primeCounting 171113286 + 175425 :=
  block primesValid 171113286 69285 175425 (by decide) (by decide) (by decide) (by decide +kernel)
lemma pp0 : Nat.primeCounting 52710 ≤ 5380 := OMA.S_oeis_a091984_PiSmall.pi_52710
lemma pp1 : Nat.primeCounting 648390 ≤ 52710 := apply_inc pr0 pp0
lemma pp2 : Nat.primeCounting 4584390 ≤ 321432 := apply_inc pr1 pp1
lemma pp3 : Nat.primeCounting 8520390 ≤ 572414 := apply_inc pr2 pp2
lemma pp4 : Nat.primeCounting 9737286 ≤ 648389 := apply_inc pr3 pp3
lemma pp5 : Nat.primeCounting 13673286 ≤ 890226 := apply_inc pr4 pp4
lemma pp6 : Nat.primeCounting 17609286 ≤ 1127946 := apply_inc pr5 pp5
lemma pp7 : Nat.primeCounting 21545286 ≤ 1362252 := apply_inc pr6 pp6
lemma pp8 : Nat.primeCounting 25481286 ≤ 1594103 := apply_inc pr7 pp7
lemma pp9 : Nat.primeCounting 29417286 ≤ 1823934 := apply_inc pr8 pp8
lemma pp10 : Nat.primeCounting 33353286 ≤ 2052086 := apply_inc pr9 pp9
lemma pp11 : Nat.primeCounting 37289286 ≤ 2278259 := apply_inc pr10 pp10
lemma pp12 : Nat.primeCounting 41225286 ≤ 2503636 := apply_inc pr11 pp11
lemma pp13 : Nat.primeCounting 45161286 ≤ 2727339 := apply_inc pr12 pp12
lemma pp14 : Nat.primeCounting 49097286 ≤ 2950022 := apply_inc pr13 pp13
lemma pp15 : Nat.primeCounting 53033286 ≤ 3171914 := apply_inc pr14 pp14
lemma pp16 : Nat.primeCounting 56969286 ≤ 3392729 := apply_inc pr15 pp15
lemma pp17 : Nat.primeCounting 60905286 ≤ 3612733 := apply_inc pr16 pp16
lemma pp18 : Nat.primeCounting 64841286 ≤ 3831749 := apply_inc pr17 pp17
lemma pp19 : Nat.primeCounting 68777286 ≤ 4050358 := apply_inc pr18 pp18
lemma pp20 : Nat.primeCounting 72713286 ≤ 4268205 := apply_inc pr19 pp19
lemma pp21 : Nat.primeCounting 76649286 ≤ 4485233 := apply_inc pr20 pp20
lemma pp22 : Nat.primeCounting 80585286 ≤ 4701566 := apply_inc pr21 pp21
lemma pp23 : Nat.primeCounting 84521286 ≤ 4917607 := apply_inc pr22 pp22
lemma pp24 : Nat.primeCounting 88457286 ≤ 5132939 := apply_inc pr23 pp23
lemma pp25 : Nat.primeCounting 92393286 ≤ 5347626 := apply_inc pr24 pp24
lemma pp26 : Nat.primeCounting 96329286 ≤ 5562018 := apply_inc pr25 pp25
lemma pp27 : Nat.primeCounting 100265286 ≤ 5775898 := apply_inc pr26 pp26
lemma pp28 : Nat.primeCounting 104201286 ≤ 5989429 := apply_inc pr27 pp27
lemma pp29 : Nat.primeCounting 108137286 ≤ 6202420 := apply_inc pr28 pp28
lemma pp30 : Nat.primeCounting 112073286 ≤ 6415048 := apply_inc pr29 pp29
lemma pp31 : Nat.primeCounting 116009286 ≤ 6627076 := apply_inc pr30 pp30
lemma pp32 : Nat.primeCounting 119945286 ≤ 6838734 := apply_inc pr31 pp31
lemma pp33 : Nat.primeCounting 123881286 ≤ 7050083 := apply_inc pr32 pp32
lemma pp34 : Nat.primeCounting 127817286 ≤ 7261222 := apply_inc pr33 pp33
lemma pp35 : Nat.primeCounting 131753286 ≤ 7472101 := apply_inc pr34 pp34
lemma pp36 : Nat.primeCounting 135689286 ≤ 7682191 := apply_inc pr35 pp35
lemma pp37 : Nat.primeCounting 139625286 ≤ 7892154 := apply_inc pr36 pp36
lemma pp38 : Nat.primeCounting 143561286 ≤ 8102087 := apply_inc pr37 pp37
lemma pp39 : Nat.primeCounting 147497286 ≤ 8311486 := apply_inc pr38 pp38
lemma pp40 : Nat.primeCounting 151433286 ≤ 8520364 := apply_inc pr39 pp39
lemma pp41 : Nat.primeCounting 155369286 ≤ 8729124 := apply_inc pr40 pp40
lemma pp42 : Nat.primeCounting 159305286 ≤ 8937631 := apply_inc pr41 pp41
lemma pp43 : Nat.primeCounting 163241286 ≤ 9145870 := apply_inc pr42 pp42
lemma pp44 : Nat.primeCounting 167177286 ≤ 9353942 := apply_inc pr43 pp43
lemma pp45 : Nat.primeCounting 171113286 ≤ 9561856 := apply_inc pr44 pp44
lemma pp46 : Nat.primeCounting 174438966 ≤ 9737281 := apply_inc pr45 pp45

lemma advance {n x y : ℕ} (h : Nat.primeCounting^[n] (10^88) ≤ x)
    (hu : Nat.primeCounting x ≤ y) : Nat.primeCounting^[n+1] (10^88) ≤ y := by
  rw [Function.iterate_succ_apply']
  exact (Nat.monotone_primeCounting h).trans hu

lemma orbit0 : Nat.primeCounting^[0] (10^88) ≤ 10^88 := le_rfl
lemma orbit1 : Nat.primeCounting^[1] (10^88) ≤ 49648926695134995026222600224941753628182766967905296688504860173070481207100141165293 :=
  advance orbit0 (pi_checked est18 est18 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 49648926695134995026222600224941753628182766967905296688504860173070481207100141165293 (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
lemma orbit2 : Nat.primeCounting^[2] (10^88) ≤ 253163350118391237227525929655281608250736345575720855032264029132314062829543286698 :=
  advance orbit1 (pi_checked est18 est18 49648926695134995026222600224941753628182766967905296688504860173070481207100141165293 253163350118391237227525929655281608250736345575720855032264029132314062829543286698 (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
lemma orbit3 : Nat.primeCounting^[3] (10^88) ≤ 1326568276995810196209364409726757452919925492071618905931634091645954957289834563 :=
  advance orbit2 (pi_checked est18 est18 253163350118391237227525929655281608250736345575720855032264029132314062829543286698 1326568276995810196209364409726757452919925492071618905931634091645954957289834563 (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
lemma orbit4 : Nat.primeCounting^[4] (10^88) ≤ 7147665404386201039460145562799290817556529128412020350514282251971468713071295 :=
  advance orbit3 (pi_checked est18 est18 1326568276995810196209364409726757452919925492071618905931634091645954957289834563 7147665404386201039460145562799290817556529128412020350514282251971468713071295 (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
lemma orbit5 : Nat.primeCounting^[5] (10^88) ≤ 39626413809798110347663715698645662953070069267248406094794960913298448512300 :=
  advance orbit4 (pi_checked est18 est18 7147665404386201039460145562799290817556529128412020350514282251971468713071295 39626413809798110347663715698645662953070069267248406094794960913298448512300 (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
lemma orbit6 : Nat.primeCounting^[6] (10^88) ≤ 226195679178331087204625079075389083502106286335845892567512199589902545590 :=
  advance orbit5 (pi_checked est18 est18 39626413809798110347663715698645662953070069267248406094794960913298448512300 226195679178331087204625079075389083502106286335845892567512199589902545590 (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
lemma orbit7 : Nat.primeCounting^[7] (10^88) ≤ 1330361467556967155369656096593897535812303753851708211305014098431944043 :=
  advance orbit6 (pi_checked est18 est18 226195679178331087204625079075389083502106286335845892567512199589902545590 1330361467556967155369656096593897535812303753851708211305014098431944043 (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
lemma orbit8 : Nat.primeCounting^[8] (10^88) ≤ 8067936425143505326008858541649726720553217742258879818524343826999930 :=
  advance orbit7 (pi_checked est18 est18 1330361467556967155369656096593897535812303753851708211305014098431944043 8067936425143505326008858541649726720553217742258879818524343826999930 (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
lemma orbit9 : Nat.primeCounting^[9] (10^88) ≤ 50489404782685499110999049705454258449035914129749224491484306034765 :=
  advance orbit8 (pi_checked est18 est18 8067936425143505326008858541649726720553217742258879818524343826999930 50489404782685499110999049705454258449035914129749224491484306034765 (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
lemma orbit10 : Nat.primeCounting^[10] (10^88) ≤ 326315415117689926643350693503722957871459164532974002105543084862 :=
  advance orbit9 (pi_checked est18 est18 50489404782685499110999049705454258449035914129749224491484306034765 326315415117689926643350693503722957871459164532974002105543084862 (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
lemma orbit11 : Nat.primeCounting^[11] (10^88) ≤ 2179954558943059424025907716298576080728192901139277861479498480 :=
  advance orbit10 (pi_checked est18 est18 326315415117689926643350693503722957871459164532974002105543084862 2179954558943059424025907716298576080728192901139277861479498480 (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
lemma orbit12 : Nat.primeCounting^[12] (10^88) ≤ 15066853770460571547991320166267406891843650593900079964255436 :=
  advance orbit11 (pi_checked est18 est18 2179954558943059424025907716298576080728192901139277861479498480 15066853770460571547991320166267406891843650593900079964255436 (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
lemma orbit13 : Nat.primeCounting^[13] (10^88) ≤ 107839327416986316892222983234792374999550974008285312517931 :=
  advance orbit12 (pi_checked est18 est18 15066853770460571547991320166267406891843650593900079964255436 107839327416986316892222983234792374999550974008285312517931 (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
lemma orbit14 : Nat.primeCounting^[14] (10^88) ≤ 800107972865660498258274049023328008513527133188447436925 :=
  advance orbit13 (pi_checked est18 est18 107839327416986316892222983234792374999550974008285312517931 800107972865660498258274049023328008513527133188447436925 (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
lemma orbit15 : Nat.primeCounting^[15] (10^88) ≤ 6160264686878273950626736024719605602304557902181631681 :=
  advance orbit14 (pi_checked est18 est18 800107972865660498258274049023328008513527133188447436925 6160264686878273950626736024719605602304557902181631681 (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
lemma orbit16 : Nat.primeCounting^[16] (10^88) ≤ 49274174704328549951472539140290188181130742898663502 :=
  advance orbit15 (pi_checked est18 est18 6160264686878273950626736024719605602304557902181631681 49274174704328549951472539140290188181130742898663502 (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
lemma orbit17 : Nat.primeCounting^[17] (10^88) ≤ 409947482540275087544056425180012332733650936673777 :=
  advance orbit16 (pi_checked est18 est18 49274174704328549951472539140290188181130742898663502 409947482540275087544056425180012332733650936673777 (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
lemma orbit18 : Nat.primeCounting^[18] (10^88) ≤ 3552042819071767574563123321657710407428557618474 :=
  advance orbit17 (pi_checked est18 est18 409947482540275087544056425180012332733650936673777 3552042819071767574563123321657710407428557618474 (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
lemma orbit19 : Nat.primeCounting^[19] (10^88) ≤ 32096461021917593482206716458997353289028395394 :=
  advance orbit18 (pi_checked est18 est18 3552042819071767574563123321657710407428557618474 32096461021917593482206716458997353289028395394 (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
lemma orbit20 : Nat.primeCounting^[20] (10^88) ≤ 302895025376834377815160234167605403370541049 :=
  advance orbit19 (pi_checked est18 est18 32096461021917593482206716458997353289028395394 302895025376834377815160234167605403370541049 (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
lemma orbit21 : Nat.primeCounting^[21] (10^88) ≤ 2989877156347404953998420082044471204483322 :=
  advance orbit20 (pi_checked est18 est18 302895025376834377815160234167605403370541049 2989877156347404953998420082044471204483322 (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
lemma orbit22 : Nat.primeCounting^[22] (10^88) ≤ 30921361606051061399305566721510934010481 :=
  advance orbit21 (pi_checked est18 est17 2989877156347404953998420082044471204483322 30921361606051061399305566721510934010481 (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
lemma orbit23 : Nat.primeCounting^[23] (10^88) ≤ 335643748586909692867877568075810822213 :=
  advance orbit22 (pi_checked est18 est17 30921361606051061399305566721510934010481 335643748586909692867877568075810822213 (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
lemma orbit24 : Nat.primeCounting^[24] (10^88) ≤ 3831269099105404272474576409076565417 :=
  advance orbit23 (pi_checked est18 est16 335643748586909692867877568075810822213 3831269099105404272474576409076565417 (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
lemma orbit25 : Nat.primeCounting^[25] (10^88) ≤ 46083538097617648100390747282395994 :=
  advance orbit24 (pi_checked est18 est16 3831269099105404272474576409076565417 46083538097617648100390747282395994 (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
lemma orbit26 : Nat.primeCounting^[26] (10^88) ≤ 585407748913475666252999345914977 :=
  advance orbit25 (pi_checked est17 est15 46083538097617648100390747282395994 585407748913475666252999345914977 (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
lemma orbit27 : Nat.primeCounting^[27] (10^88) ≤ 7872954546362386803484166563786 :=
  advance orbit26 (pi_checked est16 est15 585407748913475666252999345914977 7872954546362386803484166563786 (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
lemma orbit28 : Nat.primeCounting^[28] (10^88) ≤ 112388066119172468016146791067 :=
  advance orbit27 (pi_checked est16 est14 7872954546362386803484166563786 112388066119172468016146791067 (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
lemma orbit29 : Nat.primeCounting^[29] (10^88) ≤ 1707907213191537987285068794 :=
  advance orbit28 (pi_checked est15 est13 112388066119172468016146791067 1707907213191537987285068794 (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
lemma orbit30 : Nat.primeCounting^[30] (10^88) ≤ 27716296777589073404326716 :=
  advance orbit29 (pi_checked est15 est13 1707907213191537987285068794 27716296777589073404326716 (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
lemma orbit31 : Nat.primeCounting^[31] (10^88) ≤ 482029172139519324822467 :=
  advance orbit30 (pi_checked est14 est11 27716296777589073404326716 482029172139519324822467 (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
lemma orbit32 : Nat.primeCounting^[32] (10^88) ≤ 9018716255368129994187 :=
  advance orbit31 (pi_checked est13 est11 482029172139519324822467 9018716255368129994187 (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
lemma orbit33 : Nat.primeCounting^[33] (10^88) ≤ 182300379456782108013 :=
  advance orbit32 (pi_checked est13 est10 9018716255368129994187 182300379456782108013 (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
lemma orbit34 : Nat.primeCounting^[34] (10^88) ≤ 4001009775885819373 :=
  advance orbit33 (pi_checked est12 est9 182300379456782108013 4001009775885819373 (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
lemma orbit35 : Nat.primeCounting^[35] (10^88) ≤ 95846608357894201 :=
  advance orbit34 (pi_checked est11 est8 4001009775885819373 95846608357894201 (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
lemma orbit36 : Nat.primeCounting^[36] (10^88) ≤ 2521576015437529 :=
  advance orbit35 (pi_checked est10 est7 95846608357894201 2521576015437529 (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
lemma orbit37 : Nat.primeCounting^[37] (10^88) ≤ 73410256671157 :=
  advance orbit36 (pi_checked est9 est6 2521576015437529 73410256671157 (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
lemma orbit38 : Nat.primeCounting^[38] (10^88) ≤ 2383073232228 :=
  advance orbit37 (pi_checked est8 est5 73410256671157 2383073232228 (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
lemma orbit39 : Nat.primeCounting^[39] (10^88) ≤ 87061613351 :=
  advance orbit38 (pi_checked est7 est4 2383073232228 87061613351 (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
lemma orbit40 : Nat.primeCounting^[40] (10^88) ≤ 3622151575 :=
  advance orbit39 (pi_checked est6 est3 87061613351 3622151575 (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
lemma orbit41 : Nat.primeCounting^[41] (10^88) ≤ 174371637 :=
  advance orbit40 (pi_checked est5 est2 3622151575 174371637 (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

theorem pi44 : Nat.primeCounting^[44] (10^88) ≤ 52710 := by
  have h : Nat.primeCounting^[41] (10^88) ≤ 174438966 := orbit41.trans (by decide)
  have h42 : Nat.primeCounting^[42] (10^88) ≤ 9737286 :=
    (advance h pp46).trans (by decide)
  have h43 : Nat.primeCounting^[43] (10^88) ≤ 648390 :=
    (advance h42 pp4).trans (by decide)
  exact advance h43 pp1
end CountCert

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a091984.main) :=
  OMA.disproof_of_pi44 CountCert.pi44
