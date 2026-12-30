import OMAStatements.S_mo_415025_c2
import Mathlib

open Filter Topology MeasureTheory
open scoped ContDiff

namespace OMA.P_mo_415025_c2
open OMA.S_mo_415025_c2

/-- the integer sequence with first value `i` and inhomogeneous term `c` -/
def u (i c : ℤ) : ℕ → ℤ
  | 0 => i
  | k + 1 => u i c k - ∑ j : Fin (k + 1), ((k + 1).choose j : ℤ) * u i c j - c
decreasing_by all_goals omega

theorem u_zero (i c : ℤ) : u i c 0 = i := by rw [u]

theorem u_succ (i c : ℤ) (k : ℕ) :
    u i c (k + 1) = u i c k - ∑ j ∈ Finset.range (k + 1), ((k + 1).choose j : ℤ) * u i c j - c := by
  rw [u, Finset.sum_range (fun j => ((k + 1).choose j : ℤ) * u i c j)]

theorem lin {R : Type*} [CommRing R] (P : ℕ → R)
    (hP : ∀ k, P k = ∑ j ∈ Finset.range (k + 2), ((k + 1).choose j : R) * P j + 1) (k : ℕ) :
    P k = (u 0 1 k : R) + (u 1 0 k : R) * P 0 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | k
    · simp [u_zero]
    · have h := hP k
      rw [Finset.sum_range_succ] at h
      have h2 : ∑ j ∈ Finset.range (k + 1), ((k + 1).choose j : R) * P j =
          ∑ j ∈ Finset.range (k + 1), ((k + 1).choose j : R) * (u 0 1 j : R) +
          (∑ j ∈ Finset.range (k + 1), ((k + 1).choose j : R) * (u 1 0 j : R)) * P 0 := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [ih j (Finset.mem_range.1 hj)]
        ring
      rw [h2, ih k (by omega)] at h
      rw [u_succ, u_succ]
      push_cast
      simp only [Nat.choose_self, Nat.cast_one, one_mul] at h
      linear_combination -h

theorem pas (n : ℕ) (g : ℕ → ℝ) :
    ∑ j ∈ Finset.range (n + 2), ((n + 1).choose j : ℝ) * g j =
      ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * g j +
        ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * g (j + 1) := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ' (fun j => (n.choose j : ℝ) * g j)]
  simp only [Nat.choose_succ_succ, Nat.cast_add, add_mul, Finset.sum_add_distrib]
  rw [Finset.sum_range_succ (fun j => (n.choose (j + 1) : ℝ) * g (j + 1))]
  simp
  ring

/-! ### the p-adic side -/

section padic
variable (p : ℕ) [hp : Fact p.Prime]

theorem pow_dvd (m : ℕ) : p ^ m ∣ (p * m).factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Nat.mul_succ]
    exact (mul_dvd_mul ih (Nat.dvd_factorial hp.out.pos le_rfl)).trans
      (Nat.factorial_mul_factorial_dvd_factorial_add _ _)

theorem fact_tendsto : Tendsto (fun n : ℕ => (n.factorial : ℚ_[p])) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ hp1)
  refine ⟨p * m, fun n hn => ?_⟩
  obtain ⟨c, hc⟩ := (pow_dvd p m).trans (Nat.factorial_dvd_factorial hn)
  rw [dist_zero_right, hc]
  push_cast
  rw [norm_mul, norm_pow, Padic.norm_p]
  have h1 : ‖(c : ℚ_[p])‖ ≤ 1 := by exact_mod_cast Padic.norm_int_le_one (p := p) c
  calc _ ≤ ((p : ℝ)⁻¹) ^ m * 1 := by gcongr
    _ < ε := by simpa using hm

theorem summ (k : ℕ) :
    Summable (fun n : ℕ => ((n + 1 : ℕ) : ℚ_[p]) ^ k * ((n + 1).factorial : ℚ_[p])) := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  rw [Nat.cofinite_eq_atTop]
  have h := (tendsto_add_atTop_iff_nat 1).2 (fact_tendsto p)
  refine squeeze_zero_norm (fun n => ?_) (tendsto_zero_iff_norm_tendsto_zero.1 h)
  have h1 : ‖((n + 1 : ℕ) : ℚ_[p])‖ ≤ 1 := by
    exact_mod_cast Padic.norm_int_le_one (p := p) ((n + 1 : ℕ) : ℤ)
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) h1)

theorem padic_rec (k : ℕ) :
    ∑' n : ℕ, ((n + 1 : ℕ) : ℚ_[p]) ^ k * ((n + 1).factorial : ℚ_[p]) =
      ∑ j ∈ Finset.range (k + 2), ((k + 1).choose j : ℚ_[p]) *
        ∑' n : ℕ, ((n + 1 : ℕ) : ℚ_[p]) ^ j * ((n + 1).factorial : ℚ_[p]) + 1 := by
  rw [(summ p k).tsum_eq_zero_add]
  simp_rw [← tsum_mul_left]
  rw [← Summable.tsum_finsetSum (fun j _ => (summ p j).mul_left _), add_comm]
  congr 1
  · refine tsum_congr fun n => ?_
    have h : ((n + 1 + 1 : ℕ) : ℚ_[p]) ^ (k + 1) =
        ∑ j ∈ Finset.range (k + 2), ((k + 1).choose j : ℚ_[p]) * ((n + 1 : ℕ) : ℚ_[p]) ^ j := by
      rw [Nat.cast_succ (n + 1), add_pow]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul, ← h, Nat.factorial_succ (n + 1)]
    push_cast
    ring
  · simp

end padic

/-! ### the operator `x d/dx` -/

theorem xDeriv_congr {f g : ℝ → ℝ} (h : ∀ x, 0 < x → f x = g x) (x : ℝ) (hx : 0 < x) :
    xDeriv f x = xDeriv g x := by
  have : f =ᶠ[𝓝 x] g := by
    filter_upwards [Ioi_mem_nhds hx] with y hy using h y hy
  simp only [xDeriv, this.deriv_eq]

theorem xDeriv_smooth {f : ℝ → ℝ} (h : ContDiffOn ℝ ∞ f (Set.Ioi 0)) :
    ContDiffOn ℝ ∞ (xDeriv f) (Set.Ioi 0) :=
  contDiffOn_id.mul ((contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi).1 h).2

theorem iter_smooth {f : ℝ → ℝ} (h : ContDiffOn ℝ ∞ f (Set.Ioi 0)) (k : ℕ) :
    ContDiffOn ℝ ∞ (xDeriv^[k] f) (Set.Ioi 0) := by
  induction k with
  | zero => exact h
  | succ k ih => rw [Function.iterate_succ_apply']; exact xDeriv_smooth ih

theorem iter_rec {G : ℝ → ℝ} (h : ContDiffOn ℝ ∞ G (Set.Ioi 0))
    (hG : ∀ x, 0 < x → G x = x * (xDeriv G x + G x + 1)) (k : ℕ) :
    ∀ x, 0 < x → xDeriv^[k] G x =
      x * (∑ j ∈ Finset.range (k + 2), ((k + 1).choose j : ℝ) * xDeriv^[j] G x + 1) := by
  induction k with
  | zero =>
    intro x hx
    simpa [Finset.sum_range_succ, add_comm, add_left_comm] using hG x hx
  | succ k ih =>
    intro x hx
    rw [Function.iterate_succ_apply', xDeriv_congr ih x hx, pas (k + 1) (fun j => xDeriv^[j] G x)]
    have hd : ∀ j, HasDerivAt (xDeriv^[j] G) (deriv (xDeriv^[j] G) x) x := fun j =>
      (((iter_smooth h j).differentiableOn (by simp)).differentiableAt
        (Ioi_mem_nhds hx)).hasDerivAt
    have h1 := (hasDerivAt_id x).mul ((HasDerivAt.fun_sum (u := Finset.range (k + 2))
      (fun j _ => (hd j).const_mul ((k + 1).choose j : ℝ))).add_const 1)
    have h2 := h1.deriv
    simp only [id] at h2
    have h3 : ∀ j, xDeriv^[j + 1] G x = x * deriv (xDeriv^[j] G) x := fun j => by
      rw [Function.iterate_succ_apply']; rfl
    simp only [h3]
    have h4 : ∑ j ∈ Finset.range (k + 2), ((k + 1).choose j : ℝ) * (x * deriv (xDeriv^[j] G) x) =
        x * ∑ j ∈ Finset.range (k + 2), ((k + 1).choose j : ℝ) * deriv (xDeriv^[j] G) x := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [h4]
    unfold xDeriv at h2 ⊢
    refine (congrArg (x * ·) h2).trans ?_
    ring

/-! ### the principal value -/

/-- `(e^(-v) - 1) / v`, extended continuously -/
noncomputable def q : ℝ → ℝ := dslope (fun v : ℝ => Real.exp (-v)) 0

theorem q_cont : Continuous q := by
  rw [continuous_iff_continuousAt]
  intro v
  rcases eq_or_ne v 0 with rfl | hv
  · exact continuousAt_dslope_same.2 (by fun_prop)
  · exact (continuousAt_dslope_of_ne hv).2 (by fun_prop)

theorem q_ne {v : ℝ} (hv : v ≠ 0) : q v = (Real.exp (-v) - 1) / v := by
  rw [q, dslope_of_ne _ hv, slope_def_field]
  simp

theorem q_int (a b : ℝ) : IntervalIntegrable q volume a b := q_cont.intervalIntegrable a b

theorem e_int {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun v : ℝ => Real.exp (-v) / v) (Set.Ioi c) := by
  have h : IntegrableOn (fun v : ℝ => Real.exp (-v) * c⁻¹) (Set.Ioi c) :=
    (integrableOn_exp_neg_Ioi c).mul_const _
  refine h.mono' ?_ ?_
  · exact (Measurable.div (by fun_prop) measurable_id).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun v hv => ?_)
    have hv' : c < v := hv
    have : 0 < v := hc.trans hv'
    rw [Real.norm_eq_abs, abs_of_pos (by positivity), div_eq_mul_inv]
    gcongr

theorem e_split {a b : ℝ} (h : (0 : ℝ) ∉ Set.uIcc a b) :
    ∫ v in a..b, Real.exp (-v) / v = (∫ v in a..b, q v) + ∫ v in a..b, v⁻¹ := by
  rw [← intervalIntegral.integral_add (q_int a b)
    (intervalIntegral.intervalIntegrable_inv (fun v hv h0 => h (h0 ▸ hv)) continuousOn_id)]
  refine intervalIntegral.integral_congr fun v hv => ?_
  have hv0 : v ≠ 0 := fun h0 => h (h0 ▸ hv)
  simp only [q_ne hv0]
  field_simp
  ring

/-- the regularised integral of `e^(-v) / v` over `v > -s` -/
noncomputable def B (s : ℝ) : ℝ :=
  (∫ v in (-s)..s, q v) + ∫ v in Set.Ioi s, Real.exp (-v) / v

noncomputable def F (x : ℝ) : ℝ := -(1 / x) * Real.exp (-(1 / x)) * B (1 / x)

theorem cut_eq {x ε : ℝ} (hx : 0 < x) (h0 : 0 < ε) (h1 : ε < 1 / x) :
    cutIntegral x ε =
      -(1 / x) * Real.exp (-(1 / x)) * (B (1 / x) - ∫ v in (-ε)..ε, q v) := by
  have key : ∀ t : ℝ, Real.exp (-t) / (1 - x * t) =
      -(1 / x) * Real.exp (-(1 / x)) * (Real.exp (-(t - 1 / x)) / (t - 1 / x)) := by
    intro t
    have e1 : Real.exp (-t) = Real.exp (-(1 / x)) * Real.exp (-(t - 1 / x)) := by
      rw [← Real.exp_add]; congr 1; ring
    have e2 : 1 - x * t = -x * (t - 1 / x) := by field_simp; ring
    rw [e1, e2, div_eq_mul_inv, div_eq_mul_inv, mul_inv, inv_neg]
    ring
  have hs : 0 < 1 / x := by positivity
  unfold cutIntegral
  simp_rw [key]
  generalize 1 / x = s at *
  rw [intervalIntegral.integral_const_mul, integral_const_mul,
    intervalIntegral.integral_comp_sub_right (fun v => Real.exp (-v) / v) s]
  have tail : ∫ t in Set.Ioi (s + ε), Real.exp (-(t - s)) / (t - s) =
      ∫ v in Set.Ioi ε, Real.exp (-v) / v := by
    have := (measurePreserving_sub_right volume s).setIntegral_preimage_emb
      (measurableEmbedding_subRight s) (fun v => Real.exp (-v) / v) (Set.Ioi ε)
    rw [← this]
    congr 2
    ext t
    simp [add_comm]
  rw [tail, ← intervalIntegral.integral_interval_add_Ioi (e_int h0) (e_int hs),
    e_split (a := 0 - s), e_split (a := ε), integral_inv_of_neg, integral_inv_of_pos h0 hs]
  · have l : Real.log ((s - ε - s) / (0 - s)) + Real.log (s / ε) = 0 := by
      rw [← Real.log_mul]
      · rw [show (s - ε - s) / (0 - s) * (s / ε) = 1 by
          have : (0 - s) ≠ 0 := by linarith
          field_simp; ring]
        simp
      · exact div_ne_zero (by linarith) (by linarith)
      · positivity
    have i1 := intervalIntegral.integral_add_adjacent_intervals (q_int (-s) (-ε)) (q_int (-ε) ε)
    have i2 := intervalIntegral.integral_add_adjacent_intervals (q_int (-s) ε) (q_int ε s)
    rw [show (0 : ℝ) - s = -s by ring, show s - ε - s = -ε by ring] at *
    unfold B
    rw [← i2, ← i1]
    linear_combination (-s * Real.exp (-s)) * l
  · linarith
  · linarith
  · rw [Set.uIcc_of_le h1.le]; intro h; linarith [h.1]
  · rw [Set.uIcc_of_le (by linarith)]; intro h; linarith [h.2]

theorem cut_tendsto {x : ℝ} (hx : 0 < x) : Tendsto (cutIntegral x) (𝓝[>] 0) (𝓝 (F x)) := by
  have hc : Continuous fun ε : ℝ => ∫ v in (-ε)..ε, q v :=
    by
      have h := intervalIntegral.continuous_primitive (fun a b => q_int a b) 0
      have e : (fun ε : ℝ => ∫ v in (-ε)..ε, q v) =
          fun ε => (∫ v in (0 : ℝ)..ε, q v) - ∫ v in (0 : ℝ)..(-ε), q v := by
        funext ε
        rw [intervalIntegral.integral_interval_sub_left (q_int _ _) (q_int _ _)]
      rw [e]
      exact h.sub (h.comp continuous_neg)
  have h0 : Tendsto (fun ε : ℝ => ∫ v in (-ε)..ε, q v) (𝓝[>] 0) (𝓝 0) := by
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using this
  have h1 : Tendsto (fun ε : ℝ => -(1 / x) * Real.exp (-(1 / x)) *
      (B (1 / x) - ∫ v in (-ε)..ε, q v)) (𝓝[>] 0) (𝓝 (F x)) := by
    have := (h0.const_sub (B (1 / x))).const_mul (-(1 / x) * Real.exp (-(1 / x)))
    simpa [F] using this
  refine h1.congr' ?_
  have : Set.Ioo (0 : ℝ) (1 / x) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (by positivity)
  filter_upwards [this] with ε hε
  exact (cut_eq hx hε.1 hε.2).symm

theorem B_deriv {s : ℝ} (hs : 0 < s) : HasDerivAt B (-Real.exp s / s) s := by
  have pr : ∀ a b : ℝ, HasDerivAt (fun u => ∫ v in a..u, q v) (q b) b := fun a b =>
    intervalIntegral.integral_hasDerivAt_right (q_int a b)
      q_cont.stronglyMeasurable.stronglyMeasurableAtFilter q_cont.continuousAt
  have h1 : HasDerivAt (fun u => ∫ v in (-u)..u, q v) (q s + q (-s)) s := by
    have e : (fun ε : ℝ => ∫ v in (-ε)..ε, q v) =
        fun ε => (∫ v in (0 : ℝ)..ε, q v) - ∫ v in (0 : ℝ)..(-ε), q v := by
      funext ε
      rw [intervalIntegral.integral_interval_sub_left (q_int _ _) (q_int _ _)]
    rw [e]
    have := (pr 0 s).sub ((pr 0 (-s)).scomp s (hasDerivAt_neg s))
    refine this.congr_deriv ?_
    simp only [smul_eq_mul]
    ring
  have h2 : HasDerivAt (fun u => ∫ v in Set.Ioi u, Real.exp (-v) / v) (-(Real.exp (-s) / s)) s := by
    have h3 : HasDerivAt (fun u => ∫ v in s..u, Real.exp (-v) / v) (Real.exp (-s) / s) s := by
      apply intervalIntegral.integral_hasDerivAt_right (by simp)
      · exact (Measurable.div (by fun_prop) measurable_id).stronglyMeasurable.stronglyMeasurableAtFilter
      · exact ContinuousAt.div (by fun_prop) continuousAt_id hs.ne'
    refine (h3.const_sub (∫ v in Set.Ioi s, Real.exp (-v) / v)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hs] with u hu
    rw [← intervalIntegral.integral_interval_add_Ioi (e_int hs) (e_int hu)]
    ring
  refine (h1.add h2).congr_deriv ?_
  rw [q_ne hs.ne', q_ne (neg_ne_zero.2 hs.ne'), neg_neg]
  field_simp
  ring

theorem F_deriv {x : ℝ} (hx : 0 < x) : HasDerivAt F (((1 - x) * F x - 1) / x ^ 2) x := by
  have hs : 0 < 1 / x := by positivity
  have i : HasDerivAt (fun y : ℝ => 1 / y) (-(1 / x ^ 2)) x := by
    simpa [one_div] using hasDerivAt_inv hx.ne'
  have h := (i.neg.mul (i.neg.exp)).mul ((B_deriv hs).comp x i)
  refine h.congr_deriv ?_
  simp only [F, Pi.mul_apply, Pi.neg_apply, Function.comp]
  have e : Real.exp (-(1 / x)) * Real.exp (1 / x) = 1 := by rw [← Real.exp_add]; simp
  generalize Real.exp (-(1 / x)) = A at *
  generalize B (1 / x) = b at *
  generalize Real.exp (1 / x) = E at *
  field_simp
  linear_combination -x * e

theorem F_smooth : ContDiffOn ℝ ∞ F (Set.Ioi 0) := by
  rw [contDiffOn_infty]
  intro n
  induction n with
  | zero =>
    exact contDiffOn_zero.2 fun x hx => (F_deriv hx).continuousAt.continuousWithinAt
  | succ n ih =>
    push_cast
    rw [contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun x hx => (F_deriv hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    have : ContDiffOn ℝ n (fun x => ((1 - x) * F x - 1) / x ^ 2) (Set.Ioi 0) :=
      (((contDiffOn_const.sub contDiffOn_id).mul ih).sub contDiffOn_const).div
        (contDiffOn_id.pow 2) (fun x hx => pow_ne_zero 2 (ne_of_gt hx))
    exact this.congr fun x hx => (F_deriv hx).deriv

theorem G_eq (x : ℝ) (hx : 0 < x) :
    F x - 1 = x * (xDeriv (fun x => F x - 1) x + (F x - 1) + 1) := by
  have h : deriv (fun x => F x - 1) x = ((1 - x) * F x - 1) / x ^ 2 :=
    ((F_deriv hx).sub_const 1).deriv
  rw [xDeriv, h]
  field_simp
  ring

end OMA.P_mo_415025_c2

open OMA.S_mo_415025_c2 OMA.P_mo_415025_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_415025_c2.main := by
  refine ⟨F, fun x hx => cut_tendsto hx, F_smooth, u 0 1, u 1 0, ⟨u_zero 0 1, u_succ 0 1⟩,
    ⟨u_zero 1 0, fun k => by simpa using u_succ 1 0 k⟩, fun k => ⟨fun p hp => ⟨summ p k, ?_⟩, ?_⟩⟩
  · have := lin (fun k => ∑' n : ℕ, ((n + 1 : ℕ) : ℚ_[p]) ^ k * ((n + 1).factorial : ℚ_[p]))
      (padic_rec p) k
    simpa using this
  · have := lin (fun k => xDeriv^[k] (fun x => F x - 1) 1) (fun k => by
      have := iter_rec (F_smooth.sub contDiffOn_const) G_eq k 1 one_pos
      simpa using this) k
    simpa using this
