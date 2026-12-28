import OMAStatements.S_mo_171524
import Mathlib


namespace OMA.Aux171
open OMA.S_mo_171524 Real MeasureTheory Set Filter

lemma term_pos (m : ℕ) {u : ℝ} (hu : 0 ≤ u) : 0 < term m u := by
  have hx : 3 < π * ((m:ℝ)+1)^2 :=
    pi_gt_three.trans_le (le_mul_of_one_le_right pi_pos.le (one_le_pow₀ (by simp)))
  have h : 6 < 4 * (π * ((m:ℝ)+1)^2 * exp (2*u)) := by
    nlinarith [one_le_exp (show 0 ≤ 2*u by linarith)]
  have e : exp (9*u/2) = exp (2*u) * exp (5*u/2) := by rw [← exp_add]; ring_nf
  refine mul_pos ?_ (exp_pos _)
  rw [e]
  nlinarith [mul_pos (mul_pos (three_pos.trans hx) (exp_pos (5*u/2))) (sub_pos.2 h)]

noncomputable def c (m : ℕ) : ℝ := 4 * π^2 * (((m:ℝ)+1)^4 * exp (-((m:ℝ)+1)))

lemma c_summable : Summable c := by
  have h := (summable_nat_add_iff 1).2 (summable_pow_mul_exp_neg_nat_mul 4 one_pos)
  simp only [Nat.cast_add_one, neg_one_mul] at h
  exact h.mul_left _

lemma term_le (m : ℕ) {u : ℝ} (hu : 0 ≤ u) : term m u ≤ c m * exp (-u) := by
  have hr : (1:ℝ) ≤ m+1 := by simp
  have h : exp (9*u/2) * exp (-π * ((m:ℝ)+1)^2 * exp (2*u)) ≤ exp (-((m:ℝ)+1)) * exp (-u) := by
    rw [← exp_add, ← exp_add, exp_le_exp]
    have : 3 * (((m:ℝ)+1)^2 * (2*u+1)) ≤ π * (((m:ℝ)+1)^2 * exp (2*u)) :=
      mul_le_mul pi_gt_three.le (mul_le_mul_of_nonneg_left (add_one_le_exp _) (sq_nonneg _))
        (by positivity) pi_pos.le
    nlinarith [mul_le_mul_of_nonneg_right (le_self_pow₀ hr two_ne_zero) (show 0 ≤ 2*u+1 by linarith),
      mul_le_mul_of_nonneg_right hr hu]
  have := mul_le_mul_of_nonneg_left h (show 0 ≤ 4*π^2*((m:ℝ)+1)^4 by positivity)
  have : 0 ≤ 6 * π * ((m:ℝ)+1)^2 * exp (5*u/2) * exp (-π * ((m:ℝ)+1)^2 * exp (2*u)) := by positivity
  unfold term c
  linarith

lemma term_summable {u : ℝ} (hu : 0 ≤ u) : Summable (fun m => term m u) :=
  .of_nonneg_of_le (fun m => (term_pos m hu).le) (fun m => term_le m hu) (c_summable.mul_right _)

lemma phi_pos {u : ℝ} (hu : 0 ≤ u) : 0 < phi u :=
  (term_summable hu).tsum_pos (fun m => (term_pos m hu).le) 0 (term_pos 0 hu)

lemma integ (k : ℕ) : IntegrableOn (fun u => u^k * phi u) (Ioi 0) := by
  have h : IntegrableOn (fun u : ℝ => exp (-u) * u^k) (Ioi 0) := by
    simpa using GammaIntegral_convergent (s := k+1) (by positivity)
  have hc : ContinuousOn phi (Ioi 0) := continuousOn_tsum (fun m => by unfold term; fun_prop) c_summable
    fun m u (hu : 0 < u) => by
      rw [norm_of_nonneg (term_pos m hu.le).le]
      exact (term_le m hu.le).trans (mul_le_of_le_one_right (by unfold c; positivity)
        (exp_le_one_iff.2 (by linarith)))
  refine (h.const_mul (∑' m, c m)).mono' (((continuousOn_pow k).mul hc).aestronglyMeasurable measurableSet_Ioi)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun u (hu : 0 < u) => ?_)
  have := phi_pos hu.le
  rw [norm_of_nonneg (by positivity), mul_comm (exp _), mul_left_comm]
  exact mul_le_mul_of_nonneg_left (((term_summable hu.le).tsum_le_tsum (fun m => term_le m hu.le)
    (c_summable.mul_right _)).trans_eq tsum_mul_right) (by positivity)

lemma pos_int (k : ℕ) {a : ℝ} (ha : 0 ≤ a) : 0 < ∫ u in Ioi a, u^k * phi u := by
  have h : ∀ u ∈ Ioi a, 0 < u^k * phi u := fun u (hu : a < u) =>
    mul_pos (pow_pos (ha.trans_lt hu) k) (phi_pos (ha.trans_lt hu).le)
  rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => (h u hu).le)
    ((integ k).mono_set (Ioi_subset_Ioi ha))]
  exact (show 0 < volume (Ioi a) by simp).trans_le
    (measure_mono (subset_inter (fun u hu => (h u hu).ne') subset_rfl))

lemma moment_pos (k : ℕ) : 0 < moment k := mul_pos two_pos (pos_int k le_rfl)

lemma ratio (η : ℝ) (hη : 0 < η) : ∀ᶠ k in atTop, moment k ≤ η * moment (k+1) := by
  obtain ⟨M, hM, rfl⟩ : ∃ M : ℝ, 0 < M ∧ η = M⁻¹ := ⟨η⁻¹, inv_pos.2 hη, (inv_inv η).symm⟩
  have hp : IntegrableOn phi (Ioi 0) := by simpa using integ 0
  have hJ : 0 < ∫ u in Ioi (M+1), phi u := by simpa using pos_int 0 (a := M+1) (by positivity)
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (show 1 < (M+1)/M by
    rw [one_lt_div hM]; linarith)).eventually_ge_atTop
    (M * (∫ u in Ioi 0, phi u) / ∫ u in Ioi (M+1), phi u)] with k hk
  rw [div_pow, le_div_iff₀ (by positivity), div_mul_eq_mul_div, div_le_iff₀ hJ, mul_assoc,
    mul_comm _ (M^k), ← mul_assoc, ← pow_succ'] at hk
  have h1 := (hp.const_mul ((M+1)^k)).indicator (measurableSet_Ioi (a := M+1))
  have h2 := hp.const_mul (M^(k+1))
  have h3 := (integ k).const_mul M
  have key := setIntegral_mono_on (h1.sub h2) ((integ (k+1)).sub h3) measurableSet_Ioi fun u (hu : 0 < u) => by
    have hf := (phi_pos hu.le).le
    simp only [Pi.sub_apply, indicator_apply]
    split_ifs with h
    · have : (M+1)^k ≤ u^k * (u-M) := (pow_le_pow_left₀ (by positivity) (le_of_lt h) k).trans
        (le_mul_of_one_le_right (by positivity) (by rw [mem_Ioi] at h; linarith))
      have := mul_le_mul_of_nonneg_right this hf
      have : 0 ≤ M^(k+1) * phi u := by positivity
      rw [pow_succ u]; linarith
    · have : -M^(k+1) ≤ u^k * (u-M) := by
        rcases le_total u M with h | h
        · rw [pow_succ, neg_le, ← mul_neg, neg_sub]
          exact mul_le_mul (pow_le_pow_left₀ hu.le h k) (by linarith) (by linarith) (by positivity)
        · exact (neg_nonpos.2 (by positivity)).trans (mul_nonneg (by positivity) (sub_nonneg.2 h))
      have := mul_le_mul_of_nonneg_right this hf
      rw [pow_succ u]; linarith
  rw [integral_sub' h1 h2, integral_sub' (integ (k+1)) h3, integral_const_mul, integral_const_mul,
    setIntegral_indicator measurableSet_Ioi, inter_eq_right.2 (Ioi_subset_Ioi (by positivity)),
    integral_const_mul] at key
  rw [inv_mul_eq_div, le_div_iff₀ hM]
  unfold moment
  linarith

lemma record (η : ℝ) (hη : 0 < η) : ∀ᶠ n in atTop, ∀ i ≤ n, moment i * η^i ≤ moment n * η^n := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ratio (η/2) (by positivity))
  set d : ℕ → ℝ := fun i => moment i * η^i with hd
  have dpos : ∀ i, 0 < d i := fun i => mul_pos (moment_pos i) (pow_pos hη i)
  have dstep : ∀ k, N ≤ k → 2 * d k ≤ d (k+1) := fun k hk => by
    have := mul_le_mul_of_nonneg_right (hN k hk) (pow_pos hη k).le
    simp only [hd, pow_succ]; linarith
  have : Tendsto (fun t => d (t + N)) atTop atTop :=
    tendsto_atTop_of_geom_le (dpos _) one_lt_two fun t =>
      (dstep (t+N) (Nat.le_add_left _ _)).trans_eq (by rw [Nat.add_right_comm])
  filter_upwards [((tendsto_add_atTop_iff_nat N).1 this).eventually_ge_atTop (∑ i ∈ Finset.range N, d i)]
    with n h1 i hi
  change d i ≤ d n
  rcases lt_or_ge i N with h | h
  · exact (Finset.single_le_sum (fun j _ => (dpos j).le) (Finset.mem_range.2 h)).trans h1
  · exact Nat.le_induction le_rfl (fun k hk _ => by linarith [dstep k (h.trans hk), dpos k]) n hi

lemma root_bound (n : ℕ) (a : ℕ → ℂ) (R : ℝ) (hR : 0 < R) (han : a n ≠ 0)
    (h : ∀ i < n, ‖a i‖ ≤ ‖a n‖ * R^(n-i)) (w : ℂ)
    (hw : ∑ i ∈ Finset.range (n+1), a i * w^i = 0) : ‖w‖ < 2 * R := by
  by_contra! hc
  rw [Finset.sum_range_succ] at hw
  have b1 : ‖a n‖ * ‖w‖^n ≤ ‖a n‖ * (R * ∑ i ∈ Finset.range n, ‖w‖^i * R^(n-1-i)) := by
    rw [← norm_pow, ← norm_mul, eq_neg_of_add_eq_zero_right hw, norm_neg, Finset.mul_sum, Finset.mul_sum]
    refine norm_sum_le_of_le _ fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [norm_mul, norm_pow]
    refine (mul_le_mul_of_nonneg_right (h i hi) (by positivity)).trans_eq ?_
    rw [show n - i = n - 1 - i + 1 by omega, pow_succ]; ring
  have b2 := mul_le_mul_of_nonneg_right (le_of_mul_le_mul_left b1 (norm_pos_iff.2 han))
    (show 0 ≤ ‖w‖ - R by linarith)
  rw [mul_assoc, geom_sum₂_mul] at b2
  linarith [mul_pos hR (pow_pos hR n),
    mul_le_mul_of_nonneg_left (show R ≤ ‖w‖ - R by linarith) (show 0 ≤ ‖w‖^n by positivity)]

noncomputable def acoef (s o : ℕ) (σ : ℂ) (k : ℕ) : ℂ :=
  σ ^ k * ((moment (s * k + o) : ℂ) / ((s * k + o).factorial : ℂ))

lemma norm_acoef (s o : ℕ) (σ : ℂ) (hσ : ‖σ‖ = 1) (k : ℕ) :
    ‖acoef s o σ k‖ = moment (s*k+o) / (s*k+o).factorial := by
  simp [acoef, hσ, abs_of_pos (moment_pos _)]

lemma acoef_ne (s o : ℕ) (σ : ℂ) (hσ : ‖σ‖ = 1) (k : ℕ) : acoef s o σ k ≠ 0 :=
  norm_pos_iff.1 (by rw [norm_acoef s o σ hσ]; exact div_pos (moment_pos _) (by positivity))

theorem collapse (s o : ℕ) (hs : 1 ≤ s) (σ : ℂ) (hσ : ‖σ‖ = 1) :
    rootsCollapse (sectionPolynomial s o σ) (fun n => s*n+o) := by
  constructor
  · intro n hpos
    have hc : (sectionPolynomial s o σ n).coeff (s*n+o) = acoef s o σ n := by
      simp only [sectionPolynomial, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
      simp [acoef, show s ≠ 0 by omega]
    obtain ⟨x, hx⟩ := Complex.exists_root (Polynomial.natDegree_pos_iff_degree_pos.1
      (hpos.trans_le (Polynomial.le_natDegree_of_ne_zero (hc ▸ acoef_ne s o σ hσ n))))
    exact ⟨x / (s*n+o : ℕ), by rwa [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hpos.ne')]⟩
  · intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1 (record (ε/2) (by positivity))
    filter_upwards [eventually_ge_atTop (N+1)] with n hn z hz
    have hsn : n ≤ s * n := Nat.le_mul_of_pos_left n hs
    set S := s*n+o with hS
    have hS0 : 0 < S := by omega
    have ev : ∀ x : ℂ, (sectionPolynomial s o σ n).eval x =
        x^o * ∑ k ∈ Finset.range (n+1), acoef s o σ k * (x^s)^k := fun x => by
      simp only [sectionPolynomial, acoef, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Finset.mul_sum, pow_add, pow_mul]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [ev, mul_eq_zero] at hz
    rcases hz with h | h
    · have := (mul_eq_zero.1 (pow_eq_zero_iff'.1 h).1).resolve_left (Nat.cast_ne_zero.2 hS0.ne')
      simpa [this] using hε
    · have rb := root_bound n (acoef s o σ) (((S:ℝ) * (ε/2))^s) (by positivity) (acoef_ne s o σ hσ n)
        (fun i hi => ?_) _ h
      · have : ‖(S:ℂ) * z‖^s < (S * ε)^s := by
          rw [← norm_pow]
          refine rb.trans_le ?_
          rw [show (S:ℝ)*ε = 2 * (S*(ε/2)) by ring, mul_pow 2]
          gcongr
          exact le_self_pow₀ one_le_two (by omega)
        have := lt_of_pow_lt_pow_left₀ s (by positivity) this
        rw [norm_mul, Complex.norm_natCast] at this
        exact lt_of_mul_lt_mul_left this (Nat.cast_nonneg _)
      · have hmd : S = s*i+o + s*(n-i) := by
          have := Nat.mul_le_mul_left s hi.le
          rw [Nat.mul_sub]; omega
        have hrec := hN S (by omega) (s*i+o) (by omega)
        rw [norm_acoef s o σ hσ, norm_acoef s o σ hσ, ← pow_mul, ← hS]
        rw [hmd] at hrec ⊢
        generalize s*i+o = m at *
        generalize s*(n-i) = d at *
        have hrec' : moment m ≤ moment (m+d) * (ε/2)^d :=
          le_of_mul_le_mul_right (hrec.trans_eq (by rw [pow_add]; ring)) (pow_pos (half_pos hε) m)
        have fac : ((m+d).factorial : ℝ) ≤ m.factorial * ((m+d : ℕ) : ℝ)^d := by
          exact_mod_cast (Nat.factorial_mul_ascFactorial m d).symm.trans_le
            (Nat.mul_le_mul_left _ (Nat.ascFactorial_le_pow_add m d))
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity), mul_pow]
        calc moment m * (m+d).factorial ≤ moment (m+d) * (ε/2)^d * (m.factorial * ((m+d : ℕ) : ℝ)^d) :=
              mul_le_mul hrec' fac (Nat.cast_nonneg _) (mul_nonneg (moment_pos _).le (by positivity))
          _ = _ := by ring

end OMA.Aux171

open OMA.Aux171 in
theorem OMA.solution : type_of% @OMA.S_mo_171524.main := by
  exact ⟨by simpa [Function.id_def] using collapse 1 0 le_rfl 1 norm_one, collapse 2 0 one_le_two (-1) (by simp),
    collapse 2 1 one_le_two (-1) (by simp)⟩
