import OMAStatements.S_mo_146998
import Mathlib.Analysis.Analytic.ConvergenceRadius
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace OMA.P146998

open Complex ContinuousLinearMap

private noncomputable def w (n j : ℕ) : ℝ := (2 ^ j) ^ n / 2 ^ j ^ 2

private noncomputable def term (n j : ℕ) (p : ℝ × ℝ) : ℂ :=
  w n j * exp ((2 ^ j * p.1 - (2 ^ j) ^ 2 * p.2 : ℝ) * I)

private noncomputable def S (n : ℕ) (p : ℝ × ℝ) : ℂ := ∑' j, term n j p

private lemma w_nonneg (n j : ℕ) : 0 ≤ w n j := by unfold w; positivity

private lemma summable_w (n : ℕ) : Summable (w n) := by
  refine summable_geometric_two.of_norm_bounded_eventually_nat ?_
  filter_upwards [Filter.eventually_gt_atTop n] with j hj
  rw [Real.norm_of_nonneg (w_nonneg n j), w, div_pow, one_pow,
    div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_mul, ← pow_add]
  exact pow_le_pow_right₀ one_le_two (by nlinarith)

private lemma norm_term (n j : ℕ) (p : ℝ × ℝ) : ‖term n j p‖ = w n j := by
  rw [term, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg (w_nonneg n j)]

private lemma hasSum_S (n : ℕ) (p : ℝ × ℝ) : HasSum (fun j => term n j p) (S n p) :=
  (Summable.of_norm_bounded (summable_w n) fun j => (norm_term n j p).le).hasSum

private noncomputable def D (z z' : ℂ) : ℝ × ℝ →L[ℝ] ℂ :=
  z • ofRealCLM.comp (fst ℝ ℝ ℝ) - z' • ofRealCLM.comp (snd ℝ ℝ ℝ)

private lemma hasFDerivAt_S (n : ℕ) (p : ℝ × ℝ) :
    HasFDerivAt (S n) (D (I * S (n + 1) p) (I * S (n + 2) p)) p := by
  have h : HasSum (fun j => D (I * term (n + 1) j p) (I * term (n + 2) j p))
      (D (I * S (n + 1) p) (I * S (n + 2) p)) :=
    (((hasSum_S _ p).mul_left I).smul_const _).sub (((hasSum_S _ p).mul_left I).smul_const _)
  rw [← h.tsum_eq]
  refine hasFDerivAt_tsum (f' := fun j q => D (I * term (n + 1) j q) (I * term (n + 2) j q))
    (((summable_w (n + 1)).mul_right ‖ofRealCLM.comp (fst ℝ ℝ ℝ)‖).add
      ((summable_w (n + 2)).mul_right ‖ofRealCLM.comp (snd ℝ ℝ ℝ)‖))
    (fun j q => ?_) (fun j q => ?_) (hasSum_S n 0).summable p
  · refine (((ofRealCLM.hasFDerivAt.comp q ((hasFDerivAt_fst.const_mul _).sub
      (hasFDerivAt_snd.const_mul _))).mul_const I).cexp.const_mul _).congr_fderiv ?_
    ext <;> simp [D, term, w, pow_succ] <;> ring
  · refine (norm_sub_le _ _).trans_eq ?_
    simp only [norm_smul, norm_mul, norm_I, one_mul, norm_term]

private lemma contDiff_S (k : ℕ) : ∀ n, ContDiff ℝ k (S n) := by
  induction k with
  | zero =>
    intro n
    rw [Nat.cast_zero, contDiff_zero]
    exact Differentiable.continuous fun p => (hasFDerivAt_S n p).differentiableAt
  | succ k ih =>
    exact fun n => contDiff_succ_iff_hasFDerivAt.2 ⟨_,
      ((contDiff_const.mul (ih _)).smul contDiff_const).sub
        ((contDiff_const.mul (ih _)).smul contDiff_const), hasFDerivAt_S n⟩

private lemma iter (k : ℕ) (t : ℝ) :
    iteratedDeriv k (fun y => S 0 (y, t)) = fun y => I ^ k * S k (y, t) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    funext y
    rw [pow_succ, mul_assoc]
    refine ((((hasFDerivAt_S k (y, t)).comp_hasDerivAt y
      (hasFDerivAt_prodMk_left y t).hasDerivAt).congr_deriv ?_).const_mul _).deriv
    simp [D]

private lemma not_analytic : ¬ AnalyticAt ℝ (fun x => S 0 (x, 0)) 0 := by
  rintro ⟨p, r, hp⟩
  obtain ⟨s, hs0, hs⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
  replace hs0 := ENNReal.coe_pos.mp hs0
  obtain ⟨C, hC0, hC⟩ := p.norm_le_div_pow_of_pos_of_lt_radius hs0 (hs.trans_le hp.r_le)
  obtain ⟨n, ⟨h1, h2⟩, h3⟩ := ((((tendsto_pow_const_div_const_pow_of_one_lt 1
      one_lt_two).eventually_lt_const (show (0 : ℝ) < s / 8 by positivity)).and
    ((tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ))).eventually_gt_atTop C)).and
      (Filter.eventually_gt_atTop 0)).exists
  have low : (2 : ℝ) ^ (2 * n) ^ 2 ≤
      ‖iteratedDeriv (2 * (2 * n)) (fun x => S 0 (x, 0)) 0‖ := by
    have h0 : S (2 * (2 * n)) (0, 0) = (∑' j, w (2 * (2 * n)) j : ℝ) := by
      simp [S, term, ofReal_tsum]
    rw [iter, norm_mul, norm_pow, norm_I, one_pow, one_mul, h0,
      norm_real, Real.norm_of_nonneg (tsum_nonneg (w_nonneg _))]
    refine le_of_eq_of_le ?_ ((summable_w _).le_tsum (2 * n) fun j _ => w_nonneg _ j)
    rw [w, eq_div_iff (by positivity), ← pow_add, ← pow_mul]
    ring
  have up : ‖iteratedDeriv (2 * (2 * n)) (fun x => S 0 (x, 0)) 0‖ ≤
      (4 * n) ^ (4 * n) * (C / s ^ (4 * n)) := by
    rw [show 2 * (2 * n) = 4 * n by ring, iteratedDeriv_eq_iteratedFDeriv,
      ← hp.factorial_smul 1, nsmul_eq_mul, norm_mul, Complex.norm_natCast]
    gcongr
    · exact_mod_cast Nat.factorial_le_pow (4 * n)
    · exact ((p _).le_opNorm _).trans (by simpa using hC (4 * n))
  refine (low.trans up).not_gt ?_
  calc (4 * n : ℝ) ^ (4 * n) * (C / s ^ (4 * n))
      < (4 * n) ^ (4 * n) * (2 ^ (4 * n) / s ^ (4 * n)) := by
        gcongr
        exact h2.trans_le (pow_le_pow_right₀ one_le_two (by omega))
    _ = (8 * n / s) ^ (4 * n) := by
      rw [← mul_div_assoc, ← mul_pow, ← div_pow]
      ring
    _ ≤ (2 ^ n) ^ (4 * n) := by
      gcongr
      rw [pow_one, div_lt_iff₀ (by positivity)] at h1
      rw [div_le_iff₀ (by positivity)]
      linarith
    _ = 2 ^ (2 * n) ^ 2 := by
      rw [← pow_mul]
      ring_nf

end OMA.P146998

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_146998.main) := by
  intro hmain
  refine OMA.P146998.not_analytic (hmain 2 one_lt_two ![0, 0, Complex.I] Complex.I_ne_zero 0 0
    Set.univ (OMA.P146998.S 0) isOpen_univ trivial
    (contDiff_infty.2 fun k => OMA.P146998.contDiff_S k 0).contDiffOn fun p _ => ?_)
  have ht := (OMA.P146998.hasFDerivAt_S 0 (p.1, p.2)).comp_hasDerivAt p.2
    (hasFDerivAt_prodMk_right p.1 p.2).hasDerivAt
  erw [ht.deriv]
  simp [Fin.sum_univ_three, OMA.P146998.iter, OMA.P146998.D, ← mul_assoc]
