import OMAReductions.R_RiemannHypothesis_weil_positivity_criterion_rhs_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Reduction RiemannHypothesis.weil_positivity_criterion_rhs.R1.H1.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R2 of step RiemannHypothesis.weil_positivity_criterion_rhs.R1.H1.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3
-- Credit: @dchaplinsky

namespace OMA.R_RiemannHypothesis_weil_positivity_criterion_rhs_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R2

open Finset
open scoped ComplexConjugate Classical
-- Source: https://arxiv.org/abs/2602.04022 (Weil positivity and RH)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/370747
-- Credit: @bigdegenenergy for the preceding height decompositions.
-- Source: https://mathdept.byu.edu/cardon/papers/criterion_for_reality_arXiv.pdf
-- Source: https://rstation.ai/problems/riemann_hypothesis/papers/41/v3
-- Background on generalized Laguerre inequalities and growing orders.
-- The proof here tests sums of coefficients. The individual higher
-- coefficients may be negative. Everything is on the critical line,
-- at rational heights only, and the order cutoff is explicit.
--
-- Write f(s) = s(s-1)Λ(s), with the poles removed, and c = 1/2+it.
-- The entire F(z) = f(c+3z/2)f(c-3z/2) equals |f(c+3z/2)|² on real z.
-- Phragmén-Lindelöf on a fixed strip and Cauchy's estimate control
-- the Taylor tail in units of F(1). The exponential factors cancel.
-- Once the partial sums at 1 are nonnegative, at least one must be
-- positive. Abel summation gives strict positivity at every 0<x<1.

theorem xi_entire :
    Differentiable ℂ (fun s : ℂ => 1 + s*(s-1)*completedRiemannZeta₀ s) := by
  exact differentiable_const _ |>.add
    ((differentiable_id.mul (differentiable_id.sub_const 1)).mul differentiable_completedZeta₀)

theorem xi_sym (s : ℂ) :
    1 + (1-s)*((1-s)-1)*completedRiemannZeta₀ (1-s) =
      1 + s*(s-1)*completedRiemannZeta₀ s := by
  rw [completedRiemannZeta₀_one_sub]
  ring

private lemma xi_prod (s : ℂ) (hs : 0 < s.re) (h1 : s ≠ 1) :
    1 + s*(s-1)*completedRiemannZeta₀ s =
      s*(s-1)*(riemannZeta s * Complex.Gammaℝ s) := by
  have h0 : s ≠ 0 := by intro e; rw [e, Complex.zero_re] at hs; exact lt_irrefl _ hs
  have h : 1 - s ≠ 0 := sub_ne_zero.mpr h1.symm
  rw [riemannZeta_def_of_ne_zero h0, div_mul_cancel₀ _ (Complex.Gammaℝ_ne_zero_of_re_pos hs),
    completedRiemannZeta_eq]
  field_simp
  ring

theorem xi_zero (s : ℂ) (hs : 0 < s.re) (hi : 20 < s.im) (hz : riemannZeta s = 0) :
    1 + s*(s-1)*completedRiemannZeta₀ s = 0 := by
  have h1 : s ≠ 1 := by intro e; norm_num [e] at hi
  rw [xi_prod s hs h1, hz, zero_mul, mul_zero]

theorem xi_edge (t : ℝ) (ht : 20 < t) :
    1 + (2 + (t : ℂ)*Complex.I)*((2 + (t : ℂ)*Complex.I)-1)*
      completedRiemannZeta₀ (2 + (t : ℂ)*Complex.I) ≠ 0 := by
  let s := 2 + (t : ℂ)*Complex.I
  have hr : 1 < s.re := by norm_num [s]
  have hs : 0 < s.re := zero_lt_one.trans hr
  have hi : s.im ≠ 0 := by simpa [s] using (show t ≠ 0 by linarith)
  have h0 : s ≠ 0 := by intro e; simp [e] at hi
  have h1 : s ≠ 1 := by intro e; simp [e] at hi
  rw [xi_prod s hs h1]
  exact mul_ne_zero (mul_ne_zero h0 (sub_ne_zero.mpr h1))
    (mul_ne_zero (riemannZeta_ne_zero_of_one_lt_re hr) (Complex.Gammaℝ_ne_zero_of_re_pos hs))

private lemma xi_conj_pos (s : ℂ) (hs : 0 < s.re) :
    1 + conj s*(conj s-1)*completedRiemannZeta₀ (conj s) =
      conj (1 + s*(s-1)*completedRiemannZeta₀ s) := by
  rcases eq_or_ne s 1 with rfl | h1
  · simp
  have hc : conj s ≠ 1 := (map_ne_one_iff _ (starRingEnd ℂ).injective).mpr h1
  have hg : Complex.Gammaℝ (conj s) = conj (Complex.Gammaℝ s) := by
    have hπ : (Real.pi : ℂ).arg ≠ Real.pi := by
      rw [Complex.arg_ofReal_of_nonneg Real.pi_pos.le]
      exact Real.pi_ne_zero.symm
    rw [Complex.Gammaℝ_def, Complex.Gammaℝ_def, show -conj s / 2 = conj (-s/2) by simp [map_ofNat],
      show conj s / 2 = conj (s/2) by simp [map_ofNat], Complex.cpow_conj _ _ hπ,
      Complex.conj_ofReal, Complex.Gamma_conj, map_mul]
  rw [xi_prod (conj s) (by rwa [Complex.conj_re]) hc, xi_prod s hs h1, hg, riemannZeta_conj]
  simp only [map_mul, map_sub, map_one]

theorem xi_conj (s : ℂ) :
    1 + conj s*(conj s-1)*completedRiemannZeta₀ (conj s) =
      conj (1 + s*(s-1)*completedRiemannZeta₀ s) := by
  by_cases hs : 0 < s.re
  · exact xi_conj_pos s hs
  have h : 0 < (1-s).re := by rw [Complex.sub_re, Complex.one_re]; linarith
  have e := xi_conj_pos (1-s) h
  rw [map_sub, map_one, xi_sym, xi_sym] at e
  exact e

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/97cc9afcbfb7d440821957b47defc206b498c2a5/proofs/Erdos402.erdos_402.R2.H2.R1.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.lean#L42-L88 (via LTS Wiki)
-- Credit: @MonMothma1ABY for the strip bound
section

open Filter Set Finset MeasureTheory Metric Real
open scoped Topology Classical ComplexConjugate

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f83be37734dcff8d03287ec6eeb41c5339e0b69c/proofs/Firoozbakht.firoozbakht_conjecture_consequence.R1.H1.R2.H1.R1.H4.R1.H1.R1.H1.lean (via LTS Wiki)
-- Credit: @bigdegenenergy
-- The Mellin bounds are adapted from the companion proof for large-height zero counting.
-- We keep both endpoint integrals and allow a variable strip width.

open Complex HurwitzZeta

lemma stripBound (s : ℂ) (b : ℝ) (h₀ : 1-b ≤ s.re) (h₁ : s.re ≤ b) :
    ‖completedRiemannZeta₀ s‖ ≤ 2 * (completedRiemannZeta₀ b).re := by
  set f := (hurwitzEvenFEPair 0).f_modif
  have hK : ∀ y > 0, 0 ≤ cosKernel 0 y - 1 := fun y hy =>
    (hasSum_nat_cosKernel₀ 0 hy).nonneg fun n => by simp [Real.exp_nonneg]
  have hf : ∀ x > 0, f x = ‖f x‖ := by
    intro x hx
    rcases lt_trichotomy x 1 with h | rfl | h
    · have : f x = ↑((x ^ (1 / 2 : ℝ))⁻¹ * (cosKernel 0 (1 / x) - 1)) := by
        simp [f, WeakFEPair.f_modif, hurwitzEvenFEPair, hx, h, not_lt.2 h.le,
          evenKernel_functional_equation, rpow_neg hx.le]; ring
      rw [this, Complex.norm_of_nonneg]
      exact mul_nonneg (by positivity) (hK _ (by positivity))
    · simp [f, WeakFEPair.f_modif]
    · rw [show f x = ↑(cosKernel 0 x - 1) by
        simp [f, WeakFEPair.f_modif, hurwitzEvenFEPair, h, not_lt.2 h.le,
          evenKernel_eq_cosKernel_of_zero], Complex.norm_of_nonneg (hK x hx)]
  have hI : ∀ z : ℂ, IntegrableOn (fun x : ℝ => ‖(x : ℂ) ^ (z / 2 - 1) • f x‖) (Ioi 0) :=
    fun z => ((hurwitzEvenFEPair 0).isStrongFEPair_toStrongFEPair.hasMellin (z / 2)).1.norm
  have hE : ∀ r : ℝ, (completedRiemannZeta₀ r).re =
      (∫ x in Ioi (0 : ℝ), ‖(x : ℂ) ^ ((r : ℂ) / 2 - 1) • f x‖) / 2 := by
    intro r
    have : mellin f (r / 2) = ↑(∫ x in Ioi (0 : ℝ), ‖(x : ℂ) ^ ((r : ℂ) / 2 - 1) • f x‖) := by
      rw [mellin, ← integral_complex_ofReal]
      refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) => ?_
      rw [norm_smul, ofReal_mul, ← hf x hx, norm_cpow_eq_rpow_re_of_pos hx, smul_eq_mul]
      congr 1
      simp [ofReal_cpow hx.le]
    rw [show completedRiemannZeta₀ r = mellin f (r / 2) / 2 from rfl, this]
    simp
  have hb : ‖completedRiemannZeta₀ s‖ ≤
      (completedRiemannZeta₀ b).re + (completedRiemannZeta₀ ((1-b:ℝ):ℂ)).re := by
    rw [hE b,hE (1-b), ← add_div, ← integral_add (hI b) (hI ((1-b:ℝ):ℂ))]
    show ‖mellin f (s / 2) / 2‖ ≤ _
    rw [norm_div, Complex.norm_ofNat]
    gcongr
    refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on (hI s)
      ((hI b).add (hI ((1-b:ℝ):ℂ))) measurableSet_Ioi fun x (hx : 0 < x) => ?_)
    simp only [norm_smul, norm_cpow_eq_rpow_re_of_pos hx, ← add_mul]
    gcongr
    rcases le_total x 1 with h | h
    · exact le_add_of_nonneg_of_le (by positivity)
        (rpow_le_rpow_of_exponent_ge hx h (by simp; linarith))
    · exact le_add_of_le_of_nonneg
        (rpow_le_rpow_of_exponent_le h (by simp; linarith)) (by positivity)
  rw [ofReal_sub,ofReal_one,completedRiemannZeta₀_one_sub] at hb
  linarith
end

private lemma gamma_sinh117 (x : ℝ) (hx : 0 < x) :
    1 ≤ x / Real.sinh x * Real.exp x ∧
    x / Real.sinh x * Real.exp x ≤ 1 + 2*x := by
  have hp := Real.sinh_pos_iff.mpr hx
  rw [div_mul_eq_mul_div, le_div_iff₀ hp, div_le_iff₀ hp, Real.sinh_eq]
  constructor
  · have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-2*x)) (Real.exp_pos x).le
    rw [← Real.exp_add, show -2*x+x = -x by ring] at h
    linarith
  · have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2*x)) (Real.exp_pos (-x)).le
    rw [← Real.exp_add, show 2*x+ -x = x by ring] at h
    linarith

private lemma gamma_raw117 (t : ℝ) :
    1 ≤ ‖Complex.Gamma ((t:ℂ)*Complex.I+1)‖^2 * Real.exp (Real.pi*|t|) ∧
    ‖Complex.Gamma ((t:ℂ)*Complex.I+1)‖^2 * Real.exp (Real.pi*|t|) ≤ 1+2*(Real.pi*|t|) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  let y := (t:ℂ)*Complex.I
  have hy : y ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr ht) Complex.I_ne_zero
  have cy : 1-y = conj (y+1) := by simp [y, sub_eq_add_neg, add_comm]
  have sn : ‖Complex.sin (Real.pi*y)‖ = Real.sinh (Real.pi*|t|) := by
    rw [show (Real.pi:ℂ)*y = ((Real.pi*t:ℝ):ℂ)*Complex.I by
          dsimp [y]; push_cast; ring, Complex.sin_mul_I, ← Complex.ofReal_sinh,
      norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      Real.abs_sinh, abs_mul, abs_of_pos Real.pi_pos]
  have hrefl := congrArg (fun z : ℂ => ‖z‖) (Complex.Gamma_mul_Gamma_one_sub y)
  rw [cy, Complex.Gamma_conj, norm_mul, Complex.norm_conj, norm_div, sn,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos] at hrefl
  have ny : ‖y‖ = |t| := by simp [y]
  have eq : ‖Complex.Gamma (y+1)‖^2 = (Real.pi*|t|) / Real.sinh (Real.pi*|t|) := by
    calc
      _ = ‖y*Complex.Gamma y‖ * ‖Complex.Gamma (y+1)‖ := by
        rw [← Complex.Gamma_add_one y hy, sq]
      _ = _ := by rw [norm_mul, mul_assoc, hrefl, ny]; ring
  rw [eq]
  exact gamma_sinh117 _ (mul_pos Real.pi_pos (abs_pos.mpr ht))

private lemma gamma_mid117 (t : ℝ) :
    1/100 ≤ ‖Complex.Gammaℝ (2+(t:ℂ)*Complex.I)‖ * Real.exp (Real.pi/4*|t|) ∧
    ‖Complex.Gammaℝ (2+(t:ℂ)*Complex.I)‖ * Real.exp (Real.pi/4*|t|) ≤ |t|+12 := by
  let z := (((t/2:ℝ):ℂ)*Complex.I+1)
  let A := ‖Complex.Gamma z‖ * Real.exp (Real.pi/4*|t|)
  have hp : 0 ≤ A := by dsimp [A]; positivity
  have hg : 1 ≤ A^2 ∧ A^2 ≤ 1+Real.pi*|t| := by
    have r := gamma_raw117 (t/2)
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)] at r
    dsimp only [A, z]
    rw [mul_pow, sq (Real.exp _), ← Real.exp_add,
      show Real.pi/4*|t|+Real.pi/4*|t| = Real.pi*(|t|/2) by ring,
      show 1+Real.pi*|t| = 1+2*(Real.pi*(|t|/2)) by ring]
    exact r
  have ha : 1 ≤ A := by nlinarith [hg.1]
  have hb : A ≤ |t|+12 := by
    nlinarith [hg.2, abs_nonneg t, mul_le_mul_of_nonneg_right Real.pi_lt_four.le (abs_nonneg t)]
  have he : ‖Complex.Gammaℝ (2+(t:ℂ)*Complex.I)‖ * Real.exp (Real.pi/4*|t|) =
      A / Real.pi := by
    rw [Complex.Gammaℝ_def, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos,
      show (-(2+(t:ℂ)*Complex.I) / 2).re = -1 by norm_num [Complex.div_ofNat_re],
      Real.rpow_neg_one, show (2+(t:ℂ)*Complex.I)/2 = z by dsimp [z]; push_cast; ring]
    dsimp only [A]
    ring
  rw [he, le_div_iff₀ Real.pi_pos]
  exact ⟨by linarith [Real.pi_lt_four], (div_le_self hp (by linarith [Real.pi_gt_three])).trans hb⟩

theorem gamma_lower117 (t : ℝ) (ht : 20 < t) :
    1/100 ≤ ‖Complex.Gammaℝ (2 + (t : ℂ)*Complex.I)‖ * Real.exp (Real.pi/4*t) := by
  simpa only [abs_of_pos (show 0 < t by linarith)] using (gamma_mid117 t).1

private lemma gamma_step117 (s : ℂ) (hs : 0 < s.re) (r w : ℝ)
    (hw : 0 ≤ w) (bound : ‖s‖ ≤ r) :
    ‖Complex.Gammaℝ (s+2)‖ * w ≤ ‖Complex.Gammaℝ s‖ * w * r := by
  have nz : s ≠ 0 := by intro e; simp [e] at hs
  rw [Complex.Gammaℝ_add_two nz, norm_div, norm_div, norm_mul, show ‖(2:ℂ)‖ = 2 by simp,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_right_comm _ w]
  apply mul_le_mul_of_nonneg_right _ hw
  refine (div_le_self (by positivity) (by linarith [Real.pi_gt_three])).trans ?_
  exact (div_le_self (by positivity) (by norm_num)).trans
    (mul_le_mul_of_nonneg_left bound (norm_nonneg _))

theorem gamma_upper117 (t : ℝ) :
    ‖Complex.Gammaℝ (6 + (t : ℂ)*Complex.I)‖ * Real.exp (Real.pi/4*|t|) ≤
      100 * (|t|+12)^3 := by
  let s := 2 + (t : ℂ)*Complex.I
  let w := Real.exp (Real.pi/4*|t|)
  let r := |t|+12
  have hw : 0 ≤ w := (Real.exp_pos _).le
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hs : ‖s‖ ≤ |t|+2 := (norm_add_le _ _).trans (by simp [add_comm])
  have hs' : ‖s+2‖ ≤ r := (norm_add_le _ _).trans (by dsimp [r]; rw [show ‖(2:ℂ)‖ = 2 by simp]; linarith)
  have he : ‖Complex.Gammaℝ (s+2)‖ * w ≤ r * r :=
    (gamma_step117 s (by norm_num [s]) r w hw (by dsimp [r]; linarith)).trans
      (mul_le_mul_of_nonneg_right (gamma_mid117 t).2 hr)
  rw [show 6 + (t : ℂ)*Complex.I = s+2+2 by dsimp [s]; ring]
  calc
    _ ≤ ‖Complex.Gammaℝ (s+2)‖ * w * r := gamma_step117 _ (by norm_num [s]) _ _ hw hs'
    _ ≤ r * r * r := mul_le_mul_of_nonneg_right he hr
    _ = r^3 := by ring
    _ ≤ 100 * r^3 := le_mul_of_one_le_left (by positivity) (by norm_num)

private lemma zeta_edges117 (s : ℂ) (hs : 2 ≤ s.re) :
    1/4 ≤ ‖riemannZeta s‖ ∧ ‖riemannZeta s‖ ≤ 2 := by
  have large : 1 < s.re := by linarith
  have z : HasSum (fun n : ℕ => 1 / (n:ℂ)^s) (riemannZeta s) := by
    rw [zeta_eq_tsum_one_div_nat_cpow large]
    exact (Complex.summable_one_div_nat_cpow.mpr large).hasSum
  have tail : ‖riemannZeta s - 1‖ ≤ Real.pi^2/6 - 1 := by
    apply (z.sub (hasSum_ite_eq 1 (1:ℂ))).norm_le_of_bounded
      (hasSum_zeta_two.sub (hasSum_ite_eq 1 (1:ℝ)))
    intro n
    by_cases hn : n = 1
    · simp [hn]
    simp only [if_neg hn,sub_zero,norm_div,norm_one]
    rcases Nat.eq_zero_or_pos n with rfl | pos
    · simp [Complex.zero_cpow (Complex.ne_zero_of_one_lt_re large)]
    rw [Complex.norm_natCast_cpow_of_pos pos]
    apply one_div_le_one_div_of_le (by positivity)
    simpa only [Real.rpow_two] using Real.rpow_le_rpow_of_exponent_le
      (show 1 ≤ (n:ℝ) by exact_mod_cast pos) hs
  have small : Real.pi^2/6 - 1 ≤ 3/4 := by
    nlinarith [Real.pi_pos,Real.pi_lt_d2]
  have e := abs_norm_sub_norm_le (riemannZeta s) (1:ℂ)
  rw [norm_one] at e
  have both := abs_le.mp (e.trans (tail.trans small))
  constructor <;> linarith

theorem edge_lower117 (t : ℝ) (ht : 20 < t)
    (gamma : 1/100 ≤ ‖Complex.Gammaℝ (2 + (t : ℂ)*Complex.I)‖ * Real.exp (Real.pi/4*t)) :
    1/1000 ≤ ‖(fun s : ℂ => 1 + s*(s-1)*completedRiemannZeta₀ s)
      (2 + (t : ℂ)*Complex.I)‖ * Real.exp (Real.pi/4*t) := by
  let s := 2 + (t : ℂ)*Complex.I
  have hr : s.re = 2 := by norm_num [s]
  have hi : s.im = t := by simp [s]
  have hp : 0 < s.re := by linarith
  have h1 : s ≠ 1 := by intro e;norm_num [e] at hr
  have a : 1 ≤ ‖s‖ := (show 1 ≤ s.im by linarith).trans (Complex.im_le_norm _)
  have b : 1 ≤ ‖s-1‖ := (show 1 ≤ (s-1).im by simp [hi];linarith).trans (Complex.im_le_norm _)
  have c := (zeta_edges117 s hr.ge).1
  change 1/1000 ≤ ‖1+s*(s-1)*completedRiemannZeta₀ s‖ * _
  rw [xi_prod s hp h1,norm_mul,norm_mul,norm_mul,mul_assoc,mul_assoc ‖riemannZeta s‖]
  refine (show (1:ℝ)/1000 ≤ 1*1*(1/4*(1/100)) by norm_num).trans ?_
  exact mul_le_mul (mul_le_mul a b (by norm_num) (norm_nonneg _))
    (mul_le_mul c gamma (by norm_num) (norm_nonneg _)) (by norm_num) (by positivity)

theorem edge_upper117 (t : ℝ)
    (gamma : ‖Complex.Gammaℝ (6 + (t : ℂ)*Complex.I)‖ * Real.exp (Real.pi/4*|t|) ≤
      100 * (|t|+12)^3) :
    ‖(fun s : ℂ => 1 + s*(s-1)*completedRiemannZeta₀ s)
      (6 + (t : ℂ)*Complex.I)‖ * Real.exp (Real.pi/4*|t|) ≤ 1000 * (|t|+12)^5 := by
  let s := 6 + (t : ℂ)*Complex.I
  have hr : s.re = 6 := by norm_num [s]
  have hp : 0 < s.re := by linarith
  have h1 : s ≠ 1 := by intro e;norm_num [e] at hr
  have size : ‖s‖ ≤ 6 + |t| := by
    simpa only [s,Complex.norm_ofNat,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      Complex.norm_I,mul_one] using norm_add_le (6:ℂ) ((t:ℂ)*Complex.I)
  have a : ‖s‖ ≤ |t|+12 := by linarith
  have b : ‖s-1‖ ≤ |t|+12 := by
    have := norm_sub_le s 1
    rw [norm_one] at this
    linarith
  have c := (zeta_edges117 s (by linarith)).2
  change ‖1+s*(s-1)*completedRiemannZeta₀ s‖ * _ ≤ _
  rw [xi_prod s hp h1,norm_mul,norm_mul,norm_mul,mul_assoc,mul_assoc ‖riemannZeta s‖]
  calc
    _ ≤ (|t|+12)*(|t|+12)*(2*(100*(|t|+12)^3)) :=
      mul_le_mul (mul_le_mul a b (by positivity) (by positivity))
        (mul_le_mul c gamma (by positivity) (by norm_num)) (by positivity) (by positivity)
    _ = 200*(|t|+12)^5 := by ring
    _ ≤ 1000*(|t|+12)^5 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

open Filter in
set_option maxHeartbeats 1000000 in
theorem vertical117 (f : ℂ → ℂ) (hf : Differentiable ℂ f) (sym : ∀ s, f (1 - s) = f s)
    (M : ℝ) (hM : 0 < M)
    (growth : ∀ s : ℂ, -5 ≤ s.re → s.re ≤ 6 → ‖f s‖ ≤ M * (‖s‖+1)^2)
    (edge : ∀ t : ℝ, ‖f (6 + (t : ℂ)*Complex.I)‖ * Real.exp (Real.pi/4*|t|) ≤
      1000 * (|t|+12)^5)
    (s : ℂ) (lo : -5 ≤ s.re) (hi : s.re ≤ 6) :
    ‖f s‖ * Real.exp (Real.pi/4*s.im) ≤ (10:ℝ)^10 * (‖s‖+12)^5 := by
  -- The pole at -12 is separated from the strip by seven units.
  let E (z : ℂ) := Complex.exp (((Real.pi/4:ℝ):ℂ)*(-Complex.I*z))
  let G (z : ℂ) := f z * E z / (z+12)^5
  have lower (z : ℂ) (hz : -5 ≤ z.re) : 7 ≤ ‖z+12‖ := by
    have e := Complex.re_le_norm (z+12)
    norm_num at e
    linarith
  have ng (z : ℂ) :
      ‖G z‖ = ‖f z‖ * Real.exp (Real.pi/4*z.im) / ‖z+12‖^5 := by
    simp [G,E,norm_pow,Complex.norm_exp,Complex.mul_re]
  have hd : DiffContOnCl ℂ G (Complex.re ⁻¹' Set.Ioo (-5) 6) := by
    apply DifferentiableOn.diffContOnCl
    rw [Complex.closure_preimage_re,closure_Ioo (by norm_num : (-5:ℝ) ≠ 6)]
    intro z hz
    have nz : 0 < ‖z+12‖ := lt_of_lt_of_le (by norm_num) (lower z hz.1)
    have hE : Differentiable ℂ E := by unfold E; fun_prop
    have hD : Differentiable ℂ (fun z : ℂ => (z+12)^5) := by fun_prop
    exact (((hf z).mul (hE z)).div (hD z)
      (pow_ne_zero 5 (norm_pos_iff.mp nz))).differentiableWithinAt
  have he (z : ℂ) (hz : z.re = -5 ∨ z.re = 6) : ‖G z‖ ≤ (10:ℝ)^10 := by
    have l := lower z (by rcases hz with h|h <;> linarith)
    have t : ‖f z‖ * Real.exp (Real.pi/4*|z.im|) ≤ 1000*(|z.im|+12)^5 := by
      rcases hz with h|h
      · have e : 1-z = 6 + ((-z.im:ℝ):ℂ)*Complex.I := by
          apply Complex.ext <;> norm_num [h]
        rw [← sym z,e]
        simpa only [abs_neg] using edge (-z.im)
      · have e : 6+(z.im:ℂ)*Complex.I = z := by
          apply Complex.ext <;> norm_num [h]
        simpa only [e] using edge z.im
    have a : |z.im| ≤ ‖z+12‖ := by simpa using Complex.abs_im_le_norm (z+12)
    have p : 0 < ‖z+12‖ := by linarith
    rw [ng,div_le_iff₀ (by positivity)]
    calc
      _ ≤ ‖f z‖ * Real.exp (Real.pi/4*|z.im|) := by
        gcongr
        exact le_abs_self _
      _ ≤ _ := t
      _ ≤ 1000 * (3*‖z+12‖)^5 := by gcongr; linarith
      _ = (1000*3^5)*‖z+12‖^5 := by ring
      _ ≤ _ := by gcongr; norm_num
  have hg : ‖G s‖ ≤ (10:ℝ)^10 := by
    refine PhragmenLindelof.vertical_strip hd ?_ (fun z hz => he z (.inl hz))
      (fun z hz => he z (.inr hz)) lo hi
    refine ⟨Real.pi/44, by norm_num; linarith [Real.pi_pos], (11:ℝ), ?_⟩
    rw [Asymptotics.isBigO_iff]
    refine ⟨9*M,?_⟩
    rw [eventually_inf_principal]
    refine Eventually.of_forall fun z hz => ?_
    have l := lower z hz.1.le
    have p : 0 < ‖z+12‖ := by linarith
    have a : ‖z‖ ≤ ‖z+12‖ + 12 := by
      simpa using norm_sub_le (z+12) (12:ℂ)
    have b : Real.pi/4*z.im ≤ 11 * Real.exp (Real.pi/44*|z.im|) := by
      have t := mul_le_mul_of_nonneg_left (le_abs_self z.im) Real.pi_pos.le
      linarith [Real.add_one_le_exp (Real.pi/44*|z.im|)]
    rw [ng, Real.norm_eq_abs, Real.abs_exp,div_le_iff₀ (by positivity)]
    calc
      _ ≤ M*(‖z‖+1)^2 * Real.exp (Real.pi/4*z.im) :=
        mul_le_mul_of_nonneg_right (growth z hz.1.le hz.2.le) (Real.exp_pos _).le
      _ ≤ M*(3*‖z+12‖)^2 * Real.exp (11*Real.exp (Real.pi/44*|z.im|)) := by
        gcongr
        linarith
      _ = 9*M * Real.exp (11*Real.exp (Real.pi/44*|z.im|)) * ‖z+12‖^2 := by ring
      _ ≤ _ := by
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith : 1 ≤ ‖z+12‖)
          (by decide : (2:ℕ) ≤ 5)) (by positivity)
  have p : 0 < ‖s+12‖ := lt_of_lt_of_le (by norm_num) (lower s lo)
  rw [ng,div_le_iff₀ (by positivity)] at hg
  refine hg.trans ?_
  gcongr
  simpa using norm_add_le s (12:ℂ)

theorem xi_vertical117 (s : ℂ) (lo : -5 ≤ s.re) (hi : s.re ≤ 6) :
    ‖1+s*(s-1)*completedRiemannZeta₀ s‖ * Real.exp (Real.pi/4*s.im) ≤
      (10:ℝ)^10 * (‖s‖+12)^5 := by
  let L := 2 * |(completedRiemannZeta₀ 6).re|
  have nn : 0 ≤ L := by dsimp [L]; positivity
  refine vertical117 _ xi_entire xi_sym (1+L) (by linarith) ?_
    (fun t => edge_upper117 t (gamma_upper117 t)) s lo hi
  intro z l h
  have b : ‖completedRiemannZeta₀ z‖ ≤ L := by
    have := stripBound z 6 (by linarith) h
    norm_num at this
    exact this.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))
  have p := norm_nonneg z
  apply (norm_add_le _ _).trans
  rw [norm_one,norm_mul,norm_mul]
  have sub : ‖z-1‖ ≤ ‖z‖+1 := by simpa using norm_sub_le z 1
  calc
    _ ≤ 1 + (‖z‖+1)*(‖z‖+1)*L := by gcongr; linarith
    _ ≤ _ := by nlinarith [sq_nonneg ‖z‖]

theorem xi_product117 (f : ℂ → ℂ) (sym : ∀ s, f (1 - s) = f s)
    (refl : ∀ s, f (conj s) = conj (f s)) (t x : ℝ) :
    (f ((1/2+(t:ℂ)*Complex.I) + 3/2*(x:ℂ)) *
      f ((1/2+(t:ℂ)*Complex.I) - 3/2*(x:ℂ))).re =
      ‖f ((1/2+(t:ℂ)*Complex.I) + 3/2*(x:ℂ))‖^2 := by
  have e : (1/2+(t:ℂ)*Complex.I) - 3/2*(x:ℂ) =
      1 - conj ((1/2+(t:ℂ)*Complex.I) + 3/2*(x:ℂ)) := by
    simp only [map_add,map_div₀,map_one,map_ofNat,map_mul,Complex.conj_ofReal,Complex.conj_I]
    ring
  rw [e,sym,refl,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

theorem abel_bound117 (a : ℕ → ℝ) (h : ∀ n : ℕ, 0 ≤ ∑ i ∈ range n, a i)
    (x : ℝ) (px : 0 < x) (sx : x < 1) (v : ℝ)
    (hv : HasSum (fun i => a i * x^i) v) (m : ℕ) (hm : 0 < m) :
    (1-x) * x^(m-1) * (∑ i ∈ range m, a i) ≤ v := by
  let b (n : ℕ) := (∑ i ∈ range n, a i * x^i) - x^n * (∑ i ∈ range n, a i)
  have step (n : ℕ) : b (n+1) - b n = (1-x) * x^n * (∑ i ∈ range (n+1), a i) := by
    simp only [b, sum_range_succ, pow_succ]
    ring
  have mono : Monotone b := by
    apply monotone_nat_of_le_succ
    intro n
    rw [← sub_nonneg,step]
    exact mul_nonneg (mul_nonneg (sub_nonneg.mpr sx.le) (pow_nonneg px.le _)) (h _)
  have lower : (1-x) * x^(m-1) * (∑ i ∈ range m, a i) ≤ b m := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    rw [Nat.succ_eq_add_one,Nat.add_sub_cancel,← step]
    exact sub_le_self _ ((show 0 = b 0 by simp [b]).trans_le (mono (Nat.zero_le n)))
  refine ge_of_tendsto hv.tendsto_sum_nat ((Filter.eventually_ge_atTop m).mono ?_)
  intro n hn
  exact (lower.trans (mono hn)).trans (sub_le_self _ (mul_nonneg (pow_nonneg px.le _) (h n)))

theorem abel_pos117 (a : ℕ → ℝ) (total : ℝ) (p : 0 < total) (sum : HasSum a total)
    (h : ∀ n : ℕ, 0 ≤ ∑ i ∈ range n, a i) (x : ℝ) (px : 0 < x)
    (sx : x < 1) (v : ℝ) (hv : HasSum (fun i => a i * x^i) v) : 0 < v := by
  obtain ⟨m,hm,sm⟩ := ((Filter.eventually_gt_atTop (0:ℕ)).and
    (sum.tendsto_sum_nat.eventually (lt_mem_nhds p))).exists
  exact lt_of_lt_of_le (mul_pos (mul_pos (sub_pos.mpr sx) (pow_pos px _)) sm)
    (abel_bound117 a h x px sx v hv m hm)

theorem horizontal_taylor (F : ℂ → ℂ) (hF : Differentiable ℂ F) (x : ℝ) :
    HasSum (fun n : ℕ => ((iteratedDeriv n F 0).re / (n.factorial:ℝ)) * x^n)
      (F x).re := by
  refine (Complex.hasSum_re (Complex.hasSum_taylorSeries_of_entire hF 0 (x:ℂ))).congr_fun ?_
  intro n
  simp only [sub_zero,smul_eq_mul,← Complex.ofReal_pow,← Complex.ofReal_natCast,
    ← Complex.ofReal_inv,Complex.re_ofReal_mul]
  ring

lemma even_test117 (F : ℂ → ℂ) (he : ∀ z : ℂ, F (-z) = F z)
    (n : ℕ) (hn : Odd n) : iteratedDeriv n F 0 = 0 := by
  have a := iteratedDeriv_comp_neg n F 0
  have eq : (fun x => F (-x)) = F := funext he
  rw [eq,neg_zero,hn.neg_one_pow] at a
  simp only [smul_eq_mul,neg_mul,one_mul] at a
  linear_combination a / 2

theorem ratio117 (f : ℂ → ℂ) (t : ℝ) (ht : 20 < t)
    (vertical : ∀ s : ℂ, -5 ≤ s.re → s.re ≤ 6 →
      ‖f s‖ * Real.exp (Real.pi/4*s.im) ≤ (10:ℝ)^10 * (‖s‖+12)^5)
    (lower : 1/1000 ≤ ‖f (2 + (t : ℂ)*Complex.I)‖ * Real.exp (Real.pi/4*t))
    (z : ℂ) (hz : ‖z‖ = 3) :
    ‖f ((1/2+(t:ℂ)*Complex.I) + 3/2*z) * f ((1/2+(t:ℂ)*Complex.I) - 3/2*z)‖ ≤
      (10:ℝ)^26 * (t+17)^10 * ‖f (2 + (t : ℂ)*Complex.I)‖^2 := by
  let c := (1/2+(t:ℂ)*Complex.I)
  let d := (3:ℂ)/2*z
  let u := 2+(t:ℂ)*Complex.I
  let w := Real.exp (Real.pi/4*t)
  let K := (10:ℝ)^10 * (t+17)^5
  have ht' : 0 < t := by linarith
  have hw : 0 < w := Real.exp_pos _
  have cs : c.re = 1/2 := by norm_num [c, Complex.div_ofNat_re]
  have ci : c.im = t := by norm_num [c, Complex.div_ofNat_im]
  have cn : ‖c‖ ≤ 1/2+t := by
    refine (norm_add_le _ _).trans ?_
    norm_num [norm_div, norm_mul, abs_of_pos ht']
  have dn : ‖d‖ = 9/2 := by norm_num [d, norm_div, norm_mul, hz]
  have dr := abs_le.mp ((Complex.abs_re_le_norm d).trans_eq dn)
  have apply_vertical (s : ℂ) (h : -5 ≤ s.re ∧ s.re ≤ 6) (n : ‖s‖ ≤ t+5) :
      ‖f s‖ * Real.exp (Real.pi/4*s.im) ≤ K := by
    refine (vertical s h.1 h.2).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have a := apply_vertical (c+d) (by rw [Complex.add_re]; constructor <;> linarith)
    ((norm_add_le _ _).trans (by linarith))
  have b := apply_vertical (c-d) (by rw [Complex.sub_re]; constructor <;> linarith)
    ((norm_sub_le _ _).trans (by linarith))
  have prod := mul_le_mul a b (by positivity) (by dsimp [K]; positivity)
  have ew : Real.exp (Real.pi/4*(c+d).im) * Real.exp (Real.pi/4*(c-d).im) = w^2 := by
    dsimp only [w]
    rw [sq, ← Real.exp_add, ← Real.exp_add, Complex.add_im, Complex.sub_im, ci]
    congr 1
    ring
  rw [mul_mul_mul_comm, ew, ← norm_mul] at prod
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hw)).mp
  refine prod.trans ?_
  have h : 1 ≤ 1000*(‖f u‖*w) := by change 1/1000 ≤ ‖f u‖*w at lower; linarith
  calc
    K*K ≤ K*K * (1000*(‖f u‖*w))^2 :=
      le_mul_of_one_le_right (mul_self_nonneg K) (one_le_pow₀ h)
    _ = (10:ℝ)^26 * (t+17)^10 * ‖f u‖^2 * w^2 := by dsimp only [K]; ring

theorem prefix_cont117 (f : ℂ → ℂ) (hf : Differentiable ℂ f) (n : ℕ) :
    Continuous (fun t : ℝ => ∑ i ∈ range n, (iteratedDeriv i
      (fun z : ℂ => f ((1/2+(t:ℂ)*Complex.I) + 3/2*z) *
        f ((1/2+(t:ℂ)*Complex.I) - 3/2*z)) 0).re / (i.factorial:ℝ)) := by
  let a : ℝ → ℂ := fun t => 1/2 + (t : ℂ) * Complex.I
  have ha : Continuous a := by unfold a; fun_prop
  let F (t : ℝ) (z : ℂ) := f (a t + 3/2*z)
  let G (t : ℝ) (z : ℂ) := f (a t - 3/2*z)
  have hF (i : ℕ) : Continuous (fun t => iteratedDeriv i (F t) 0) := by
    have d (t : ℝ) : ContDiff ℂ i (fun z : ℂ => f (a t + z)) :=
      hf.contDiff.comp (contDiff_const.add contDiff_id)
    have h (t : ℝ) : iteratedDeriv i (F t) 0 = (3/2:ℂ)^i * iteratedDeriv i f (a t) := by
      simpa only [iteratedDeriv_comp_const_add, mul_zero, add_zero, F] using
        congrFun (iteratedDeriv_comp_const_mul (d t) (3/2)) 0
    simp_rw [h]
    exact continuous_const.mul ((hf.contDiff.continuous_iteratedDeriv' i).comp ha)
  have hG (i : ℕ) : Continuous (fun t => iteratedDeriv i (G t) 0) := by
    have d (t : ℝ) : ContDiff ℂ i (fun z : ℂ => f (a t - z)) :=
      hf.contDiff.comp (contDiff_const.sub contDiff_id)
    have h (t : ℝ) : iteratedDeriv i (G t) 0 =
        (3/2:ℂ)^i * ((-1:ℂ)^i * iteratedDeriv i f (a t)) := by
      simpa only [iteratedDeriv_comp_const_sub, mul_zero, sub_zero, smul_eq_mul, G] using
        congrFun (iteratedDeriv_comp_const_mul (d t) (3/2)) 0
    simp_rw [h]
    exact continuous_const.mul
      (continuous_const.mul ((hf.contDiff.continuous_iteratedDeriv' i).comp ha))
  apply continuous_finsetSum
  intro i _
  have product : Continuous (fun t => iteratedDeriv i (F t * G t) 0) := by
    have fd (t : ℝ) : ContDiffAt ℂ i (F t) 0 := by
      unfold F
      exact hf.contDiff.contDiffAt.comp 0 (by fun_prop)
    have gd (t : ℝ) : ContDiffAt ℂ i (G t) 0 := by
      unfold G
      exact hf.contDiff.contDiffAt.comp 0 (by fun_prop)
    simp_rw [fun t => iteratedDeriv_mul (fd t) (gd t)]
    exact continuous_finsetSum _ fun j _ =>
      (continuous_const.mul (hF j)).mul (hG (i-j))
  exact (Complex.continuous_re.comp product).div_const _

theorem radius_three (F : ℂ → ℂ) (hF : Differentiable ℂ F) (C : ℝ)
    (bound : ∀ z : ℂ, ‖z‖ = 3 → ‖F z‖ ≤ C) (n : ℕ) :
    |(iteratedDeriv n F 0).re / (n.factorial:ℝ)| ≤ C/3^n := by
  have q := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n
    (show (0:ℝ)<3 by norm_num) (hF.diffContOnCl (s:=Metric.ball (0:ℂ) 3))
    (C:=C) (fun z hz => bound z (by simpa [Metric.mem_sphere] using hz))
  have pos : (0:ℝ) < n.factorial := by positivity
  rw [abs_div,abs_of_pos pos,div_le_iff₀ pos,show C/3^n*(n.factorial:ℝ) = n.factorial*C/3^n by ring]
  exact (Complex.abs_re_le_norm _).trans q

open Filter Topology in
theorem rat_nonneg117 (r : ℝ → ℝ) (hr : Continuous r)
    (h : ∀ q : ℚ, 20 < q → 0 ≤ r q) (t : ℝ) (ht : 20 < t) : 0 ≤ r t := by
  by_contra! hneg
  have nb : ∀ᶠ u in 𝓝 t, r u < 0 := hr.continuousAt.eventually (gt_mem_nhds hneg)
  obtain ⟨ε,hε,small⟩ := Metric.eventually_nhds_iff.mp nb
  obtain ⟨q,hq,lt⟩ := exists_rat_btwn (show t < t+ε by linarith)
  have he : 20 < q := by exact_mod_cast (show (20:ℝ) < q from ht.trans hq)
  have no := small (show dist (q:ℝ) t < ε by rw [Real.dist_eq,abs_of_pos (sub_pos.mpr hq)];linarith)
  exact (not_lt.mpr (h q he)) no

theorem prefix_three (a : ℕ → ℝ) (total C : ℝ) (sum : HasSum a total)
    (bound : ∀ i : ℕ, |a i| ≤ C/3^i) (n : ℕ) :
    (3:ℝ)^n * (total - ∑ i ∈ range n, a i) ≤ (3/2)*C := by
  have g := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/3)
    (by norm_num)).mul_right C
  rw [show (1-1/3:ℝ)⁻¹ = 3/2 by norm_num] at g
  refine hasSum_le ?_ (((hasSum_nat_add_iff' n).mpr sum).mul_left ((3:ℝ)^n)) g
  intro i
  calc
    (3:ℝ)^n * a (i+n) ≤ 3^n * (C/3^(i+n)) :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans (bound _)) (by positivity)
    _ = (1/3:ℝ)^i * C := by rw [pow_add,div_pow,one_pow]; field_simp

theorem finite_three (M : ℝ) : {n : ℕ | (3:ℝ)^n ≤ M}.Finite := by
  obtain ⟨N,hN⟩ := exists_nat_gt M
  refine (Set.finite_Iio N).subset ?_
  intro n hn
  have h : (n:ℝ) < 2^n := by exact_mod_cast Nat.lt_two_pow_self (n := n)
  have h' : (n:ℝ) < 3^n := h.trans_le (pow_le_pow_left₀ (by norm_num) (by norm_num) n)
  change n < N
  exact_mod_cast (h'.trans_le hn).trans hN

theorem test_product (F : ℂ → ℂ) (hF : Differentiable ℂ F) (he : ∀ z, F (-z) = F z)
    (h0 : 0 ≤ (F 0).re) (h1 : 0 < (F 1).re)
    (B : ℝ) (bd : ∀ z : ℂ, ‖z‖ = 3 → ‖F z‖ ≤ B*(F 1).re)
    (two : 0 ≤ (F 0).re + (iteratedDeriv 2 F 0).re / 2)
    (high : ∀ n : ℕ, 5 ≤ n → Odd n → (3:ℝ)^n ≤ (3/2)*B →
       0 ≤ ∑ i ∈ range n, (iteratedDeriv i F 0).re / (i.factorial:ℝ))
    (n : ℕ) : 0 ≤ ∑ i ∈ range n, (iteratedDeriv i F 0).re / (i.factorial:ℝ) := by
  let a (i : ℕ) := (iteratedDeriv i F 0).re / (i.factorial:ℝ)
  have az (i : ℕ) (hi : Odd i) : a i = 0 := by simp [a,even_test117 F he i hi]
  have sum : HasSum a (F 1).re := by simpa [a] using horizontal_taylor F hF 1
  have test (u : ℕ) (hu : Odd u) : 0 ≤ ∑ i ∈ range u, a i := by
    rcases hu with ⟨k,rfl⟩
    by_cases small : k < 2
    · have a1 := az 1 (by decide)
      have a0 : a 0 = (F 0).re := by simp [a]
      have a2 : a 2 = (iteratedDeriv 2 F 0).re / 2 := by norm_num [a,Nat.factorial]
      interval_cases k <;> norm_num [sum_range_succ,a0,a1,a2] <;> assumption
    by_cases top : (3:ℝ)^(2*k+1) ≤ (3/2)*B
    · exact high _ (by omega) ⟨k,rfl⟩ top
    have le := prefix_three a _ _ sum (radius_three F hF _ bd) (2*k+1)
    have lt := mul_lt_mul_of_pos_right (lt_of_not_ge top) h1
    have p : 0 < (3:ℝ)^(2*k+1) := by positivity
    apply nonneg_of_mul_nonneg_right _ p
    linarith
  change 0 ≤ ∑ i ∈ range n, a i
  rcases Nat.even_or_odd n with hn|hn
  · cases n with
    | zero => simp
    | succ m =>
      have odd := Nat.even_add_one.mp hn
      have u : Odd m := Nat.not_even_iff_odd.mp odd
      rw [sum_range_succ,az m u,add_zero]
      exact test m u
  exact test n hn

theorem xi_test117 (t : ℝ) (ht : 20 < t) :
    let f := fun s : ℂ => 1+s*(s-1)*completedRiemannZeta₀ s
    let F := fun z : ℂ => f ((1/2+(t:ℂ)*Complex.I) + 3/2*z) *
      f ((1/2+(t:ℂ)*Complex.I) - 3/2*z)
    0 ≤ (F 0).re + (iteratedDeriv 2 F 0).re / 2 →
    (∀ n : ℕ, 5 ≤ n → Odd n → (3:ℝ)^n ≤ (3/2)*(10^26*(t+17)^10) →
      0 ≤ ∑ i ∈ range n, (iteratedDeriv i F 0).re / (i.factorial:ℝ)) →
    ∀ n : ℕ, 0 ≤ ∑ i ∈ range n, (iteratedDeriv i F 0).re / (i.factorial:ℝ) := by
  intro f F two high
  have hf : Differentiable ℂ f := xi_entire
  have hF : Differentiable ℂ F := by dsimp only [F];fun_prop
  have he (z : ℂ) : F (-z) = F z := by
    simp only [F,mul_neg,sub_neg_eq_add,← sub_eq_add_neg]
    ring
  have id (x : ℝ) : (F x).re = ‖f ((1/2+(t:ℂ)*Complex.I) + 3/2*(x:ℂ))‖^2 :=
    xi_product117 f xi_sym xi_conj t x
  have h0 : 0 ≤ (F 0).re := by
    have e := id 0
    rw [Complex.ofReal_zero] at e
    rw [e];exact sq_nonneg _
  have e : (F 1).re = ‖f (2+(t:ℂ)*Complex.I)‖^2 := by
    have := id 1
    rwa [Complex.ofReal_one,show (1/2+(t:ℂ)*Complex.I)+3/2*1 = 2+(t:ℂ)*Complex.I by ring] at this
  have h1 : 0 < (F 1).re := by
    rw [e];exact pow_pos (norm_pos_iff.mpr (xi_edge t ht)) _
  refine test_product F hF he h0 h1 _ ?_ two high
  rw [e]
  exact ratio117 f t ht xi_vertical117 (edge_lower117 t ht (gamma_lower117 t ht))

theorem xi_criterion117 :
    let f := fun s : ℂ => 1+s*(s-1)*completedRiemannZeta₀ s
    let F := fun (t : ℝ) (z : ℂ) => f ((1/2+(t:ℂ)*Complex.I) + 3/2*z) *
      f ((1/2+(t:ℂ)*Complex.I) - 3/2*z)
    (∀ q : ℚ, 20 < q → 0 ≤ (F q 0).re + (iteratedDeriv 2 (F q) 0).re / 2) →
    (∀ q : ℚ, 20 < q → ∀ n : ℕ, 5 ≤ n → Odd n →
       (3:ℝ)^n ≤ (3/2)*(10^26*((q:ℝ)+17)^10) →
       0 ≤ ∑ i ∈ range n, (iteratedDeriv i (F q) 0).re / (i.factorial:ℝ)) →
    ∀ s : ℂ, 1/2 < s.re → s.re < 2 → 20 < s.im → riemannZeta s ≠ 0 := by
  intro f F two high s hs us ht hz
  have hf : Differentiable ℂ f := xi_entire
  let t := s.im
  let a (i : ℕ) := (iteratedDeriv i (F t) 0).re / (i.factorial:ℝ)
  have ps (n : ℕ) : 0 ≤ ∑ i ∈ range n, a i := by
    refine rat_nonneg117 _ (prefix_cont117 f hf n) ?_ t ht
    intro q hq
    exact xi_test117 q (by exact_mod_cast hq) (two q hq) (high q hq) n
  have hF : Differentiable ℂ (F t) := by dsimp only [F];fun_prop
  have sum : HasSum a (F t 1).re := by simpa [a] using horizontal_taylor (F t) hF 1
  have pos : 0 < (F t 1).re := by
    have e : (F t (↑(1:ℝ))).re = ‖f ((1/2+(t:ℂ)*Complex.I)+3/2*(↑(1:ℝ)))‖^2 :=
      xi_product117 f xi_sym xi_conj t 1
    rw [Complex.ofReal_one,show (1/2+(t:ℂ)*Complex.I)+3/2*1 = 2+(t:ℂ)*Complex.I by ring] at e
    rw [e];exact pow_pos (norm_pos_iff.mpr (xi_edge t ht)) _
  let x := (s.re-1/2)*(2/3:ℝ)
  have p := abel_pos117 a _ pos sum ps x (by dsimp [x];linarith) (by dsimp [x];linarith)
    _ (horizontal_taylor (F t) hF x)
  have e : (1/2+(t:ℂ)*Complex.I)+3/2*(x:ℂ) = s := by
    apply Complex.ext <;> simp [t,x]
    ring
  have z : f s = 0 := xi_zero s (by linarith) ht hz
  dsimp only [F] at p
  rw [e,z,zero_mul,Complex.zero_re] at p
  exact lt_irrefl _ p

/-- Degree two. The constant term can offset a negative quadratic term. -/
def H1 : Prop :=
  let f := fun s : ℂ => 1+s*(s-1)*completedRiemannZeta₀ s
  let F := fun (t : ℝ) (z : ℂ) => f ((1/2+(t:ℂ)*Complex.I) + 3/2*z) *
    f ((1/2+(t:ℂ)*Complex.I) - 3/2*z)
  ∀ q : ℚ, 20 < q → 0 ≤ (F q 0).re + (iteratedDeriv 2 (F q) 0).re / 2

/-- Higher even Taylor sections. At each rational height the number of
inequalities grows at most logarithmically in the height. -/
def H2 : Prop :=
  let f := fun s : ℂ => 1+s*(s-1)*completedRiemannZeta₀ s
  let F := fun (t : ℝ) (z : ℂ) => f ((1/2+(t:ℂ)*Complex.I) + 3/2*z) *
    f ((1/2+(t:ℂ)*Complex.I) - 3/2*z)
  ∀ q : ℚ, 20 < q → ∀ n : ℕ, 5 ≤ n → Odd n →
    (3:ℝ)^n ≤ (3/2)*(10^26*((q:ℝ)+17)^10) →
    0 ≤ ∑ i ∈ range n, (iteratedDeriv i (F q) 0).re / (i.factorial:ℝ)

theorem main : H1 → H2 → OMA.R_RiemannHypothesis_weil_positivity_criterion_rhs_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H3 := by
  intro h₁ h₂ s lo hi ht
  apply xi_criterion117 h₁ h₂ s lo _ ht
  have lg : 1 < Real.log (s.im+16) := by
    exact (Real.lt_log_iff_exp_lt (by linarith)).mpr (by linarith [Real.exp_one_lt_d9])
  have ll := Real.log_pos lg
  have p : 0 < Real.log (s.im+16) := by linarith
  have nonneg : 0 ≤ 1 / (100000000000000 * (Real.log (s.im + 16)) ^ (2/3:ℝ) *
      (Real.log (Real.log (s.im + 16))) ^ (1/3:ℝ)) := by positivity
  linarith

end OMA.R_RiemannHypothesis_weil_positivity_criterion_rhs_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R2
