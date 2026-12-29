import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2
import Mathlib

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R2.H2.R2.H2.R3 of step WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R2.H2.R2.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H2_R3

open MeasureTheory Filter Asymptotics
open scoped Topology BigOperators

/- Both tests are on the convergent side. The first is absolute
summability at one real point. The second concerns only derivatives
of the completed Dirichlet series at 2.

Absolute summability gives a vertical bound by Euler reflection for
Gamma, and permits inversion of the kernel one variable at a time.
The derivative estimate lets us approximate the completed series on
a vertical segment of length 4R to accuracy exp (-R) by a polynomial
of degree O(R log R). A half-period translation of the phase negates
it. Taking differences therefore retains the integral up to a power
of two and cancels the polynomial. The remaining cost is exponentially
small in R, which can be chosen as a negative power of x. This gives
the empty polar sum without assuming a functional equation. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    2 ≤ Module.finrank ℚ K →
    LSeriesSummable (fun n : ℕ => (E.LFunction n : ℂ)) (7/4)

def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    2 ≤ Module.finrank ℚ K →
    let G := fun s : ℂ => Complex.Gamma s ^ Module.finrank ℚ K * E.LSeries s
    ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ n : ℕ in atTop,
      ‖iteratedDeriv n G 2‖ ≤ (A * Real.log n)^n

lemma gamma_square {t : ℝ} (ht : t ≠ 0) :
    ‖Complex.Gamma (2 + (t:ℂ)*Complex.I)‖^2 =
      ‖1+(t:ℂ)*Complex.I‖^2 * |t| * (Real.pi / Real.sinh (Real.pi * |t|)) := by
  let z := (t:ℂ)*Complex.I
  have hz : z ≠ 0 := mul_ne_zero (by exact_mod_cast ht) Complex.I_ne_zero
  have hz' : (1:ℂ) + z ≠ 0 := by
    intro ho
    have hh := congrArg Complex.re ho
    simp [z] at hh
  have two : (starRingEnd ℂ) 2 = 2 := by rw [← one_add_one_eq_two, map_add,map_one]
  have hc : (starRingEnd ℂ) (2+z) = 2-z := by simp [two,z,sub_eq_add_neg]
  have eq : Complex.Gamma (2+z) * (starRingEnd ℂ) (Complex.Gamma (2+z)) =
      (1+z) * (1-z) * z * (Real.pi / Complex.sin (Real.pi * z)) := by
    rw [← Complex.Gamma_conj, hc,show 2+z = 1+z+1 by ring,show 2-z=1-z+1 by ring,
      Complex.Gamma_add_one _ hz', Complex.Gamma_add_one (1-z) (by
        intro h
        have hr := congrArg Complex.re h
        simp [z] at hr), add_comm 1 z,Complex.Gamma_add_one _ hz,
        ← Complex.Gamma_mul_Gamma_one_sub]
    ring
  have hzn : ‖1-z‖ = ‖1+z‖ := by
    rw [← Complex.norm_conj (1+z)]
    simp [z,sub_eq_add_neg]
  have he := congrArg norm eq
  rw [norm_mul,Complex.norm_conj,←sq,norm_mul,norm_mul,norm_mul,hzn,←sq,norm_div] at he
  unfold z at he
  rw [← mul_assoc (Real.pi:ℂ) (t:ℂ), ← Complex.ofReal_mul,Complex.sin_mul_I,
    ← Complex.ofReal_sinh,norm_mul,norm_mul,Complex.norm_I,mul_one,mul_one,
    Complex.norm_real,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    Real.norm_eq_abs,Real.abs_sinh,abs_mul,abs_of_pos Real.pi_pos] at he
  exact he

lemma hyperbolic_bound {u : ℝ} (hu : 0 < u) :
    (1+u)^2 * u * (Real.pi / Real.sinh (Real.pi * u)) ≤
      400 * Real.exp (-2*u) := by
  have hpi := Real.pi_pos
  have hs := Real.sinh_pos_iff.mpr (mul_pos hpi hu)
  rw [← mul_div_assoc,div_le_iff₀ hs,Real.sinh_eq]
  have el : Real.exp (-(Real.pi*u)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have ex := Real.add_one_le_exp (Real.pi*u)
  by_cases hu1 : u ≤ 1
  · have h1 : Real.exp (2*u) ≤ 9 := by
      have e := Real.exp_one_lt_d9
      refine (Real.exp_le_exp.mpr (by linarith : 2*u ≤ 1+1)).trans ?_
      rw [Real.exp_add]
      nlinarith [Real.exp_pos 1]
    have h2 : 1/9 ≤ Real.exp (-2*u) := by
      rw [neg_mul,Real.exp_neg,one_div]
      simpa only [one_div] using one_div_le_one_div_of_le (Real.exp_pos _) h1
    have h3 : (1+u)^2 ≤ 4 := by nlinarith
    calc
      _ ≤ 4 * u * Real.pi := by gcongr
      _ ≤ 400*(1/9)*(Real.pi*u/2) := by nlinarith
      _ ≤ _ := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left h2 (by norm_num)) (by linarith)
          (by positivity) (by positivity)
  · have h1 : (1+u)^2 ≤ 4*u^2 := by nlinarith
    have h2 : u^3 ≤ 6 * Real.exp u := by
      have h := Real.pow_div_factorial_le_exp u hu.le 3
      norm_num [Nat.factorial] at h
      linarith
    have h3 : Real.exp (3*u) ≤ Real.exp (Real.pi*u) :=
      Real.exp_le_exp.mpr (by nlinarith [Real.pi_gt_three])
    have h4 : 2 ≤ Real.exp (Real.pi*u) := by nlinarith [Real.pi_gt_three]
    calc
      _ ≤ (4*u^2)*u*4 := by gcongr; exact Real.pi_lt_four.le
      _ ≤ 100*Real.exp u := by nlinarith [Real.exp_pos u]
      _ = 400*Real.exp (-2*u)*(Real.exp (3*u)/4) := by
        have e : Real.exp (-2*u) * Real.exp (3*u) = Real.exp u := by
          rw [← Real.exp_add]; congr 1; ring
        rw [← e]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

lemma gamma_on_line (t : ℝ) :
    ‖Complex.Gamma (2 + (t:ℂ)*Complex.I)‖ ≤ 20 * Real.exp (-|t|) := by
  by_cases ht : t = 0
  · have hv : Complex.Gamma 2 = 1 := by
      simpa only [Nat.cast_one,one_add_one_eq_two,Nat.factorial_one] using
        Complex.Gamma_nat_eq_factorial 1
    subst t
    norm_num [hv]
  have hu := abs_pos.mpr ht
  have hn : ‖1+(t:ℂ)*Complex.I‖ ≤ 1+|t| := by
    simpa [norm_mul,Real.norm_eq_abs] using norm_add_le (1:ℂ) ((t:ℂ)*Complex.I)
  have hs := Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos hu)
  have h : ‖Complex.Gamma (2 + (t:ℂ)*Complex.I)‖ ^ 2 ≤ 400*Real.exp (-2*|t|) := by
    rw [gamma_square ht]
    refine le_trans ?_ (hyperbolic_bound hu)
    gcongr
  have he : (20*Real.exp (-|t|))^2 = 400*Real.exp (-2*|t|) := by
    rw [mul_pow,sq (Real.exp _),←Real.exp_add,show -|t| + -|t| = -2*|t| by ring]
    norm_num
  exact le_of_sq_le_sq (h.trans_eq he.symm) (by positivity)

/-- Converting the derivative bound to a Taylor coefficient bound
costs a fixed factor in the base. -/
lemma taylor_size {A : ℝ} (ha : 1 ≤ A) {G : ℂ → ℂ}
    (hc : ∀ᶠ n : ℕ in atTop, ‖iteratedDeriv n G 2‖ ≤ (A * Real.log n)^n) :
    ∀ᶠ n : ℕ in atTop, ‖iteratedDeriv n G 2 / (n.factorial:ℂ)‖ ≤
      (A * Real.exp 1 * Real.log n / n)^n := by
  filter_upwards [hc,eventually_ge_atTop 1] with n hn h
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast h
  have hn0 : (0:ℝ) < n := lt_of_lt_of_le zero_lt_one hn1
  have hfact : (0:ℝ) < n.factorial := by positivity
  have hf := Real.pow_div_factorial_le_exp n hn0.le n
  have he : Real.exp (n:ℝ) = Real.exp 1 ^ n := by
    simpa only [mul_one] using Real.exp_nat_mul 1 n
  rw [he] at hf
  rw [norm_div,Complex.norm_natCast]
  calc
    _ ≤ (A * Real.log n)^n / n.factorial := div_le_div_of_nonneg_right hn hfact.le
    _ = ((A * Real.log n) / (n:ℝ))^n * ((n:ℝ)^n / n.factorial) := by
      rw [div_pow]
      field_simp
    _ ≤ ((A * Real.log n) / (n:ℝ))^n * Real.exp 1 ^ n := by
      have hl := Real.log_nonneg hn1
      have hap : 0 < A := by linarith
      exact mul_le_mul_of_nonneg_left hf (by positivity)
    _ = _ := by rw [← mul_pow]; congr 1; ring

lemma ratio_cut {A R m : ℝ} (ha : 1 ≤ A) (hr : 8*A ≤ R) (hL : 1 ≤ Real.log R)
    (hm : 16*A*R*Real.log R ≤ m) :
    A*Real.log m/m*(2*R) ≤ 1/2 := by
  have hA : 0 < A := by linarith
  have hR : 0 < R := by linarith
  have hM : 0 < m := lt_of_lt_of_le (by positivity) hm
  have hx := Real.log_le_sub_one_of_pos (show 0 < m/(8*A*R) by positivity)
  rw [Real.log_div hM.ne' (by positivity),Real.log_mul (by positivity) hR.ne'] at hx
  have hy : Real.log m - 2*Real.log R ≤ m/(8*A*R) := by
    linarith [Real.log_le_log (show 0 < 8*A by positivity) hr]
  have hz := (le_div_iff₀ (by positivity : 0 < 8*A*R)).mp hy
  rw [div_mul_eq_mul_div,div_le_iff₀ hM]
  linarith

lemma cut_term {A R : ℝ} (ha : 1 ≤ A) (hr : 8*A ≤ R) (hL : 1 ≤ Real.log R)
    {a : ℕ → ℂ} {n : ℕ} (hn : 16*A*R*Real.log R ≤ (n:ℝ))
    (hc : ‖a n‖ ≤ (A*Real.log n/n)^n) (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 2*R) :
    ‖a n‖ * u^n ≤ (1/2:ℝ)^n := by
  calc
    _ ≤ ‖a n‖ * (2*R)^n := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hu hu' n) (norm_nonneg _)
    _ ≤ (A*Real.log n/n)^n * (2*R)^n :=
      mul_le_mul_of_nonneg_right hc (pow_nonneg (hu.trans hu') n)
    _ ≤ _ := by
      have hn' : (1:ℝ) ≤ n := by
        have h1 : (1:ℝ) ≤ 16*A*R*Real.log R := by
          exact one_le_mul_of_one_le_of_one_le
            (one_le_mul_of_one_le_of_one_le
              (one_le_mul_of_one_le_of_one_le (by norm_num) ha) (by linarith)) hL
        exact h1.trans hn
      rw [← mul_pow]
      have hn0 := Real.log_nonneg hn'
      have hR : 0 < R := by linarith
      have hA : 0 < A := by linarith
      exact pow_le_pow_left₀ (by positivity) (ratio_cut ha hr hL hn) _

lemma geometric_cut {R : ℝ} {n : ℕ} (hr : 1 ≤ R) (hn : 4*R ≤ (n:ℝ)) :
    2*(1/2:ℝ)^n ≤ Real.exp (-R) := by
  rw [← Real.log_le_log_iff (by positivity) (Real.exp_pos _),Real.log_exp,
    Real.log_mul (by norm_num) (by positivity), Real.log_pow,Real.log_div (by norm_num)
      (by norm_num),Real.log_one]
  nlinarith [Real.log_two_lt_d9, Real.log_two_gt_d9, mul_le_mul_of_nonneg_left
    (show 1/2 ≤ Real.log 2 by linarith [Real.log_two_gt_d9]) (Nat.cast_nonneg (α:=ℝ) n)]

/-- A bound on the coefficients at one point makes the Taylor series
entire. Agreement with the original function is needed only to the
right of the abscissa of absolute convergence. -/
lemma from_coefficients {G : ℂ → ℂ} {A : ℝ} (ha : 1 ≤ A)
    (hg : DifferentiableOn ℂ G {s : ℂ | 7/4 < s.re})
    (hc : ∀ᶠ n : ℕ in atTop, ‖iteratedDeriv n G 2 / (n.factorial:ℂ)‖ ≤
      (A*Real.log n/n)^n) (t : ℝ) :
    HasSum (fun n : ℕ => (iteratedDeriv n G 2 / (n.factorial:ℂ)) *
      ((t:ℂ) * Complex.I)^n) (G (2 + (t:ℂ)*Complex.I)) := by
  let a := fun n : ℕ => iteratedDeriv n G 2 / (n.factorial:ℂ)
  let p := FormalMultilinearSeries.ofScalars ℂ a
  have rad : p.radius = ⊤ := by
    apply FormalMultilinearSeries.radius_eq_top_of_summable_norm
    intro r
    let R := max (8*A) (max (Real.exp 1) (r:ℝ))
    have hR : 8*A ≤ R := le_max_left _ _
    have hL : 1 ≤ Real.log R := by
      have ht : Real.exp 1 ≤ R := (le_max_left _ _).trans (le_max_right _ _)
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) ht
    have hr : (r:ℝ) ≤ R := (le_max_right _ _).trans (le_max_right _ _)
    apply Summable.of_norm_bounded_eventually hasSum_geometric_two.summable
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [hc, (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
      (eventually_ge_atTop (16*A*R*Real.log R))] with n hn hm
    rw [Real.norm_of_nonneg (by positivity),FormalMultilinearSeries.norm_apply_eq_norm_coef]
    change ‖(FormalMultilinearSeries.ofScalars ℂ a).coeff n‖ * (r:ℝ)^n ≤ _
    rw [FormalMultilinearSeries.coeff_ofScalars]
    exact cut_term ha hR hL (a:=a) hm hn r r.property (by linarith [r.property])
  have all (z : ℂ) : HasSum (fun n => a n * z^n) (p.sum z) := by
    have hh := p.hasSum (x:=z) (by rw [rad,Metric.eball_top]; exact Set.mem_univ _)
    simpa only [p, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] using hh
  let U := {s : ℂ | 7/4 < s.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have h0 : (2:ℂ) ∈ U := by simp [U]; norm_num
  let H := fun z : ℂ => p.sum (z-2)
  have hh : AnalyticOnNhd ℂ H U := by
    have hs := (p.hasFPowerSeriesOnBall (by rw [rad]; exact ENNReal.zero_lt_top)).analyticOnNhd
    rw [rad,Metric.eball_top] at hs
    intro z _
    exact (hs (z-2) (Set.mem_univ _)).comp (f:=fun w : ℂ => w-2)
      (by exact analyticAt_id.sub analyticAt_const)
  obtain ⟨r,hr,hr'⟩ := Metric.isOpen_iff.mp hU _ h0
  have hagree : G =ᶠ[𝓝 2] H := by
    filter_upwards [Metric.ball_mem_nhds _ hr] with z hz
    have hs := Complex.hasSum_taylorSeries_on_ball (hg.mono hr') hz
    apply hs.unique
    convert all (z-2) using 1 <;> try rfl
    funext n
    simp only [a,smul_eq_mul,div_eq_mul_inv]
    ring
  have eq := (hg.analyticOnNhd hU).eqOn_of_preconnected_of_eventuallyEq hh
    (convex_halfSpace_re_gt _).isPreconnected h0 hagree
  have ht : (2 + (t:ℂ)*Complex.I) ∈ U := by simp [U]; norm_num
  rw [eq ht]
  unfold H
  rw [add_sub_cancel_left]
  exact all _

/-- At height R an order R log R truncation suffices. -/
lemma finite_band {G : ℂ → ℂ} {A : ℝ} (ha : 1 ≤ A)
    (hg : DifferentiableOn ℂ G {s : ℂ | 7/4 < s.re})
    (hc : ∀ᶠ n : ℕ in atTop, ‖iteratedDeriv n G 2 / (n.factorial:ℂ)‖ ≤
      (A*Real.log n/n)^n) :
    ∀ᶠ R : ℝ in atTop, ∃ p : Polynomial ℂ,
      (↑(p.natDegree+1) : ℝ) ≤ 32*A*R*Real.log R ∧
      ∀ t : ℝ, |t| ≤ 2*R → ‖G (2 + (t:ℂ)*Complex.I) - p.eval (t:ℂ)‖ ≤ Real.exp (-R) := by
  obtain ⟨M,hM⟩ := eventually_atTop.1 hc
  filter_upwards [eventually_ge_atTop (8*A),eventually_ge_atTop (Real.exp 1),
    eventually_ge_atTop (M:ℝ)] with R hr he hm
  have hR : 1 ≤ R := by linarith
  have hL : 1 ≤ Real.log R := by simpa using Real.log_le_log (Real.exp_pos _) he
  let a := fun n : ℕ => iteratedDeriv n G 2 / (n.factorial:ℂ)
  let N := ⌈16*A*R*Real.log R⌉₊
  let q (i : ℕ) := Polynomial.C (a i * Complex.I^i) * Polynomial.X^i
  let p := ∑ i ∈ Finset.range N, q i
  have hN : 16*A*R*Real.log R ≤ (N:ℝ) := Nat.le_ceil _
  have hx : 4*R ≤ 16*A*R*Real.log R := by
    have h : 4 ≤ 16*A*Real.log R := by nlinarith
    linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ R by linarith)]
  have hmN : M ≤ N := by exact_mod_cast (show (M:ℝ) ≤ N by linarith)
  refine ⟨p,?_,?_⟩
  · have hd : p.natDegree ≤ N := by
      apply Polynomial.natDegree_sum_le_of_forall_le
      intro i hi
      exact (Polynomial.natDegree_C_mul_le _ _).trans (by
        simpa using (Finset.mem_range.mp hi).le)
    have hup : (N:ℝ) < 16*A*R*Real.log R+1 := Nat.ceil_lt_add_one (by linarith)
    push_cast
    linarith [show (p.natDegree:ℝ) ≤ N by exact_mod_cast hd]
  intro t ht
  have hs : HasSum (fun n => a n * ((t:ℂ)*Complex.I)^n)
      (G (2 + (t:ℂ)*Complex.I)) := from_coefficients ha hg hc t
  have eq : p.eval (t:ℂ) = ∑ i ∈ Finset.range N, a i * ((t:ℂ)*Complex.I)^i := by
    unfold p
    rw [Polynomial.eval_finsetSum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [q,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X,mul_pow]
    ring
  rw [eq]
  have rem := (hasSum_nat_add_iff' N).2 hs
  refine (rem.norm_le_of_bounded (hasSum_geometric_two.mul_right ((1/2:ℝ)^N)) ?_).trans
    (geometric_cut hR (hx.trans hN))
  intro i
  simp only [norm_mul,norm_pow,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,mul_one]
  rw [← pow_add]
  have hl : N ≤ i+N := by omega
  exact cut_term ha hr hL (a:=a) (hN.trans (by exact_mod_cast hl))
    (hM _ (hmN.trans hl)) _ (abs_nonneg t) ht

/-- Unit differences after an affine change of parameter. -/
lemma kills_polynomial (p : Polynomial ℂ) {n : ℕ} (hd : p.natDegree < n) (h t : ℝ) :
    ((fwdDiff h)^[n] (fun u : ℝ => p.eval (u : ℂ))) t = 0 := by
  let q := Polynomial.C (t:ℂ) + Polynomial.C (h:ℂ) * Polynomial.X
  have hdq : q.natDegree ≤ 1 := by
    refine Polynomial.natDegree_add_le _ _ |>.trans (max_le (by simp) ?_)
    exact (Polynomial.natDegree_mul_le).trans (by simp)
  have hd' : (p.comp q).natDegree < n := by
    rw [Polynomial.natDegree_comp]
    exact lt_of_le_of_lt (by simpa using (Nat.mul_le_mul_left p.natDegree hdq)) hd
  have e := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hd') (0:ℂ)
  rw [fwdDiff_iter_eq_sum_shift] at e ⊢
  change ∑ k ∈ Finset.range (n+1), ((-1:ℤ)^(n-k)*↑(n.choose k)) •
    (p.comp q).eval ((0:ℂ)+k • (1:ℂ)) = (0:ℂ) at e
  refine Eq.trans (Finset.sum_congr rfl ?_) e
  intro i _
  simp [Polynomial.eval_comp,q,nsmul_eq_mul,mul_comm (h:ℂ)]

lemma stable_difference {F P : ℝ → ℂ} (h : ℝ) (n : ℕ) (t B : ℝ)
    (hB : ∀ j : ℕ, j ≤ n → ‖F (t+j*h) - P (t+j*h)‖ ≤ B) :
    ‖(fwdDiff h)^[n] F t - (fwdDiff h)^[n] P t‖ ≤ 2^n * B := by
  induction n generalizing t with
  | zero => simpa using hB 0 le_rfl
  | succ n ih =>
    have L := ih t (fun j hj => hB j (by omega))
    have R := ih (t+h) (by
      intro j hj
      simpa only [Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_assoc,add_comm h] using
        hB (j+1) (by omega))
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    change ‖(_ - _) - (_ - _)‖ ≤ _
    rw [sub_sub_sub_comm,pow_succ]
    exact (norm_sub_le _ _).trans ((add_le_add R L).trans (by ring_nf; exact le_rfl))

/-- A half-period translation changes the sign of the phase. Taking
the difference thus multiplies the integral by negative two. -/
lemma wave_diff (φ F : ℝ → ℂ) {h : ℝ} (hs : ∀ t, φ (t+h) = -φ t)
    (hi : Integrable (fun t => φ t * F t)) (n : ℕ) :
    Integrable (fun t => φ t * (fwdDiff h)^[n] F t) ∧
    (∫ t : ℝ, φ t * (fwdDiff h)^[n] F t) = (-2:ℂ)^n * ∫ t : ℝ, φ t * F t := by
  induction n with
  | zero => simpa using hi
  | succ n ih =>
    let G := fun t => φ t * (fwdDiff h)^[n] F t
    have hG : Integrable G := ih.1
    have eq : (fun t => φ t * (fwdDiff h)^[n+1] F t) =
        fun t => -G (t+h) - G t := by
      funext t
      simp [Function.iterate_succ_apply',fwdDiff,G,hs,mul_sub]
    rw [eq]
    refine ⟨(hG.comp_add_right h).neg.sub hG, ?_⟩
    have hneg : Integrable (fun t => - G (t+h)) := (hG.comp_add_right h).neg
    rw [integral_sub hneg hG, integral_neg,
      integral_add_right_eq_self]
    have hp : (∫ t, G t) = _ := ih.2
    rw [hp,pow_succ]
    ring

lemma envelope_ok : Integrable (fun t : ℝ => Real.exp (-|t|/4)) := by
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0:ℝ))]
  apply IntegrableOn.union
  · refine (integrableOn_exp_mul_Iic (show 0 < (1:ℝ)/4 by norm_num) 0).congr_fun ?_
      measurableSet_Iic
    intro t ht
    dsimp
    rw [abs_of_nonpos (Set.mem_Iic.mp ht)]
    ring_nf
  · refine (integrableOn_exp_mul_Ioi (show (-1:ℝ)/4 < 0 by norm_num) 0).congr_fun ?_
      measurableSet_Ioi
    intro t ht
    dsimp
    rw [abs_of_pos (Set.mem_Ioi.mp ht)]
    ring_nf

/-- On the central interval the polynomial disappears. Outside, all the
translates remain far from zero, so no bound on the polynomial is needed. -/
lemma suppress {F : ℝ → ℂ} {B R h : ℝ} (hB : 1 ≤ B) (hr : 0 < R) (hh : 0 ≤ h)
    (hf : ∀ t, ‖F t‖ ≤ B * Real.exp (-|t|))
    {n : ℕ} (hn : n*h ≤ R/2) {p : Polynomial ℂ} (hd : p.natDegree < n)
    (hp : ∀ t : ℝ, |t| ≤ 2*R → ‖F t - p.eval (t:ℂ)‖ ≤ Real.exp (-R))
    (t : ℝ) :
    ‖(fwdDiff h)^[n] F t‖ ≤ 2^n * (B * Real.exp (-R/4) * Real.exp (-|t|/4)) := by
  rw [mul_assoc B, ← Real.exp_add]
  have dist : ∀ j : ℕ, j ≤ n → |(j:ℝ)*h| ≤ R/2 := by
    intro j hj
    rw [abs_of_nonneg (by positivity : 0 ≤ (j:ℝ)*h)]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hh).trans hn
  by_cases hc : |t| ≤ R
  · have bound := stable_difference (F:=F) (P:=fun u : ℝ => p.eval (u:ℂ))
        h n t (B * Real.exp (-R/4 + -|t|/4)) (by
      intro j hj
      apply (hp _ ((abs_add_le _ _).trans (by linarith [dist j hj]))).trans
      exact (Real.exp_le_exp.mpr (by linarith)).trans
        (le_mul_of_one_le_left (Real.exp_pos _).le hB))
    rw [kills_polynomial p hd,sub_zero] at bound
    exact bound
  · have bound := stable_difference (F:=F) (P:=fun u : ℝ => (0:ℂ))
        h n t (B * Real.exp (-R/4 + -|t|/4)) (by
      intro j hj
      rw [sub_zero]
      apply (hf _).trans
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by linarith)
      have hr' : |t| ≤ |t + j*h| + |j*h| := by
        simpa using abs_sub (t+j*h) (j*h)
      linarith [dist j hj])
    rw [show ((fwdDiff h)^[n] (fun u : ℝ => (0:ℂ))) t = 0 by
          have e (m : ℕ) (v : ℝ) : ((fwdDiff h)^[m] (fun u : ℝ => (0:ℂ))) v = 0 := by
            induction m generalizing v with
            | zero => rfl
            | succ m ih => rw [Function.iterate_succ_apply']; simp [fwdDiff,ih]
          exact e n t, sub_zero] at bound
    exact bound

lemma inverse_phase {x h : ℝ} (hx : 0 < x) (he : -Real.log x*h = Real.pi) :
    let φ : ℝ → ℂ := fun t => (x:ℂ) ^ (-(2 + (t:ℂ)*Complex.I))
    (∀ t, φ (t+h) = -φ t) ∧ (∀ t, ‖φ t‖ = x ^ (-(2:ℝ))) ∧ Continuous φ := by
  intro φ
  have hne : (x:ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  refine ⟨?_, ?_, ?_⟩
  · intro t
    have ep : -(Real.log x:ℂ)*(h:ℂ) = Real.pi := by exact_mod_cast he
    dsimp [φ]
    rw [Complex.cpow_def_of_ne_zero hne, Complex.cpow_def_of_ne_zero hne,
      ← Complex.ofReal_log hx.le,Complex.ofReal_add]
    have e : (Real.log x:ℂ) * -(2 + ((t:ℂ) + h)*Complex.I) =
        (Real.log x:ℂ) * -(2 + (t:ℂ)*Complex.I) + (Real.pi:ℂ)*Complex.I := by
      rw [← ep]; ring
    rw [e,Complex.exp_add,Complex.exp_pi_mul_I,mul_neg_one]
  · intro t
    dsimp [φ]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]
    simp
  · dsimp [φ]
    simp only [Complex.cpow_def_of_ne_zero hne]
    fun_prop

lemma line_bound {F : ℝ → ℂ} {B R h x : ℝ} (hB : 1 ≤ B) (hr : 0 < R) (hh : 0 ≤ h)
    (hx : 0 < x) (he : -Real.log x*h = Real.pi) (hi : Integrable F)
    (hf : ∀ t, ‖F t‖ ≤ B * Real.exp (-|t|))
    {n : ℕ} (hn : n*h ≤ R/2) {p : Polynomial ℂ} (hd : p.natDegree < n)
    (hp : ∀ t : ℝ, |t| ≤ 2*R → ‖F t - p.eval (t:ℂ)‖ ≤ Real.exp (-R)) :
    ‖∫ t : ℝ, (x:ℂ) ^ (-(2 + (t:ℂ)*Complex.I)) * F t‖ ≤
      (B * ∫ t : ℝ, Real.exp (-|t|/4)) * (x ^ (-(2:ℝ)) * Real.exp (-R/4)) := by
  let φ := fun t : ℝ => (x:ℂ) ^ (-(2 + (t:ℂ)*Complex.I))
  obtain ⟨hs,hφ,ht⟩ := inverse_phase hx he
  have hi' : Integrable (fun t => φ t * F t) :=
    hi.bdd_mul (c := x ^ (-(2:ℝ))) ht.aestronglyMeasurable
      (ae_of_all _ (fun t => (hφ t).le))
  have eq := (wave_diff φ F hs hi' n).2
  let A := x ^ (-(2:ℝ)) * 2^n * (B * Real.exp (-R/4))
  have ht' : ∀ t : ℝ, ‖φ t * (fwdDiff h)^[n] F t‖ ≤ A * Real.exp (-|t|/4) := by
    intro t
    rw [norm_mul,show ‖φ t‖ = _ from hφ t]
    exact (mul_le_mul_of_nonneg_left (suppress hB hr hh hf hn hd hp t)
      (Real.rpow_nonneg hx.le _)).trans (by unfold A; exact le_of_eq (by ring))
  have v := norm_integral_le_of_norm_le (envelope_ok.const_mul A) (ae_of_all _ ht')
  rw [eq,norm_mul,norm_pow,norm_neg,integral_const_mul] at v
  rw [show ‖(2:ℂ)‖ = (2:ℝ) by norm_num] at v
  refine le_of_mul_le_mul_left ?_ (show 0 < (2:ℝ)^n by positivity)
  exact v.trans (by unfold A; exact le_of_eq (by ring))

lemma small_scales {C : ℝ} (hc : 0 < C) :
    let α := 1 / (2*C*Real.pi)
    ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x ∧ x < 1 ∧
      x ^ (-(2:ℝ)) * Real.exp (-(x ^ (-α))/4) ≤ Real.exp (-(1/8) * x ^ (-α)) := by
  intro α
  have hα : 0 < α := by unfold α; positivity
  have small := (isLittleO_log_rpow_nhdsGT_zero (neg_lt_zero.mpr hα)).bound
    (show (0:ℝ) < 1/16 by norm_num)
  filter_upwards [small,Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with x hb hx
  have hp := hx.1
  simp only [Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos hp (-α))] at hb
  refine ⟨hp,hx.2,?_⟩
  rw [Real.rpow_def_of_pos hp (-(2:ℝ)), ← Real.exp_add, Real.exp_le_exp]
  linarith [neg_le_abs (Real.log x)]

lemma steps_fit {C x : ℝ} (hc : 0 < C) (hx : 0 < x) (hu : x < 1) :
    let α := 1 / (2*C*Real.pi)
    let R := x ^ (-α)
    let h := Real.pi / (-Real.log x)
    0 ≤ h ∧ -Real.log x*h = Real.pi ∧ C*R*Real.log R*h = R/2 := by
  intro α R h
  have hL : 0 < -Real.log x := neg_pos.mpr (Real.log_neg hx hu)
  refine ⟨by unfold h; positivity, mul_div_cancel₀ _ hL.ne', ?_⟩
  have eq : Real.log R = -α * Real.log x := Real.log_rpow hx _
  rw [eq]
  unfold h α
  have hL' := (Real.log_neg hx hu).ne
  field_simp [Real.pi_ne_zero]

lemma small_inverse {θ F : ℝ → ℂ} {B C : ℝ} (hB : 1 ≤ B) (hc : 0 < C)
    (hθ : ∀ x : ℝ, 0 < x → θ x = (1/(2*Real.pi)) •
      ∫ t : ℝ, (x:ℂ) ^ (-(2 + (t:ℂ)*Complex.I)) * F t)
    (hi : Integrable F) (hf : ∀ t, ‖F t‖ ≤ B * Real.exp (-|t|))
    (happ : ∀ᶠ R : ℝ in atTop, ∃ p : Polynomial ℂ,
      (↑(p.natDegree+1) : ℝ) ≤ C*R*Real.log R ∧
      ∀ t : ℝ, |t| ≤ 2*R → ‖F t - p.eval (t:ℂ)‖ ≤ Real.exp (-R)) :
    let α := 1 / (2*C*Real.pi)
    θ =O[𝓝[>] 0] (fun x : ℝ => Real.exp (-(1/8) * x ^ (-α))) := by
  intro α
  have hα : 0 < α := by unfold α; positivity
  have hfront : Tendsto (fun x : ℝ => x ^ (-α)) (𝓝[>] 0) atTop := by
    refine ((tendsto_rpow_atTop hα).comp tendsto_inv_nhdsGT_zero).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    change (x⁻¹) ^ α = x ^ (-α)
    rw [Real.inv_rpow (le_of_lt hx),Real.rpow_neg (le_of_lt hx)]
  let A := B * ∫ t : ℝ, Real.exp (-|t|/4)
  refine IsBigO.of_bound (‖1/(2*Real.pi)‖ * A) ?_
  filter_upwards [small_scales hc,hfront.eventually happ] with x hx hR
  obtain ⟨hx0,hx1,hsmall⟩ := hx
  let R := x ^ (-α)
  let h := Real.pi / (-Real.log x)
  obtain ⟨p,hd,hp⟩ := hR
  obtain ⟨hh,he,hlen⟩ := steps_fit hc hx0 hx1
  have hfit : (↑(p.natDegree+1) : ℝ) * h ≤ R/2 :=
    (mul_le_mul_of_nonneg_right hd hh).trans hlen.le
  have hint := line_bound hB (Real.rpow_pos_of_pos hx0 (-α)) hh hx0 he hi hf hfit
    (Nat.lt_succ_self p.natDegree) hp
  have im := hθ x hx0
  have hA : 0 ≤ A := mul_nonneg (by linarith)
    (integral_nonneg (fun t => (Real.exp_pos _).le))
  rw [im,norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (hint.trans (mul_le_mul_of_nonneg_left hsmall hA)) (norm_nonneg _)

lemma right_side {f : ℕ → ℂ} (hf : LSeriesSummable f (7/4)) (d : ℕ) (hd : 2 ≤ d) :
    let G := fun s : ℂ => Complex.Gamma s ^ d * LSeries f s
    let F := fun t : ℝ => G (2 + (t:ℂ)*Complex.I)
    DifferentiableOn ℂ G {s : ℂ | 7/4 < s.re} ∧ Integrable F ∧
      ∃ B : ℝ, 1 ≤ B ∧ ∀ t : ℝ, ‖F t‖ ≤ B * Real.exp (-|t|) := by
  intro G F
  have hconv := hf.abscissaOfAbsConv_le
  have gd : DifferentiableOn ℂ G {s : ℂ | 7/4 < s.re} := by
    refine DifferentiableOn.mul (DifferentiableOn.pow ?_ _) ((LSeries_differentiableOn f).mono ?_)
    · intro s hs
      apply DifferentiableAt.differentiableWithinAt
      apply Complex.differentiableAt_Gamma
      intro m he
      change 7/4 < s.re at hs
      rw [he,Complex.neg_re,Complex.natCast_re] at hs
      linarith [(Nat.cast_nonneg m : 0 ≤ (m:ℝ))]
    · intro s hs
      change 7/4 < s.re at hs
      refine hconv.trans_lt (EReal.coe_lt_coe_iff.mpr ?_)
      simpa using hs
  have hline (t : ℝ) : 2 + (t:ℂ)*Complex.I ∈ {s : ℂ | 7/4 < s.re} := by
    simp; norm_num
  have ct : Continuous F := gd.continuousOn.comp_continuous (by fun_prop)
    (fun t => hline t)
  let B := ∑' n, ‖LSeries.term f (7/4) n‖
  have hb : 0 ≤ B := tsum_nonneg (fun _ => norm_nonneg _)
  have bound (t : ℝ) : ‖F t‖ ≤ (20^d * B + 1) * Real.exp (-|t|) := by
    have hre : ((7/4:ℂ)).re ≤ (2 + (t:ℂ)*Complex.I).re := by norm_num
    have ht : LSeriesSummable f (2 + (t:ℂ)*Complex.I) :=
      LSeriesSummable.of_re_le_re hre hf
    have hs : ‖LSeries f (2 + (t:ℂ)*Complex.I)‖ ≤ B := by
      exact (norm_tsum_le_tsum_norm ht.norm).trans
        (ht.norm.tsum_le_tsum (LSeries.norm_term_le_of_re_le_re f hre) hf.norm)
    dsimp only [F,G]
    rw [norm_mul,norm_pow]
    calc
      _ ≤ (20 * Real.exp (-|t|))^d * B := by gcongr; exact gamma_on_line t
      _ = 20^d * B * Real.exp (-|t|)^d := by ring
      _ ≤ _ := by
        apply mul_le_mul (by linarith)
          (pow_le_of_le_one (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by simp))
            (by omega)) (by positivity) (by positivity)
  refine ⟨gd,?_,20^d*B+1,le_add_of_nonneg_left (by positivity),bound⟩
  refine (envelope_ok.const_mul (20^d*B+1)).mono' ct.aestronglyMeasurable
    (ae_of_all _ ?_)
  intro t
  refine (bound t).trans ?_
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [abs_nonneg t]))
    (by positivity)

lemma gamma_vertical_continuous :
    Continuous (fun t : ℝ => Complex.Gamma (2+(t:ℂ)*Complex.I)) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  refine ContinuousAt.comp (f:=fun t : ℝ => (2:ℂ)+t*Complex.I)
    (Complex.continuousAt_Gamma _ ?_) (by fun_prop)
  intro k he
  have h := congrArg Complex.re he
  simp at h
  linarith [(Nat.cast_nonneg k : 0 ≤ (k:ℝ))]


lemma gamma_log (s : ℂ) (hs : 0 < s.re) :
    (∫ u : ℝ, Complex.exp (s*(u:ℂ) - Real.exp u)) = Complex.Gamma s := by
  let f : ℝ → ℂ := fun t => (Real.exp (-t):ℂ) * (t:ℂ)^(s-1)
  have e := integral_image_eq_integral_abs_deriv_smul (f:=Real.exp) (f':=Real.exp)
    MeasurableSet.univ (fun t _ => (Real.hasDerivAt_exp t).hasDerivWithinAt)
    Real.exp_injective.injOn f
  rw [Set.image_univ,Real.range_exp,setIntegral_univ] at e
  rw [Complex.Gamma_eq_integral hs]
  change _ = ∫ t in Set.Ioi (0:ℝ), f t
  rw [e]
  apply integral_congr_ae
  filter_upwards with u
  unfold f
  rw [abs_of_pos (Real.exp_pos u),Complex.real_smul,Complex.cpow_def_of_ne_zero
    (by exact_mod_cast (Real.exp_pos u).ne'),← Complex.ofReal_log (Real.exp_pos u).le,
    Real.log_exp,Complex.ofReal_exp,Complex.ofReal_exp,Complex.ofReal_neg,
    ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  simp only [Complex.ofReal_exp]
  ring

lemma gamma_log_product (m : ℕ) (s : ℂ) (hs : 0 < s.re) :
    (∫ u : Fin m → ℝ, Complex.exp (s*(↑(∑ j, u j):ℂ) - ↑(∑ j, Real.exp (u j)))) =
      Complex.Gamma s ^ m := by
  have h := integral_fintype_prod_volume_eq_pow (ι:=Fin m)
    (fun v : ℝ => Complex.exp (s*(v:ℂ) - Real.exp v))
  rw [gamma_log s hs,Fintype.card_fin] at h
  refine Eq.trans ?_ h
  apply integral_congr_ae
  filter_upwards with u
  rw [Complex.ofReal_sum,Complex.ofReal_sum,Finset.mul_sum,← Finset.sum_sub_distrib,
    Complex.exp_sum]

lemma gamma_line_integrable (d : ℕ) (hd : d ≠ 0) :
    Integrable (fun t : ℝ => Complex.Gamma (2+(t:ℂ)*Complex.I)^d) := by
  have c := gamma_vertical_continuous
  refine (envelope_ok.const_mul (20^d)).mono' (c.pow d).aestronglyMeasurable
    (ae_of_all _ ?_)
  intro t
  rw [norm_pow]
  refine (pow_le_pow_left₀ (norm_nonneg _) (gamma_on_line t) d).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left ((pow_le_of_le_one (Real.exp_pos _).le
    (Real.exp_le_one_iff.mpr (by simp)) hd).trans (Real.exp_le_exp.mpr
      (by linarith [abs_nonneg t]))) (by positivity)

lemma model_inversion {x : ℝ} (hx : 0 < x) :
    (Real.exp (-x) : ℂ) = ((1/(2*Real.pi):ℝ):ℂ) *
      ∫ t : ℝ, (x:ℂ) ^ (-(2+(t:ℂ)*Complex.I)) * Complex.Gamma (2+(t:ℂ)*Complex.I) := by
  let f : ℝ → ℂ := fun u => Real.exp (-u)
  have mc : MellinConvergent f ((2:ℝ):ℂ) := by
    simpa only [MellinConvergent,f,smul_eq_mul,mul_comm] using
      Complex.GammaIntegral_convergent (s:=((2:ℝ):ℂ)) (by norm_num)
  have eq (t : ℝ) : mellin f (((2:ℝ):ℂ) + (t:ℂ)*Complex.I) =
      Complex.Gamma (2+(t:ℂ)*Complex.I) := by
    rw [Complex.Gamma_eq_integral (by norm_num : 0 < ((2:ℂ)+t*Complex.I).re),
      Complex.GammaIntegral_eq_mellin,Complex.ofReal_ofNat]
  have hi : Complex.VerticalIntegrable (mellin f) 2 := by
    unfold Complex.VerticalIntegrable
    simp only [eq]
    simpa only [pow_one] using gamma_line_integrable 1 one_ne_zero
  have inv := mellinInv_mellin_eq 2 f hx mc hi (by unfold f; fun_prop)
  unfold mellinInv at inv
  simp only [eq] at inv
  simp only [Complex.ofReal_ofNat,smul_eq_mul,Complex.real_smul] at inv
  exact inv.symm

lemma separate_power {x : ℝ} (hx : 0 < x) (s : ℂ) (u v : ℝ) :
    (Real.exp (-v):ℂ) * (↑(x * Real.exp (-u)):ℂ)^(-s) =
      Complex.exp (s*(u:ℂ)-(v:ℂ)) * (x:ℂ)^(-s) := by
  rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hx.le (Real.exp_pos _).le,
    Complex.cpow_def_of_ne_zero (x:=↑(Real.exp (-u))) (by exact_mod_cast (Real.exp_pos _).ne'),
    ← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp,Complex.ofReal_exp,
    Complex.ofReal_neg,Complex.ofReal_neg,mul_left_comm,← Complex.exp_add]
  rw [show -(v:ℂ) + -(u:ℂ) * -s = s*(u:ℂ)-v by ring, mul_comm]

lemma gamma_weighted {x : ℝ} (hx : 0 < x) {d : ℕ} (hd : d ≠ 0) :
    let G := fun t : ℝ => (x:ℂ) ^ (-(2 + (t:ℂ)*Complex.I)) *
      Complex.Gamma (2+(t:ℂ)*Complex.I)^d
    Continuous G ∧ Integrable G := by
  intro G
  have cp : Continuous (fun t : ℝ => (x:ℂ) ^ (-(2 + (t:ℂ)*Complex.I))) := by
    have hne : (x:ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    simp only [Complex.cpow_def_of_ne_zero hne]
    fun_prop
  have cg := gamma_vertical_continuous
  refine ⟨cp.mul (cg.pow d), (gamma_line_integrable d hd).bdd_mul
      (c:=x^(-(2:ℝ))) cp.aestronglyMeasurable (ae_of_all _ ?_)⟩
  intro t
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]
  simp

lemma product_majorant (m : ℕ) :
    Integrable (fun u : Fin m → ℝ => Real.exp (2 * (∑ i, u i) - ∑ i, Real.exp (u i))) := by
  have h := gamma_log_product m 2 (by norm_num)
  have ev : Complex.Gamma 2 = 1 := by
    simpa only [Nat.cast_one,one_add_one_eq_two,Nat.factorial_one] using
      Complex.Gamma_nat_eq_factorial 1
  rw [ev,one_pow] at h
  have hi : Integrable (fun u : Fin m → ℝ => Complex.exp
      (2*(↑(∑ j, u j):ℂ) - ↑(∑ j, Real.exp (u j)))) := by
    by_contra hn
    rw [integral_undef hn] at h
    exact zero_ne_one h
  simpa only [Complex.norm_exp, Complex.sub_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.re_ofNat]
      using hi.norm

/-- Invert the first exponential and integrate each remaining variable.
The inner integral is a product of Gamma integrals in log coordinates. -/
lemma kernel_inversion (m : ℕ) {x : ℝ} (hx : 0 < x) :
    (↑(∫ u : Fin m → ℝ, Real.exp (-(x * Real.exp (-(∑ i, u i)) +
      ∑ i, Real.exp (u i)))) : ℂ) = ((1/(2*Real.pi):ℝ):ℂ) *
      ∫ t : ℝ, (x:ℂ) ^ (-(2+(t:ℂ)*Complex.I)) *
        Complex.Gamma (2+(t:ℂ)*Complex.I)^(m+1) := by
  let U := fun u : Fin m → ℝ => ∑ i, u i
  let V := fun u : Fin m → ℝ => ∑ i, Real.exp (u i)
  let s := fun t : ℝ => (2:ℂ)+(t:ℂ)*Complex.I
  let G := fun t : ℝ => (x:ℂ)^(-s t) * Complex.Gamma (s t)
  let P := fun (u : Fin m → ℝ) (t : ℝ) =>
    Complex.exp (s t*(U u:ℂ)-(V u:ℂ)) * G t
  have hp : Continuous G ∧ Integrable G := by
    simpa only [pow_one] using gamma_weighted hx one_ne_zero
  have ic : Continuous (Function.uncurry P) := by
    have hG : Continuous (fun z : (Fin m → ℝ) × ℝ => G z.2) :=
      hp.1.comp continuous_snd
    refine Continuous.mul ?_ hG
    unfold s U V
    fun_prop
  have hi : Integrable (Function.uncurry P) (volume.prod volume) := by
    refine ((product_majorant m).mul_prod hp.2.norm).mono' ic.aestronglyMeasurable
      (ae_of_all _ ?_)
    rintro ⟨u,t⟩
    simp [Function.uncurry,P,U,V,s,Complex.norm_exp,-Complex.ofReal_exp]
  rw [← integral_complex_ofReal]
  let c : ℂ := ↑(1/(2*Real.pi):ℝ)
  calc
    _ = ∫ u : Fin m → ℝ, c * ∫ t, P u t := by
      apply integral_congr_ae
      filter_upwards with u
      change (Real.exp (-(x * Real.exp (-(U u)) + V u)):ℂ) = _
      rw [neg_add_rev,Real.exp_add,Complex.ofReal_mul,
          model_inversion (mul_pos hx (Real.exp_pos (-(U u))))]
      change _ * (c * _) = _
      rw [mul_left_comm, ← integral_const_mul]
      congr 1
      apply integral_congr_ae
      filter_upwards with t
      dsimp only [P,G]
      rw [← mul_assoc,separate_power hx,mul_assoc]
    _ = c * ∫ t : ℝ, ∫ u : Fin m → ℝ, P u t := by
      rw [integral_const_mul,integral_integral_swap hi]
    _ = _ := by
      congr 1
      apply integral_congr_ae
      filter_upwards with t
      unfold P U V
      rw [integral_mul_const,gamma_log_product m (s t) (by unfold s; norm_num)]
      change Complex.Gamma (s t)^m * ((x:ℂ)^(-s t) * Complex.Gamma (s t)) =
        (x:ℂ)^(-s t) * Complex.Gamma (s t)^(m+1)
      ring

/-- Put the Dirichlet series inside the integral on the line through 2.
Absolute summability there controls all heights by the same series. -/
lemma series_inversion {f : ℕ → ℂ} (h0 : f 0 = 0) (hf : LSeriesSummable f (7/4))
    {d : ℕ} (hd : 2 ≤ d) {x : ℝ} (hx : 0 < x) :
    let W := fun y : ℝ => ∫ u : Fin (d-1) → ℝ,
      Real.exp (-(y * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))
    (∑' n : ℕ, f n * (W (n*x):ℂ)) = (1/(2*Real.pi)) •
      ∫ t : ℝ, (x:ℂ) ^ (-(2+(t:ℂ)*Complex.I)) *
        (Complex.Gamma (2+(t:ℂ)*Complex.I)^d * LSeries f (2+(t:ℂ)*Complex.I)) := by
  intro W
  let s := fun t : ℝ => (2:ℂ)+(t:ℂ)*Complex.I
  let G := fun t : ℝ => (x:ℂ)^(-s t) * Complex.Gamma (s t)^d
  let J := fun (n : ℕ) (t : ℝ) => G t * LSeries.term f (s t) n
  have gi : Continuous G ∧ Integrable G := gamma_weighted hx (by omega)
  have eq (n : ℕ) (t : ℝ) : ‖J n t‖ = ‖G t‖ * ‖LSeries.term f 2 n‖ := by
    unfold J
    rw [norm_mul,LSeries.norm_term_eq,LSeries.norm_term_eq]
    simp [s]
  have hi (n : ℕ) : Integrable (J n) := by
    have ct : Continuous (fun t => LSeries.term f (s t) n) := by
      by_cases hn : n = 0
      · simp [LSeries.term_def,hn]; exact continuous_const
      · have ne : (n:ℂ) ≠ 0 := by exact_mod_cast hn
        simp only [LSeries.term_of_ne_zero hn,div_eq_mul_inv,Complex.cpow_def_of_ne_zero ne,s]
        exact continuous_const.mul (Continuous.inv₀ (by fun_prop) (fun _ => Complex.exp_ne_zero _))
    exact (gi.2.norm.mul_const _).mono' (gi.1.mul ct).aestronglyMeasurable
      (ae_of_all _ (fun t => (eq n t).le))
  have ha : LSeriesSummable f 2 := LSeriesSummable.of_re_le_re (by norm_num) hf
  have hsum : Summable (fun n => ∫ t : ℝ, ‖J n t‖) := by
    simp only [eq,integral_mul_const]
    exact ha.norm.mul_left _
  let c : ℂ := ↑(1/(2*Real.pi):ℝ)
  have one (n : ℕ) : f n * (W (n*x):ℂ) = c * ∫ t : ℝ, J n t := by
    by_cases hn : n = 0
    · simp [hn,h0,J,LSeries.term_def]
    have hn' : 0 < (n:ℝ) := by positivity
    have hi' := kernel_inversion (d-1) (mul_pos hn' hx)
    rw [show d-1+1=d by omega] at hi'
    unfold W
    rw [hi']
    change _ * (c * _) = _
    rw [mul_left_comm,← integral_const_mul]
    congr 1
    apply integral_congr_ae
    filter_upwards with t
    dsimp only [J,G,s]
    rw [LSeries.term_of_ne_zero hn,Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg hn'.le hx.le,Complex.ofReal_natCast,
      div_eq_mul_inv, ← Complex.cpow_neg]
    ring
  rw [tsum_congr one,tsum_mul_left,integral_tsum_of_summable_integral_norm hi hsum,
    Complex.real_smul]
  congr 1
  apply integral_congr_ae
  filter_upwards with t
  unfold J
  rw [tsum_mul_left]
  exact mul_assoc _ _ _

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2.H2 := by
  intro h1 h2 K _ _ _ E _ hd
  let d := Module.finrank ℚ K
  let f : ℕ → ℂ := fun n => (E.LFunction n : ℂ)
  have h0 : f 0 = 0 := by simp [f]
  have hf : LSeriesSummable f (7/4) := h1 K E hd
  let G := fun s : ℂ => Complex.Gamma s ^ d * LSeries f s
  let F := fun t : ℝ => G (2 + (t:ℂ)*Complex.I)
  obtain ⟨hg,hi,B,hB,hbound⟩ := right_side hf d hd
  obtain ⟨A,ha,hc⟩ := h2 K E hd
  have he : 1 ≤ A * Real.exp 1 := one_le_mul_of_one_le_of_one_le ha
    (Real.one_le_exp (by norm_num))
  have approx := finite_band (G:=G) he hg (taylor_size ha hc)
  let W := fun y : ℝ => ∫ u : Fin (d-1) → ℝ,
    Real.exp (-(y * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))
  let θ := fun x : ℝ => ∑' n : ℕ, f n * (W (n*x):ℂ)
  have hm := small_inverse (θ:=θ) (F:=F) (C:=32*(A * Real.exp 1)) hB
    (by linarith) (fun _ hx => series_inversion h0 hf hd hx) hi hbound approx
  have hap : 0 < A := by linarith
  refine ⟨0, Fin.elim0, Fin.elim0, 1/8, 1/(2*(32*(A * Real.exp 1))*Real.pi), fun i => Fin.elim0 i,
    by norm_num, by positivity, ?_⟩
  simpa only [Finset.univ_eq_empty,Finset.sum_empty,sub_zero] using hm

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H2_R3

