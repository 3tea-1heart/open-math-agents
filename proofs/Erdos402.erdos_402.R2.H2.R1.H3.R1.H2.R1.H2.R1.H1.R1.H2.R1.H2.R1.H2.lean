import OMAReductions.R_Erdos402_erdos_402_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1

-- Step Erdos402.erdos_402.R2.H2.R1.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2: hypothesis H2 of reduction Erdos402.erdos_402.R2.H2.R1.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1
-- Credit: @chrisneeley
-- Credit: @MonMothma1ABY
-- H2 := ∃ f : ℝ → ℝ, Continuous f ∧     (∀ s : ℝ, HasSum (fun n : ℕ => ((529:ℝ)^n/(n.factorial:ℝ)^2) * s^n) (f s)) ∧     ∀ y r : ℂ, r^2 = 2116 + y^2 → r ≠ 0 →       (∫ t in (0:ℝ)..1, ((23 / sinh 46 * f (1-t^2) : ℝ):ℂ) *         (Complex.exp (y*t) + Complex.exp (-(y*t)))) =           ((46 / sinh 46 : ℝ):ℂ) * Complex.sinh r / r

-- Logan transform, cf. Büthe, arXiv:1410.7015, (2.2), with c = 46.
-- Expand I₀ and cosh together. Integrating each homogeneous part gives
-- the odd exponential series divided by its argument, for complex y.
namespace KernelLogan
open Real Finset MeasureTheory
open scoped Classical
noncomputable section

-- Integration by parts without endpoint singularities.
lemma moment_step (n m : ℕ) :
    (2 * ((n:ℝ) + m) + 3) * (∫ t in (0:ℝ)..1, (1 - t^2)^(n+1) * t^(2*m)) =
    (2 * ((n:ℝ) + 1)) * (∫ t in (0:ℝ)..1, (1 - t^2)^n * t^(2*m)) := by
  let F := fun t : ℝ => t^(2*m+1) * (1-t^2)^(n+1)
  let A := fun t : ℝ => (2 * ((n:ℝ) + m) + 3) * ((1 - t^2)^(n+1) * t^(2*m))
  let B := fun t : ℝ => (2 * ((n:ℝ) + 1)) * ((1 - t^2)^n * t^(2*m))
  have hd (t : ℝ) : HasDerivAt F (A t - B t) t := by
    have h := ((hasDerivAt_id' t).pow (2*m+1)).mul
      (((hasDerivAt_const t (1:ℝ)).sub ((hasDerivAt_id' t).pow 2)).pow (n+1))
    convert h using 1 <;> try rfl
    dsimp [A,B]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat,
      pow_succ]
    ring
  have ha : IntervalIntegrable A volume 0 1 := (show Continuous A by unfold A; fun_prop).intervalIntegrable _ _
  have hb : IntervalIntegrable B volume 0 1 := (show Continuous B by unfold B; fun_prop).intervalIntegrable _ _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := F) (f' := fun t => A t - B t) (fun t _ => hd t) (ha.sub hb)
  rw [intervalIntegral.integral_sub ha hb] at h
  have hf : F 1 - F 0 = 0 := by simp [F]
  rw [hf] at h
  unfold A B at h
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h
  exact sub_eq_zero.mp h

lemma moment (n m : ℕ) :
    (∫ t in (0:ℝ)..1, (1 - t^2)^n * t^(2*m)) =
    (4:ℝ)^n * n.factorial * (n+m).factorial * (2*m).factorial /
      (m.factorial * ((2*(n+m)+1).factorial:ℝ)) := by
  induction n with
  | zero =>
    simp only [pow_zero, one_mul, Nat.zero_add, Nat.factorial_zero, Nat.cast_one, integral_pow,
      one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero, Nat.factorial_succ]
    push_cast
    field_simp
  | succ n ih =>
    have h := moment_step n m
    rw [ih] at h
    apply mul_left_cancel₀ (show (2 * ((n:ℝ) + m) + 3) ≠ 0 by positivity)
    rw [h, show n.succ + m = n + m + 1 by omega,
      show 2 * (n + m + 1) + 1 = (2 * (n + m) + 1) + 1 + 1 by omega,
      pow_succ, Nat.factorial_succ n, Nat.factorial_succ (n+m),
      Nat.factorial_succ (2*(n+m)+1+1), Nat.factorial_succ (2*(n+m)+1)]
    push_cast
    field_simp
    ring

def coeff (n : ℕ) (s : ℝ) : ℝ := 529^n / (n.factorial:ℝ)^2 * s^n

lemma coeff_le {s R : ℝ} (h : |s| ≤ R) (n : ℕ) :
    ‖coeff n s‖ ≤ (529 * R)^n / n.factorial := by
  have hf : (1:ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_pos n
  rw [coeff, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (529:ℝ)^n / (n.factorial:ℝ)^2),
    abs_pow, mul_pow, div_mul_eq_mul_div]
  have hR : 0 ≤ R := (abs_nonneg s).trans h
  exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) h n)
    (by positivity)) (by positivity) (by nlinarith)

lemma coeff_sum (s : ℝ) : Summable fun n => coeff n s :=
  (Real.summable_pow_div_factorial (529 * |s|)).of_norm_bounded (coeff_le le_rfl)

lemma profile_continuous : Continuous (fun s => ∑' n, coeff n s) := by
  rw [continuous_iff_continuousAt]
  intro s
  let R := |s| + 1
  have h : ContinuousOn (fun x => ∑' n, coeff n x) {x : ℝ | |x| < R} := by
    apply continuousOn_tsum (f := coeff) (fun n => (show Continuous (coeff n) by unfold coeff; fun_prop).continuousOn)
      (Real.summable_pow_div_factorial (529 * R))
    exact fun n x hx => coeff_le (le_of_lt hx) n
  exact h.continuousAt ((isOpen_lt continuous_abs continuous_const).mem_nhds
    (show |s| < R by unfold R; linarith))

def term (y : ℂ) (n m : ℕ) (t : ℝ) : ℂ :=
  (coeff n (1-t^2) : ℂ) * ((y*t)^(2*m) / (2*m).factorial)

def diag (y : ℂ) (k : ℕ) (t : ℝ) : ℂ :=
  ∑ n ∈ range (k+1), term y n (k-n) t

lemma diag_sum (y : ℂ) (t : ℝ) :
    (∑' k, diag y k t) =
      ((∑' n, coeff n (1-t^2) : ℝ):ℂ) * Complex.cosh (y*t) := by
  have ha := Complex.hasSum_ofReal.mpr (coeff_sum (1-t^2)).hasSum
  have hb := Complex.hasSum_cosh (y*t)
  rw [← ha.tsum_eq, ← hb.tsum_eq,
    tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm ha.summable.norm hb.summable.norm]
  rfl

lemma term_cont (y : ℂ) (n m : ℕ) : Continuous (term y n m) := by
  unfold term coeff
  fun_prop

lemma term_bound (y : ℂ) (n m : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ‖term y n m t‖ ≤ (529^n / (n.factorial:ℝ)) * (‖y‖^(2*m) / (2*m).factorial) := by
  have ht' := abs_of_nonneg ht.1
  have hs : |1-t^2| ≤ 1 := by
    have h0 := ht.1
    have h1 := ht.2
    rw [abs_le]
    constructor <;> nlinarith
  have h0 := ht.1
  rw [term, norm_mul, Complex.norm_real, norm_div, norm_pow, norm_mul,
    Complex.norm_real, Real.norm_eq_abs t, ht', Complex.norm_natCast]
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · simpa only [mul_one] using coeff_le hs n
  · exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_right (norm_nonneg _) ht.2) _)
      (by positivity)

-- A summable bound independent of t justifies the integrated Cauchy product.
lemma integrated_sum (y : ℂ) :
    HasSum (fun k => ∫ t in (0:ℝ)..1, diag y k t)
      (∫ t in (0:ℝ)..1, ((∑' n, coeff n (1-t^2) : ℝ):ℂ) * Complex.cosh (y*t)) := by
  have hc (k : ℕ) : Continuous (diag y k) := by
    unfold diag
    exact continuous_finsetSum _ fun n _ => term_cont y n (k-n)
  let u (n : ℕ) := (529:ℝ)^n / n.factorial
  let v (m : ℕ) := ‖y‖^(2*m) / (2*m).factorial
  let w (k : ℕ) := ∑ n ∈ range (k+1), u n * v (k-n)
  have hu : Summable u := Real.summable_pow_div_factorial _
  have hv : Summable v := (Real.hasSum_cosh ‖y‖).summable
  have hw : Summable w := summable_sum_mul_range_of_summable_mul
    (hu.mul_of_nonneg hv (fun n => by unfold u; positivity) (fun m => by unfold v; positivity))
  have hb (k : ℕ) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : ‖diag y k t‖ ≤ w k :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => term_bound y n (k-n) ht)
  have hm : Summable fun k => ∫ t in Set.Ioc (0:ℝ) 1, ‖diag y k t‖ := by
    refine hw.of_nonneg_of_le (fun k => integral_nonneg (fun _ => norm_nonneg _)) ?_
    intro k
    rw [← intervalIntegral.integral_of_le zero_le_one]
    have h := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
      ((hc k).norm.intervalIntegrable (0:ℝ) 1) (intervalIntegrable_const (c := w k)) (hb k)
    simpa only [intervalIntegral.integral_const, sub_zero, one_smul] using h
  simp_rw [← diag_sum y, intervalIntegral.integral_of_le zero_le_one]
  exact hasSum_integral_of_summable_integral_norm (F := diag y)
    (fun k => (hc k).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self) hm

-- The moment cancels the even factorial from cosh and one copy of n!.
-- On each diagonal the remaining constants are binomial coefficients.
lemma term_integral (y : ℂ) (n m : ℕ) :
    (∫ t in (0:ℝ)..1, term y n m t) =
      (2116:ℂ)^n * (y^2)^m * (n+m).choose n / (2*(n+m)+1).factorial := by
  let c : ℂ := (529^n / (n.factorial:ℂ)^2) * (y^(2*m) / (2*m).factorial)
  have h (t : ℝ) : term y n m t = c * (((1 - t^2)^n * t^(2*m) : ℝ):ℂ) := by
    unfold term coeff c
    push_cast
    rw [mul_pow]
    ring
  simp_rw [h]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal, moment]
  have hc : ((n+m).choose n:ℂ) * n.factorial * m.factorial = (n+m).factorial := by
    exact_mod_cast (show (n+m).choose n * n.factorial * m.factorial = (n+m).factorial by
      simpa only [Nat.add_sub_cancel_left] using
        Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right n m))
  unfold c
  push_cast
  rw [← hc, pow_mul y 2 m, show (2116:ℂ) = 529 * 4 by norm_num, mul_pow]
  have hf (k : ℕ) : (k.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  field_simp [hf]

lemma diag_integral (y : ℂ) (k : ℕ) :
    (∫ t in (0:ℝ)..1, diag y k t) = (2116 + y^2)^k / (2*k+1).factorial := by
  unfold diag
  rw [intervalIntegral.integral_finsetSum (f := fun n => term y n (k-n))
      (fun n _ => (term_cont y n (k-n)).intervalIntegrable _ _), add_pow, Finset.sum_div]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [term_integral, Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hn))]

lemma transform (y r : ℂ) (hr : r^2 = 2116 + y^2) (hr0 : r ≠ 0) :
    (∫ t in (0:ℝ)..1, ((∑' n, coeff n (1-t^2) : ℝ):ℂ) * Complex.cosh (y*t)) =
      Complex.sinh r / r := by
  apply (integrated_sum y).unique
  refine ((Complex.hasSum_sinh r).div_const r).congr_fun ?_
  intro k
  rw [diag_integral, ← hr, ← pow_mul, pow_succ, mul_div_right_comm, mul_div_cancel_right₀ _ hr0]

lemma result : ∃ f : ℝ → ℝ, Continuous f ∧
    (∀ s : ℝ, HasSum (fun n : ℕ => ((529:ℝ)^n/(n.factorial:ℝ)^2) * s^n) (f s)) ∧
    ∀ y r : ℂ, r^2 = 2116 + y^2 → r ≠ 0 →
      (∫ t in (0:ℝ)..1, ((23 / sinh 46 * f (1-t^2) : ℝ):ℂ) *
        (Complex.exp (y*t) + Complex.exp (-(y*t)))) =
          ((46 / sinh 46 : ℝ):ℂ) * Complex.sinh r / r := by
  refine ⟨fun s => ∑' n, coeff n s, profile_continuous, fun s => (coeff_sum s).hasSum, ?_⟩
  intro y r hr hr0
  have ha (t : ℝ) (v : ℝ) :
      ((23 / sinh 46 * v : ℝ):ℂ) * (Complex.exp (y*t) + Complex.exp (-(y*t))) =
        ((46 / sinh 46 : ℝ):ℂ) * ((v:ℂ) * Complex.cosh (y*t)) := by
    unfold Complex.cosh
    rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_div]
    norm_num only [Complex.ofReal_ofNat]
    ring
  simp_rw [ha]
  rw [intervalIntegral.integral_const_mul, transform y r hr hr0, mul_div_assoc]
end
end KernelLogan

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  exact KernelLogan.result

