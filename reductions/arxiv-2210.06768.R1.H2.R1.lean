import OMAReductions.R_arxiv_2210_06768_R1
import Mathlib

-- Reduction arxiv-2210.06768.R1.H2.R1 of step arxiv-2210.06768.R1.H2
-- Credit: @kumagi

/-!
# A finite exclusion and an ordered-pair criterion for Euler–Gompertz

See Murabayashi and Yoshida, arXiv:2210.06768, section 7, especially
Theorem 7.4 and Conjecture 7.5. Here the arithmetic condition has no real
parameter, and asks only for individual pairs, with no nesting requirement.

Write x for the shifted integral. With r(t) = -log(t)/(1-log(t)), the moments
J(n) of r give D(n) = J(n) - J(n+1). Integration of the derivative of
t r(t)^(n+1) supplies the recurrence, including the singular endpoint by
squeezing. H1 is proved below. Independently of H2, no_small_denominator
excludes every positive denominator through 10^50.

In H2 write F(n) = n!, u(n) = {P(n)/F(n)}, v(n) = {Q(n)/F(n)}.
The normalized coordinates A/F, C/F are u, u-v. For each large B ask for
one pair n < m in the tail where both coordinates drop by amounts in
[0, 1/(2B)). Their convex combination u-xv does too. Adding D, which is
strictly decreasing, gives a strictly positive drop smaller than 1/B.
This drop is an integer linear form in x. The existence of such ordered
pairs remains open.
-/

open MeasureTheory Set Filter Topology

namespace OMA.R_arxiv_2210_06768_R1_H2_R1

def H1 : Prop :=
  ∃ D : ℕ → ℝ, D 0 = (∫ x in Ioo (0 : ℝ) 1, 1 / (1 - Real.log x)) ∧
    D 1 = 2 * D 0 - 1 ∧
    (∀ n : ℕ, (n + 2 : ℝ) * D (n + 2) =
      (2 * n + 4 : ℝ) * D (n + 1) - (n + 1 : ℝ) * D n) ∧
    ∀ n : ℕ, 0 < D n ∧ D (n+1) < D n ∧ (n + 1 : ℝ) * D n ≤ 1

def H2 : Prop :=
  ∃ P Q : ℕ → ℤ, P 0 = 0 ∧ P 1 = 1 ∧ Q 0 = 1 ∧ Q 1 = 2 ∧
    (∀ n : ℕ, P (n+2) = (2*n+4 : ℤ)*P (n+1) - (n+1 : ℤ)^2*P n) ∧
    (∀ n : ℕ, Q (n+2) = (2*n+4 : ℤ)*Q (n+1) - (n+1 : ℤ)^2*Q n) ∧
    ∀ B : ℕ, 10^50 < B → ∃ n m : ℕ, 2*B ≤ n ∧ n < m ∧
      let F := fun i : ℕ => (i.factorial : ℤ)
      let A := fun i => P i % F i
      let C := fun i => A i - Q i % F i
      let close := fun S : ℕ → ℤ =>
        let d := S n * F m - S m * F n
        0 ≤ d ∧ 2 * (B : ℤ) * d < F n * F m
      close A ∧ close C

/-- Integrate a bounded derivative on the unit interval to get a moment recurrence. -/
theorem moments (r : ℝ → ℝ) (hr : r = fun x => -Real.log x / (1 - Real.log x))
    (J : ℕ → ℝ) (hJ : J = fun n => ∫ x in Ioo (0 : ℝ) 1, r x ^ n) :
    J 0 = 1 ∧ J 0 - J 1 = (∫ x in Ioo (0 : ℝ) 1, 1 / (1 - Real.log x)) ∧
    (∀ n, 0 < J n ∧ J (n+1) < J n) ∧
    ∀ n : ℕ, J (n+1) = (n + 1 : ℝ) *
      ((J n - J (n+1)) - (J (n+1) - J (n+2))) := by
  have hr0 (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : 0 < r x ∧ r x < 1 := by
    have h := Real.log_neg hx.1 hx.2
    rw [hr]
    dsimp
    exact ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩
  have hi (n : ℕ) : IntegrableOn (fun x => r x ^ n) (Ioo (0 : ℝ) 1) := by
    have hc : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioo (0 : ℝ) 1) :=
      integrableOn_const (by simp)
    apply hc.mono' (by rw [hr]; apply Measurable.aestronglyMeasurable; fun_prop)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    obtain ⟨h,k⟩ := hr0 x hx
    simpa [Real.norm_eq_abs, abs_of_pos h] using pow_le_one₀ h.le k.le (n := n)
  have pos (g : ℝ → ℝ) (hg : IntegrableOn g (Ioo (0 : ℝ) 1))
      (hp : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < g x) :
      0 < ∫ x in Ioo (0 : ℝ) 1, g x := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae _ hg]
    · have he : Function.support g ∩ Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 :=
        inter_eq_right.mpr (fun x hx => (hp x hx).ne')
      rw [he]
      simp
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx using (hp x hx).le
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [hJ, Real.volume_real_Ioo]
  · rw [hJ]
    dsimp only
    rw [← integral_sub (hi 0) (hi 1)]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro x hx
    have h := Real.log_neg hx.1 hx.2
    have h1 : 1 - Real.log x ≠ 0 := by linarith
    simp only [hr, pow_zero, pow_one]
    field_simp
    ring
  · intro n
    rw [hJ]
    dsimp only
    refine ⟨pos _ (hi n) (fun x hx => pow_pos (hr0 x hx).1 n), ?_⟩
    rw [← sub_pos, ← integral_sub (hi n) (hi (n+1))]
    apply pos _ ((hi n).sub (hi (n+1)))
    intro x hx
    obtain ⟨h,k⟩ := hr0 x hx
    dsimp
    rw [pow_succ]
    exact sub_pos.mpr (mul_lt_of_lt_one_right (pow_pos h n) k)
  intro n
  let f := fun x : ℝ => x * r x ^ (n+1)
  let g := fun x : ℝ => r x ^ (n+1) - (n+1 : ℝ) *
    ((r x ^ n - r x ^ (n+1)) - (r x ^ (n+1) - r x ^ (n+2)))
  have hc : ContinuousOn f (Icc (0 : ℝ) 1) := by
    intro x hx
    rcases hx.1.eq_or_lt with e | e
    · subst x
      rw [ContinuousWithinAt, show f 0 = 0 by simp [f]]
      apply squeeze_zero' (g := id) _ _ (continuousWithinAt_id (x := (0 : ℝ)))
      · filter_upwards [self_mem_nhdsWithin] with y hy
        have h := Real.log_nonpos hy.1 hy.2
        unfold f
        rw [hr]
        dsimp only
        exact mul_nonneg hy.1 (pow_nonneg (div_nonneg (by linarith) (by linarith)) _)
      · filter_upwards [self_mem_nhdsWithin] with y hy
        have h := Real.log_nonpos hy.1 hy.2
        unfold f
        rw [hr]
        dsimp only
        exact mul_le_of_le_one_right hy.1 (pow_le_one₀ (div_nonneg (by linarith)
          (by linarith)) ((div_le_one (by linarith)).2 (by linarith)))
    · have hx0 := e.ne'
      have h1 : 1 - Real.log x ≠ 0 := by linarith [Real.log_nonpos e.le hx.2]
      apply ContinuousAt.continuousWithinAt
      unfold f
      rw [hr]
      fun_prop
  have hd (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : HasDerivAt f (g x) x := by
    have hx0 := hx.1.ne'
    have h1 : 1 - Real.log x ≠ 0 := by linarith [Real.log_neg hx.1 hx.2]
    have hlog := Real.hasDerivAt_log hx0
    have h := (hasDerivAt_id' x).mul ((hlog.neg.div (hlog.const_sub 1) h1).pow (n+1))
    unfold f g
    rw [hr]
    refine h.congr_deriv ?_
    simp only [Pi.div_apply, Pi.neg_apply, Pi.pow_apply, Nat.add_sub_cancel, Nat.cast_add,
      Nat.cast_one, pow_succ]
    field_simp
    ring
  have h1 : IntegrableOn (fun x => r x ^ n - r x ^ (n+1)) (Ioo (0 : ℝ) 1) :=
    (hi n).sub (hi (n+1))
  have h2 : IntegrableOn (fun x => r x ^ (n+1) - r x ^ (n+2)) (Ioo (0 : ℝ) 1) :=
    (hi (n+1)).sub (hi (n+2))
  have h3 := (h1.sub h2).const_mul (n+1 : ℝ)
  dsimp only [Pi.sub_apply] at h3
  have ig : IntervalIntegrable g volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr ((hi (n+1)).sub h3)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hc hd ig
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at he
  have hf : f 1 - f 0 = 0 := by simp [f, hr]
  rw [hf] at he
  unfold g at he
  rw [integral_sub (hi (n+1)) h3, integral_const_mul, integral_sub h1 h2,
    integral_sub (hi n) (hi (n+1)), integral_sub (hi (n+1)) (hi (n+2))] at he
  rw [hJ]
  exact sub_eq_zero.mp he

theorem H1_holds : H1 := by
  let r := fun x => -Real.log x / (1 - Real.log x)
  let J := fun n : ℕ => ∫ x in Ioo (0 : ℝ) 1, r x ^ n
  obtain ⟨h0, hd, hp, hj⟩ := moments r rfl J rfl
  let D := fun n => J n - J (n+1)
  have dec (n : ℕ) : D (n+1) < D n := by
    exact sub_pos.mp (pos_of_mul_pos_right ((hj n) ▸ (hp (n+1)).1 :
      0 < (n + 1 : ℝ) * (D n - D (n+1))) (by positivity))
  refine ⟨D, hd, ?_, ?_, ?_⟩
  · dsimp [D]
    have hh := hj 0
    norm_num at hh
    linarith
  · intro n
    have hh := hj (n+1)
    push_cast at hh
    dsimp only [D]
    linarith [hj n]
  · intro n
    refine ⟨sub_pos.mpr (hp n).2, dec n, ?_⟩
    have bound (k : ℕ) : (k+1 : ℝ) * D k ≤ 1 - J (k+1) := by
      induction k with
      | zero => simp [D, h0]
      | succ k ih =>
        have mono := mul_le_mul_of_nonneg_left (dec k).le (show (0:ℝ) ≤ k+1 by positivity)
        push_cast
        unfold D at *
        linarith
    linarith [(hp (n+1)).1, bound n]
/-- An integer linear form gives a uniform exclusion interval for denominators. -/
theorem exclude (x : ℝ) (p q : ℤ) (B : ℕ)
    (hl : 0 < x*q - p) (hu : (B : ℝ) * (x*q-p) < 1)
    (a : ℤ) (b : ℕ) (hb : 0 < b) (he : (b : ℝ) * x = a) : B < b := by
  by_contra! le
  have hpos : (0 : ℝ) < b := by exact_mod_cast hb
  have eq : (b : ℝ) * (x*q-p) = ((a*q - (b : ℤ)*p : ℤ) : ℝ) := by
    push_cast
    rw [← he]
    ring
  have lo : 0 < a*q - (b : ℤ)*p := by
    have h := mul_pos hpos hl
    rw [eq] at h
    exact_mod_cast h
  have hi : (b : ℝ) * (x*q-p) < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast le) hl.le) hu
  rw [eq] at hi
  have h : a*q - (b : ℤ)*p < 1 := by exact_mod_cast hi
  omega

/- Check both endpoints of a rational interval by iterating a pair of integers.
The components at the true value are n! D(n) and (n+1)! (D(n)-D(n+1)).
Moving the initial input up increases the first and decreases the second. -/
set_option maxRecDepth 16000 in
set_option maxHeartbeats 800000 in
theorem denominator_bound (D : ℕ → ℝ) (h1 : D 1 = 2 * D 0 - 1)
    (hr : ∀ n : ℕ, (n + 2 : ℝ) * D (n + 2) =
      (2 * n + 4 : ℝ) * D (n + 1) - (n + 1 : ℝ) * D n)
    (hd : ∀ n : ℕ, 0 < D n ∧ D (n+1) < D n ∧ (n + 1 : ℝ) * D n ≤ 1)
    (a : ℤ) (b : ℕ) (hb : 0 < b) (he : (b : ℝ) * D 0 = a) : 10^50 < b := by
  let T := fun (a b : ℤ) (n : ℕ) =>
    Nat.rec (motive := fun _ => ℤ × ℤ) (a, b-a)
      (fun k t => ((k+1 : ℤ) * t.1 - t.2, (k+2 : ℤ) * t.2 - (k+1 : ℤ) * t.1)) n
  let p : ℤ := 63658001696495861963855848016642160919435769072645
  let q : ℤ := 106746513388611286218930370017593490504733501254304
  let B : ℤ := 10^50
  have lo : (T p q 3500).1 < 0 := by decide +kernel
  have hi : (T (B*p+1) (B*q) 3500).2 < 0 := by decide +kernel
  let U (n : ℕ) : ℝ := n.factorial * D n
  let V (n : ℕ) : ℝ := (n+1).factorial * (D n - D (n+1))
  have hU (n : ℕ) : U (n+1) = (n+1 : ℝ) * U n - V n := by
    simp only [U, V, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    ring
  have hV (n : ℕ) : V (n+1) = (n+2 : ℝ) * V n - (n+1 : ℝ) * U n := by
    simp only [U, V, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    linear_combination -((n+1 : ℝ) * n.factorial) * hr n
  have step (i j : ℤ) (n : ℕ) :
      ((T i j (n+1)).1 : ℝ) = (n+1 : ℝ) * (T i j n).1 - (T i j n).2 ∧
      ((T i j (n+1)).2 : ℝ) = (n+2 : ℝ) * (T i j n).2 - (n+1 : ℝ) * (T i j n).1 := by
    change (((((n+1 : ℤ) * (T i j n).1 - (T i j n).2 : ℤ)) : ℝ) = _) ∧
      ((((n+2 : ℤ) * (T i j n).2 - (n+1 : ℤ) * (T i j n).1 : ℤ) : ℝ) = _)
    push_cast
    exact ⟨rfl, rfl⟩
  have cmp (i j : ℤ) (s : ℝ) (hs : 0 ≤ s * (i - j * D 0)) (n : ℕ) :
      0 ≤ s * ((T i j n).1 - (j : ℝ) * U n) ∧
      0 ≤ s * ((j : ℝ) * V n - (T i j n).2) := by
    induction n with
    | zero =>
      change 0 ≤ s * ((i : ℝ) - (j : ℝ) * U 0) ∧ 0 ≤ s * ((j : ℝ) * V 0 - ((j-i : ℤ) : ℝ))
      simp only [U, V, Nat.factorial_zero, zero_add, Nat.factorial_one, Nat.cast_one, one_mul,
        Int.cast_sub, h1]
      exact ⟨hs, by linarith⟩
    | succ k ih =>
      rw [(step i j k).1, (step i j k).2, hU, hV]
      have h := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) ih.1
      have l := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) ih.2
      constructor <;> linarith only [h,l,ih.1,ih.2]
  have pu (n : ℕ) : 0 < U n := mul_pos (by positivity) (hd n).1
  have pv (n : ℕ) : 0 < V n := mul_pos (by positivity) (sub_pos.mpr (hd n).2.1)
  have hq : (0 : ℝ) < q := by norm_num [q]
  have hB : (0 : ℝ) < B := by norm_num [B]
  apply exclude (D 0) p q (10^50) _ _ a b hb he
  · by_contra! hh
    have h := (cmp p q 1 (by linarith) 3500).1
    have l : ((T p q 3500).1 : ℝ) < 0 := by exact_mod_cast lo
    linarith only [h, l, mul_pos hq (pu 3500)]
  · push_cast
    by_contra! hh
    change 1 ≤ (B : ℝ) * (D 0 * q - p) at hh
    have h := (cmp (B*p+1) (B*q) (-1) (by push_cast; linarith) 3500).2
    have l : ((T (B*p+1) (B*q) 3500).2 : ℝ) < 0 := by exact_mod_cast hi
    have j : (0 : ℝ) < ((B*q : ℤ) : ℝ) := by push_cast; exact mul_pos hB hq
    linarith only [h, l, mul_pos j (pv 3500)]

/-- Identify the two integer recurrences as coefficients of the exact error. -/
theorem scaled (D : ℕ → ℝ) (h1 : D 1 = 2 * D 0 - 1)
    (hr : ∀ n : ℕ, (n + 2 : ℝ) * D (n + 2) =
      (2 * n + 4 : ℝ) * D (n + 1) - (n + 1 : ℝ) * D n)
    (P Q : ℕ → ℤ) (p0 : P 0 = 0) (p1 : P 1 = 1) (q0 : Q 0 = 1) (q1 : Q 1 = 2)
    (hp : ∀ n : ℕ, P (n+2) = (2*n+4 : ℤ)*P (n+1) - (n+1 : ℤ)^2*P n)
    (hq : ∀ n : ℕ, Q (n+2) = (2*n+4 : ℤ)*Q (n+1) - (n+1 : ℤ)^2*Q n)
    (n : ℕ) : (n.factorial : ℝ) * D n = D 0 * Q n - P n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [p0, q0]
  | one => simp [p1, q1, h1, mul_comm]
  | more k ih ik =>
    rw [hp, hq, Nat.factorial_succ]
    push_cast
    rw [Nat.factorial_succ] at ik ⊢
    push_cast at ik ⊢
    linear_combination ((k+1 : ℝ) * k.factorial) * hr k + (2*k+4 : ℝ) * ik -
      (k+1 : ℝ)^2 * ih

/-- Unconditional bound for the shifted integral. -/
theorem no_small_denominator (a : ℤ) (b : ℕ) (hb : 0 < b)
    (he : (b : ℝ) * (∫ x in Ioo (0 : ℝ) 1, 1 / (1 - Real.log x)) = a) :
    10^50 < b := by
  obtain ⟨D, h0, h1, hr, hd⟩ := H1_holds
  rw [← h0] at he
  exact denominator_bound D h1 hr hd a b hb he

/-- One close pair of ordered residues rules out a given denominator. -/
theorem pair_test (D : ℕ → ℝ)
    (hd : ∀ n : ℕ, 0 < D n ∧ D (n+1) < D n ∧ (n + 1 : ℝ) * D n ≤ 1)
    (P Q : ℕ → ℤ) (h : ∀ n : ℕ, (n.factorial : ℝ) * D n = D 0 * Q n - P n)
    (a : ℤ) (b : ℕ) (hb : 0 < b) (he : (b : ℝ) * D 0 = a)
    (n m : ℕ) (hn : 2*b ≤ n) (hm : n < m)
    (hp :
      let F := fun i : ℕ => (i.factorial : ℤ)
      let A := fun i => P i % F i
      let C := fun i => A i - Q i % F i
      let close := fun S : ℕ → ℤ =>
        let d := S n * F m - S m * F n
        0 ≤ d ∧ 2 * (b : ℤ) * d < F n * F m
      close A ∧ close C) : False := by
  let F := fun i : ℕ => (i.factorial : ℤ)
  let A := fun i => P i % F i
  let C := fun i => A i - Q i % F i
  let Z := fun (S : ℕ → ℤ) i => (S i : ℝ) / (F i : ℝ)
  have hf (i : ℕ) : 0 < (F i : ℝ) := by simp [F, Nat.factorial_pos]
  have close (S : ℕ → ℤ) (hs :
      let d := S n * F m - S m * F n
      0 ≤ d ∧ 2 * (b : ℤ) * d < F n * F m) :
      0 ≤ Z S n - Z S m ∧ 2 * (b : ℝ) * (Z S n - Z S m) < 1 := by
    have h0 : (0 : ℝ) ≤ (S n : ℝ) * F m - S m * (F n : ℝ) := by exact_mod_cast hs.1
    have h1 : 2 * (b : ℝ) * ((S n : ℝ) * F m - S m * (F n : ℝ)) < (F n : ℝ) * F m :=
      by exact_mod_cast hs.2
    have hf1 := hf n
    have hf2 := hf m
    dsimp only [Z]
    constructor
    · exact sub_nonneg.mpr ((div_le_div_iff₀ hf2 hf1).mpr (sub_nonneg.mp h0))
    · rw [div_sub_div _ _ hf1.ne' hf2.ne', ← mul_div_assoc, div_lt_one (mul_pos hf1 hf2)]
      rw [mul_comm (F n : ℝ) (S m : ℝ)]
      exact h1
  have ha := close A hp.1
  have hc := close C hp.2
  have hh := (hd 0).2.2
  norm_num at hh
  have h0 := (hd 0).1
  let E := fun i => (1 - D 0) * Z A i + D 0 * Z C i
  have lo : 0 ≤ E n - E m := by
    unfold E
    linarith only [mul_nonneg (sub_nonneg.mpr hh) ha.1, mul_nonneg h0.le hc.1]
  have up : 2 * (b : ℝ) * (E n - E m) < 1 := by
    unfold E
    linarith only [mul_le_mul_of_nonneg_left ha.2.le (sub_nonneg.mpr hh),
      mul_lt_mul_of_pos_left hc.2 h0]
  let L := fun (R : ℕ → ℤ) i => R i / F i
  have f (i : ℕ) : D 0 * L Q i - L P i = D i + E i := by
    have de (R : ℕ → ℤ) : (R i % F i : ℤ) + F i * L R i = R i :=
      Int.emod_add_mul_ediv _ _
    have cast (R : ℕ → ℤ) :
        ((R i % F i : ℤ) : ℝ) + (F i : ℝ) * L R i = R i := by exact_mod_cast de R
    have hi : (F i : ℝ) * D i = D 0 * Q i - P i := by simpa [F] using h i
    have hfi := hf i
    unfold E Z A C
    push_cast only [Int.cast_sub]
    field_simp
    linarith only [hi, cast P, congrArg (fun x : ℝ => D 0 * x) (cast Q)]
  have dec : StrictAnti D := strictAnti_nat_of_succ_lt (fun k => (hd k).2.1)
  have hu : 2 * (b : ℝ) * D n ≤ 1 := by
    apply le_trans _ (hd n).2.2
    apply mul_le_mul_of_nonneg_right _ (hd n).1.le
    exact_mod_cast (show 2*b ≤ n+1 by omega)
  have e : D 0 * ((L Q n - L Q m : ℤ) : ℝ) - ((L P n - L P m : ℤ) : ℝ) =
      D n - D m + (E n - E m) := by
    push_cast
    linarith only [f n, f m]
  have hlt := exclude (D 0) (L P n - L P m) (L Q n - L Q m) b
    (by rw [e]; exact add_pos_of_pos_of_nonneg (sub_pos.mpr (dec hm)) lo)
    (by rw [e]; linarith only [hu, up, mul_pos (show (0:ℝ) < b by positivity) (hd m).1])
    a b hb he
  exact (lt_irrefl b hlt)

theorem main : H1 → H2 → OMA.R_arxiv_2210_06768_R1.H2 := by
  unfold OMA.R_arxiv_2210_06768_R1.H2
  rintro ⟨D, h0, h1, hr, hd⟩ ⟨P, Q, p0, p1, q0, q1, hp, hq, hits⟩
  rw [← h0]
  rintro ⟨r, eq⟩
  have he : (r.den : ℝ) * D 0 = r.num := by
    rw [← eq]
    have h : (r.num : ℝ) / r.den = (r : ℝ) := by exact_mod_cast r.num_div_den
    rw [mul_comm]
    exact ((div_eq_iff (by positivity)).mp h).symm
  have hb := denominator_bound D h1 hr hd r.num r.den r.den_pos he
  obtain ⟨n, m, hn, hm, hpair⟩ := hits r.den hb
  exact pair_test D hd P Q (scaled D h1 hr P Q p0 p1 q0 q1 hp hq)
    r.num r.den r.den_pos he n m hn hm hpair

end OMA.R_arxiv_2210_06768_R1_H2_R1
