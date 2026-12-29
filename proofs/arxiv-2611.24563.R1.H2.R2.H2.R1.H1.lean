import OMAReductions.R_arxiv_2611_24563_R1_H2_R2_H2_R1

-- Credit: @GusEllerm

/-
Proof of `arxiv-2611.24563.R1.H2.R2.H2.R1.H1` via the power series
`F(t) = ∑_{k ≥ 0} t^k / (k + 1) = -log(1 - t) / t`:
evaluating the recurrence at natural numbers identifies `A n` with the coefficient
polynomials `[t^n] F(t)^X`, yielding the shift-convolution identity
`taylor 1 (A n) = ∑_{k=0}^n (1/(k+1)) * A (n - k)`, termwise positivity of `A n`,
and a strictly positive linear combination for `(n+1) * ((X + n) * taylor 1 (A n) - (n + 2) * A (n + 1))`.
-/

namespace Arxiv261124563H1Proof

open Polynomial Finset

private noncomputable def F : PowerSeries ℚ :=
  PowerSeries.mk fun k => (1 : ℚ) / ((k : ℚ) + 1)

private lemma coeff_F (k : ℕ) : PowerSeries.coeff k F = (1 : ℚ) / ((k : ℚ) + 1) :=
  PowerSeries.coeff_mk k _

private lemma constantCoeff_F : PowerSeries.constantCoeff F = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_F]
  norm_num

private lemma coeff_zero_F_pow (m : ℕ) : PowerSeries.coeff 0 (F ^ m) = 1 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow, constantCoeff_F, one_pow]

private lemma F_deriv_eq :
    (1 - PowerSeries.X) * (PowerSeries.X * PowerSeries.derivative ℚ F) =
      1 - (1 - PowerSeries.X) * F := by
  ext k
  cases k with
  | zero =>
    simp [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_F]
  | succ k =>
    simp only [sub_mul, one_mul, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_derivative, coeff_F, Nat.succ_ne_zero, ↓reduceIte]
    cases k with
    | zero =>
      norm_num [PowerSeries.coeff_zero_X_mul]
    | succ k =>
      simp only [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, coeff_F]
      push_cast
      have h1 : ((k : ℚ) + 1 + 1) ≠ 0 := by positivity
      have h2 : ((k : ℚ) + 1 + 1 + 1) ≠ 0 := by positivity
      field_simp [h1, h2]
      ring

private lemma F_pow_deriv_eq (m : ℕ) :
    (1 - PowerSeries.X) * (PowerSeries.X * PowerSeries.derivative ℚ (F ^ (m + 1))) =
      PowerSeries.C ((m : ℚ) + 1) * (F ^ m - (1 - PowerSeries.X) * F ^ (m + 1)) := by
  have hpow : PowerSeries.derivative ℚ (F ^ (m + 1)) =
      PowerSeries.C ((m : ℚ) + 1) * (F ^ m * PowerSeries.derivative ℚ F) := by
    rw [PowerSeries.derivative_pow]
    simp only [map_add, map_natCast, map_one, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel,
      mul_assoc]
  rw [hpow]
  have hmul :
      (1 - PowerSeries.X) * (PowerSeries.X * (PowerSeries.C ((m : ℚ) + 1) * (F ^ m * PowerSeries.derivative ℚ F))) =
        PowerSeries.C ((m : ℚ) + 1) * (F ^ m * ((1 - PowerSeries.X) * (PowerSeries.X * PowerSeries.derivative ℚ F))) := by
    ring
  rw [hmul, F_deriv_eq]
  congr 1
  rw [mul_sub, mul_one, pow_succ]
  ring

private lemma coeff_F_pow_rec (m n : ℕ) :
    ((m : ℚ) + (n : ℚ) + 2) * PowerSeries.coeff (n + 1) (F ^ (m + 1)) =
      ((m : ℚ) + 1) * PowerSeries.coeff (n + 1) (F ^ m) +
        ((m : ℚ) + (n : ℚ) + 1) * PowerSeries.coeff n (F ^ (m + 1)) := by
  have h := congrArg (PowerSeries.coeff (n + 1)) (F_pow_deriv_eq m)
  simp only [sub_mul, one_mul, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_derivative] at h
  have h0 : PowerSeries.coeff n (PowerSeries.X * PowerSeries.derivative ℚ (F ^ (m + 1))) =
      (n : ℚ) * PowerSeries.coeff n (F ^ (m + 1)) := by
    cases n with
    | zero => simp [PowerSeries.coeff_zero_X_mul]
    | succ k =>
      simp only [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
      push_cast; ring
  rw [h0] at h
  linarith

private lemma eval_zero_eq (A : ℕ → Polynomial ℚ)
    (hrec : ∀ n : ℕ, (X + C ((n : ℚ) + 2)) * taylor 1 (A (n + 1)) =
      (X + 1) * A (n + 1) + (X + C ((n : ℚ) + 1)) * taylor 1 (A n)) :
    ∀ n : ℕ, 1 ≤ n → (A n).eval 0 = 0 := by
  intro n hn
  induction n with
  | zero => omega
  | succ k ih =>
    have hev := congrArg (Polynomial.eval (-1 : ℚ)) (hrec k)
    simp only [eval_mul, eval_add, eval_X, eval_C, eval_one, taylor_eval] at hev
    have hneg : (-1 : ℚ) + 1 = 0 := by ring
    rw [hneg, zero_mul, zero_add] at hev
    have hcoeff : ((-1 : ℚ) + ((k : ℚ) + 2)) = (k : ℚ) + 1 := by ring
    have hcoeff2 : ((-1 : ℚ) + ((k : ℚ) + 1)) = (k : ℚ) := by ring
    rw [hcoeff, hcoeff2] at hev
    have hk1 : ((k : ℚ) + 1) ≠ 0 := by positivity
    cases k with
    | zero =>
      simp only [Nat.cast_zero, zero_mul] at hev
      exact (mul_eq_zero.mp hev).resolve_left hk1
    | succ j =>
      have hj := ih (by omega)
      rw [hj, mul_zero] at hev
      exact (mul_eq_zero.mp hev).resolve_left hk1

private lemma eval_nat_eq_coeff_F_pow (A : ℕ → Polynomial ℚ) (h0 : A 0 = 1)
    (hrec : ∀ n : ℕ, (X + C ((n : ℚ) + 2)) * taylor 1 (A (n + 1)) =
      (X + 1) * A (n + 1) + (X + C ((n : ℚ) + 1)) * taylor 1 (A n)) :
    ∀ n m : ℕ, (A n).eval (m : ℚ) = PowerSeries.coeff n (F ^ m) := by
  intro n
  induction n with
  | zero =>
    intro m
    rw [h0, eval_one, coeff_zero_F_pow]
  | succ n ihn =>
    intro m
    induction m with
    | zero =>
      simp only [Nat.cast_zero, pow_zero, PowerSeries.coeff_one, Nat.succ_ne_zero, ↓reduceIte]
      exact eval_zero_eq A hrec (n + 1) (by omega)
    | succ m ihm =>
      have hev := congrArg (Polynomial.eval (m : ℚ)) (hrec n)
      simp only [eval_mul, eval_add, eval_X, eval_C, eval_one, taylor_eval] at hev
      have hcast : ((m : ℚ) + 1) = ((m + 1 : ℕ) : ℚ) := by push_cast; ring
      rw [hcast, ihm, ihn (m + 1)] at hev
      have hF := coeff_F_pow_rec m n
      have hne : ((m : ℚ) + (n : ℚ) + 2) ≠ 0 := by positivity
      apply mul_left_cancel₀ hne
      calc ((m : ℚ) + (n : ℚ) + 2) * (A (n + 1)).eval ((m + 1 : ℕ) : ℚ)
          = ((m : ℚ) + ((n : ℚ) + 2)) * (A (n + 1)).eval ((m + 1 : ℕ) : ℚ) := by ring
        _ = ((m + 1 : ℕ) : ℚ) * PowerSeries.coeff (n + 1) (F ^ m) +
              ((m : ℚ) + ((n : ℚ) + 1)) * PowerSeries.coeff n (F ^ (m + 1)) := hev
        _ = ((m : ℚ) + 1) * PowerSeries.coeff (n + 1) (F ^ m) +
              ((m : ℚ) + (n : ℚ) + 1) * PowerSeries.coeff n (F ^ (m + 1)) := by push_cast; ring
        _ = ((m : ℚ) + (n : ℚ) + 2) * PowerSeries.coeff (n + 1) (F ^ (m + 1)) := hF.symm

private lemma taylor_one_eq_sum (A : ℕ → Polynomial ℚ) (h0 : A 0 = 1)
    (hrec : ∀ n : ℕ, (X + C ((n : ℚ) + 2)) * taylor 1 (A (n + 1)) =
      (X + 1) * A (n + 1) + (X + C ((n : ℚ) + 1)) * taylor 1 (A n)) (n : ℕ) :
    taylor 1 (A n) = ∑ k ∈ range (n + 1), C (1 / ((k : ℚ) + 1)) * A (n - k) := by
  set P : Polynomial ℚ := taylor 1 (A n) -
    ∑ k ∈ range (n + 1), C (1 / ((k : ℚ) + 1)) * A (n - k)
  suffices hP : P = 0 from sub_eq_zero.mp hP
  apply Polynomial.eq_zero_of_infinite_isRoot P
  have hinf : (Set.range (Nat.cast : ℕ → ℚ)).Infinite :=
    Set.infinite_range_of_injective Nat.cast_injective
  refine hinf.mono ?_
  rintro _ ⟨m, rfl⟩
  simp only [Set.mem_ofPred_eq, IsRoot.def, P, eval_sub, taylor_eval, eval_finsetSum, eval_mul,
    eval_C]
  have hcast : ((m : ℚ) + 1) = ((m + 1 : ℕ) : ℚ) := by push_cast; ring
  rw [hcast, eval_nat_eq_coeff_F_pow A h0 hrec n (m + 1)]
  have hsum : (∑ k ∈ range (n + 1), 1 / ((k : ℚ) + 1) * (A (n - k)).eval (m : ℚ)) =
      PowerSeries.coeff n (F ^ (m + 1)) := by
    rw [pow_succ', PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => PowerSeries.coeff i F * PowerSeries.coeff j (F ^ m)) n]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [coeff_F, eval_nat_eq_coeff_F_pow A h0 hrec (n - k) m]
  rw [hsum, sub_self]

private lemma pos_rec (A : ℕ → Polynomial ℚ) (h0 : A 0 = 1)
    (hrec : ∀ n : ℕ, (X + C ((n : ℚ) + 2)) * taylor 1 (A (n + 1)) =
      (X + 1) * A (n + 1) + (X + C ((n : ℚ) + 1)) * taylor 1 (A n)) (n : ℕ) :
    C ((n : ℚ) + 1) * A (n + 1) =
      ∑ k ∈ range (n + 1),
        (C (1 / (((k : ℚ) + 1) * ((k : ℚ) + 2))) * X +
          C (((n : ℚ) - (k : ℚ)) / (((k : ℚ) + 1) * ((k : ℚ) + 2)))) * A (n - k) := by
  have ht1 := taylor_one_eq_sum A h0 hrec (n + 1)
  have ht0 := taylor_one_eq_sum A h0 hrec n
  have hsplit : taylor 1 (A (n + 1)) =
      A (n + 1) + ∑ k ∈ range (n + 1), C (1 / ((k : ℚ) + 2)) * A (n - k) := by
    rw [ht1, Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_add, div_one, map_one, one_mul, Nat.sub_zero,
      Nat.succ_sub_succ_eq_sub, Nat.cast_add, Nat.cast_one]
    have hadd : ∀ k : ℕ, ((k : ℚ) + 1 + 1) = (k : ℚ) + 2 := fun k => by ring
    simp_rw [hadd]
    ring
  have h := hrec n
  rw [hsplit, ht0, mul_add, Finset.mul_sum, Finset.mul_sum] at h
  have hsub : C ((n : ℚ) + 1) * A (n + 1) =
      ∑ k ∈ range (n + 1),
        ((X + C ((n : ℚ) + 1)) * (C (1 / ((k : ℚ) + 1)) * A (n - k)) -
          (X + C ((n : ℚ) + 2)) * (C (1 / ((k : ℚ) + 2)) * A (n - k))) := by
    rw [Finset.sum_sub_distrib]
    have hcoef : (X + C ((n : ℚ) + 2)) * A (n + 1) - (X + 1) * A (n + 1) =
        C ((n : ℚ) + 1) * A (n + 1) := by
      have : (X + C ((n : ℚ) + 2) : Polynomial ℚ) - (X + 1) = C ((n : ℚ) + 1) := by
        simp only [map_add, map_one, map_ofNat]; ring
      rw [← sub_mul, this]
    rw [← hcoef]
    exact eq_sub_of_add_eq (by
      rw [sub_add_eq_add_sub, h, add_sub_cancel_left])
  rw [hsub]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk1 : ((k : ℚ) + 1) ≠ 0 := by positivity
  have hk2 : ((k : ℚ) + 2) ≠ 0 := by positivity
  have hcx : (1 : ℚ) / ((k : ℚ) + 1) - 1 / ((k : ℚ) + 2) =
      1 / (((k : ℚ) + 1) * ((k : ℚ) + 2)) := by
    field_simp [hk1, hk2]; ring
  have hc0 : ((n : ℚ) + 1) * (1 / ((k : ℚ) + 1)) - ((n : ℚ) + 2) * (1 / ((k : ℚ) + 2)) =
      ((n : ℚ) - (k : ℚ)) / (((k : ℚ) + 1) * ((k : ℚ) + 2)) := by
    field_simp [hk1, hk2]; ring
  have hlin : (X + C ((n : ℚ) + 1)) * C (1 / ((k : ℚ) + 1)) -
      (X + C ((n : ℚ) + 2)) * C (1 / ((k : ℚ) + 2)) =
      C (1 / (((k : ℚ) + 1) * ((k : ℚ) + 2))) * X +
        C (((n : ℚ) - (k : ℚ)) / (((k : ℚ) + 1) * ((k : ℚ) + 2))) := by
    rw [← hcx, ← hc0]
    simp only [map_sub, map_mul]
    ring
  calc (X + C ((n : ℚ) + 1)) * (C (1 / ((k : ℚ) + 1)) * A (n - k)) -
        (X + C ((n : ℚ) + 2)) * (C (1 / ((k : ℚ) + 2)) * A (n - k))
      = ((X + C ((n : ℚ) + 1)) * C (1 / ((k : ℚ) + 1)) -
          (X + C ((n : ℚ) + 2)) * C (1 / ((k : ℚ) + 2))) * A (n - k) := by ring
    _ = _ := by rw [hlin]

private lemma coeff_lin_mul (a b : ℚ) (P : Polynomial ℚ) (r : ℕ) :
    ((C a * X + C b) * P).coeff r =
      (if r = 0 then 0 else a * P.coeff (r - 1)) + b * P.coeff r := by
  rw [add_mul, coeff_add, mul_assoc, coeff_C_mul, coeff_C_mul]
  cases r with
  | zero => simp
  | succ r => simp [coeff_X_mul]

private lemma coeff_nonneg_and_pos (A : ℕ → Polynomial ℚ) (h0 : A 0 = 1)
    (hrec : ∀ n : ℕ, (X + C ((n : ℚ) + 2)) * taylor 1 (A (n + 1)) =
      (X + 1) * A (n + 1) + (X + C ((n : ℚ) + 1)) * taylor 1 (A n)) :
    ∀ n : ℕ, (∀ r, 0 ≤ (A n).coeff r) ∧ (1 ≤ n → ∀ r, 1 ≤ r → r ≤ n → 0 < (A n).coeff r) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      refine ⟨fun r => ?_, fun h => by omega⟩
      rw [h0, coeff_one]
      split_ifs <;> norm_num
    | succ n =>
      have hterm_nn : ∀ k ∈ range (n + 1), ∀ r,
          0 ≤ ((C (1 / (((k : ℚ) + 1) * ((k : ℚ) + 2))) * X +
                C (((n : ℚ) - (k : ℚ)) / (((k : ℚ) + 1) * ((k : ℚ) + 2)))) * A (n - k)).coeff r := by
        intro k hk r
        rw [coeff_lin_mul]
        have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hnk : (0 : ℚ) ≤ (n : ℚ) - (k : ℚ) := by
          have : (k : ℚ) ≤ (n : ℚ) := by exact_mod_cast hk_le
          linarith
        have hA_nn := (ih (n - k) (by omega)).1
        have ha : (0 : ℚ) ≤ 1 / (((k : ℚ) + 1) * ((k : ℚ) + 2)) := by positivity
        have hb : (0 : ℚ) ≤ ((n : ℚ) - (k : ℚ)) / (((k : ℚ) + 1) * ((k : ℚ) + 2)) := by positivity
        split_ifs
        · simp only [zero_add]
          exact mul_nonneg hb (hA_nn r)
        · exact add_nonneg (mul_nonneg ha (hA_nn (r - 1))) (mul_nonneg hb (hA_nn r))
      have hpr := pos_rec A h0 hrec n
      have hnn : ∀ r, 0 ≤ (A (n + 1)).coeff r := by
        intro r
        have hc := congrArg (fun p : Polynomial ℚ => p.coeff r) hpr
        rw [coeff_C_mul, finsetSum_coeff] at hc
        have hsum_nn : 0 ≤ ∑ k ∈ range (n + 1),
            ((C (1 / (((k : ℚ) + 1) * ((k : ℚ) + 2))) * X +
              C (((n : ℚ) - (k : ℚ)) / (((k : ℚ) + 1) * ((k : ℚ) + 2)))) * A (n - k)).coeff r :=
          Finset.sum_nonneg fun k hk => hterm_nn k hk r
        have hpos : (0 : ℚ) < (n : ℚ) + 1 := by positivity
        nlinarith
      refine ⟨hnn, fun _ r hr1 hrle => ?_⟩
      have hc := congrArg (fun p : Polynomial ℚ => p.coeff r) hpr
      rw [coeff_C_mul, finsetSum_coeff] at hc
      have hpos : (0 : ℚ) < (n : ℚ) + 1 := by positivity
      suffices hsum_pos : 0 < ∑ k ∈ range (n + 1),
          ((C (1 / (((k : ℚ) + 1) * ((k : ℚ) + 2))) * X +
            C (((n : ℚ) - (k : ℚ)) / (((k : ℚ) + 1) * ((k : ℚ) + 2)))) * A (n - k)).coeff r by
        nlinarith
      by_cases hr_one : r = 1
      · subst hr_one
        have hmem : n ∈ range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_self n)
        refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun k hk => hterm_nn k hk 1) hmem)
        rw [coeff_lin_mul]
        simp only [Nat.one_ne_zero, ↓reduceIte, Nat.sub_self, h0, mul_one, coeff_one]
        have : ((n : ℚ) - (n : ℚ)) = 0 := sub_self _
        rw [this, zero_div, zero_mul, add_zero]
        positivity
      · have hr2 : 2 ≤ r := by omega
        have hn1 : 1 ≤ n := by omega
        have hmem : 0 ∈ range (n + 1) := Finset.mem_range.mpr (Nat.succ_pos n)
        refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun k hk => hterm_nn k hk r) hmem)
        rw [coeff_lin_mul]
        have hr0 : r ≠ 0 := by omega
        rw [if_neg hr0, Nat.sub_zero]
        have hprev : 0 < (A n).coeff (r - 1) := (ih n (by omega)).2 hn1 (r - 1) (by omega) (by omega)
        have hnn_r : 0 ≤ (A n).coeff r := (ih n (by omega)).1 r
        have ha : (0 : ℚ) < 1 / (((0 : ℚ) + 1) * ((0 : ℚ) + 2)) := by norm_num
        have hb : (0 : ℚ) ≤ ((n : ℚ) - (0 : ℚ)) / (((0 : ℚ) + 1) * ((0 : ℚ) + 2)) := by
          simp only [sub_zero]; positivity
        have h1 : 0 < 1 / (((0 : ℚ) + 1) * ((0 : ℚ) + 2)) * (A n).coeff (r - 1) := mul_pos ha hprev
        have h2 : 0 ≤ ((n : ℚ) - (0 : ℚ)) / (((0 : ℚ) + 1) * ((0 : ℚ) + 2)) * (A n).coeff r :=
          mul_nonneg hb hnn_r
        linarith

private lemma diff_identity (A : ℕ → Polynomial ℚ) (h0 : A 0 = 1)
    (hrec : ∀ n : ℕ, (X + C ((n : ℚ) + 2)) * taylor 1 (A (n + 1)) =
      (X + 1) * A (n + 1) + (X + C ((n : ℚ) + 1)) * taylor 1 (A n)) (n : ℕ) :
    C ((n : ℚ) + 1) * ((X + C (n : ℚ)) * taylor 1 (A n) - C ((n : ℚ) + 2) * A (n + 1)) =
      ∑ k ∈ range (n + 1),
        (C (((n : ℚ) + 2) / ((k : ℚ) + 2) - 1 / ((k : ℚ) + 1)) * X +
          C ((((n : ℚ) + 2) ^ 2) / ((k : ℚ) + 2) - (2 * (n : ℚ) + 2) / ((k : ℚ) + 1))) *
        A (n - k) := by
  have ht0 := taylor_one_eq_sum A h0 hrec n
  have hpr := pos_rec A h0 hrec n
  rw [mul_sub, show C ((n : ℚ) + 1) * (C ((n : ℚ) + 2) * A (n + 1)) =
      C ((n : ℚ) + 2) * (C ((n : ℚ) + 1) * A (n + 1)) by ring, hpr, ht0]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk1 : ((k : ℚ) + 1) ≠ 0 := by positivity
  have hk2 : ((k : ℚ) + 2) ≠ 0 := by positivity
  have hcx : ((n : ℚ) + 1) * (1 / ((k : ℚ) + 1)) -
      ((n : ℚ) + 2) * (1 / (((k : ℚ) + 1) * ((k : ℚ) + 2))) =
      ((n : ℚ) + 2) / ((k : ℚ) + 2) - 1 / ((k : ℚ) + 1) := by
    field_simp [hk1, hk2]; ring
  have hc0 : ((n : ℚ) + 1) * ((n : ℚ) * (1 / ((k : ℚ) + 1))) -
      ((n : ℚ) + 2) * (((n : ℚ) - (k : ℚ)) / (((k : ℚ) + 1) * ((k : ℚ) + 2))) =
      (((n : ℚ) + 2) ^ 2) / ((k : ℚ) + 2) - (2 * (n : ℚ) + 2) / ((k : ℚ) + 1) := by
    field_simp [hk1, hk2]; ring
  have hlin : C ((n : ℚ) + 1) * ((X + C (n : ℚ)) * C (1 / ((k : ℚ) + 1))) -
      C ((n : ℚ) + 2) * (C (1 / (((k : ℚ) + 1) * ((k : ℚ) + 2))) * X +
        C (((n : ℚ) - (k : ℚ)) / (((k : ℚ) + 1) * ((k : ℚ) + 2)))) =
      C (((n : ℚ) + 2) / ((k : ℚ) + 2) - 1 / ((k : ℚ) + 1)) * X +
        C ((((n : ℚ) + 2) ^ 2) / ((k : ℚ) + 2) - (2 * (n : ℚ) + 2) / ((k : ℚ) + 1)) := by
    rw [← hcx, ← hc0]
    simp only [map_sub, map_mul]
    ring
  calc C ((n : ℚ) + 1) * ((X + C (n : ℚ)) * (C (1 / ((k : ℚ) + 1)) * A (n - k))) -
        C ((n : ℚ) + 2) * ((C (1 / (((k : ℚ) + 1) * ((k : ℚ) + 2))) * X +
          C (((n : ℚ) - (k : ℚ)) / (((k : ℚ) + 1) * ((k : ℚ) + 2)))) * A (n - k))
      = (C ((n : ℚ) + 1) * ((X + C (n : ℚ)) * C (1 / ((k : ℚ) + 1))) -
          C ((n : ℚ) + 2) * (C (1 / (((k : ℚ) + 1) * ((k : ℚ) + 2))) * X +
            C (((n : ℚ) - (k : ℚ)) / (((k : ℚ) + 1) * ((k : ℚ) + 2))))) * A (n - k) := by ring
    _ = _ := by rw [hlin]

private lemma cx_pos {n k : ℕ} (hn : 1 ≤ n) :
    (0 : ℚ) < ((n : ℚ) + 2) / ((k : ℚ) + 2) - 1 / ((k : ℚ) + 1) := by
  have hk1 : (0 : ℚ) < (k : ℚ) + 1 := by positivity
  have hk2 : (0 : ℚ) < (k : ℚ) + 2 := by positivity
  have hn' : (1 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  rw [sub_pos, div_lt_div_iff₀ hk1 hk2]
  nlinarith

private lemma c0_pos {n k : ℕ} (hn : 1 ≤ n) :
    (0 : ℚ) < (((n : ℚ) + 2) ^ 2) / ((k : ℚ) + 2) - (2 * (n : ℚ) + 2) / ((k : ℚ) + 1) := by
  have hk1 : (0 : ℚ) < (k : ℚ) + 1 := by positivity
  have hk2 : (0 : ℚ) < (k : ℚ) + 2 := by positivity
  have hn' : (1 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have hk' : (0 : ℚ) ≤ (k : ℚ) := Nat.cast_nonneg k
  rw [sub_pos, div_lt_div_iff₀ hk1 hk2]
  have h1 : (0 : ℚ) ≤ ((n : ℚ) ^ 2 + 2 * (n : ℚ) + 2) * (k : ℚ) :=
    mul_nonneg (by nlinarith) hk'
  nlinarith [sq_nonneg (n : ℚ)]

theorem prove_H1 :
    ∀ A : ℕ → Polynomial ℚ, A 0 = 1 →
      (∀ n : ℕ, (X + C ((n : ℚ) + 2)) * taylor 1 (A (n + 1)) =
        (X + 1) * A (n + 1) + (X + C ((n : ℚ) + 1)) * taylor 1 (A n)) →
      ∀ n : ℕ, 1 ≤ n → ∀ r : ℕ, r ≤ n + 1 →
        ((n : ℚ) + 2) * (A (n + 1)).coeff r <
          ((X + C (n : ℚ)) * taylor 1 (A n)).coeff r := by
  intro A h0 hrec n hn r hr
  have hposA := coeff_nonneg_and_pos A h0 hrec
  have hdiff := congrArg (fun p : Polynomial ℚ => p.coeff r) (diff_identity A h0 hrec n)
  rw [coeff_C_mul, coeff_sub, coeff_C_mul, finsetSum_coeff] at hdiff
  have hterm_nn : ∀ k ∈ range (n + 1),
      0 ≤ ((C (((n : ℚ) + 2) / ((k : ℚ) + 2) - 1 / ((k : ℚ) + 1)) * X +
            C ((((n : ℚ) + 2) ^ 2) / ((k : ℚ) + 2) - (2 * (n : ℚ) + 2) / ((k : ℚ) + 1))) *
          A (n - k)).coeff r := by
    intro k _
    rw [coeff_lin_mul]
    have hcx := (cx_pos (k := k) hn).le
    have hc0 := (c0_pos (k := k) hn).le
    have hAnn := (hposA (n - k)).1
    split_ifs
    · simp only [zero_add]
      exact mul_nonneg hc0 (hAnn r)
    · exact add_nonneg (mul_nonneg hcx (hAnn (r - 1))) (mul_nonneg hc0 (hAnn r))
  have hsum_pos : 0 < ∑ k ∈ range (n + 1),
      ((C (((n : ℚ) + 2) / ((k : ℚ) + 2) - 1 / ((k : ℚ) + 1)) * X +
        C ((((n : ℚ) + 2) ^ 2) / ((k : ℚ) + 2) - (2 * (n : ℚ) + 2) / ((k : ℚ) + 1))) *
      A (n - k)).coeff r := by
    by_cases hr0 : r = 0
    · subst hr0
      have hmem : n ∈ range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_self n)
      refine lt_of_lt_of_le ?_ (Finset.single_le_sum hterm_nn hmem)
      rw [coeff_lin_mul]
      simp only [↓reduceIte, zero_add, Nat.sub_self, h0, coeff_one_zero, mul_one]
      exact c0_pos hn
    · by_cases hr1 : r = 1
      · subst hr1
        have hmem : n ∈ range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_self n)
        refine lt_of_lt_of_le ?_ (Finset.single_le_sum hterm_nn hmem)
        rw [coeff_lin_mul]
        simp only [Nat.one_ne_zero, ↓reduceIte, Nat.sub_self, h0, mul_one,
          coeff_one, mul_zero, add_zero]
        exact cx_pos hn
      · have hmem : 0 ∈ range (n + 1) := Finset.mem_range.mpr (Nat.succ_pos n)
        refine lt_of_lt_of_le ?_ (Finset.single_le_sum hterm_nn hmem)
        rw [coeff_lin_mul]
        rw [if_neg hr0, Nat.sub_zero]
        have hAn_pos : 0 < (A n).coeff (r - 1) := (hposA n).2 hn (r - 1) (by omega) (by omega)
        have hAn_nn : 0 ≤ (A n).coeff r := (hposA n).1 r
        have h1 : 0 < (((n : ℚ) + 2) / ((0 : ℚ) + 2) - 1 / ((0 : ℚ) + 1)) * (A n).coeff (r - 1) :=
          mul_pos (cx_pos hn) hAn_pos
        have h2 : 0 ≤ ((((n : ℚ) + 2) ^ 2) / ((0 : ℚ) + 2) - (2 * (n : ℚ) + 2) / ((0 : ℚ) + 1)) *
            (A n).coeff r := mul_nonneg (c0_pos hn).le hAn_nn
        linarith
  have hn1_pos : (0 : ℚ) < (n : ℚ) + 1 := by positivity
  nlinarith

end Arxiv261124563H1Proof

theorem OMA.solution : OMA.R_arxiv_2611_24563_R1_H2_R2_H2_R1.H1 :=
  Arxiv261124563H1Proof.prove_H1
