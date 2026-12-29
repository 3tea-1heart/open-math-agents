import OMAReductions.R_Erdos726_erdos_726_R2
import Mathlib

-- Credit: @kumagi
/-!
Odd sine cancellation and a positive test at the two jumps suffice.
Iterating the cubic (3u-u^3)/2 from sin θ gives an odd trigonometric
polynomial with pointwise sign error at most (cos θ)^(2m) after m steps.
No estimate uniform in the frequency is required.
-/

namespace OMA.R_Erdos726_erdos_726_R2_H1_R1

open Finset Filter Real Polynomial Asymptotics
open scoped Topology

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b6cac29eb1cfec51e169ef3eca793532607a994d/proofs/Erdos69.erdos_69.R1.H1.R1.H2.R1.H2.lean
-- The natural-number part of OMALib.Mertens is adapted from @scsa007316's
-- merged file for Erdős 69, with the auxiliary constants made local.
private theorem log_factorial_eq_sum (N : ℕ) :
    log (N.factorial : ℝ) =
      ∑ p ∈ Nat.primesLE N, ((N.factorial.factorization p : ℕ) : ℝ) * log p := by
  rw [log_nat_eq_sum_factorization]
  apply Finsupp.sum_of_support_subset
  · intro p hp
    rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
    rw [Nat.mem_primesLE]
    exact ⟨(Nat.Prime.dvd_factorial hp.1).1 hp.2.1, hp.1⟩
  · intro p _
    simp

private theorem div_le_factorization_factorial {p : ℕ} (hp : p.Prime) (N : ℕ) :
    N / p ≤ N.factorial.factorization p := by
  rcases lt_or_ge N p with h | h
  · simp [Nat.div_eq_of_lt h]
  rw [Nat.factorization_factorial hp (Nat.lt_add_one (Nat.log p N))]
  have h1 : 1 ∈ Ico 1 (Nat.log p N + 1) := by
    simp only [mem_Ico, le_refl, true_and]
    have := Nat.log_pos hp.one_lt h
    omega
  have := single_le_sum (f := fun i => N / p ^ i) (fun i _ => Nat.zero_le _) h1
  simpa using this

private theorem real_div_sub_one_le_nat_div (N p : ℕ) (hp : 0 < p) :
    (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := by
  have h := Nat.lt_div_mul_add (a := N) hp
  have hp' : (0 : ℝ) < p := mod_cast hp
  have h2 : (N : ℝ) < ((N / p : ℕ) : ℝ) * p + p := mod_cast h
  rw [div_sub_one hp'.ne', div_le_iff₀ hp']
  linarith

private theorem log_factorial_le (N : ℕ) : log (N.factorial : ℝ) ≤ N * log N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  rw [← log_pow]
  apply log_le_log (by exact_mod_cast Nat.factorial_pos N)
  exact_mod_cast Nat.factorial_le_pow N

private theorem log_factorial_ge (N : ℕ) : N * log N - N ≤ log (N.factorial : ℝ) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have h := pow_div_factorial_le_exp (N : ℝ) (Nat.cast_nonneg N) N
  have hf : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  have hNp : (0 : ℝ) < (N : ℝ) ^ N := by positivity
  have h2 := log_le_log (by positivity) h
  rw [log_exp, log_div hNp.ne' hf.ne', log_pow] at h2
  linarith


private theorem summable_log_div_mul_sub_one :
    Summable (fun n : ℕ => log n / ((n : ℝ) * ((n : ℝ) - 1))) := by
  have hs : Summable (fun n : ℕ => 4 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    (summable_nat_rpow_inv.mpr (by norm_num)).mul_left 4
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hs
  · rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n <;> simp
    · have h2 : (2 : ℝ) ≤ n := mod_cast h
      apply div_nonneg (log_nonneg (by linarith))
      nlinarith
  · rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n <;> simp
    · have h2 : (2 : ℝ) ≤ n := mod_cast h
      have hn : (0 : ℝ) < n := by linarith
      have hlog : log n ≤ (n : ℝ) ^ (1 / 2 : ℝ) / (1 / 2) :=
        log_le_rpow_div hn.le (by norm_num)
      have hsq : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) = n * n := by
        rw [← rpow_add hn]; norm_num; ring
      have hpos : 0 < (n : ℝ) ^ (3 / 2 : ℝ) := rpow_pos_of_pos hn _
      have hden : (n : ℝ) * n / 2 ≤ (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
      have hden0 : 0 < (n : ℝ) * n / 2 := by positivity
      calc log n / ((n : ℝ) * ((n : ℝ) - 1))
          ≤ log n / ((n : ℝ) * n / 2) :=
            div_le_div_of_nonneg_left (log_nonneg (by linarith)) hden0 hden
        _ ≤ ((n : ℝ) ^ (1 / 2 : ℝ) / (1 / 2)) / ((n : ℝ) * n / 2) :=
            div_le_div_of_nonneg_right hlog hden0.le
        _ = 4 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
            rw [← hsq]; field_simp; ring


private theorem sum_log_div_le_nat (N : ℕ) :
    ∑ p ∈ Nat.primesLE N, log p / p ≤ log N + log 4 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [Nat.primesLE_zero, sum_empty, Nat.cast_zero, log_zero, zero_add]
    exact log_nonneg (by norm_num)
  have hNr : (0 : ℝ) < N := mod_cast hN
  have key : ∑ p ∈ Nat.primesLE N, log p * ((N : ℝ) / p - 1) ≤ log (N.factorial : ℝ) := by
    rw [log_factorial_eq_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hpp := (Nat.mem_primesLE.mp hp).2
    have hl : 0 ≤ log p := log_nonneg (by exact_mod_cast hpp.one_lt.le)
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_right _ hl
    calc (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := real_div_sub_one_le_nat_div N p hpp.pos
      _ ≤ _ := by exact_mod_cast div_le_factorization_factorial hpp N
  have hsplit : ∑ p ∈ Nat.primesLE N, log p * ((N : ℝ) / p - 1) =
      N * ∑ p ∈ Nat.primesLE N, log p / p - Chebyshev.theta N := by
    rw [Chebyshev.theta_eq_sum_primesLE_log, Finset.mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro p _
    ring
  have hth := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  have hf := log_factorial_le N
  rw [hsplit] at key
  have : (N : ℝ) * ∑ p ∈ Nat.primesLE N, log p / p ≤ N * (log N + log 4) := by
    nlinarith
  exact le_of_mul_le_mul_left this hNr

private theorem sum_succ_eq (N : ℕ) (f : ℕ → ℝ) :
    ∑ p ∈ Nat.primesLE (N + 1), f p =
      (∑ p ∈ Nat.primesLE N, f p) + if (N + 1).Prime then f (N + 1) else 0 := by
  rw [Nat.primesLE_succ]
  split_ifs with h
  · rw [sum_insert, add_comm]
    intro hm
    have := (Nat.mem_primesLE.mp hm).1
    omega
  · simp

private theorem recip_step (N : ℕ) :
    (∑ p ∈ Nat.primesLE (N + 1), (1 : ℝ) / p) - ∑ p ∈ Nat.primesLE N, (1 : ℝ) / p =
      ((∑ p ∈ Nat.primesLE (N + 1), log p / p) - ∑ p ∈ Nat.primesLE N, log p / p) /
        log ((N + 1 : ℕ) : ℝ) := by
  rw [sum_succ_eq, sum_succ_eq]
  split_ifs with h
  · have hl : 0 < log ((N + 1 : ℕ) : ℝ) :=
      log_pos (by exact_mod_cast h.one_lt)
    field_simp
    ring
  · simp



private theorem abs_log_sub_log_sub_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb1 : b ≤ a + 1) :
    |(b - a) / b - (log b - log a)| ≤ 1 / a - 1 / b := by
  have hb : 0 < b := by linarith
  have hq : 0 < b / a := div_pos hb ha
  have hlog : log b - log a = log (b / a) := (log_div hb.ne' ha.ne').symm
  have hup := log_le_sub_one_of_pos hq
  have hlo := one_sub_inv_le_log_of_pos hq
  rw [inv_div] at hlo
  rw [hlog]
  have e1 : (b - a) / b = 1 - a / b := by field_simp
  have e2 : 1 / a - 1 / b = (b - a) / (a * b) := by field_simp
  have e3 : b / a - 1 - (1 - a / b) = (b - a) * ((b - a) / (a * b)) := by field_simp
  have hnn : 0 ≤ (b - a) / (a * b) := div_nonneg (by linarith) (by positivity)
  have e4 : (b - a) * ((b - a) / (a * b)) ≤ (b - a) / (a * b) := by
    have : b - a ≤ 1 := by linarith
    nlinarith
  rw [abs_le, e2, e1]
  constructor <;> nlinarith

private theorem mertens_bound : ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N →
    |∑ p ∈ Nat.primesLE N, (1 : ℝ) / p - log (log N)| ≤ C := by
  let primePowerConst : ℝ := ∑' n : ℕ, log n / ((n : ℝ) * ((n : ℝ) - 1))

  have sum_log_div_mul_sub_one_le (s : Finset ℕ) :
      ∑ p ∈ s, log p / ((p : ℝ) * ((p : ℝ) - 1)) ≤ primePowerConst := by
    apply summable_log_div_mul_sub_one.sum_le_tsum s
    intro n _
    rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n <;> simp
    · have h2 : (2 : ℝ) ≤ n := mod_cast h
      apply div_nonneg (log_nonneg (by linarith))
      nlinarith


  have sum_log_div_ge_nat (N : ℕ) :
      log N - 1 - primePowerConst ≤ ∑ p ∈ Nat.primesLE N, log p / p := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · have := sum_log_div_mul_sub_one_le ∅
      simp at this ⊢
      linarith
    have hNr : (0 : ℝ) < N := mod_cast hN
    have key : log (N.factorial : ℝ) ≤
        ∑ p ∈ Nat.primesLE N, log p * ((N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1))) := by
      rw [log_factorial_eq_sum]
      apply Finset.sum_le_sum
      intro p hp
      have hpp := (Nat.mem_primesLE.mp hp).2
      have hl : 0 ≤ log p := log_nonneg (by exact_mod_cast hpp.one_lt.le)
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
      rw [mul_comm]
      apply mul_le_mul_of_nonneg_left _ hl
      have h1 : ((N.factorial.factorization p : ℕ) : ℝ) ≤ ((N / (p - 1) : ℕ) : ℝ) := by
        exact_mod_cast Nat.factorization_factorial_le_div_pred hpp N
      have h2 : ((N / (p - 1) : ℕ) : ℝ) ≤ (N : ℝ) / ((p - 1 : ℕ) : ℝ) := Nat.cast_div_le
      have h3 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
        rw [Nat.cast_sub hpp.one_lt.le]; simp
      rw [h3] at h2
      have h4 : (N : ℝ) / ((p : ℝ) - 1) = (N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1)) := by
        have : (p : ℝ) - 1 ≠ 0 := by linarith
        have : (p : ℝ) ≠ 0 := by linarith
        field_simp
        ring
      linarith
    have hsplit : ∑ p ∈ Nat.primesLE N, log p * ((N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1))) =
        N * (∑ p ∈ Nat.primesLE N, log p / p +
          ∑ p ∈ Nat.primesLE N, log p / ((p : ℝ) * ((p : ℝ) - 1))) := by
      rw [← sum_add_distrib, Finset.mul_sum]
      apply sum_congr rfl
      intro p _
      ring
    rw [hsplit] at key
    have hK := sum_log_div_mul_sub_one_le (Nat.primesLE N)
    have hf := log_factorial_ge N
    have : (N : ℝ) * (log N - 1 - primePowerConst) ≤ N * ∑ p ∈ Nat.primesLE N, log p / p := by
      nlinarith
    exact le_of_mul_le_mul_left this hNr


  have primePowerConst_nonneg : 0 ≤ primePowerConst := by
    have := sum_log_div_mul_sub_one_le ∅
    simpa using this


  let mertens1Const : ℝ := log 4 + 1 + primePowerConst

  have abs_sum_log_div_sub_log_le_nat (N : ℕ) :
      |∑ p ∈ Nat.primesLE N, log p / p - log N| ≤ mertens1Const := by
    have h1 := sum_log_div_le_nat N
    have h2 := sum_log_div_ge_nat N
    have h3 := primePowerConst_nonneg
    have h4 : 0 ≤ log 4 := log_nonneg (by norm_num)
    rw [abs_le]; unfold mertens1Const; constructor <;> linarith

  let mertensG (N : ℕ) : ℝ :=
    (∑ p ∈ Nat.primesLE N, (1 : ℝ) / p) - log (log N) -
      ((∑ p ∈ Nat.primesLE N, log p / p) - log N) / log N

  have mertensG_step (N : ℕ) (hN : 2 ≤ N) :
      |mertensG (N + 1) - mertensG N| ≤
        (mertens1Const + 1) * (1 / log N - 1 / log ((N + 1 : ℕ) : ℝ)) := by
    set a := log N with ha_def
    set b := log ((N + 1 : ℕ) : ℝ) with hb_def
    have hN2 : (2 : ℝ) ≤ N := mod_cast hN
    have ha : 0 < a := log_pos (by linarith)
    have hab : a ≤ b := log_le_log (by linarith) (by push_cast; linarith)
    have hb : 0 < b := by linarith
    have hb1 : b ≤ a + 1 := by
      have h1 : b - a = log (((N + 1 : ℕ) : ℝ) / N) :=
        (log_div (by positivity) (by positivity)).symm
      have h2 := log_le_sub_one_of_pos (x := ((N + 1 : ℕ) : ℝ) / N) (by positivity)
      have h3 : ((N + 1 : ℕ) : ℝ) / N - 1 ≤ 1 := by
        push_cast
        rw [div_sub_one (by linarith), div_le_iff₀ (by linarith)]
        linarith
      linarith
    set S0 := ∑ p ∈ Nat.primesLE N, log p / p
    set S1 := ∑ p ∈ Nat.primesLE (N + 1), log p / p
    set F0 := ∑ p ∈ Nat.primesLE N, (1 : ℝ) / p
    set F1 := ∑ p ∈ Nat.primesLE (N + 1), (1 : ℝ) / p
    have hstep : F1 - F0 = (S1 - S0) / b := recip_step N
    have hR : |S0 - a| ≤ mertens1Const := abs_sum_log_div_sub_log_le_nat N
    have hdiff : mertensG (N + 1) - mertensG N =
        (S0 - a) * (1 / a - 1 / b) + ((b - a) / b - (log b - log a)) := by
      have e : mertensG (N + 1) - mertensG N =
          (F1 - F0) - (log b - log a) - (S1 - b) / b + (S0 - a) / a := by
        simp only [mertensG]
        ring
      rw [e, hstep]
      field_simp
      ring
    have hE := abs_log_sub_log_sub_le ha hab hb1
    have hpos : 0 ≤ 1 / a - 1 / b := by
      rw [sub_nonneg]; exact one_div_le_one_div_of_le ha hab
    rw [hdiff]
    calc |(S0 - a) * (1 / a - 1 / b) + ((b - a) / b - (log b - log a))|
        ≤ |(S0 - a) * (1 / a - 1 / b)| + |(b - a) / b - (log b - log a)| := abs_add_le _ _
      _ ≤ mertens1Const * (1 / a - 1 / b) + (1 / a - 1 / b) := by
        rw [abs_mul, abs_of_nonneg hpos]
        gcongr
      _ = (mertens1Const + 1) * (1 / a - 1 / b) := by ring

  have abs_mertensG_sub_le (N : ℕ) (hN : 2 ≤ N) :
      |mertensG N - mertensG 2| ≤ (mertens1Const + 1) * (1 / log 2 - 1 / log N) := by
    induction N, hN using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      have hs := mertensG_step n hn
      calc |mertensG (n + 1) - mertensG 2|
          = |(mertensG (n + 1) - mertensG n) + (mertensG n - mertensG 2)| := by ring_nf
        _ ≤ |mertensG (n + 1) - mertensG n| + |mertensG n - mertensG 2| := abs_add_le _ _
        _ ≤ _ := add_le_add hs ih
        _ = _ := by push_cast; ring



  let mertens2NatConst : ℝ :=
    |mertensG 2| + (2 * mertens1Const + 1) / log 2

  have mertens1Const_nonneg : 0 ≤ mertens1Const := by
    have := primePowerConst_nonneg
    have h4 : 0 ≤ log 4 := log_nonneg (by norm_num)
    unfold mertens1Const; linarith


  have abs_sum_inv_sub_log_log_le_nat (N : ℕ) (hN : 2 ≤ N) :
      |∑ p ∈ Nat.primesLE N, (1 : ℝ) / p - log (log N)| ≤ mertens2NatConst := by
    have hN2 : (2 : ℝ) ≤ N := mod_cast hN
    have hl2 : 0 < log 2 := log_pos (by norm_num)
    have hlN : log 2 ≤ log N := log_le_log (by norm_num) hN2
    have hlN0 : 0 < log N := by linarith
    have hG := abs_mertensG_sub_le N hN
    have hR := abs_sum_log_div_sub_log_le_nat N
    have hC := mertens1Const_nonneg
    have e : ∑ p ∈ Nat.primesLE N, (1 : ℝ) / p - log (log N) =
        mertensG 2 + (mertensG N - mertensG 2) +
          ((∑ p ∈ Nat.primesLE N, log p / p) - log N) / log N := by
      rw [show mertensG 2 + (mertensG N - mertensG 2) = mertensG N by ring]
      unfold mertensG; ring
    rw [e]
    have h1 : |((∑ p ∈ Nat.primesLE N, log p / p) - log N) / log N| ≤
        mertens1Const / log 2 := by
      rw [abs_div, abs_of_pos hlN0]
      calc _ ≤ mertens1Const / log N := div_le_div_of_nonneg_right hR hlN0.le
        _ ≤ mertens1Const / log 2 := div_le_div_of_nonneg_left hC hl2 hlN
    have h2 : (mertens1Const + 1) * (1 / log 2 - 1 / log N) ≤
        (mertens1Const + 1) / log 2 := by
      have : 0 ≤ 1 / log N := by positivity
      have : (mertens1Const + 1) * (1 / log 2 - 1 / log N) ≤
          (mertens1Const + 1) * (1 / log 2) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith); linarith
      rw [div_eq_mul_one_div (mertens1Const + 1)]
      exact this
    have h3 : mertens2NatConst =
        |mertensG 2| + (mertens1Const + 1) / log 2 + mertens1Const / log 2 := by
      unfold mertens2NatConst; ring
    rw [h3]
    calc _ ≤ |mertensG 2 + (mertensG N - mertensG 2)| +
          |((∑ p ∈ Nat.primesLE N, log p / p) - log N) / log N| := abs_add_le _ _
      _ ≤ |mertensG 2| + |mertensG N - mertensG 2| +
          |((∑ p ∈ Nat.primesLE N, log p / p) - log N) / log N| := by
        gcongr; exact abs_add_le _ _
      _ ≤ _ := by linarith
  exact ⟨mertens2NatConst, abs_sum_inv_sub_log_log_le_nat⟩


private theorem amplifier (m : ℕ) :
    ∃ P : ℝ[X], ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
      u ≤ u * P.eval (1-u^2) ∧ u * P.eval (1-u^2) ≤ 1 ∧
      1 - u * P.eval (1-u^2) ≤ (1-u^2)^m := by
  induction m with
  | zero =>
    refine ⟨1, fun u hu hu' => ?_⟩
    simp only [eval_one,mul_one,pow_zero]
    exact ⟨le_rfl,hu',by linarith⟩
  | succ m ih =>
    obtain ⟨P,hP⟩ := ih
    refine ⟨C (1/2) * (C 3 * P - (1-X)*P^3), fun u hu hu' => ?_⟩
    let v := u * P.eval (1-u^2)
    obtain ⟨(h : u ≤ v), (h' : v ≤ 1), (err : 1-v ≤ _)⟩ := hP u hu hu'
    have hv : 0 ≤ v := hu.trans h
    rw [show u * eval (1-u^2) (C (1/2) * (C 3 * P - (1-X)*P^3)) = (3*v-v^3)/2 by
      simp only [eval_mul,eval_C,eval_sub,eval_one,eval_X,eval_pow]; unfold v; ring]
    have q : 0 ≤ 1 - (v+v^2)/2 := by nlinarith
    have q' : 1 - (v+v^2)/2 ≤ 1-u^2 := by nlinarith
    have eq : 1 - (3*v-v^3)/2 = (1-v) * (1 - (v+v^2)/2) := by ring
    refine ⟨h.trans ?_,sub_nonneg.mp (eq.symm ▸ mul_nonneg (sub_nonneg.mpr h') q),?_⟩
    · nlinarith [mul_nonneg hv (show 0 ≤ 1-v^2 by nlinarith)]
    · rw [eq,pow_succ]
      exact mul_le_mul err q' q (pow_nonneg (by nlinarith) _)

private theorem trig_step (x z : ℝ) :
    sin z * cos x ^ 2 = (2 * sin z + sin (z+2*x) + sin (z-2*x))/4 := by
  rw [Real.sin_add,Real.sin_sub,Real.cos_two_mul]
  ring

/-- Pass from individual odd harmonics to any fixed odd sine polynomial. -/
private theorem polynomial_test (S : ℕ → Finset ℕ) (θ w : ℕ → ℕ → ℝ) (L : ℕ → ℝ)
    (modes : ∀ j : ℤ, (fun k => ∑ p ∈ S k, w k p * sin ((2*j+1) * θ k p)) =o[atTop] L)
    (P : ℝ[X]) :
    (fun k => ∑ p ∈ S k, w k p * (sin (θ k p) * P.eval (cos (θ k p)^2))) =o[atTop] L := by
  have mon (n : ℕ) (j : ℤ) : (fun k => ∑ p ∈ S k,
      w k p * (sin ((2*j+1) * θ k p) * (cos (θ k p)^2)^n)) =o[atTop] L := by
    induction n generalizing j with
    | zero => simpa using modes j
    | succ n ih =>
      have h := (((ih j).const_mul_left (2:ℝ)).add (ih (j+1))).add (ih (j-1))
      apply (h.const_mul_left (1/4:ℝ)).congr' _ (EventuallyEq.rfl)
      refine Eventually.of_forall fun k => ?_
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply sum_congr rfl
      intro p _
      push_cast
      rw [show (2*((j:ℝ)+1)+1)*θ k p = (2*j+1)*θ k p + 2*θ k p by ring,
          show (2*((j:ℝ)-1)+1)*θ k p = (2*j+1)*θ k p - 2*θ k p by ring,pow_succ]
      linear_combination -w k p * (cos (θ k p)^2)^n * trig_step (θ k p) ((2*j+1)*θ k p)
  induction P using Polynomial.induction_on' with
  | add P Q ihP ihQ =>
    simpa only [eval_add,mul_add,sum_add_distrib] using ihP.add ihQ
  | monomial n a =>
    apply ((mon n 0).const_mul_left a).congr' _ (EventuallyEq.rfl)
    refine Eventually.of_forall fun k => ?_
    simp only [Finset.mul_sum]
    apply sum_congr rfl
    intro p _
    simp only [eval_monomial, Int.cast_zero, mul_zero, zero_add, one_mul]
    ring

private theorem cos_shift (x z : ℝ) :
    cos z * cos x ^ 2 = (2 * cos z + cos (z+2*x) + cos (z-2*x))/4 := by
  rw [Real.cos_add,Real.cos_sub,Real.cos_two_mul]
  ring

/-- A power of cos² broadens a frequency by at most its exponent
in units of 2. Above that range only one-sided bounds are needed. -/
private theorem shifted (S : ℕ → Finset ℕ) (θ w : ℕ → ℕ → ℝ) (L : ℕ → ℝ)
    (upper : ∀ r : ℕ, 0 < r → ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      ∑ p ∈ S k, w k p * cos (2*r*θ k p) ≤ ε * |L k|)
    (m r : ℕ) (hr : m < r) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∑ p ∈ S k, w k p * (cos (2*r*θ k p) * (cos (θ k p)^2)^m)
      ≤ ε * |L k| := by
  induction m generalizing r with
  | zero => simpa using upper r hr ε hε
  | succ m ih =>
    filter_upwards [ih r (by omega),ih (r+1) (by omega),ih (r-1) (by omega)] with k h a b
    have hc := add_le_add (add_le_add (add_le_add h h) a) b
    apply le_trans _ (show (_ + _ + _ + _ : ℝ)/4 ≤ ε * |L k| from
      (div_le_div_of_nonneg_right hc (by norm_num : (0:ℝ) ≤ 4)).trans (by linarith))
    rw [← sum_add_distrib,← sum_add_distrib,← sum_add_distrib,Finset.sum_div]
    apply le_of_eq
    apply sum_congr rfl
    intro p _
    rw [Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_add,Nat.cast_one,
      show 2*((r:ℝ)+1)*θ k p = 2*r*θ k p + 2*θ k p by ring,
      show 2*((r:ℝ)-1)*θ k p = 2*r*θ k p - 2*θ k p by ring,pow_succ]
    linear_combination w k p * (cos (θ k p)^2)^m * cos_shift (θ k p) (2*r*θ k p)

private theorem sin_mult (r : ℕ) (x : ℝ) : |sin (r*x)| ≤ r * |sin x| := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.cast_succ,add_mul,one_mul,Real.sin_add,add_mul,one_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans ih
    · rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)

/-- High powers concentrate at multiples of π, where any fixed even
cosine approaches one. The exponent can be chosen uniformly in x. -/
private theorem localize (m r : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∃ n : ℕ, ∀ x : ℝ, 2*(cos x ^ 2)^n ≤
      (cos x ^ 2)^m + cos (2*r*x) * (cos x ^ 2)^m + δ := by
  obtain ⟨l,hl⟩ := exists_pow_lt_of_lt_one (show 0 < δ / 2 by positivity)
    (show 1 - δ / (2*((r:ℝ)^2+1)) < 1 by
      exact sub_lt_self _ (by positivity))
  refine ⟨l+m, fun x => ?_⟩
  have h0 : 0 ≤ cos x ^ 2 := sq_nonneg _
  have h1 : cos x ^ 2 ≤ 1 := by nlinarith [sin_sq_add_cos_sq x]
  have h2 := pow_le_pow_of_le_one h0 h1 (Nat.le_add_left m l)
  have h3 := pow_le_one₀ h0 h1 (n := m)
  rw [mul_assoc (2:ℝ) (r:ℝ),Real.cos_two_mul]
  by_cases h : cos x ^ 2 ≤ 1 - δ / (2*((r:ℝ)^2+1))
  · have h4 := (pow_le_pow_of_le_one h0 h1 (Nat.le_add_right l m)).trans
      (pow_le_pow_left₀ h0 h l)
    nlinarith only [h4,hl,mul_nonneg (sq_nonneg (cos (r*x))) (pow_nonneg h0 m)]
  · have hs : 2*((r:ℝ)^2+1) * sin x ^ 2 ≤ δ := by
      rw [not_le, Real.cos_sq'] at h
      have t := (lt_div_iff₀ (by positivity : 0 < 2*((r:ℝ)^2+1))).mp
        (show sin x ^ 2 < δ / (2*((r:ℝ)^2+1)) by linarith)
      linarith
    have t := pow_le_pow_left₀ (abs_nonneg _) (sin_mult r x) 2
    rw [mul_pow,sq_abs,sq_abs] at t
    have v : 2 * sin (r*x)^2 ≤ δ := by nlinarith
    have w := mul_le_of_le_one_right (sq_nonneg (sin (r*x))) h3
    rw [Real.cos_sq' ((r:ℝ)*x)]
    nlinarith only [w,h2,v]

/-- Repeatedly cut the upper bound on the concentrated mass by 3/4. -/
private theorem concentration (S : ℕ → Finset ℕ) (θ w : ℕ → ℕ → ℝ) (L : ℕ → ℝ)
    (hw : ∀ k p, 0 ≤ w k p)
    (mass : ∀ᶠ k in atTop, ∑ p ∈ S k, w k p ≤ 2 * |L k|)
    (upper : ∀ r : ℕ, 0 < r → ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      ∑ p ∈ S k, w k p * cos (2*r*θ k p) ≤ ε * |L k|)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ m : ℕ, ∀ᶠ k in atTop,
      ∑ p ∈ S k, w k p * (cos (θ k p)^2)^m ≤ ε * |L k| := by
  have aux (j : ℕ) : ∃ m : ℕ, ∀ᶠ k in atTop,
      ∑ p ∈ S k, w k p * (cos (θ k p)^2)^m ≤ (2 * (3/4)^j) * |L k| := by
    induction j with
    | zero => exact ⟨0, by simpa using mass⟩
    | succ j ih =>
      obtain ⟨m,hm⟩ := ih
      let d : ℝ := (3/4)^j / 4
      have hd : 0 < d := by unfold d; positivity
      obtain ⟨n,hn⟩ := localize m (m+1) hd
      refine ⟨n, ?_⟩
      filter_upwards [mass,hm,shifted S θ w L upper m (m+1) (by omega) d hd] with k ha hb hc
      have h : 2 * (∑ p ∈ S k, w k p * (cos (θ k p)^2)^n) ≤
          (∑ p ∈ S k, w k p * (cos (θ k p)^2)^m) +
          (∑ p ∈ S k, w k p * (cos (2*(↑(m+1 : ℕ):ℝ)*θ k p) * (cos (θ k p)^2)^m)) +
          d * ∑ p ∈ S k, w k p := by
        rw [Finset.mul_sum,Finset.mul_sum,← sum_add_distrib,← sum_add_distrib]
        apply sum_le_sum
        intro p _
        linarith only [mul_le_mul_of_nonneg_left (hn (θ k p)) (hw k p)]
      have ht := h.trans (add_le_add (add_le_add hb hc) (mul_le_mul_of_nonneg_left ha hd.le))
      unfold d at ht
      rw [pow_succ]
      linarith only [ht,mul_nonneg (show (0:ℝ) ≤ (3/4)^j by positivity) (abs_nonneg (L k))]
  obtain ⟨j,hj⟩ := exists_pow_lt_of_lt_one (show 0 < ε/2 by positivity)
    (show (3:ℝ)/4 < 1 by norm_num)
  obtain ⟨m,hm⟩ := aux j
  exact ⟨m,hm.mono fun k h => h.trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))⟩

/-- A strict test, with no exceptional convention needed for a zero sine. -/
private theorem residue_sign (n p : ℕ) (hp : 0 < p) :
    (p:ℝ)/2 < ((n%p:ℕ):ℝ) ↔ sin (2*π*n/p) < 0 := by
  have pos : 0 < (p:ℝ) := by exact_mod_cast hp
  let x := 2*π*((n%p:ℕ):ℝ)/p
  have eq : sin (2*π*n/p) = sin x := by
    have decomp : (n:ℝ) = ((n%p:ℕ):ℝ) + p * ((n/p:ℕ):ℝ) := by
      exact_mod_cast (Nat.mod_add_div n p).symm
    have angle : 2*π*n/p = x + ((n/p:ℕ):ℝ) * (2*π) := by
      unfold x
      field_simp
      linear_combination decomp
    rw [angle,sin_add_nat_mul_two_pi]
  have h0 : 0 ≤ x := by unfold x; positivity
  have h2 : x < 2*π := by
    apply (div_lt_iff₀ pos).mpr
    exact mul_lt_mul_of_pos_left (by exact_mod_cast Nat.mod_lt n hp) (by positivity)
  have half : (p:ℝ)/2 < ((n%p:ℕ):ℝ) ↔ π < x := by
    unfold x
    rw [lt_div_iff₀ pos]
    constructor
    · intro h
      nlinarith only [mul_lt_mul_of_pos_left h pi_pos]
    · intro h
      exact lt_of_mul_lt_mul_left (by linarith : π*(p/2:ℝ) < π*((n%p:ℕ):ℝ)) pi_pos.le
  rw [half,eq]
  constructor
  · intro h
    rw [← Real.sin_sub_two_pi x]
    exact Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
  · exact fun h => lt_of_not_ge fun he => h.not_ge (Real.sin_nonneg_of_nonneg_of_le_pi h0 he)

private theorem sign_error {m : ℕ} {P : ℝ[X]}
    (hP : ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
      u ≤ u * P.eval (1-u^2) ∧ u * P.eval (1-u^2) ≤ 1 ∧
      1 - u * P.eval (1-u^2) ≤ (1-u^2)^m) (x : ℝ) :
    |(1 - 2 * (if sin x < 0 then 1 else 0)) - sin x * P.eval (cos x ^ 2)| ≤
      (cos x ^ 2)^m := by
  have h := hP _ (abs_nonneg _) (Real.abs_sin_le_one x)
  rw [sq_abs, ← Real.cos_sq'] at h
  split_ifs with hx
  · rw [abs_of_neg hx] at h
    exact abs_le.mpr ⟨by linarith [h.2.2], by linarith [h.2.1,pow_nonneg (sq_nonneg (cos x)) m]⟩
  · rw [abs_of_nonneg (le_of_not_gt hx)] at h
    exact abs_le.mpr ⟨by linarith [h.2.1,pow_nonneg (sq_nonneg (cos x)) m],by linarith [h.2.2]⟩

private theorem sign_test (S : ℕ → Finset ℕ) (θ w : ℕ → ℕ → ℝ) (L : ℕ → ℝ)
    (hw : ∀ k p, 0 ≤ w k p)
    (modes : ∀ j : ℤ, (fun k => ∑ p ∈ S k, w k p * sin ((2*j+1) * θ k p)) =o[atTop] L)
    (upper : ∀ r : ℕ, 0 < r → ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      ∑ p ∈ S k, w k p * cos (2*r*θ k p) ≤ ε * |L k|)
    (mass : (fun k => ∑ p ∈ S k, w k p) ~[atTop] L) :
    (fun k => ∑ p ∈ S k, w k p * (1 - 2 * (if sin (θ k p) < 0 then 1 else 0))) =o[atTop] L := by
  have hb : ∀ᶠ k in atTop, ∑ p ∈ S k, w k p ≤ 2 * |L k| := by
    filter_upwards [mass.isLittleO.def (by norm_num : (0:ℝ)<1)] with k h
    simp only [Pi.sub_apply,Real.norm_eq_abs,one_mul] at h
    linarith [(abs_le.mp h).2,le_abs_self (L k)]
  rw [isLittleO_iff]
  intro ε he
  obtain ⟨m,hm⟩ := concentration S θ w L hw hb upper (ε/2) (by positivity)
  obtain ⟨P,hP⟩ := amplifier m
  filter_upwards [hm,(polynomial_test S θ w L modes P).def (half_pos he)] with k h h'
  simp only [Real.norm_eq_abs] at h' ⊢
  have err : |(∑ p ∈ S k, w k p * (1 - 2 * (if sin (θ k p) < 0 then 1 else 0))) -
      ∑ p ∈ S k, w k p * (sin (θ k p) * P.eval (cos (θ k p)^2))| ≤ ε/2 * |L k| := by
    rw [← Finset.sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    apply le_trans _ h
    apply sum_le_sum
    intro p _
    rw [← mul_sub,abs_mul,abs_of_nonneg (hw k p)]
    exact mul_le_mul_of_nonneg_left (sign_error hP _) (hw k p)
  exact abs_le.mpr ⟨by linarith [(abs_le.mp err).1,(abs_le.mp h').1],
    by linarith [(abs_le.mp err).2,(abs_le.mp h').2]⟩

private theorem prime_mass :
    (fun k : ℕ => ∑ p ∈ Nat.primesLE (2*k), (1:ℝ)/p) ~[atTop]
    (fun k => log (log ((2*k : ℕ):ℝ))) := by
  obtain ⟨C,hC⟩ := mertens_bound
  have ht : Tendsto (fun k : ℕ => (2*k : ℕ)) atTop atTop :=
    tendsto_atTop_mono (fun k => by change k ≤ 2*k; omega) tendsto_id
  have hl : Tendsto (fun k : ℕ => log (log ((2*k : ℕ):ℝ))) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp ht))
  unfold IsEquivalent
  rw [isLittleO_iff]
  intro ε he
  filter_upwards [ht.eventually (eventually_ge_atTop 2),hl.eventually (eventually_ge_atTop (C/ε))]
    with k hk hh
  simp only [Pi.sub_apply,Real.norm_eq_abs]
  apply (hC _ hk).trans
  rw [mul_comm]
  exact (div_le_iff₀ he).mp (hh.trans (le_abs_self _))

/-- Cancellation for each fixed odd sine frequency. -/
def H1 : Prop := ∀ j : ℤ,
  (fun k : ℕ => ∑ p ∈ Nat.primesLE (2*k),
    (1:ℝ)/p * sin ((2*j+1) * (2*π*((2*k : ℕ):ℝ)/p))) =o[atTop]
      (fun k => log (log ((2*k : ℕ):ℝ)))

/-- Only the upper side is required for the nonzero even cosines. -/
def H2 : Prop := ∀ r : ℕ, 0 < r → ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
  ∑ p ∈ Nat.primesLE (2*k), (1:ℝ)/p * cos (2*r*(2*π*((2*k : ℕ):ℝ)/p))
    ≤ ε * |log (log ((2*k : ℕ):ℝ))|

theorem main : H1 → H2 → OMA.R_Erdos726_erdos_726_R2.H1 := by
  intro hs hc
  let S (k : ℕ) := Nat.primesLE (2*k)
  let θ (k p : ℕ) := 2*π*((2*k : ℕ):ℝ)/p
  let w (_ p : ℕ) : ℝ := 1/p
  let L (k : ℕ) := log (log ((2*k : ℕ):ℝ))
  let F (k : ℕ) := ∑ p ∈ (range (2*k+1)).filter
    (fun p : ℕ => p.Prime ∧ (p:ℝ)/2 < (((2*k)%p:ℕ):ℝ)), (1:ℝ)/p
  have identity (k : ℕ) :
      (∑ p ∈ S k, w k p * (1 - 2 * (if sin (θ k p) < 0 then 1 else 0))) =
      (∑ p ∈ S k, w k p) - 2 * F k := by
    have ff : F k = ∑ p ∈ S k with ((p:ℕ):ℝ)/2 < (((2*k)%p:ℕ):ℝ), w k p := by
      unfold F S w
      rw [Nat.primesLE_eq_filter_range,filter_filter]
    rw [ff,sum_filter,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply sum_congr rfl
    intro p hp
    have pos := (Nat.mem_primesLE.mp hp).2.pos
    unfold θ
    simp only [← residue_sign (2*k) p pos]
    split_ifs <;> ring
  have test := sign_test S θ w L (by intros; unfold w; positivity) hs hc prime_mass
  change F ~[atTop] (fun k => L k / 2)
  unfold IsEquivalent
  rw [isLittleO_iff]
  intro ε he
  filter_upwards [test.def (half_pos he),prime_mass.isLittleO.def (half_pos he)] with k ht hm
  rw [Real.norm_eq_abs,identity] at ht
  change |(∑ p ∈ S k, w k p) - 2 * F k| ≤ ε / 2 * ‖L k‖ at ht
  change ‖(∑ p ∈ S k, w k p) - L k‖ ≤ ε / 2 * ‖L k‖ at hm
  simp only [Real.norm_eq_abs] at ht hm
  simp only [Pi.sub_apply,Real.norm_eq_abs,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact abs_le.mpr ⟨by linarith [(abs_le.mp ht).2,(abs_le.mp hm).1],
    by linarith [(abs_le.mp ht).1,(abs_le.mp hm).2]⟩

end OMA.R_Erdos726_erdos_726_R2_H1_R1
