import OMAReductions.R_Erdos244_erdos_244_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

-- The sieve is reused from Erdos244.erdos_244.variants.Romanoff.R1.H2.

open Real

open scoped Classical

namespace OMALib.Mertens

open Real Finset

theorem a7 (N : ℕ) :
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

theorem aa {p : ℕ} (hp : p.Prime) (N : ℕ) :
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

theorem ae (N p : ℕ) (hp : 0 < p) :
    (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := by
  have h := Nat.lt_div_mul_add (a := N) hp
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have h2 : (N : ℝ) < ((N / p : ℕ) : ℝ) * p + p := by exact_mod_cast h
  rw [div_sub_one hp'.ne', div_le_iff₀ hp']
  linarith

theorem br (N : ℕ) : log (N.factorial : ℝ) ≤ N * log N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  rw [← log_pow]
  apply log_le_log (by exact_mod_cast Nat.factorial_pos N)
  exact_mod_cast Nat.factorial_le_pow N

theorem bs (N : ℕ) : N * log N - N ≤ log (N.factorial : ℝ) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have h := pow_div_factorial_le_exp (N : ℝ) (Nat.cast_nonneg N) N
  have hf : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  have hNp : (0 : ℝ) < (N : ℝ) ^ N := by positivity
  have h2 := log_le_log (by positivity) h
  rw [log_exp, log_div hNp.ne' hf.ne', log_pow] at h2
  linarith

theorem ad :
    Summable (fun n : ℕ => log n / ((n : ℝ) * ((n : ℝ) - 1))) := by
  have hs : Summable (fun n : ℕ => 4 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    (summable_nat_rpow_inv.mpr (by norm_num)).mul_left 4
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hs
  · rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n <;> simp
    · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
      apply div_nonneg (log_nonneg (by linarith))
      nlinarith
  · rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n <;> simp
    · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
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

theorem sum_log_div_le_nat (N : ℕ) :
    ∑ p ∈ Nat.primesLE N, log p / p ≤ log N + log 4 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [Nat.primesLE_zero, sum_empty, Nat.cast_zero, log_zero, zero_add]
    exact log_nonneg (by norm_num)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have key : ∑ p ∈ Nat.primesLE N, log p * ((N : ℝ) / p - 1) ≤ log (N.factorial : ℝ) := by
    rw [a7]
    apply sum_le_sum
    intro p hp
    have hpp := (Nat.mem_primesLE.mp hp).2
    have hl : 0 ≤ log p := log_nonneg (by exact_mod_cast hpp.one_lt.le)
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_right _ hl
    calc (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := ae N p hpp.pos
      _ ≤ _ := by exact_mod_cast aa hpp N
  have hsplit : ∑ p ∈ Nat.primesLE N, log p * ((N : ℝ) / p - 1) =
      N * ∑ p ∈ Nat.primesLE N, log p / p - Chebyshev.theta N := by
    rw [Chebyshev.theta_eq_sum_primesLE_log, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro p _
    ring
  have hth := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  have hf := br N
  rw [hsplit] at key
  have : (N : ℝ) * ∑ p ∈ Nat.primesLE N, log p / p ≤ N * (log N + log 4) := by
    nlinarith
  exact le_of_mul_le_mul_left this hNr

noncomputable def primePowerConst : ℝ := ∑' n : ℕ, log n / ((n : ℝ) * ((n : ℝ) - 1))

theorem af (s : Finset ℕ) :
    ∑ p ∈ s, log p / ((p : ℝ) * ((p : ℝ) - 1)) ≤ primePowerConst := by
  apply ad.sum_le_tsum s
  intro n _
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n <;> simp
  · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
    apply div_nonneg (log_nonneg (by linarith))
    nlinarith

theorem bh (N : ℕ) :
    log N - 1 - primePowerConst ≤ ∑ p ∈ Nat.primesLE N, log p / p := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have := af ∅
    simp at this ⊢
    linarith
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have key : log (N.factorial : ℝ) ≤
      ∑ p ∈ Nat.primesLE N, log p * ((N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1))) := by
    rw [a7]
    apply sum_le_sum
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
    rw [← sum_add_distrib, mul_sum]
    apply sum_congr rfl
    intro p _
    ring
  rw [hsplit] at key
  have hK := af (Nat.primesLE N)
  have hf := bs N
  have : (N : ℝ) * (log N - 1 - primePowerConst) ≤ N * ∑ p ∈ Nat.primesLE N, log p / p := by
    nlinarith
  exact le_of_mul_le_mul_left this hNr

theorem aq : 0 ≤ primePowerConst := by
  have := af ∅
  simpa using this

noncomputable def b6 : ℝ := log 4 + 1 + primePowerConst

theorem ab (N : ℕ) :
    |∑ p ∈ Nat.primesLE N, log p / p - log N| ≤ b6 := by
  have h1 := sum_log_div_le_nat N
  have h2 := bh N
  have h3 := aq
  have h4 : 0 ≤ log 4 := log_nonneg (by norm_num)
  rw [abs_le]; unfold b6; constructor <;> linarith

theorem a8 (x : ℝ) (hx : 1 ≤ x) :
    log ⌊x⌋₊ ≤ log x ∧ log x ≤ log ⌊x⌋₊ + log 2 := by
  have hN1 : 1 ≤ ⌊x⌋₊ := Nat.one_le_floor_iff _ |>.mpr hx
  have hN : (1 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast hN1
  have hle : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hlt : x < ⌊x⌋₊ + 1 := Nat.lt_floor_add_one x
  constructor
  · exact log_le_log (by linarith) hle
  · rw [← log_mul (by linarith) (by norm_num)]
    apply log_le_log (by linarith)
    linarith

theorem abs_sum_log_div_sub_log_le (x : ℝ) (hx : 1 ≤ x) :
    |∑ p ∈ Nat.primesLE ⌊x⌋₊, log p / p - log x| ≤ b6 + log 2 := by
  have h := ab ⌊x⌋₊
  obtain ⟨h1, h2⟩ := a8 x hx
  have h3 : 0 ≤ log 2 := log_nonneg (by norm_num)
  rw [abs_le] at h ⊢
  constructor <;> linarith [h.1, h.2]

theorem ci (N : ℕ) (f : ℕ → ℝ) :
    ∑ p ∈ Nat.primesLE (N + 1), f p =
      (∑ p ∈ Nat.primesLE N, f p) + if (N + 1).Prime then f (N + 1) else 0 := by
  rw [Nat.primesLE_succ]
  split_ifs with h
  · rw [sum_insert, add_comm]
    intro hm
    have := (Nat.mem_primesLE.mp hm).1
    omega
  · simp

theorem ck (N : ℕ) :
    (∑ p ∈ Nat.primesLE (N + 1), (1 : ℝ) / p) - ∑ p ∈ Nat.primesLE N, (1 : ℝ) / p =
      ((∑ p ∈ Nat.primesLE (N + 1), log p / p) - ∑ p ∈ Nat.primesLE N, log p / p) /
        log ((N + 1 : ℕ) : ℝ) := by
  rw [ci, ci]
  split_ifs with h
  · have hl : 0 < log ((N + 1 : ℕ) : ℝ) :=
      log_pos (by exact_mod_cast h.one_lt)
    field_simp
    ring
  · simp

theorem ar {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb1 : b ≤ a + 1) :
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

noncomputable def cx (N : ℕ) : ℝ :=
  (∑ p ∈ Nat.primesLE N, (1 : ℝ) / p) - log (log N) -
    ((∑ p ∈ Nat.primesLE N, log p / p) - log N) / log N

theorem b7 (N : ℕ) (hN : 2 ≤ N) :
    |cx (N + 1) - cx N| ≤
      (b6 + 1) * (1 / log N - 1 / log ((N + 1 : ℕ) : ℝ)) := by
  set a := log N with ha_def
  set b := log ((N + 1 : ℕ) : ℝ) with hb_def
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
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
  have hstep : F1 - F0 = (S1 - S0) / b := ck N
  have hR : |S0 - a| ≤ b6 := ab N
  have hdiff : cx (N + 1) - cx N =
      (S0 - a) * (1 / a - 1 / b) + ((b - a) / b - (log b - log a)) := by
    have e : cx (N + 1) - cx N =
        (F1 - F0) - (log b - log a) - (S1 - b) / b + (S0 - a) / a := by
      simp only [cx]
      ring
    rw [e, hstep]
    field_simp
    ring
  have hE := ar ha hab hb1
  have hpos : 0 ≤ 1 / a - 1 / b := by
    rw [sub_nonneg]; exact one_div_le_one_div_of_le ha hab
  rw [hdiff]
  calc |(S0 - a) * (1 / a - 1 / b) + ((b - a) / b - (log b - log a))|
      ≤ |(S0 - a) * (1 / a - 1 / b)| + |(b - a) / b - (log b - log a)| := abs_add_le _ _
    _ ≤ b6 * (1 / a - 1 / b) + (1 / a - 1 / b) := by
      rw [abs_mul, abs_of_nonneg hpos]
      gcongr
    _ = (b6 + 1) * (1 / a - 1 / b) := by ring

theorem bc (N : ℕ) (hN : 2 ≤ N) :
    |cx N - cx 2| ≤ (b6 + 1) * (1 / log 2 - 1 / log N) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hs := b7 n hn
    calc |cx (n + 1) - cx 2|
        = |(cx (n + 1) - cx n) + (cx n - cx 2)| := by ring_nf
      _ ≤ |cx (n + 1) - cx n| + |cx n - cx 2| := abs_add_le _ _
      _ ≤ _ := add_le_add hs ih
      _ = _ := by push_cast; ring

noncomputable def bt : ℝ :=
  |cx 2| + (2 * b6 + 1) / log 2

theorem a9 : 0 ≤ b6 := by
  have := aq
  have h4 : 0 ≤ log 4 := log_nonneg (by norm_num)
  unfold b6; linarith

theorem ac (N : ℕ) (hN : 2 ≤ N) :
    |∑ p ∈ Nat.primesLE N, (1 : ℝ) / p - log (log N)| ≤ bt := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  have hlN : log 2 ≤ log N := log_le_log (by norm_num) hN2
  have hlN0 : 0 < log N := by linarith
  have hG := bc N hN
  have hR := ab N
  have hC := a9
  have e : ∑ p ∈ Nat.primesLE N, (1 : ℝ) / p - log (log N) =
      cx 2 + (cx N - cx 2) +
        ((∑ p ∈ Nat.primesLE N, log p / p) - log N) / log N := by
    rw [show cx 2 + (cx N - cx 2) = cx N by ring]
    unfold cx; ring
  rw [e]
  have h1 : |((∑ p ∈ Nat.primesLE N, log p / p) - log N) / log N| ≤
      b6 / log 2 := by
    rw [abs_div, abs_of_pos hlN0]
    calc _ ≤ b6 / log N := div_le_div_of_nonneg_right hR hlN0.le
      _ ≤ b6 / log 2 := div_le_div_of_nonneg_left hC hl2 hlN
  have h2 : (b6 + 1) * (1 / log 2 - 1 / log N) ≤
      (b6 + 1) / log 2 := by
    have : 0 ≤ 1 / log N := by positivity
    have : (b6 + 1) * (1 / log 2 - 1 / log N) ≤
        (b6 + 1) * (1 / log 2) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith); linarith
    rw [div_eq_mul_one_div (b6 + 1)]
    exact this
  have h3 : bt =
      |cx 2| + (b6 + 1) / log 2 + b6 / log 2 := by
    unfold bt; ring
  rw [h3]
  calc _ ≤ |cx 2 + (cx N - cx 2)| +
        |((∑ p ∈ Nat.primesLE N, log p / p) - log N) / log N| := abs_add_le _ _
    _ ≤ |cx 2| + |cx N - cx 2| +
        |((∑ p ∈ Nat.primesLE N, log p / p) - log N) / log N| := by
      gcongr; exact abs_add_le _ _
    _ ≤ _ := by linarith

theorem bu (x : ℝ) (hx : 2 ≤ x) :
    log (log ⌊x⌋₊) ≤ log (log x) ∧
      log (log x) ≤ log (log ⌊x⌋₊) + 1 := by
  have hN2 : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have hN2r : (2 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast hN2
  have hlN : log 2 ≤ log ⌊x⌋₊ := log_le_log (by norm_num) hN2r
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  have hlN0 : 0 < log ⌊x⌋₊ := by linarith
  obtain ⟨h1, h2⟩ := a8 x (by linarith)
  have hlx : 0 < log x := by linarith
  constructor
  · exact log_le_log hlN0 h1
  · have hq := log_le_sub_one_of_pos (div_pos hlx hlN0)
    rw [log_div hlx.ne' hlN0.ne'] at hq
    have : log x / log ⌊x⌋₊ - 1 ≤ 1 := by
      rw [div_sub_one hlN0.ne', div_le_iff₀ hlN0]; linarith
    linarith

noncomputable def mertens2Const : ℝ := bt + 1

theorem ag (x : ℝ) (hx : 2 ≤ x) :
    |∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / p - log (log x)| ≤ mertens2Const := by
  have hN2 : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have h := ac ⌊x⌋₊ hN2
  obtain ⟨h1, h2⟩ := bu x hx
  unfold mertens2Const
  rw [abs_le] at h ⊢
  constructor <;> linarith [h.1, h.2]

theorem au {p : ℕ} (hp : p.Prime) :
    -(1 / (p : ℝ)) - log p / ((p : ℝ) * ((p : ℝ) - 1)) / log 2 ≤
        log (1 - 1 / (p : ℝ)) ∧
      log (1 - 1 / (p : ℝ)) ≤ -(1 / (p : ℝ)) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hpos : 0 < 1 - 1 / (p : ℝ) := by
    have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    linarith
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  constructor
  · have h := one_sub_inv_le_log_of_pos hpos
    have e : 1 - (1 - 1 / (p : ℝ))⁻¹ = -(1 / (p : ℝ)) - 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
      have : (p : ℝ) - 1 ≠ 0 := by linarith
      have : (p : ℝ) ≠ 0 := by linarith
      field_simp
      ring
    rw [e] at h
    have hden : 0 < (p : ℝ) * ((p : ℝ) - 1) := by nlinarith
    have hlp : log 2 ≤ log p := log_le_log (by norm_num) hp2
    have : 1 / ((p : ℝ) * ((p : ℝ) - 1)) ≤
        log p / ((p : ℝ) * ((p : ℝ) - 1)) / log 2 := by
      rw [div_div, div_le_div_iff₀ hden (by positivity)]
      nlinarith
    linarith
  · have h := log_le_sub_one_of_pos hpos
    linarith

theorem prod_one_sub_inv_bounds (z : ℝ) (hz : 2 ≤ z) :
    exp (-(mertens2Const + primePowerConst / log 2)) / log z ≤
        ∏ p ∈ Nat.primesLE ⌊z⌋₊, (1 - 1 / (p : ℝ)) ∧
      ∏ p ∈ Nat.primesLE ⌊z⌋₊, (1 - 1 / (p : ℝ)) ≤ exp mertens2Const / log z := by
  have hlz : 0 < log z := log_pos (by linarith)
  have hne : ∀ p ∈ Nat.primesLE ⌊z⌋₊, (1 - 1 / (p : ℝ)) ≠ 0 := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
    have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    intro h; linarith
  have hPpos : 0 < ∏ p ∈ Nat.primesLE ⌊z⌋₊, (1 - 1 / (p : ℝ)) := by
    apply prod_pos
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
    have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    linarith
  have hlogP := log_prod (s := Nat.primesLE ⌊z⌋₊) (f := fun p => (1 - 1 / (p : ℝ))) hne
  have hup : log (∏ p ∈ Nat.primesLE ⌊z⌋₊, (1 - 1 / (p : ℝ))) ≤
      -∑ p ∈ Nat.primesLE ⌊z⌋₊, (1 : ℝ) / p := by
    rw [hlogP, ← sum_neg_distrib]
    exact sum_le_sum fun p hp => (au (Nat.mem_primesLE.mp hp).2).2
  have hlo : -∑ p ∈ Nat.primesLE ⌊z⌋₊, (1 : ℝ) / p - primePowerConst / log 2 ≤
      log (∏ p ∈ Nat.primesLE ⌊z⌋₊, (1 - 1 / (p : ℝ))) := by
    rw [hlogP]
    have hK := af (Nat.primesLE ⌊z⌋₊)
    have hl2 : 0 < log 2 := log_pos (by norm_num)
    have hK' : ∑ p ∈ Nat.primesLE ⌊z⌋₊, log p / ((p : ℝ) * ((p : ℝ) - 1)) / log 2 ≤
        primePowerConst / log 2 := by
      rw [← sum_div]; exact div_le_div_of_nonneg_right hK hl2.le
    have hs := sum_le_sum (s := Nat.primesLE ⌊z⌋₊) fun p hp =>
      (au (Nat.mem_primesLE.mp hp).2).1
    rw [sum_sub_distrib, sum_neg_distrib] at hs
    linarith
  have hM := ag z hz
  rw [abs_le] at hM
  have hexp : ∀ t : ℝ, exp t / log z = exp (t - log (log z)) := by
    intro t
    rw [exp_sub, exp_log hlz]
  rw [hexp, hexp, ← exp_log hPpos]
  constructor
  · apply exp_le_exp.mpr; linarith [hM.1, hM.2]
  · apply exp_le_exp.mpr; linarith [hM.1, hM.2]

end OMALib.Mertens

open scoped Classical
open Finset

namespace OMALib.Sieve

variable {ι : Type*} [DecidableEq ι]

noncomputable def hFun (g : ι → ℝ) (p : ι) : ℝ := g p / (1 - g p)

noncomputable def cy (g : ι → ℝ) (D : Finset (Finset ι)) : ℝ :=
  ∑ S ∈ D, ∏ p ∈ S, hFun g p

noncomputable def b8 (g : ι → ℝ) (D : Finset (Finset ι)) (S : Finset ι) : ℝ :=
  (-1) ^ S.card * (∏ p ∈ S, (g p)⁻¹) / cy g D * ∑ T ∈ D with S ⊆ T, ∏ p ∈ T, hFun g p

theorem ak {U T : Finset ι} (hUT : U ⊆ T) :
    ∑ S ∈ T.powerset with U ⊆ S, ((-1 : ℝ)) ^ S.card = if T = U then (-1) ^ U.card else 0 := by
  have h1 : ∑ S ∈ T.powerset with U ⊆ S, ((-1 : ℝ)) ^ S.card
      = ∑ V ∈ (T \ U).powerset, (-1 : ℝ) ^ U.card * (-1) ^ V.card := by
    refine sum_nbij' (fun S => S \ U) (fun V => U ∪ V) ?_ ?_ ?_ ?_ ?_
    · intro S hS
      simp only [mem_filter, mem_powerset, coe_filter, mem_coe] at hS ⊢
      exact sdiff_subset_sdiff hS.1 le_rfl
    · intro V hV
      simp only [mem_filter, mem_powerset, coe_filter, mem_coe] at hV ⊢
      refine ⟨union_subset hUT (hV.trans sdiff_subset), subset_union_left⟩
    · intro S hS
      simp only [mem_filter, mem_powerset, coe_filter, mem_coe] at hS
      exact union_sdiff_of_subset hS.2
    · intro V hV
      simp only [mem_powerset, mem_coe] at hV
      have : Disjoint U V := by
        rw [disjoint_iff_ne]; intro a ha b hb hab; subst hab
        have := hV hb; simp at this; exact this.2 ha
      exact union_sdiff_cancel_left this
    · intro S hS
      simp only [mem_filter, mem_powerset, coe_filter, mem_coe] at hS
      rw [← pow_add, add_comm, card_sdiff_add_card_eq_card hS.2]
  have h2 : ∑ V ∈ (T \ U).powerset, ((-1 : ℝ)) ^ V.card = if T \ U = ∅ then 1 else 0 := by
    have := congrArg (Int.cast : ℤ → ℝ) (sum_powerset_neg_one_pow_card (x := T \ U))
    push_cast at this
    rw [this]
  rw [h1, ← mul_sum, h2]
  have : T \ U = ∅ ↔ T = U := by
    constructor
    · intro h; exact Subset.antisymm (sdiff_eq_empty_iff_subset.mp h) hUT
    · intro h; subst h; simp
  by_cases hT : T = U
  · simp [hT]
  · rw [if_neg (by rwa [this]), if_neg hT, mul_zero]

section Abstract

variable {Q : Finset ι} {g : ι → ℝ} {D : Finset (Finset ι)}

theorem cz (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1) {p : ι} (hp : p ∈ Q) :
    0 < hFun g p := div_pos (hg0 p hp) (by linarith [hg1 p hp])

theorem b9 (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1) {S : Finset ι}
    (hS : S ⊆ Q) : 0 < ∏ p ∈ S, hFun g p :=
  prod_pos fun p hp => cz hg0 hg1 (hS hp)

theorem b0 (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1)
    (hDQ : ∀ S ∈ D, S ⊆ Q) (hemp : ∅ ∈ D) : 1 ≤ cy g D := by
  unfold cy
  have := single_le_sum (f := fun S => ∏ p ∈ S, hFun g p)
    (fun S hS => (b9 hg0 hg1 (hDQ S hS)).le) hemp
  simpa using this

theorem av (hg0 : ∀ p ∈ Q, 0 < g p) {S : Finset ι} (hS : S ⊆ Q) :
    b8 g D S * ∏ p ∈ S, g p
      = (-1) ^ S.card / cy g D * ∑ T ∈ D with S ⊆ T, ∏ p ∈ T, hFun g p := by
  unfold b8
  have h : (∏ p ∈ S, (g p)⁻¹) * ∏ p ∈ S, g p = 1 := by
    rw [← prod_mul_distrib]
    exact prod_eq_one fun p hp => inv_mul_cancel₀ (hg0 p (hS hp)).ne'
  calc _ = (-1) ^ S.card / cy g D * (∑ T ∈ D with S ⊆ T, ∏ p ∈ T, hFun g p) *
        ((∏ p ∈ S, (g p)⁻¹) * ∏ p ∈ S, g p) := by ring
    _ = _ := by rw [h, mul_one]

theorem c0 (hg0 : ∀ p ∈ Q, 0 < g p) (hDQ : ∀ S ∈ D, S ⊆ Q)
    (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D) (U : Finset ι) :
    ∑ S ∈ D with U ⊆ S, b8 g D S * ∏ p ∈ S, g p
      = if U ∈ D then (-1) ^ U.card * (∏ p ∈ U, hFun g p) / cy g D else 0 := by
  set G := cy g D
  set hS : Finset ι → ℝ := fun T => ∏ p ∈ T, hFun g p
  have e1 : ∑ S ∈ D with U ⊆ S, b8 g D S * ∏ p ∈ S, g p
      = ∑ S ∈ D, ∑ T ∈ D, if U ⊆ S ∧ S ⊆ T then (-1) ^ S.card / G * hS T else 0 := by
    rw [sum_filter]
    refine sum_congr rfl fun S hSD => ?_
    by_cases hU : U ⊆ S
    · rw [if_pos hU, av hg0 (hDQ S hSD), mul_sum, sum_filter]
      refine sum_congr rfl fun T _ => ?_
      by_cases hST : S ⊆ T <;> simp [hU, hST, hS, G]
    · rw [if_neg hU]; symm
      exact sum_eq_zero fun T _ => by simp [hU]
  rw [e1, sum_comm]
  have e2 : ∀ T ∈ D, (∑ S ∈ D, if U ⊆ S ∧ S ⊆ T then (-1) ^ S.card / G * hS T else 0)
      = if T = U then (-1) ^ U.card / G * hS U else 0 := by
    intro T hT
    rw [← sum_filter]
    by_cases hUT : U ⊆ T
    · have hf : D.filter (fun S => U ⊆ S ∧ S ⊆ T) = T.powerset.filter (fun S => U ⊆ S) := by
        ext S; simp only [mem_filter, mem_powerset]
        constructor
        · rintro ⟨_, h1, h2⟩; exact ⟨h2, h1⟩
        · rintro ⟨h2, h1⟩; exact ⟨hdown T hT S h2, h1, h2⟩
      rw [hf, ← sum_mul, ← sum_div, ak hUT]
      by_cases hTU : T = U
      · subst hTU; simp
      · simp [hTU]
    · have hTU : T ≠ U := by rintro rfl; exact hUT le_rfl
      rw [if_neg hTU]
      refine sum_eq_zero fun S hS' => ?_
      simp only [mem_filter] at hS'
      exact absurd (hS'.2.1.trans hS'.2.2) hUT
  rw [sum_congr rfl e2, sum_ite_eq']
  split_ifs <;> ring

theorem ca (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1) {S₁ S₂ : Finset ι}
    (h₁ : S₁ ⊆ Q) (h₂ : S₂ ⊆ Q) :
    ∏ p ∈ S₁ ∪ S₂, g p = (∏ p ∈ S₁, g p) * (∏ p ∈ S₂, g p) *
      ∑ U ∈ Q.powerset, if U ⊆ S₁ ∧ U ⊆ S₂ then (∏ p ∈ U, hFun g p)⁻¹ else 0 := by
  have hinv : (∏ p ∈ S₁ ∩ S₂, g p)⁻¹ = ∑ U ∈ (S₁ ∩ S₂).powerset, (∏ p ∈ U, hFun g p)⁻¹ := by
    rw [← prod_inv_distrib]
    have : ∀ p ∈ S₁ ∩ S₂, (g p)⁻¹ = 1 + (hFun g p)⁻¹ := by
      intro p hp
      have hp' : p ∈ Q := h₁ (mem_inter.mp hp).1
      have a := hg0 p hp'; have b := hg1 p hp'
      unfold hFun; rw [inv_div]; field_simp; ring
    rw [prod_congr rfl this, prod_one_add]
    exact sum_congr rfl fun U _ => by rw [prod_inv_distrib]
  have hsum : ∑ U ∈ Q.powerset, (if U ⊆ S₁ ∧ U ⊆ S₂ then (∏ p ∈ U, hFun g p)⁻¹ else 0)
      = ∑ U ∈ (S₁ ∩ S₂).powerset, (∏ p ∈ U, hFun g p)⁻¹ := by
    rw [← sum_filter]
    congr 1
    ext U; simp only [mem_filter, mem_powerset, subset_inter_iff]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨h.1.trans h₁, h⟩
  have hne : (∏ p ∈ S₁ ∩ S₂, g p) ≠ 0 :=
    (prod_pos fun p hp => hg0 p (h₁ (mem_inter.mp hp).1)).ne'
  rw [hsum, ← hinv, ← prod_union_inter (s₁ := S₁) (s₂ := S₂)]
  field_simp

theorem bv (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1)
    (hDQ : ∀ S ∈ D, S ⊆ Q) (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D) (hemp : ∅ ∈ D) :
    ∑ S₁ ∈ D, ∑ S₂ ∈ D, b8 g D S₁ * b8 g D S₂ * ∏ p ∈ S₁ ∪ S₂, g p
      = 1 / cy g D := by
  set G := cy g D with hG
  set a : Finset ι → ℝ := fun S => b8 g D S * ∏ p ∈ S, g p
  set w : Finset ι → ℝ := fun U => (∏ p ∈ U, hFun g p)⁻¹
  have hG1 : 1 ≤ G := b0 hg0 hg1 hDQ hemp
  have e1 : ∀ S₁ ∈ D, ∀ S₂ ∈ D,
      b8 g D S₁ * b8 g D S₂ * ∏ p ∈ S₁ ∪ S₂, g p
        = ∑ U ∈ Q.powerset, w U * ((if U ⊆ S₁ then a S₁ else 0) * (if U ⊆ S₂ then a S₂ else 0)) := by
    intro S₁ h₁ S₂ h₂
    rw [ca hg0 hg1 (hDQ _ h₁) (hDQ _ h₂), mul_sum, mul_sum]
    refine sum_congr rfl fun U _ => ?_
    by_cases u1 : U ⊆ S₁ <;> by_cases u2 : U ⊆ S₂ <;> simp [u1, u2, a, w] <;> ring
  rw [sum_congr rfl fun S₁ h₁ => sum_congr rfl fun S₂ h₂ => e1 S₁ h₁ S₂ h₂]
  have eswap : ∑ S₁ ∈ D, ∑ S₂ ∈ D, ∑ U ∈ Q.powerset,
      w U * ((if U ⊆ S₁ then a S₁ else 0) * (if U ⊆ S₂ then a S₂ else 0))
      = ∑ U ∈ Q.powerset, w U * ((∑ S ∈ D with U ⊆ S, a S) * (∑ S ∈ D with U ⊆ S, a S)) := by
    simp_rw [sum_filter, sum_mul_sum, mul_sum]
    conv_lhs => arg 2; ext S₁; rw [sum_comm]
    rw [sum_comm]
  rw [eswap]
  have hy : ∀ U, ∑ S ∈ D with U ⊆ S, a S
      = if U ∈ D then (-1) ^ U.card * (∏ p ∈ U, hFun g p) / G else 0 :=
    c0 hg0 hDQ hdown
  simp_rw [hy]
  have e3 : ∀ U ∈ Q.powerset, w U * ((if U ∈ D then (-1) ^ U.card * (∏ p ∈ U, hFun g p) / G else 0) *
      (if U ∈ D then (-1) ^ U.card * (∏ p ∈ U, hFun g p) / G else 0))
      = if U ∈ D then (∏ p ∈ U, hFun g p) / G ^ 2 else 0 := by
    intro U hU
    split_ifs with hUD
    · have hpos := b9 hg0 hg1 (hDQ U hUD)
      simp only [w]
      field_simp
      rw [← pow_mul, mul_comm (U.card) 2, pow_mul]; simp
    · simp
  rw [sum_congr rfl e3, ← sum_filter]
  have : Q.powerset.filter (fun U => U ∈ D) = D := by
    ext U; simp only [mem_filter, mem_powerset]
    exact ⟨fun h => h.2, fun h => ⟨hDQ U h, h⟩⟩
  rw [this, ← sum_div]
  change G / G ^ 2 = 1 / G
  field_simp

theorem ba (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1)
    (hDQ : ∀ S ∈ D, S ⊆ Q) (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D) (hemp : ∅ ∈ D)
    {S : Finset ι} (hS : S ∈ D) : |b8 g D S| ≤ 1 := by
  set G := cy g D with hG
  set hp : Finset ι → ℝ := fun T => ∏ p ∈ T, hFun g p
  have hG1 : 1 ≤ G := b0 hg0 hg1 hDQ hemp
  have hSQ := hDQ S hS
  have hnn : ∀ T ⊆ Q, 0 ≤ hp T := fun T hT => (b9 hg0 hg1 hT).le
  have hginv : 0 < ∏ p ∈ S, (g p)⁻¹ := prod_pos fun p h => inv_pos.mpr (hg0 p (hSQ h))
  have habs : |b8 g D S|
      = (∏ p ∈ S, (g p)⁻¹) * (∑ T ∈ D with S ⊆ T, hp T) / G := by
    unfold b8
    rw [abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos hginv, abs_of_pos (by linarith : (0:ℝ) < G),
      abs_of_nonneg (sum_nonneg fun T hT => hnn T (hDQ T (mem_filter.mp hT).1))]
    ring
  rw [habs, div_le_one (by linarith)]
  have key : ∀ T ∈ D.filter (fun T => S ⊆ T),
      (∏ p ∈ S, (g p)⁻¹) * hp T = ∑ W ∈ S.powerset, hp (W ∪ (T \ S)) := by
    intro T hT
    have hST := (mem_filter.mp hT).2
    have h1 : hp T = hp S * hp (T \ S) := by
      simp only [hp]; rw [mul_comm, prod_sdiff hST]
    have h2 : (∏ p ∈ S, (g p)⁻¹) * hp S = ∏ p ∈ S, (1 + hFun g p) := by
      simp only [hp]; rw [← prod_mul_distrib]
      refine prod_congr rfl fun p h => ?_
      have a := hg0 p (hSQ h); have b := hg1 p (hSQ h)
      have c : 1 - g p ≠ 0 := by linarith
      unfold hFun; field_simp; ring
    rw [h1, ← mul_assoc, h2, prod_one_add, sum_mul]
    refine sum_congr rfl fun W hW => ?_
    simp only [hp]
    rw [prod_union]
    exact disjoint_of_subset_left (mem_powerset.mp hW) disjoint_sdiff
  rw [mul_sum, sum_congr rfl key, sum_comm, ← sum_product']
  rw [← sum_image (s := S.powerset ×ˢ D.filter (fun T => S ⊆ T)) (g := fun x => x.1 ∪ (x.2 \ S))
    (f := hp)]
  · apply sum_le_sum_of_subset_of_nonneg
    · intro U hU
      simp only [mem_image, mem_product, mem_powerset, mem_filter] at hU
      obtain ⟨⟨W, T⟩, ⟨hW, hT, _⟩, rfl⟩ := hU
      exact hdown T hT _ (union_subset (hW.trans (by assumption)) sdiff_subset)
    · intro U hU _
      exact hnn U (hDQ U hU)
  · intro x hx y hy hxy
    simp only [coe_product, Set.mem_prod, mem_coe, mem_powerset, mem_filter] at hx hy
    simp only at hxy
    have e1 : x.1 = (x.1 ∪ (x.2 \ S)) ∩ S := by
      rw [union_inter_distrib_right, sdiff_inter_self, union_empty, inter_eq_left.mpr hx.1]
    have e2 : y.1 = (y.1 ∪ (y.2 \ S)) ∩ S := by
      rw [union_inter_distrib_right, sdiff_inter_self, union_empty, inter_eq_left.mpr hy.1]
    have f1 : x.2 = S ∪ (x.1 ∪ (x.2 \ S)) := by
      rw [← union_assoc, union_eq_left.mpr hx.1, union_sdiff_of_subset hx.2.2]
    have f2 : y.2 = S ∪ (y.1 ∪ (y.2 \ S)) := by
      rw [← union_assoc, union_eq_left.mpr hy.1, union_sdiff_of_subset hy.2.2]
    exact Prod.ext (by rw [e1, e2, hxy]) (by rw [f1, f2, hxy])

theorem bd (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1)
    (hDQ : ∀ S ∈ D, S ⊆ Q) (hemp : ∅ ∈ D) : b8 g D ∅ = 1 := by
  have hG1 : 1 ≤ cy g D := b0 hg0 hg1 hDQ hemp
  unfold b8
  simp only [card_empty, pow_zero, prod_empty, one_mul, empty_subset, filter_true_of_mem,
    implies_true]
  change 1 / cy g D * cy g D = 1
  field_simp

theorem aw {α : Type*} (A : Finset α) (E : α → Finset ι)
    (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1)
    (hDQ : ∀ S ∈ D, S ⊆ Q) (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D) (hemp : ∅ ∈ D)
    (X : ℝ) (r : Finset ι → ℝ)
    (hr : ∀ S ⊆ Q, ((A.filter (fun a => S ⊆ E a)).card : ℝ) = X * ∏ p ∈ S, g p + r S) :
    ((A.filter (fun a => Disjoint Q (E a))).card : ℝ)
      ≤ X / cy g D + ∑ S₁ ∈ D, ∑ S₂ ∈ D, |r (S₁ ∪ S₂)| := by
  set lam := b8 g D
  have step1 : ((A.filter (fun a => Disjoint Q (E a))).card : ℝ)
      ≤ ∑ a ∈ A, (∑ S ∈ D, if S ⊆ E a then lam S else 0) ^ 2 := by
    rw [card_filter]; push_cast
    refine sum_le_sum fun a _ => ?_
    split_ifs with hd
    · have : (∑ S ∈ D, if S ⊆ E a then lam S else 0) = lam ∅ := by
        have e := sum_ite_eq' D ∅ lam
        rw [if_pos hemp] at e
        rw [← e]
        refine sum_congr rfl fun S hS => ?_
        by_cases hS0 : S = ∅
        · subst hS0; simp
        · have : ¬ S ⊆ E a := by
            intro h
            apply hS0
            exact subset_empty.mp fun x hx =>
              (disjoint_left.mp hd (hDQ S hS hx) (h hx)).elim
          simp [this, hS0, Ne.symm hS0]
      have e1 : lam ∅ = 1 := bd hg0 hg1 hDQ hemp
      rw [this, e1]; norm_num
    · positivity
  have step2 : ∑ a ∈ A, (∑ S ∈ D, if S ⊆ E a then lam S else 0) ^ 2
      = ∑ S₁ ∈ D, ∑ S₂ ∈ D, lam S₁ * lam S₂ *
          ((A.filter (fun a => S₁ ∪ S₂ ⊆ E a)).card : ℝ) := by
    simp_rw [sq, sum_mul_sum, card_filter]
    push_cast
    rw [sum_comm]
    refine sum_congr rfl fun S₁ _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun S₂ _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun a _ => ?_
    by_cases h1 : S₁ ⊆ E a <;> by_cases h2 : S₂ ⊆ E a <;> simp [h1, h2, union_subset_iff]
  have step3 : ∑ S₁ ∈ D, ∑ S₂ ∈ D, lam S₁ * lam S₂ *
          ((A.filter (fun a => S₁ ∪ S₂ ⊆ E a)).card : ℝ)
      = X * (∑ S₁ ∈ D, ∑ S₂ ∈ D, lam S₁ * lam S₂ * ∏ p ∈ S₁ ∪ S₂, g p)
        + ∑ S₁ ∈ D, ∑ S₂ ∈ D, lam S₁ * lam S₂ * r (S₁ ∪ S₂) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun S₁ h₁ => ?_
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun S₂ h₂ => ?_
    rw [hr _ (union_subset (hDQ _ h₁) (hDQ _ h₂))]; ring
  have step4 : ∑ S₁ ∈ D, ∑ S₂ ∈ D, lam S₁ * lam S₂ * r (S₁ ∪ S₂)
      ≤ ∑ S₁ ∈ D, ∑ S₂ ∈ D, |r (S₁ ∪ S₂)| := by
    refine sum_le_sum fun S₁ h₁ => sum_le_sum fun S₂ h₂ => ?_
    have a1 := ba hg0 hg1 hDQ hdown hemp h₁
    have a2 := ba hg0 hg1 hDQ hdown hemp h₂
    calc lam S₁ * lam S₂ * r (S₁ ∪ S₂) ≤ |lam S₁ * lam S₂ * r (S₁ ∪ S₂)| := le_abs_self _
      _ = |lam S₁| * |lam S₂| * |r (S₁ ∪ S₂)| := by rw [abs_mul, abs_mul]
      _ ≤ 1 * 1 * |r (S₁ ∪ S₂)| := by gcongr
      _ = _ := by ring
  rw [bv hg0 hg1 hDQ hdown hemp] at step3
  calc _ ≤ _ := step1
    _ = _ := step2
    _ = _ := step3
    _ ≤ X / cy g D + ∑ S₁ ∈ D, ∑ S₂ ∈ D, |r (S₁ ∪ S₂)| := by
      rw [mul_one_div]; linarith

end Abstract

theorem bi (P : ℕ → Prop) [DecidablePred P] {m : ℕ} (hper : ∀ n, P n ↔ P (n % m)) (q : ℕ) :
    Nat.count P (m * q) = q * Nat.count P m := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hfun : (fun k => P (m * q + k)) = P := by
      funext k; apply propext
      rw [hper (m * q + k), hper k, Nat.mul_add_mod]
    rw [Nat.mul_succ, Nat.count_add, ih]
    have : Nat.count (fun k => P (m * q + k)) m = Nat.count P m := by
      simp_rw [hfun]
    rw [this]; ring

theorem ah (P : ℕ → Prop) [DecidablePred P] {m : ℕ} (hm : 0 < m)
    (hper : ∀ n, P n ↔ P (n % m)) (N : ℕ) :
    |(((range N).filter P).card : ℝ) - N * ((range m).filter P).card / m|
      ≤ ((range m).filter P).card := by
  rw [← Nat.count_eq_card_filter_range, ← Nat.count_eq_card_filter_range]
  set K := Nat.count P m
  have hN : N = m * (N / m) + N % m := (Nat.div_add_mod N m).symm
  have hc : Nat.count P N = (N / m) * K + Nat.count P (N % m) := by
    conv_lhs => rw [hN]
    rw [Nat.count_add, bi P hper]
    congr 1
    congr 1
    funext k; apply propext
    rw [hper (m * (N / m) + k), hper k, Nat.mul_add_mod]
  have hle : Nat.count P (N % m) ≤ K := Nat.count_monotone P (Nat.mod_lt N hm).le
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hsR : ((N % m : ℕ) : ℝ) < m := by exact_mod_cast Nat.mod_lt N hm
  have hNR : (N : ℝ) = m * ((N / m : ℕ) : ℝ) + ((N % m : ℕ) : ℝ) := by exact_mod_cast hN
  rw [hc, abs_le]
  push_cast
  have hleR : ((Nat.count P (N % m) : ℕ) : ℝ) ≤ K := by exact_mod_cast hle
  have hK0 : (0 : ℝ) ≤ K := by positivity
  have e : (N : ℝ) * K / m = ((N / m : ℕ) : ℝ) * K + ((N % m : ℕ) : ℝ) * K / m := by
    rw [hNR]; field_simp
  have h2 : ((N % m : ℕ) : ℝ) * K / m ≤ K := by
    rw [div_le_iff₀ hmR]; nlinarith
  have h3 : 0 ≤ ((N % m : ℕ) : ℝ) * K / m := by positivity
  rw [e]
  constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.count P (N % m))]

theorem az (F : ℕ → Prop) [DecidablePred F] {p : ℕ} (hp : 0 < p) (m : ℕ) :
    ((range (p * m)).filter F).card
      = ∑ j ∈ range p, ((range m).filter (fun t => F (j + p * t))).card := by
  have : ((range (p * m)).filter F).card
      = ((range p ×ˢ range m).filter (fun x => F (x.1 + p * x.2))).card := by
    refine card_nbij' (fun r => (r % p, r / p)) (fun x => x.1 + p * x.2) ?_ ?_ ?_ ?_
    · intro r hr
      simp only [coe_filter, mem_range, Set.mem_setOf_eq, mem_product] at hr ⊢
      refine ⟨⟨Nat.mod_lt _ hp, ?_⟩, by rw [Nat.mod_add_div]; exact hr.2⟩
      exact Nat.div_lt_of_lt_mul hr.1
    · intro x hx
      simp only [coe_filter, mem_range, Set.mem_setOf_eq, mem_product] at hx ⊢
      refine ⟨?_, hx.2⟩
      calc x.1 + p * x.2 < p + p * x.2 := by omega
        _ = p * (x.2 + 1) := by ring
        _ ≤ p * m := Nat.mul_le_mul_left _ hx.1.2
    · intro r _
      simp only [Nat.mod_add_div]
    · intro x hx
      simp only [coe_filter, mem_range, Set.mem_setOf_eq, mem_product] at hx
      simp only
      refine Prod.ext ?_ ?_
      · simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx.1.1]
      · simp only [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hx.1.1, zero_add]
  rw [this, card_filter, sum_product]
  refine sum_congr rfl fun j _ => ?_
  rw [card_filter]

theorem al (P : ℕ → Prop) [DecidablePred P] {m p : ℕ} (hm : 0 < m) (hpm : Nat.Coprime p m)
    (hper : ∀ n, P n ↔ P (n % m)) (j : ℕ) :
    ((range m).filter (fun t => P (j + p * t))).card = ((range m).filter P).card := by
  set f : ℕ → ℕ := fun t => (j + p * t) % m
  have hinj : Set.InjOn f (range m) := by
    intro t ht t' ht' h
    simp only [coe_range, Set.mem_Iio] at ht ht'
    have h1 : j + p * t ≡ j + p * t' [MOD m] := h
    have h2 := Nat.ModEq.add_left_cancel' j h1
    have h3 := Nat.ModEq.cancel_left_of_coprime (by rw [Nat.gcd_comm]; exact hpm) h2
    have := Nat.mod_eq_of_lt ht; have := Nat.mod_eq_of_lt ht'
    unfold Nat.ModEq at h3; omega
  have himg : (range m).image f = range m := by
    apply eq_of_subset_of_card_le
    · intro u hu
      simp only [mem_image, mem_range] at hu ⊢
      obtain ⟨t, _, rfl⟩ := hu
      exact Nat.mod_lt _ hm
    · rw [card_image_of_injOn hinj]
  have hfilt : (range m).filter (fun t => P (j + p * t)) = (range m).filter (fun t => P (f t)) := by
    refine filter_congr fun t _ => ?_
    simp only [f]; exact hper _
  have himg2 : (range m).filter P = ((range m).filter (fun t => P (f t))).image f := by
    ext u
    simp only [mem_filter, mem_image]
    constructor
    · rintro ⟨hu, hP⟩
      rw [← himg] at hu
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hu
      exact ⟨t, ⟨ht, hP⟩, rfl⟩
    · rintro ⟨t, ⟨ht, hP⟩, rfl⟩
      exact ⟨mem_range.mpr (Nat.mod_lt _ hm), hP⟩
  rw [hfilt, himg2, card_image_of_injOn (hinj.mono (filter_subset _ _))]

theorem ax (C : ℕ → ℕ → Prop) (hper : ∀ p n, C p n ↔ C p (n % p))
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ((range (∏ p ∈ S, p)).filter (fun r => ∀ p ∈ S, C p r)).card
      = ∏ p ∈ S, ((range p).filter (C p)).card := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hpS ih =>
    have hp := hS p (mem_insert_self p S)
    have hS' : ∀ q ∈ S, q.Prime := fun q hq => hS q (mem_insert_of_mem hq)
    have hm : 0 < ∏ q ∈ S, q := prod_pos fun q hq => (hS' q hq).pos
    have hcop : Nat.Coprime p (∏ q ∈ S, q) := Nat.Coprime.prod_right fun q hq =>
      (Nat.coprime_primes hp (hS' q hq)).mpr (fun h => hpS (h ▸ hq))
    rw [prod_insert hpS, prod_insert hpS, az (fun r => ∀ q ∈ insert p S, C q r) hp.pos, ← ih hS']
    have hperS : ∀ n, (∀ q ∈ S, C q n) ↔ (∀ q ∈ S, C q (n % ∏ q ∈ S, q)) := by
      intro n
      refine forall₂_congr fun q hq => ?_
      have := Nat.mod_mod_of_dvd n (dvd_prod_of_mem (fun i : ℕ => i) hq)
      rw [hper q (n % ∏ q ∈ S, q), this, ← hper q n]
    have step : ∀ j ∈ range p,
        ((range (∏ q ∈ S, q)).filter (fun t => ∀ q ∈ insert p S, C q (j + p * t))).card
          = if C p j then ((range (∏ q ∈ S, q)).filter (fun r => ∀ q ∈ S, C q r)).card else 0 := by
      intro j hj
      have hj' : ∀ t, C p (j + p * t) ↔ C p j := by
        intro t
        rw [hper p, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (mem_range.mp hj)]
      simp_rw [forall_mem_insert, hj']
      split_ifs with hc
      · simp only [hc, true_and]
        convert al (fun n => ∀ q ∈ S, C q n) hm hcop hperS j using 2 <;> (ext; simp)
      · simp [hc]
    rw [sum_congr rfl step, ← sum_filter, sum_const, smul_eq_mul]

noncomputable def omega (C : ℕ → ℕ → Prop) (p : ℕ) : ℕ := ((range p).filter (C p)).card

noncomputable def cj (Q : Finset ℕ) (z : ℕ) : Finset (Finset ℕ) :=
  Q.powerset.filter (fun S => ∏ p ∈ S, p < z)

theorem bj (C : ℕ → ℕ → Prop) (hper : ∀ p n, C p n ↔ C p (n % p))
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (N : ℕ) :
    |(((range N).filter (fun n => ∀ p ∈ S, C p n)).card : ℝ)
        - N * ∏ p ∈ S, ((omega C p : ℝ) / p)| ≤ ∏ p ∈ S, (omega C p : ℝ) := by
  have hm : 0 < ∏ p ∈ S, p := prod_pos fun p hp => (hS p hp).pos
  have hper' : ∀ n, (∀ p ∈ S, C p n) ↔ (∀ p ∈ S, C p (n % ∏ q ∈ S, q)) := by
    intro n
    refine forall₂_congr fun q hq => ?_
    have := Nat.mod_mod_of_dvd n (dvd_prod_of_mem (fun i : ℕ => i) hq)
    rw [hper q (n % ∏ q ∈ S, q), this, ← hper q n]
  have hcount := ah (fun n => ∀ p ∈ S, C p n) hm hper' N
  have hK := ax C hper S hS
  have hK' : (((range (∏ p ∈ S, p)).filter (fun n => ∀ p ∈ S, C p n)).card : ℝ)
      = ∏ p ∈ S, (omega C p : ℝ) := by
    have e : ∏ i ∈ S, omega C i = ∏ p ∈ S, ((range p).filter (C p)).card := rfl
    rw [← Nat.cast_prod, e, ← hK]
  rw [hK'] at hcount
  convert hcount using 3
  rw [prod_div_distrib]; push_cast; ring

theorem b1 (N : ℕ) (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (C : ℕ → ℕ → Prop) (hper : ∀ p n, C p n ↔ C p (n % p))
    (hω0 : ∀ p ∈ Q, 0 < omega C p) (hω1 : ∀ p ∈ Q, omega C p < p)
    (D : Finset (Finset ℕ)) (hDQ : ∀ S ∈ D, S ⊆ Q) (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D)
    (hemp : ∅ ∈ D) :
    (((range N).filter (fun n => ∀ p ∈ Q, ¬ C p n)).card : ℝ)
      ≤ N / cy (fun p => (omega C p : ℝ) / p) D
        + ∑ S₁ ∈ D, ∑ S₂ ∈ D, ∏ p ∈ S₁ ∪ S₂, (omega C p : ℝ) := by
  set g : ℕ → ℝ := fun p => (omega C p : ℝ) / p
  have hg0 : ∀ p ∈ Q, 0 < g p := fun p hp =>
    div_pos (by exact_mod_cast hω0 p hp) (by exact_mod_cast (hQ p hp).pos)
  have hg1 : ∀ p ∈ Q, g p < 1 := fun p hp => by
    have : (0 : ℝ) < p := by exact_mod_cast (hQ p hp).pos
    simp only [g]; rw [div_lt_one this]; exact_mod_cast hω1 p hp
  set E : ℕ → Finset ℕ := fun n => Q.filter (fun p => C p n)
  set r : Finset ℕ → ℝ := fun S =>
    (((range N).filter (fun n => S ⊆ E n)).card : ℝ) - N * ∏ p ∈ S, g p
  have key := aw (range N) E hg0 hg1 hDQ hdown hemp (N : ℝ) r
    (fun S _ => by simp only [r]; rw [add_sub_cancel])
  have hrem : ∑ S₁ ∈ D, ∑ S₂ ∈ D, |r (S₁ ∪ S₂)|
      ≤ ∑ S₁ ∈ D, ∑ S₂ ∈ D, ∏ p ∈ S₁ ∪ S₂, (omega C p : ℝ) := by
    refine sum_le_sum fun S₁ h₁ => sum_le_sum fun S₂ h₂ => ?_
    have hSQ : S₁ ∪ S₂ ⊆ Q := union_subset (hDQ _ h₁) (hDQ _ h₂)
    have hc : ((range N).filter (fun n => S₁ ∪ S₂ ⊆ E n)).card
        = ((range N).filter (fun n => ∀ p ∈ S₁ ∪ S₂, C p n)).card := by
      congr 1; ext n
      simp only [E, mem_filter, subset_iff]
      exact ⟨fun h => ⟨h.1, fun p hp => (h.2 hp).2⟩, fun h => ⟨h.1, fun p hp => ⟨hSQ hp, h.2 p hp⟩⟩⟩
    have := bj C hper (S₁ ∪ S₂) (fun p hp => hQ p (hSQ hp)) N
    simp only [r]; rw [hc]
    exact this
  have k2 := key.trans (add_le_add le_rfl hrem)
  have hc : ((range N).filter (fun n => ∀ p ∈ Q, ¬ C p n)).card
      = ((range N).filter (fun n => Disjoint Q (E n))).card := by
    congr 1; ext n
    simp only [E, disjoint_left, mem_filter, not_and]
    exact ⟨fun h => ⟨h.1, fun p hp _ => h.2 p hp⟩, fun h => ⟨h.1, fun p hp => h.2 hp hp⟩⟩
  have hc' : (((range N).filter (fun n => ∀ p ∈ Q, ¬ C p n)).card : ℝ)
      = (((range N).filter (fun n => Disjoint Q (E n))).card : ℝ) := by
    exact_mod_cast hc
  rw [hc']
  exact k2

theorem bk {Q : Finset ℕ} {z : ℕ} : ∀ S ∈ cj Q z, S ⊆ Q :=
  fun S hS => mem_powerset.mp (mem_filter.mp hS).1

theorem bw {Q : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime) {z : ℕ} :
    ∀ S ∈ cj Q z, ∀ T ⊆ S, T ∈ cj Q z := by
  intro S hS T hT
  simp only [cj, mem_filter, mem_powerset] at hS ⊢
  refine ⟨hT.trans hS.1, lt_of_le_of_lt ?_ hS.2⟩
  exact prod_le_prod_of_subset_of_one_le' hT fun p hp _ => (hQ p (hS.1 hp)).one_lt.le

theorem a5 {Q : Finset ℕ} {z : ℕ} (hz : 2 ≤ z) : ∅ ∈ cj Q z := by
  simp only [cj, mem_filter, empty_mem_powerset, prod_empty, true_and]; omega

theorem bf {Q : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime) (z : ℕ) :
    (cj Q z).card ≤ z := by
  have := card_le_card_of_injOn (s := cj Q z) (t := range z) (fun S => ∏ p ∈ S, p)
    (fun S hS => by
      simp only [cj, coe_filter, mem_powerset, Set.mem_setOf_eq] at hS
      simp only [coe_range, Set.mem_Iio]; exact hS.2)
    (fun S hS T hT h => by
      simp only [cj, coe_filter, mem_powerset, Set.mem_setOf_eq] at hS hT
      have h1 := Nat.primeFactors_prod (s := S) fun p hp => hQ p (hS.1 hp)
      have h2 := Nat.primeFactors_prod (s := T) fun p hp => hQ p (hT.1 hp)
      simp only at h
      rw [← h1, ← h2, h])
  simpa using this

theorem a6 (N z : ℕ) (hz : 2 ≤ z) (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (C : ℕ → ℕ → Prop) (hper : ∀ p n, C p n ↔ C p (n % p))
    (hω0 : ∀ p ∈ Q, 0 < omega C p) (hω1 : ∀ p ∈ Q, omega C p < p) :
    (((range N).filter (fun n => ∀ p ∈ Q, ¬ C p n)).card : ℝ)
      ≤ N / cy (fun p => (omega C p : ℝ) / p) (cj Q z) + (z : ℝ) ^ 4 := by
  have key := b1 N Q hQ C hper hω0 hω1 (cj Q z) bk
    (bw hQ) (a5 hz)
  refine key.trans (add_le_add le_rfl ?_)
  have hterm : ∀ S₁ ∈ cj Q z, ∀ S₂ ∈ cj Q z,
      ∏ p ∈ S₁ ∪ S₂, (omega C p : ℝ) ≤ (z : ℝ) ^ 2 := by
    intro S₁ h₁ S₂ h₂
    have h₁' := h₁; have h₂' := h₂
    simp only [cj, mem_filter, mem_powerset] at h₁' h₂'
    have hSQ : S₁ ∪ S₂ ⊆ Q := union_subset h₁'.1 h₂'.1
    have a : ∏ p ∈ S₁ ∪ S₂, (omega C p : ℝ) ≤ ∏ p ∈ S₁ ∪ S₂, (p : ℝ) :=
      prod_le_prod (fun p _ => by positivity)
        (fun p hp => by exact_mod_cast (hω1 p (hSQ hp)).le)
    have b : ∏ p ∈ S₁ ∪ S₂, p ≤ (∏ p ∈ S₁, p) * ∏ p ∈ S₂, p := by
      rw [← prod_union_inter]
      exact Nat.le_mul_of_pos_right _ (prod_pos fun p hp => (hQ p (h₁'.1 (mem_inter.mp hp).1)).pos)
    have c : (∏ p ∈ S₁, p) * ∏ p ∈ S₂, p ≤ z * z :=
      Nat.mul_le_mul h₁'.2.le h₂'.2.le
    have : ((∏ p ∈ S₁ ∪ S₂, p : ℕ) : ℝ) ≤ (z : ℝ) ^ 2 := by
      rw [sq]; exact_mod_cast b.trans c
    push_cast at this
    linarith
  calc ∑ S₁ ∈ cj Q z, ∑ S₂ ∈ cj Q z, ∏ p ∈ S₁ ∪ S₂, (omega C p : ℝ)
      ≤ ∑ S₁ ∈ cj Q z, ∑ S₂ ∈ cj Q z, (z : ℝ) ^ 2 :=
        sum_le_sum fun S₁ h₁ => sum_le_sum fun S₂ h₂ => hterm S₁ h₁ S₂ h₂
    _ = ((cj Q z).card : ℝ) ^ 2 * (z : ℝ) ^ 2 := by
        simp only [sum_const, nsmul_eq_mul]; ring
    _ ≤ (z : ℝ) ^ 2 * (z : ℝ) ^ 2 := by
        have h1 : ((cj Q z).card : ℝ) ≤ z := by exact_mod_cast bf hQ z
        have h0 : (0 : ℝ) ≤ ((cj Q z).card : ℝ) := Nat.cast_nonneg _
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 h1 2) (by positivity)
    _ = (z : ℝ) ^ 4 := by ring

theorem b3 {Q : Finset ℕ} {D : Finset (Finset ℕ)} (hDQ : ∀ S ∈ D, S ⊆ Q)
    {g g' : ℕ → ℝ} (h : ∀ p ∈ Q, g p = g' p) : cy g D = cy g' D := by
  unfold cy hFun
  exact sum_congr rfl fun S hS => prod_congr rfl fun p hp => by rw [h p (hDQ S hS hp)]

def c1 (d : ℕ) (p n : ℕ) : Prop := p ∣ n * (n + d)

def co (d p : ℕ) : ℕ := if p ∣ d then 1 else 2

noncomputable def pairG (d z : ℕ) : ℝ :=
  cy (fun p => (co d p : ℝ) / p) (cj (Nat.primesBelow z) z)

theorem bq (d p n : ℕ) : c1 d p n ↔ c1 d p (n % p) := by
  unfold c1
  simp only [Nat.dvd_iff_mod_eq_zero, Nat.mul_mod, Nat.add_mod, Nat.mod_mod]

theorem bl {d p r : ℕ} (hp : p.Prime) (hr : r < p) :
    c1 d p r ↔ r = 0 ∨ r + d % p = p := by
  unfold c1
  rw [hp.dvd_mul]
  have hk : d % p < p := Nat.mod_lt _ hp.pos
  have e1 : p ∣ r ↔ r = 0 := ⟨fun h => Nat.eq_zero_of_dvd_of_lt h hr, fun h => h ▸ dvd_zero p⟩
  have e2 : p ∣ r + d ↔ p ∣ r + d % p := by
    have : r + d = (r + d % p) + p * (d / p) := by
      have := Nat.mod_add_div d p; omega
    rw [this, Nat.dvd_add_left (dvd_mul_right p _)]
  have e3 : p ∣ r + d % p ↔ r + d % p = 0 ∨ r + d % p = p := by
    constructor
    · rintro ⟨m, hm⟩
      have : m < 2 := by
        by_contra h; push_neg at h
        have : p * 2 ≤ p * m := Nat.mul_le_mul_left _ h
        omega
      interval_cases m <;> simp_all
    · rintro (h | h) <;> rw [h]
      · exact dvd_zero p
  rw [e1, e2, e3]
  omega

theorem b4 {d p : ℕ} (hp : p.Prime) : omega (c1 d) p = co d p := by
  unfold omega co
  have hk : d % p < p := Nat.mod_lt _ hp.pos
  split_ifs with hd
  · have : (range p).filter (c1 d p) = {0} := by
      ext r
      simp only [mem_filter, mem_range, mem_singleton]
      constructor
      · rintro ⟨hr, h⟩
        rw [bl hp hr, Nat.mod_eq_zero_of_dvd hd] at h
        omega
      · rintro rfl; exact ⟨hp.pos, (bl hp hp.pos).mpr (Or.inl rfl)⟩
    rw [this, card_singleton]
  · have hk0 : d % p ≠ 0 := fun h => hd (Nat.dvd_of_mod_eq_zero h)
    have : (range p).filter (c1 d p) = {0, p - d % p} := by
      ext r
      simp only [mem_filter, mem_range, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hr, h⟩
        rw [bl hp hr] at h
        omega
      · intro h
        have hr : r < p := by omega
        refine ⟨hr, (bl hp hr).mpr ?_⟩
        omega
    rw [this, card_insert_of_notMem (by simp; omega), card_singleton]

theorem cb (d p : ℕ) : 0 < co d p := by
  unfold co; split_ifs <;> norm_num

theorem ce {d p : ℕ} (hd : Even d) (hp : p.Prime) : co d p < p := by
  unfold co
  split_ifs with h
  · exact hp.one_lt
  · have h2 : p ≠ 2 := by rintro rfl; exact h (even_iff_two_dvd.mp hd)
    have := hp.two_le; omega

theorem aj (d x z : ℕ) (hd : Even d) (hz : 2 ≤ z) :
    (((range (x + 1)).filter (fun p => p.Prime ∧ (p + d).Prime)).card : ℝ)
      ≤ z + (x + 1) / pairG d z + (z : ℝ) ^ 4 := by
  set Q := Nat.primesBelow z
  have hQ : ∀ p ∈ Q, p.Prime := fun p hp => (Nat.mem_primesBelow.mp hp).2
  have hsub : (range (x + 1)).filter (fun p => p.Prime ∧ (p + d).Prime)
      ⊆ range z ∪ (range (x + 1)).filter (fun n => ∀ p ∈ Q, ¬ c1 d p n) := by
    intro n hn
    simp only [mem_filter, mem_range] at hn
    simp only [mem_union, mem_range, mem_filter]
    by_cases hnz : n < z
    · exact Or.inl hnz
    · right
      refine ⟨hn.1, fun q hq hdiv => ?_⟩
      have hq' := Nat.mem_primesBelow.mp hq
      unfold c1 at hdiv
      rcases (hq'.2.dvd_mul).mp hdiv with h | h
      · have := (Nat.prime_dvd_prime_iff_eq hq'.2 hn.2.1).mp h; omega
      · have := (Nat.prime_dvd_prime_iff_eq hq'.2 hn.2.2).mp h; omega
  have hω0 : ∀ p ∈ Q, 0 < omega (c1 d) p := fun p hp => by
    rw [b4 (hQ p hp)]; exact cb d p
  have hω1 : ∀ p ∈ Q, omega (c1 d) p < p := fun p hp => by
    rw [b4 (hQ p hp)]; exact ce hd (hQ p hp)
  have hsieve := a6 (x + 1) z hz Q hQ (c1 d) (bq d) hω0 hω1
  have hG : cy (fun p => (omega (c1 d) p : ℝ) / p) (cj Q z) = pairG d z :=
    b3 bk fun p hp => by rw [b4 (hQ p hp)]
  rw [hG] at hsieve
  push_cast at hsieve
  have hcard := card_le_card hsub
  have hu := card_union_le (range z) ((range (x + 1)).filter (fun n => ∀ p ∈ Q, ¬ c1 d p n))
  rw [card_range] at hu
  have : (((range (x + 1)).filter (fun p => p.Prime ∧ (p + d).Prime)).card : ℝ)
      ≤ z + (((range (x + 1)).filter (fun n => ∀ p ∈ Q, ¬ c1 d p n)).card : ℝ) := by
    exact_mod_cast hcard.trans hu
  linarith

theorem cf (x : ℕ) (hx : 65536 ≤ x) :
    ∃ z : ℕ, 2 ≤ z ∧ ((z : ℝ) + (z : ℝ) ^ 4) * log x ^ 2 ≤ 32 * x ∧
      log x ≤ 16 * log z := by
  set y : ℝ := (x : ℝ) ^ ((1 : ℝ) / 8) with hydef
  have hx0 : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  have hy0 : 0 ≤ y := rpow_nonneg hx0 _
  have hy8 : y ^ 8 = x := by
    rw [hydef, ← rpow_natCast, ← rpow_mul hx0]; norm_num
  have hxR : (65536 : ℝ) ≤ x := by exact_mod_cast hx
  have hy4 : 4 ≤ y := by
    by_contra h; push_neg at h
    have : y ^ 8 < 4 ^ 8 := pow_lt_pow_left₀ h hy0 (by norm_num)
    rw [hy8] at this; norm_num at this; linarith
  set z := ⌊y⌋₊
  have hzle : (z : ℝ) ≤ y := Nat.floor_le hy0
  have hzgt : y < z + 1 := Nat.lt_floor_add_one y
  have hz3 : (3 : ℝ) < z := by linarith
  have hz2 : 2 ≤ z := by
    have : (2 : ℝ) < z := by linarith
    exact_mod_cast this.le
  have hzpos : (0 : ℝ) < z := by linarith
  have hlogx : log x = 8 * log y := by
    rw [← hy8, log_pow]; norm_num
  have hlogy : log y ≤ y := (log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hlogy0 : 0 ≤ log y := log_nonneg (by linarith)
  refine ⟨z, hz2, ?_, ?_⟩
  · have h1 : (z : ℝ) + (z : ℝ) ^ 4 ≤ 2 * y ^ 4 := by
      have : (z : ℝ) ^ 4 ≤ y ^ 4 := pow_le_pow_left₀ hzpos.le hzle 4
      have : y ≤ y ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) (by linarith : (1:ℝ) ≤ y) 3]
      linarith
    have h2 : log x ^ 2 ≤ 64 * y ^ 2 := by
      rw [hlogx]; nlinarith
    have h3 : (16 : ℝ) ≤ y ^ 2 := by nlinarith
    have h4 : 0 ≤ log x ^ 2 := sq_nonneg _
    calc ((z : ℝ) + (z : ℝ) ^ 4) * log x ^ 2 ≤ (2 * y ^ 4) * (64 * y ^ 2) := by
          apply mul_le_mul h1 h2 h4 (by positivity)
      _ = 128 * (y ^ 4 * y ^ 2) := by ring
      _ ≤ 8 * (y ^ 4 * y ^ 2 * y ^ 2) := by nlinarith [pow_nonneg hy0 4, pow_nonneg hy0 2]
      _ = 8 * y ^ 8 := by ring
      _ ≤ 32 * x := by rw [hy8]; linarith
  · have hzy : y / 2 ≤ z := by linarith
    have h1 : log (y / 2) ≤ log z := log_le_log (by linarith) hzy
    rw [log_div (by linarith) (by norm_num)] at h1
    have h2 : log 4 ≤ log y := log_le_log (by norm_num) hy4
    have h3 : log 4 = 2 * log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; norm_num
    rw [hlogx]; linarith

noncomputable def pairSingularProduct (d : ℕ) : ℝ :=
  ∏ p ∈ d.primeFactors with 2 < p, (1 + 1 / (p : ℝ))

theorem one_le_pairSingularProduct (d : ℕ) : 1 ≤ pairSingularProduct d := by
  unfold pairSingularProduct
  have := prod_le_prod (s := d.primeFactors.filter (fun p => 2 < p)) (f := fun _ : ℕ => (1 : ℝ))
    (g := fun p : ℕ => 1 + 1 / (p : ℝ)) (fun _ _ => zero_le_one)
    (fun p _ => by
      have : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
      linarith)
  simpa using this

def b2 (c : ℝ) : Prop :=
  ∀ d : ℕ, 0 < d → Even d → ∀ z : ℕ, 2 ≤ z →
    c * log z ^ 2 ≤ pairG d z * pairSingularProduct d

theorem am {c : ℝ} (hc : 0 < c) (hG : b2 c) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 0 < d → Even d → ∀ x : ℕ, 2 ≤ x →
      (((range (x + 1)).filter (fun p => p.Prime ∧ (p + d).Prime)).card : ℝ)
        ≤ C * ((x : ℝ) / log x ^ 2) * pairSingularProduct d := by
  refine ⟨320 + 512 / c, by positivity, fun d hd0 hd x hx => ?_⟩
  set PP := pairSingularProduct d
  have hPP : 1 ≤ PP := one_le_pairSingularProduct d
  have hxR : (2 : ℝ) ≤ x := by exact_mod_cast hx
  have hL : 0 < log x := log_pos (by linarith)
  have hL2 : 0 < log x ^ 2 := by positivity
  set cnt := (((range (x + 1)).filter (fun p => p.Prime ∧ (p + d).Prime)).card : ℝ)
  have hcnt0 : cnt ≤ x + 1 := by
    have := card_filter_le (range (x + 1)) (fun p => p.Prime ∧ (p + d).Prime)
    rw [card_range] at this
    simp only [cnt]; exact_mod_cast this
  by_cases hbig : 65536 ≤ x
  · obtain ⟨z, hz2, hzrem, hlogz⟩ := cf x hbig
    have hs := aj d x z hd hz2
    have hGz := hG d hd0 hd z hz2
    have hGpos : 0 < pairG d z := by
      have := b0 (Q := Nat.primesBelow z)
        (g := fun p => (co d p : ℝ) / p) (D := cj (Nat.primesBelow z) z)
        (fun p hp => div_pos (by exact_mod_cast cb d p)
          (by exact_mod_cast (Nat.mem_primesBelow.mp hp).2.pos))
        (fun p hp => by
          have hp' := (Nat.mem_primesBelow.mp hp).2
          rw [div_lt_one (by exact_mod_cast hp'.pos)]; exact_mod_cast ce hd hp')
        bk (a5 hz2)
      unfold pairG; linarith
    have hlz : log x ^ 2 ≤ 256 * log z ^ 2 := by nlinarith
    have hlz0 : 0 < log z ^ 2 := by nlinarith
    
    have hmain : ((x : ℝ) + 1) / pairG d z ≤ (512 / c) * ((x : ℝ) / log x ^ 2) * PP := by
      rw [div_le_iff₀ hGpos]
      have e : (512 / c) * ((x : ℝ) / log x ^ 2) * PP * pairG d z
          = (512 * x) / (c * log x ^ 2) * (pairG d z * PP) := by
        field_simp
      rw [e]
      have h1 : (512 * (x : ℝ)) / (c * log x ^ 2) * (c * log z ^ 2)
          ≤ (512 * x) / (c * log x ^ 2) * (pairG d z * PP) :=
        mul_le_mul_of_nonneg_left hGz (by positivity)
      refine le_trans ?_ h1
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      have k1 : ((x : ℝ) + 1) * log x ^ 2 ≤ (2 * x) * (256 * log z ^ 2) :=
        mul_le_mul (by linarith) hlz hL2.le (by linarith)
      have k2 := mul_le_mul_of_nonneg_left k1 hc.le
      nlinarith
    have hrem : (z : ℝ) + (z : ℝ) ^ 4 ≤ 32 * ((x : ℝ) / log x ^ 2) * PP := by
      have : (z : ℝ) + (z : ℝ) ^ 4 ≤ 32 * ((x : ℝ) / log x ^ 2) := by
        rw [mul_div_assoc', le_div_iff₀ hL2]; exact hzrem
      have h0 : 0 ≤ 32 * ((x : ℝ) / log x ^ 2) := by positivity
      nlinarith
    have h0 : 0 ≤ ((x : ℝ) / log x ^ 2) * PP := by positivity
    calc cnt ≤ z + (x + 1) / pairG d z + (z : ℝ) ^ 4 := hs
      _ ≤ 32 * ((x : ℝ) / log x ^ 2) * PP + (512 / c) * ((x : ℝ) / log x ^ 2) * PP := by
        linarith
      _ ≤ (320 + 512 / c) * ((x : ℝ) / log x ^ 2) * PP := by nlinarith
  · push_neg at hbig
    have hxs : (x : ℝ) < 65536 := by exact_mod_cast hbig
    have hlog : log x < 12 := by
      have h1 : log x < log 65536 := log_lt_log (by linarith) hxs
      have h2 : log (65536 : ℝ) = 16 * log 2 := by
        rw [show (65536 : ℝ) = 2 ^ 16 by norm_num, log_pow]; norm_num
      have := log_two_lt_d9
      linarith
    have hLsq : log x ^ 2 ≤ 144 := by nlinarith
    have h1 : cnt ≤ 288 * ((x : ℝ) / log x ^ 2) := by
      rw [mul_div_assoc', le_div_iff₀ hL2]; nlinarith
    have h0 : 0 ≤ ((x : ℝ) / log x ^ 2) := by positivity
    have h2 : 0 ≤ 512 / c * ((x : ℝ) / log x ^ 2) * PP := by positivity
    nlinarith

theorem bm (g : ℕ → ℝ) (Q Qbig : Finset ℕ) (hQQ : Q ⊆ Qbig)
    (hQ : ∀ p ∈ Q, p.Prime) (hh : ∀ p ∈ Qbig, 0 ≤ hFun g p) (z : ℕ) (hz : 1 ≤ z)
    {ε : ℝ} (hε : 0 ≤ ε) :
    ∏ p ∈ Q, (1 + hFun g p) - (z : ℝ) ^ (-ε) * ∏ p ∈ Q, (1 + hFun g p * (p : ℝ) ^ ε)
      ≤ cy g (cj Qbig z) := by
  have hzR : (1 : ℝ) ≤ z := by exact_mod_cast hz
  have hz0 : (0 : ℝ) < z := by linarith
  have hnn : ∀ S ∈ Q.powerset, 0 ≤ ∏ p ∈ S, hFun g p := fun S hS =>
    prod_nonneg fun p hp => hh p (hQQ (mem_powerset.mp hS hp))
  rw [prod_one_add, prod_one_add]
  rw [← sum_filter_add_sum_filter_not Q.powerset (fun S => ∏ p ∈ S, p < z)]
  have h1 : ∑ S ∈ Q.powerset with ∏ p ∈ S, p < z, ∏ p ∈ S, hFun g p
      ≤ cy g (cj Qbig z) := by
    unfold cy
    apply sum_le_sum_of_subset_of_nonneg
    · intro S hS
      simp only [mem_filter, mem_powerset] at hS
      simp only [cj, mem_filter, mem_powerset]
      exact ⟨hS.1.trans hQQ, hS.2⟩
    · intro S hS _
      simp only [cj, mem_filter, mem_powerset] at hS
      exact prod_nonneg fun p hp => hh p (hS.1 hp)
  have h2 : ∑ S ∈ Q.powerset with ¬ ∏ p ∈ S, p < z, ∏ p ∈ S, hFun g p
      ≤ (z : ℝ) ^ (-ε) * ∑ S ∈ Q.powerset, ∏ p ∈ S, hFun g p * (p : ℝ) ^ ε := by
    rw [mul_sum]
    refine (sum_le_sum_of_subset_of_nonneg (filter_subset (fun S : Finset ℕ => ¬ ∏ p ∈ S, p < z) Q.powerset) ?_).trans' ?_
    · intro S hS _
      have := hnn S hS
      rw [prod_mul_distrib]
      exact mul_nonneg (rpow_nonneg hz0.le _)
        (mul_nonneg this (prod_nonneg fun p _ => rpow_nonneg (Nat.cast_nonneg p) _))
    · refine sum_le_sum fun S hS => ?_
      simp only [mem_filter, not_lt] at hS
      have hpos := hnn S hS.1
      rw [prod_mul_distrib, finsetProd_rpow _ _ (fun p _ => Nat.cast_nonneg p)]
      have hge : (z : ℝ) ^ ε ≤ (∏ p ∈ S, (p : ℝ)) ^ ε := by
        apply rpow_le_rpow hz0.le _ hε
        have := hS.2
        rw [← Nat.cast_prod]; exact_mod_cast this
      have hzz : (z : ℝ) ^ (-ε) * (z : ℝ) ^ ε = 1 := by
        rw [rpow_neg hz0.le, inv_mul_cancel₀ (rpow_pos_of_pos hz0 ε).ne']
      have : 1 ≤ (z : ℝ) ^ (-ε) * (∏ p ∈ S, (p : ℝ)) ^ ε := by
        rw [← hzz]
        exact mul_le_mul_of_nonneg_left hge (rpow_nonneg hz0.le _)
      nlinarith
  linarith

theorem bg (s : Finset ℕ) (a : ℕ → ℝ) (h0 : ∀ i ∈ s, 0 ≤ a i)
    (h1 : ∀ i ∈ s, a i ≤ 1) : 1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [sum_insert hj, prod_insert hj]
    have ih' := ih (fun i hi => h0 i (mem_insert_of_mem hi)) (fun i hi => h1 i (mem_insert_of_mem hi))
    have a0 := h0 j (mem_insert_self j s); have a1 := h1 j (mem_insert_self j s)
    have hP : 0 ≤ ∏ i ∈ s, (1 - a i) :=
      prod_nonneg fun i hi => by linarith [h1 i (mem_insert_of_mem hi)]
    have hS : 0 ≤ ∑ i ∈ s, a i := sum_nonneg fun i hi => h0 i (mem_insert_of_mem hi)
    nlinarith

theorem ao (N : ℕ) (hN : 2 ≤ N) :
    ∑ n ∈ Icc 3 N, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 / 2 - 1 / N := by
  induction N, hN using Nat.le_induction with
  | base => norm_num
  | succ N hN ih =>
    rw [sum_Icc_succ_top (by omega)]
    have hNR : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have : (1 : ℝ) / ((N + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / N - 1 / ((N + 1 : ℕ) : ℝ) := by
      push_cast
      rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
        (by positivity)]
      nlinarith
    linarith

theorem ap (d : ℕ) (hd : 0 < d) :
    1 / 2 ≤ (∏ p ∈ d.primeFactors with 2 < p, (1 - 1 / (p : ℝ))) * pairSingularProduct d := by
  unfold pairSingularProduct
  set T := d.primeFactors.filter (fun p => 2 < p)
  rw [← prod_mul_distrib]
  have e : ∀ p ∈ T, (1 - 1 / (p : ℝ)) * (1 + 1 / p) = 1 - 1 / (p : ℝ) ^ 2 := by
    intro p _; ring
  rw [prod_congr rfl e]
  have hT : ∀ p ∈ T, 3 ≤ p := fun p hp => (mem_filter.mp hp).2
  refine le_trans ?_ (bg T _ (fun p _ => by positivity) (fun p hp => by
    have : (3 : ℝ) ≤ p := by exact_mod_cast hT p hp
    rw [div_le_one (by positivity)]; nlinarith))
  have hsub : T ⊆ Icc 3 d := fun p hp => by
    have h1 := hT p hp
    have h2 : p ≤ d := Nat.le_of_dvd hd (Nat.dvd_of_mem_primeFactors (mem_filter.mp hp).1)
    exact mem_Icc.mpr ⟨h1, h2⟩
  have hle : ∑ p ∈ T, (1 : ℝ) / (p : ℝ) ^ 2 ≤ ∑ n ∈ Icc 3 d, (1 : ℝ) / (n : ℝ) ^ 2 :=
    sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
  rcases lt_or_ge d 2 with h | h
  · have : T = ∅ := by
      ext p; simp only [notMem_empty, iff_false]; intro hp
      have := hsub hp; simp at this; omega
    simp [this]; norm_num
  · have := ao d h
    have : (0 : ℝ) ≤ 1 / (d : ℝ) := by positivity
    linarith

theorem cp (d : ℕ) {p : ℕ} (hd : Even d) (hp : p.Prime) :
    hFun (fun p => (co d p : ℝ) / p) p
      = (co d p : ℝ) / ((p : ℝ) - co d p) := by
  have hlt : (co d p : ℝ) < p := by exact_mod_cast ce hd hp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  unfold hFun
  have : (p : ℝ) - co d p ≠ 0 := by linarith
  field_simp

theorem bx (d : ℕ) {p : ℕ} (hd : Even d) (hp : p.Prime) :
    0 ≤ hFun (fun p => (co d p : ℝ) / p) p := by
  rw [cp d hd hp]
  have hlt : (co d p : ℝ) < p := by exact_mod_cast ce hd hp
  exact div_nonneg (Nat.cast_nonneg _) (by linarith)

theorem cg (d : ℕ) {p : ℕ} (hd : Even d) (hp : p.Prime) :
    hFun (fun p => (co d p : ℝ) / p) p ≤ 6 / p := by
  rw [cp d hd hp]
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  unfold co
  split_ifs with h
  · push_cast
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
  · have h2 : p ≠ 2 := by rintro rfl; exact h (even_iff_two_dvd.mp hd)
    have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by have := hp.two_le; omega)
    push_cast
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith

theorem bb (d : ℕ) {p : ℕ} (hd : Even d) (hp : p.Prime) :
    (1 - 1 / (p : ℝ))⁻¹ ^ 2 * (if p ∣ d then 1 - 1 / (p : ℝ) else 1)
      ≤ 1 + hFun (fun p => (co d p : ℝ) / p) p := by
  rw [cp d hd hp]
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have e : 1 - 1 / (p : ℝ) = ((p : ℝ) - 1) / p := by field_simp
  rw [e, inv_div]
  unfold co
  split_ifs with h
  · push_cast
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    rw [div_pow, div_mul_div_comm, div_le_iff₀ (by positivity)]
    have : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp; nlinarith
  · have h2 : p ≠ 2 := by rintro rfl; exact h (even_iff_two_dvd.mp hd)
    have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by have := hp.two_le; omega)
    push_cast
    rw [mul_one, div_pow, div_le_iff₀ (by nlinarith)]
    have : (p : ℝ) - 2 ≠ 0 := by linarith
    rw [show (1 : ℝ) + 2 / ((p : ℝ) - 2) = p / ((p : ℝ) - 2) by field_simp; ring]
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    nlinarith

theorem bz (d z Y : ℕ) (hd : Even d) (hY3 : 3 ≤ Y) (hYz : Y < z)
    (hlYup : log Y ≤ log z / 37)
    (hM1 : ∀ N : ℕ, ∑ p ∈ Nat.primesLE N, log p / p ≤ log N + log 4) :
    (1 / 2) * ∏ p ∈ Nat.primesLE Y, (1 + hFun (fun p => (co d p : ℝ) / p) p)
      ≤ pairG d z := by
  set g : ℕ → ℝ := fun p => (co d p : ℝ) / p
  have hYR : (3 : ℝ) ≤ Y := by exact_mod_cast hY3
  have hlY : 0 < log Y := log_pos (by linarith)
  have hzR : (2 : ℝ) ≤ z := by exact_mod_cast (show 2 ≤ z by omega)

  set Q := Nat.primesLE Y
  have hQp : ∀ p ∈ Q, p.Prime := fun p hp => (Nat.mem_primesLE.mp hp).2
  have hQQ : Q ⊆ Nat.primesBelow z := fun p hp => by
    have := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesBelow.mpr ⟨by omega, this.2⟩
  set ε : ℝ := 1 / log Y
  have hε : 0 ≤ ε := by positivity
  have hrank := bm g Q (Nat.primesBelow z) hQQ hQp
    (fun p hp => bx d hd (Nat.mem_primesBelow.mp hp).2) z (by omega) hε
  change _ ≤ pairG d z at hrank
  set H : ℕ → ℝ := fun p => hFun g p
  have hH0 : ∀ p ∈ Q, 0 ≤ H p := fun p hp => bx d hd (hQp p hp)
  
  have hpe : ∀ p ∈ Q, (p : ℝ) ^ ε - 1 ≤ 2 * (log p / log Y) := by
    intro p hp
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (hQp p hp).one_lt.le
    have hlp : 0 ≤ log p := log_nonneg hp1
    have hlpY : log p ≤ log Y :=
      log_le_log (by linarith) (by exact_mod_cast (Nat.mem_primesLE.mp hp).1)
    have ht : |log p * ε| ≤ 1 := by
      rw [abs_of_nonneg (by positivity)]
      simp only [ε]; rw [mul_one_div, div_le_one hlY]; exact hlpY
    rw [rpow_def_of_pos (by linarith)]
    have := (abs_le.mp (abs_exp_sub_one_le ht)).2
    rw [abs_of_nonneg (by positivity)] at this
    have e : log p * ε = log p / log Y := by simp only [ε]; ring
    rw [← e]; exact this
  have hsumtail : ∑ p ∈ Q, H p * ((p : ℝ) ^ ε - 1) ≤ 36 := by
    calc ∑ p ∈ Q, H p * ((p : ℝ) ^ ε - 1)
        ≤ ∑ p ∈ Q, (6 / (p : ℝ)) * (2 * (log p / log Y)) := by
          refine sum_le_sum fun p hp => ?_
          have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (hQp p hp).one_lt.le
          have : (0 : ℝ) ≤ (p : ℝ) ^ ε - 1 := by
            have := one_le_rpow hp1 hε; linarith
          exact mul_le_mul (cg d hd (hQp p hp)) (hpe p hp) this (by positivity)
      _ = (12 / log Y) * ∑ p ∈ Q, log p / p := by
          rw [mul_sum]; refine sum_congr rfl fun p _ => by ring
      _ ≤ (12 / log Y) * (log Y + log 4) :=
          mul_le_mul_of_nonneg_left (hM1 Y) (by positivity)
      _ ≤ 36 := by
          have h4 : log 4 ≤ 2 * log Y := by
            have : log 4 = 2 * log 2 := by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; norm_num
            have : log 2 ≤ log Y := log_le_log (by norm_num) (by linarith)
            linarith
          rw [div_mul_eq_mul_div, div_le_iff₀ hlY]; nlinarith
  have hprod_tail : ∏ p ∈ Q, (1 + H p * (p : ℝ) ^ ε)
      ≤ (∏ p ∈ Q, (1 + H p)) * exp 36 := by
    calc ∏ p ∈ Q, (1 + H p * (p : ℝ) ^ ε)
        ≤ ∏ p ∈ Q, ((1 + H p) * exp (H p * ((p : ℝ) ^ ε - 1))) := by
          refine prod_le_prod (fun p hp => by
            have := hH0 p hp; positivity) fun p hp => ?_
          have h0 := hH0 p hp
          have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (hQp p hp).one_lt.le
          have hb : 1 ≤ (p : ℝ) ^ ε := one_le_rpow hp1 hε
          have := add_one_le_exp (H p * ((p : ℝ) ^ ε - 1))
          nlinarith [mul_nonneg h0 (by linarith : (0:ℝ) ≤ (p : ℝ) ^ ε - 1)]
      _ = (∏ p ∈ Q, (1 + H p)) * exp (∑ p ∈ Q, H p * ((p : ℝ) ^ ε - 1)) := by
          rw [prod_mul_distrib, exp_sum]
      _ ≤ (∏ p ∈ Q, (1 + H p)) * exp 36 :=
          mul_le_mul_of_nonneg_left (exp_le_exp.mpr hsumtail)
            (prod_nonneg fun p hp => by have := hH0 p hp; linarith)
  have hzeps : (z : ℝ) ^ (-ε) ≤ exp (-37) := by
    rw [rpow_def_of_pos (by linarith), exp_le_exp]
    simp only [ε]
    rw [mul_neg, mul_one_div, neg_le_neg_iff, le_div_iff₀ hlY]; linarith
  have hP0 : 0 ≤ ∏ p ∈ Q, (1 + H p) := prod_nonneg fun p hp => by have := hH0 p hp; linarith
  have hhalf : (1 / 2) * ∏ p ∈ Q, (1 + H p) ≤ pairG d z := by
    have he : exp (-37) * exp 36 ≤ 1 / 2 := by
      rw [← exp_add]; norm_num
      have := exp_one_gt_d9
      rw [exp_neg, inv_le_comm₀ (exp_pos 1) (by norm_num)]; norm_num; linarith
    have ht : (z : ℝ) ^ (-ε) * ∏ p ∈ Q, (1 + H p * (p : ℝ) ^ ε)
        ≤ (1 / 2) * ∏ p ∈ Q, (1 + H p) := by
      calc (z : ℝ) ^ (-ε) * ∏ p ∈ Q, (1 + H p * (p : ℝ) ^ ε)
          ≤ exp (-37) * ((∏ p ∈ Q, (1 + H p)) * exp 36) :=
            mul_le_mul hzeps hprod_tail (prod_nonneg fun p hp => by
              have := hH0 p hp; positivity) (exp_pos _).le
        _ = (exp (-37) * exp 36) * ∏ p ∈ Q, (1 + H p) := by ring
        _ ≤ (1 / 2) * ∏ p ∈ Q, (1 + H p) := mul_le_mul_of_nonneg_right he hP0
    linarith
  exact hhalf

theorem cc (d Y : ℕ) (hd0 : 0 < d) (hd : Even d) :
    ((∏ p ∈ Nat.primesLE Y, (1 - 1 / (p : ℝ)))⁻¹) ^ 2 * ∏ p ∈ d.primeFactors, (1 - 1 / (p : ℝ))
      ≤ ∏ p ∈ Nat.primesLE Y, (1 + hFun (fun p => (co d p : ℝ) / p) p) := by
  set Q := Nat.primesLE Y
  have hQp : ∀ p ∈ Q, p.Prime := fun p hp => (Nat.mem_primesLE.mp hp).2
  set H : ℕ → ℝ := fun p => hFun (fun p => (co d p : ℝ) / p) p

  
  have hE : ((∏ p ∈ Q, (1 - 1 / (p : ℝ)))⁻¹) ^ 2 * ∏ p ∈ d.primeFactors, (1 - 1 / (p : ℝ))
      ≤ ∏ p ∈ Q, (1 + H p) := by
    have hf : ∀ p ∈ Q, 0 ≤ 1 - 1 / (p : ℝ) := fun p hp => by
      have : (1 : ℝ) ≤ p := by exact_mod_cast (hQp p hp).one_lt.le
      rw [sub_nonneg, div_le_one (by linarith)]; exact this
    have step1 : ∏ p ∈ Q, ((1 - 1 / (p : ℝ))⁻¹ ^ 2 * (if p ∣ d then 1 - 1 / (p : ℝ) else 1))
        ≤ ∏ p ∈ Q, (1 + H p) :=
      prod_le_prod (fun p hp => by
        have := hf p hp
        split_ifs <;> positivity) fun p hp => bb d hd (hQp p hp)
    rw [prod_mul_distrib, prod_pow, prod_inv_distrib] at step1
    refine le_trans ?_ step1
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← prod_filter]
    have hsub : Q.filter (fun p => p ∣ d) ⊆ d.primeFactors := fun p hp => by
      simp only [mem_filter] at hp
      exact Nat.mem_primeFactors.mpr ⟨hQp p hp.1, hp.2, hd0.ne'⟩
    rw [← prod_sdiff hsub]
    have h0 : 0 ≤ ∏ p ∈ Q.filter (fun p => p ∣ d), (1 - 1 / (p : ℝ)) :=
      prod_nonneg fun p hp => hf p (mem_filter.mp hp).1
    have h1 : ∏ p ∈ d.primeFactors \ Q.filter (fun p => p ∣ d), (1 - 1 / (p : ℝ)) ≤ 1 := by
      refine prod_le_one (fun p hp => ?_) (fun p hp => ?_)
      · have hp' := Nat.prime_of_mem_primeFactors (mem_sdiff.mp hp).1
        have : (1 : ℝ) ≤ p := by exact_mod_cast hp'.one_lt.le
        rw [sub_nonneg, div_le_one (by linarith)]; exact this
      · have : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
        linarith
    nlinarith
  exact hE

theorem ai {M : ℝ} (hM : 0 < M)
    (hM1 : ∀ N : ℕ, ∑ p ∈ Nat.primesLE N, log p / p ≤ log N + log 4)
    (hM3 : ∀ N : ℕ, 2 ≤ N → ∏ p ∈ Nat.primesLE N, (1 - 1 / (p : ℝ)) ≤ M / log N) :
    b2 (min (1 / 2700) (1 / (43808 * M ^ 2))) := by
  intro d hd0 hd z hz
  set g : ℕ → ℝ := fun p => (co d p : ℝ) / p
  have hgQ0 : ∀ p ∈ Nat.primesBelow z, 0 < g p := fun p hp =>
    div_pos (by exact_mod_cast cb d p)
      (by exact_mod_cast (Nat.mem_primesBelow.mp hp).2.pos)
  have hgQ1 : ∀ p ∈ Nat.primesBelow z, g p < 1 := fun p hp => by
    have hp' := (Nat.mem_primesBelow.mp hp).2
    simp only [g]; rw [div_lt_one (by exact_mod_cast hp'.pos)]; exact_mod_cast ce hd hp'
  have hG1 : 1 ≤ pairG d z :=
    b0 hgQ0 hgQ1 bk (a5 hz)
  have hPP := one_le_pairSingularProduct d
  have hzR : (2 : ℝ) ≤ z := by exact_mod_cast hz
  have hlz : 0 < log z := log_pos (by linarith)
  have hl2 := log_two_lt_d9
  have hl2' : 0 < log 2 := log_pos (by norm_num)
  have hmin1 : min (1 / 2700) (1 / (43808 * M ^ 2)) ≤ 1 / 2700 := min_le_left _ _
  have hmin2 : min (1 / 2700) (1 / (43808 * M ^ 2)) ≤ 1 / (43808 * M ^ 2) := min_le_right _ _
  have hmin0 : 0 < min (1 / 2700) (1 / (43808 * M ^ 2)) := lt_min (by norm_num) (by positivity)
  set c := min (1 / 2700) (1 / (43808 * M ^ 2))
  have hGP : 1 ≤ pairG d z * pairSingularProduct d := by nlinarith
  by_cases hbig : 74 * log 2 ≤ log z
  swap
  · push_neg at hbig
    have : log z ^ 2 ≤ 2700 := by nlinarith
    calc c * log z ^ 2 ≤ (1 / 2700) * 2700 := by
          apply mul_le_mul hmin1 this (sq_nonneg _) (by norm_num)
      _ = 1 := by norm_num
      _ ≤ _ := hGP
  
  set y : ℝ := (z : ℝ) ^ ((1 : ℝ) / 37) with hydef
  have hz0 : (0 : ℝ) ≤ z := Nat.cast_nonneg z
  have hy0 : 0 < y := rpow_pos_of_pos (by linarith) _
  have hlogy : log y = log z / 37 := by
    rw [hydef, log_rpow (by linarith)]; ring
  have hy4 : log 4 ≤ log y := by
    rw [hlogy, show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; push_cast; linarith
  have hy4' : 4 ≤ y := by
    have := exp_le_exp.mpr hy4
    rwa [exp_log (by norm_num), exp_log hy0] at this
  set Y := ⌊y⌋₊
  have hYle : (Y : ℝ) ≤ y := Nat.floor_le hy0.le
  have hYgt : y < Y + 1 := Nat.lt_floor_add_one y
  have hY3 : 3 ≤ Y := by
    have : (3 : ℝ) < Y := by linarith
    exact_mod_cast this.le
  have hYR : (3 : ℝ) ≤ Y := by exact_mod_cast hY3
  have hlY : 0 < log Y := log_pos (by linarith)
  have hlYup : log Y ≤ log z / 37 := by
    rw [← hlogy]; exact log_le_log (by linarith) hYle
  have hlYlo : log z / 74 ≤ log Y := by
    have h1 : log (y / 2) ≤ log Y := log_le_log (by linarith) (by linarith)
    rw [log_div hy0.ne' (by norm_num), hlogy] at h1
    linarith
  have hYz : Y < z := by
    have h1 : log Y < log z := by linarith
    have := (log_lt_log_iff (by linarith) (by linarith)).mp h1
    exact_mod_cast this
  set Q := Nat.primesLE Y
  have hQp : ∀ p ∈ Q, p.Prime := fun p hp => (Nat.mem_primesLE.mp hp).2
  set H : ℕ → ℝ := fun p => hFun g p
  have hhalf := bz d z Y hd hY3 hYz hlYup hM1
  have hE := cc d Y hd0 hd
  have hM3Y := hM3 Y (by omega)
  have hQpos : 0 < ∏ p ∈ Q, (1 - 1 / (p : ℝ)) := prod_pos fun p hp => by
    have : (2 : ℝ) ≤ p := by exact_mod_cast (hQp p hp).two_le
    have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) this
    linarith
  have hinv : log Y / M ≤ (∏ p ∈ Q, (1 - 1 / (p : ℝ)))⁻¹ := by
    rw [le_inv_comm₀ (by positivity) hQpos, inv_div]; exact hM3Y
  
  have h2d : 2 ∈ d.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, even_iff_two_dvd.mp hd, hd0.ne'⟩
  have hsplit2 : ∏ p ∈ d.primeFactors, (1 - 1 / (p : ℝ))
      = (1 / 2) * ∏ p ∈ d.primeFactors with 2 < p, (1 - 1 / (p : ℝ)) := by
    have : d.primeFactors.filter (fun p => 2 < p) = d.primeFactors.erase 2 := by
      ext p; simp only [mem_filter, mem_erase]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨by omega, h1⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h2, by have := (Nat.prime_of_mem_primeFactors h2).two_le; omega⟩
    rw [this, ← mul_prod_erase _ _ h2d]; norm_num
  have hodd := ap d hd0
  have hD : 1 / 4 ≤ (∏ p ∈ d.primeFactors, (1 - 1 / (p : ℝ))) * pairSingularProduct d := by
    rw [hsplit2]
    have : 1 / 2 * (∏ p ∈ d.primeFactors with 2 < p, (1 - 1 / (p : ℝ))) * pairSingularProduct d
        = 1 / 2 * ((∏ p ∈ d.primeFactors with 2 < p, (1 - 1 / (p : ℝ))) * pairSingularProduct d) := by
      ring
    linarith
  
  have hY2 : (log z / 74) ^ 2 / M ^ 2 ≤ ((∏ p ∈ Q, (1 - 1 / (p : ℝ)))⁻¹) ^ 2 := by
    have : log z / 74 / M ≤ (∏ p ∈ Q, (1 - 1 / (p : ℝ)))⁻¹ :=
      le_trans (div_le_div_of_nonneg_right hlYlo hM.le) hinv
    rw [← div_pow]; exact pow_le_pow_left₀ (by positivity) this 2
  have hDpos : 0 ≤ ∏ p ∈ d.primeFactors, (1 - 1 / (p : ℝ)) := prod_nonneg fun p hp => by
    have : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le
    rw [sub_nonneg, div_le_one (by linarith)]; exact this
  have hfinal : (log z / 74) ^ 2 / M ^ 2 * (1 / 8) ≤ pairG d z * pairSingularProduct d := by
    set A := (log z / 74) ^ 2 / M ^ 2
    set P := ∏ p ∈ d.primeFactors, (1 - 1 / (p : ℝ))
    set E := ∏ p ∈ Q, (1 + H p)
    set PP := pairSingularProduct d
    have hA0 : 0 ≤ A := by positivity
    have hPP0 : 0 ≤ PP := by linarith
    have a1 : A * P ≤ E := le_trans (mul_le_mul_of_nonneg_right hY2 hDpos) hE
    have a2 : A * (1 / 4) ≤ A * (P * PP) := mul_le_mul_of_nonneg_left hD hA0
    have a3 : A * P * PP ≤ E * PP := mul_le_mul_of_nonneg_right a1 hPP0
    have a4 : 1 / 2 * E * PP ≤ pairG d z * PP := mul_le_mul_of_nonneg_right hhalf hPP0
    have e1 : A * P * PP = A * (P * PP) := by ring
    have e2 : 1 / 2 * E * PP = 1 / 2 * (E * PP) := by ring
    linarith
  have hc : c * log z ^ 2 ≤ (log z / 74) ^ 2 / M ^ 2 * (1 / 8) := by
    have : (log z / 74) ^ 2 / M ^ 2 * (1 / 8) = (1 / (43808 * M ^ 2)) * log z ^ 2 := by
      field_simp; ring
    rw [this]; exact mul_le_mul_of_nonneg_right hmin2 (sq_nonneg _)
  linarith

end OMALib.Sieve

open scoped Classical
open Finset

namespace OMALib.Sieve

theorem ay : ∃ c : ℝ, 0 < c ∧ b2 c := by
  set M := exp OMALib.Mertens.mertens2Const
  have hM : 0 < M := exp_pos _
  refine ⟨min (1 / 2700) (1 / (43808 * M ^ 2)), lt_min (by norm_num) (by positivity),
    ai hM OMALib.Mertens.sum_log_div_le_nat ?_⟩
  intro N hN
  have h := (OMALib.Mertens.prod_one_sub_inv_bounds (N : ℝ) (by exact_mod_cast hN)).2
  rwa [Nat.floor_natCast] at h

theorem prime_pairs_upper_bound' :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 0 < d → Even d → ∀ x : ℕ, 2 ≤ x →
      (((range (x + 1)).filter (fun p => p.Prime ∧ (p + d).Prime)).card : ℝ)
        ≤ C * ((x : ℝ) / log x ^ 2) * pairSingularProduct d := by
  obtain ⟨c, hc, hG⟩ := ay
  exact am hc hG

end OMALib.Sieve

namespace OMA.P_Erdos244_erdos_244_R1_H2_R1_H2_R1_H1

open OMA.R_Erdos244_erdos_244_R1_H2_R1_H2_R1
open Finset Real
open scoped Classical

noncomputable def pairWeight (a b : ℕ) : ℝ :=
  if a ≠ b ∧ Even (max a b - min a b) then
    ∏ p ∈ (max a b - min a b).primeFactors with 2 < p, (1 + 1 / (p : ℝ))
  else 0

noncomputable def shiftWeight (N a b : ℕ) : ℝ :=
  if a = b then log N
  else if Even (max a b - min a b) then pairWeight a b else 1

def primeLayer (N a : ℕ) : Finset ℕ :=
  ((range (N / 2)).filter Nat.Prime).image (fun p => p + a)

private theorem translate_pairs_le (N a b : ℕ) (hab : a ≤ b) :
    (primeLayer N a ∩ primeLayer N b).card ≤
      ((range (N + 1)).filter (fun p => p.Prime ∧ (p + (b - a)).Prime)).card := by
  apply card_le_card_of_injOn (fun x => x - b)
  · intro x hx
    have ⟨hx₁, hx₂⟩ := mem_inter.mp (show x ∈ primeLayer N a ∩ primeLayer N b from hx)
    obtain ⟨p, hp, hpadd⟩ := mem_image.mp hx₁
    obtain ⟨q, hq, hqadd⟩ := mem_image.mp hx₂
    have hp' := (mem_filter.mp hp).2
    have hq' := mem_filter.mp hq
    have hbound := mem_range.mp hq'.1
    change x - b ∈ (range (N + 1)).filter (fun p => p.Prime ∧ (p + (b - a)).Prime)
    rw [show x - b = q by omega]
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), hq'.2, by rwa [show q + (b - a) = p by omega]⟩
  · intro x hx y hy he
    have ⟨p, _, hp⟩ := mem_image.mp (mem_inter.mp (show x ∈ primeLayer N a ∩ primeLayer N b from hx)).2
    have ⟨q, _, hq⟩ := mem_image.mp (mem_inter.mp (show y ∈ primeLayer N a ∩ primeLayer N b from hy)).2
    change x - b = y - b at he
    omega

private theorem odd_pairs_le_one (N d : ℕ) (hd : 0 < d) (ho : ¬ Even d) :
    ((range (N + 1)).filter (fun p => p.Prime ∧ (p + d).Prime)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro p hp q hq
  have hodd := Nat.not_even_iff.mp ho
  have small : ∀ r : ℕ, r.Prime → (r + d).Prime → r = 2 := by
    intro r hr hrs
    have hr2 := hr.two_le
    rcases hr.eq_two_or_odd with h | h
    · exact h
    · rcases hrs.eq_two_or_odd with h' | h' <;> omega
  exact (small p (mem_filter.mp hp).2.1 (mem_filter.mp hp).2.2).trans
    (small q (mem_filter.mp hq).2.1 (mem_filter.mp hq).2.2).symm

private theorem log_sq_le_four_mul (x : ℝ) (hx : 1 ≤ x) : log x ^ 2 ≤ 4 * x := by
  have hpos : 0 < sqrt x := sqrt_pos.mpr (by linarith)
  have hs := log_le_sub_one_of_pos hpos
  rw [log_sqrt (by linarith : 0 ≤ x)] at hs
  have h1 : log x ≤ 2 * sqrt x := by linarith
  have h2 := mul_self_le_mul_self (log_nonneg hx) h1
  nlinarith [sq_sqrt (by linarith : 0 ≤ x)]

private theorem translate_le_primeCounting (N a : ℕ) :
    (primeLayer N a).card ≤ Nat.primeCounting N := by
  unfold primeLayer
  apply card_image_le.trans
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  exact card_le_card fun p hp =>
    mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp (mem_filter.mp hp).1; omega),
      (mem_filter.mp hp).2⟩

theorem uniform_bound : H1 := by
  change ∃ A : ℝ, 0 < A ∧ ∃ M : ℕ, 2 ≤ M ∧ ∀ N : ℕ, M ≤ N → ∀ a b : ℕ,
    ((primeLayer N a ∩ primeLayer N b).card : ℝ) ≤
      A * ((N : ℝ) / log N ^ 2) * shiftWeight N a b
  obtain ⟨S, hS, hsieve⟩ := OMALib.Sieve.prime_pairs_upper_bound'
  have hCheb := Chebyshev.eventually_primeCounting_le (ε := 1) (by norm_num)
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp hCheb
  obtain ⟨m, hm⟩ := exists_nat_ge X
  let A := max S (max 4 (log 4 + 1))
  have hSA : S ≤ A := le_max_left _ _
  have h4A : 4 ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have hCA : log 4 + 1 ≤ A := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨A, hS.trans_le hSA, max m 2, le_max_right _ _, ?_⟩
  intro N hN a b
  have hn : 2 ≤ N := (le_max_right _ _).trans hN
  have hXn : X ≤ (N : ℝ) := hm.trans (by exact_mod_cast ((le_max_left m 2).trans hN))
  have hlog : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  have hscale : 0 ≤ (N : ℝ) / log N ^ 2 := by positivity
  have ordered : ∀ a b : ℕ, a ≤ b →
      ((primeLayer N a ∩ primeLayer N b).card : ℝ) ≤
        A * ((N : ℝ) / log N ^ 2) * shiftWeight N a b := by
    intro a b hab
    rcases hab.eq_or_lt with rfl | hab
    · rw [inter_self, shiftWeight, if_pos rfl]
      have hπ := hX N hXn
      rw [Nat.floor_natCast] at hπ
      calc
        _ ≤ (Nat.primeCounting N : ℝ) := by exact_mod_cast translate_le_primeCounting N a
        _ ≤ (log 4 + 1) * (N : ℝ) / log N := hπ
        _ ≤ A * (N : ℝ) / log N := by gcongr
        _ = _ := by field_simp
    · let d := b - a
      have hd : 0 < d := Nat.sub_pos_of_lt hab
      rw [shiftWeight, if_neg hab.ne, max_eq_right hab.le, min_eq_left hab.le]
      by_cases he : Even d
      · rw [if_pos he, pairWeight, max_eq_right hab.le, min_eq_left hab.le,
          if_pos ⟨hab.ne, he⟩]
        change _ ≤ A * ((N : ℝ) / log N ^ 2) * OMALib.Sieve.pairSingularProduct d
        calc
          _ ≤ (((range (N + 1)).filter fun p => p.Prime ∧ (p + d).Prime).card : ℝ) := by
            exact_mod_cast translate_pairs_le N a b hab.le
          _ ≤ S * ((N : ℝ) / log N ^ 2) * OMALib.Sieve.pairSingularProduct d := hsieve d hd he N hn
          _ ≤ _ := by
            gcongr
            exact zero_le_one.trans (OMALib.Sieve.one_le_pairSingularProduct d)
      · rw [if_neg he, mul_one]
        calc
          _ ≤ 1 := by exact_mod_cast (translate_pairs_le N a b hab.le).trans (odd_pairs_le_one N d hd he)
          _ ≤ 4 * ((N : ℝ) / log N ^ 2) := by
            rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
            simpa using log_sq_le_four_mul N (by exact_mod_cast (show 1 ≤ N by omega))
          _ ≤ _ := mul_le_mul_of_nonneg_right h4A hscale
  rcases le_total a b with hab | hba
  · exact ordered a b hab
  · simpa only [inter_comm (primeLayer N b), shiftWeight, pairWeight, eq_comm (a := b),
      ne_comm (a := b), max_comm b a, min_comm b a] using ordered b a hba

end OMA.P_Erdos244_erdos_244_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos244_erdos_244_R1_H2_R1_H2_R1.H1 :=
  OMA.P_Erdos244_erdos_244_R1_H2_R1_H2_R1_H1.uniform_bound
