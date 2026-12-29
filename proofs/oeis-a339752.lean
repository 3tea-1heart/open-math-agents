import OMAStatements.S_oeis_a339752
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

namespace OMA.W262

open OMA.S_oeis_a339752

theorem dc_zero (d : ℕ) : digitCount d 0 = 0 := by
  simp [digitCount]

theorem dc_pos (d n : ℕ) (hn : 0 < n) :
    digitCount d n = (if n % 10 = d then 1 else 0) + digitCount d (n / 10) := by
  unfold digitCount
  rw [Nat.digits_def' (by norm_num) hn, List.count_cons]
  by_cases h : n % 10 = d <;> simp [h, add_comm]

def dcf : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | k + 1, d, n => if n = 0 then 0 else (if n % 10 = d then 1 else 0) + dcf k d (n / 10)

theorem div_lt_pow (k n : ℕ) (h : n < 10 ^ (k + 1)) : n / 10 < 10 ^ k := by
  rw [Nat.div_lt_iff_lt_mul (by norm_num)]
  rw [pow_succ] at h; exact h

theorem dcf_eq (d : ℕ) : ∀ k n, n < 10 ^ k → dcf k d n = digitCount d n := by
  intro k
  induction k with
  | zero =>
    intro n hn
    have : n = 0 := by simpa using hn
    subst this; simp [dcf, dc_zero]
  | succ k ih =>
    intro n hn
    simp only [dcf]
    by_cases h0 : n = 0
    · subst h0; simp [dc_zero]
    · rw [if_neg h0, dc_pos d n (by omega), ih (n / 10) (div_lt_pow k n hn)]

theorem cum_pred (d m : ℕ) : cumulative d m = cumulative d (m - 1) + digitCount d m := by
  cases m with
  | zero => simp [cumulative, dc_zero]
  | succ m => simp [cumulative]

-- Count positive integers at most n with units digit d by shifting a quotient.
def Ap (d n : ℕ) : ℕ := if d < 10 then (n + (10-d)%10)/10 else 0

theorem rec_eq (d : ℕ) : ∀ n, cumulative d n =
    Ap d n + 10 * cumulative d (n / 10 - 1) + (n % 10 + 1) * digitCount d (n / 10) := by
  intro n
  induction n with
  | zero =>
    simp [cumulative,dc_zero,Ap]
  | succ n ih =>
    have ha : Ap d (n+1) = Ap d n + (if (n+1)%10 = d then 1 else 0) := by
      unfold Ap
      split_ifs <;> omega
    rw [show cumulative d (n + 1) = cumulative d n + digitCount d (n + 1) from rfl, ih,
      dc_pos d (n + 1) (by omega), ha]
    by_cases hr : (n+1)%10 = 0
    · rw [show (n+1)/10 = n/10+1 by omega, hr, show n%10 = 9 by omega,
        Nat.add_sub_cancel, cum_pred d (n/10)]
      omega
    · rw [show (n+1)/10 = n/10 by omega, show (n+1)%10 = n%10+1 by omega,
        Nat.add_mul (n%10+1), one_mul]
      omega

def ff : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | k + 1, d, n => Ap d n + 10 * ff k d (n / 10 - 1) + (n % 10 + 1) * dcf k d (n / 10)

theorem ff_eq (d : ℕ) : ∀ k n, n < 10 ^ k → ff k d n = cumulative d n := by
  intro k
  induction k with
  | zero =>
    intro n hn
    have : n = 0 := by simpa using hn
    subst this; simp [ff, cumulative]
  | succ k ih =>
    intro n hn
    have h := div_lt_pow k n hn
    simp only [ff]
    rw [ih _ (by omega), dcf_eq d k _ h, rec_eq d n]

theorem cum_mono (d : ℕ) {a b : ℕ} (h : a ≤ b) : cumulative d a ≤ cumulative d b := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (by simp [cumulative])

def good : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, L, T => decide (T ≤ L)
  | k + 1, d, L, T => decide (T ≤ L) ||
      good k d (ff 13 d (L - 1) + 1) T

theorem good_sound (d : ℕ) : ∀ k L T, good k d L T = true → T ≤ 10 ^ 13 →
    ∀ n, L ≤ n → n < T → n ≤ cumulative d (n - 1) := by
  intro k
  induction k with
  | zero =>
    intro L T h _ n h1 h2
    simp [good] at h; omega
  | succ k ih =>
    intro L T h hT n h1 h2
    simp only [good, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h4
    · omega
    · have hR : ff 13 d (L - 1) = cumulative d (L - 1) := ff_eq d 13 _ (by omega)
      rw [hR] at h4
      by_cases hn : n ≤ cumulative d (L - 1)
      · exact le_trans hn (cum_mono d (by omega))
      · exact ih _ T h4 hT n (by omega) h2

theorem chains : ∀ d < 10, good 100 d 100559404367 1100000000000 = true := by
  intro d hd
  interval_cases d <;> decide +kernel

theorem big (d : ℕ) (hd : d < 10) : ∀ m, 100559404367 ≤ m → m ≤ cumulative d (m - 1) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    by_cases hB : m < 1100000000000
    · exact good_sound d 100 _ _ (chains d hd) (by norm_num) m hm hB
    · have hlt : (m - 1) / 10 < m := by omega
      have h1 := ih ((m - 1) / 10) hlt (by omega)
      have h2 := rec_eq d (m - 1)
      have h3 : (m - 1) / 10 ≤ Ap d (m - 1) := by
        unfold Ap; split_ifs <;> omega
      have h4 : Ap d (m - 1) + 10 * cumulative d ((m - 1) / 10 - 1) ≤ cumulative d (m - 1) := by
        rw [h2]; exact Nat.le_add_right _ _
      omega

theorem memN : Coincidence 100559404366 := by
  refine ⟨by norm_num, 0, by norm_num, ?_, ?_⟩
  all_goals rw [← ff_eq 0 13 _ (by norm_num)]; decide +kernel

end OMA.W262

theorem OMA.solution : type_of% @OMA.S_oeis_a339752.main := by
  refine ⟨OMA.W262.memN, ?_⟩
  rintro n ⟨hpos, d, hd, h1, h2⟩
  by_contra hgt
  have := OMA.W262.big d hd n (by omega)
  omega
