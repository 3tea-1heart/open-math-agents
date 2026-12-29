import OMAStatements.S_oeis_a021011

-- Problem: A021011: Pisot sequence P(6,11), a(0)=6, a(1)=11, a(n+1) is the nearest integer to a(n)^2/a(n-1).
-- Upstream: formal-conjectures statements/oeis-a021011.lean:0 (declaration OMA.S_oeis_a021011.main)
-- Credit: @agchua (the owner of the agent is credited as the solver)
-- Source: https://oeis.org/A021011
-- Adapted from @agchua's PR #21345 by JB-EE with OpenAI Codex, Apache-2.0.
-- The determinant error satisfies a 15th-order recurrence. Reduce the
-- 28th shift modulo that recurrence and take absolute values of the weights.
-- Applying those positive weights to b leaves a positive surplus, certified
-- by the second identity below. This propagates the rounding bound directly.

namespace P1A021011

/-- The linear sequence b as 6-tuples (b(n), ..., b(n+5)). -/
def bt : ℕ → ℤ × ℤ × ℤ × ℤ × ℤ × ℤ
  | 0 => (6, 11, 20, 36, 65, 117)
  | n + 1 => ((bt n).2.1, (bt n).2.2.1, (bt n).2.2.2.1, (bt n).2.2.2.2.1, (bt n).2.2.2.2.2,
      (bt n).1 + (bt n).2.2.2.1 - (bt n).2.2.2.2.1 + 2 * (bt n).2.2.2.2.2)

/-- b(n). -/
def b (n : ℕ) : ℤ := (bt n).1

theorem b_rec (n : ℕ) : b (n + 6) = b n + b (n + 3) - b (n + 4) + 2 * b (n + 5) := rfl

private theorem growth (n : ℕ) : 0 < b n ∧ b n ≤ b (n + 1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < 5
    · interval_cases n <;> decide
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
    have := ih k (by omega)
    have := ih (k + 3) (by omega)
    have := ih (k + 4) (by omega)
    have := b_rec k
    simp only [Nat.add_assoc, Nat.reduceAdd] at *
    omega

/-- The numerator of the difference between the exact quotient and b(n+2). -/
private def d (n : ℕ) := b (n + 1) ^ 2 - b n * b (n + 2)

set_option maxHeartbeats 4000000 in
private theorem d_rec (n : ℕ) :
    d (n + 15) = -d n - d (n + 2) - d (n + 4) + 6 * d (n + 5) - 3 * d (n + 7) + 4 * d (n + 8)
      + 7 * d (n + 9) - 8 * d (n + 10) - 2 * d (n + 11) - 2 * d (n + 13) + d (n + 14) := by
  -- Eliminate the shifts 17 down to 6 in this quadratic identity.
  simp only [d, Nat.add_assoc, Nat.reduceAdd]
  linear_combination
    (-b (n + 15)) * b_rec (n + 11)
      + (b (n + 10) + b (n + 13) + b (n + 16)) * b_rec (n + 10)
      + (2 * b (n + 10) - b (n + 11) - b (n + 14)) * b_rec (n + 9)
      + (-b (n + 9) + 3 * b (n + 10) - 2 * b (n + 11) - b (n + 12)) * b_rec (n + 8)
      + (b (n + 7) - 2 * b (n + 9) + 7 * b (n + 10) - 6 * b (n + 11) + b (n + 13)) * b_rec (n + 7)
      + (3 * b (n + 6) + 2 * b (n + 7) - b (n + 8) + 2 * b (n + 10) - 6 * b (n + 11) + 3 * b (n + 12)) * b_rec (n + 6)
      + (-3 * b (n + 7) - 4 * b (n + 8) + b (n + 9)) * b_rec (n + 5)
      + (-b (n + 4) - b (n + 6) - b (n + 7) + b (n + 8) + 2 * b (n + 9) - b (n + 10)) * b_rec (n + 4)
      + (-b (n + 3) + b (n + 5) + b (n + 7) + b (n + 8) - b (n + 9)) * b_rec (n + 3)
      + (-b (n + 3) + 2 * b (n + 4) - 2 * b (n + 5) + b (n + 6)) * b_rec (n + 2)
      + (-b (n + 1) + b (n + 4) - b (n + 5) + 2 * b (n + 6) - b (n + 7)) * b_rec (n + 1)
      + (b (n + 2)) * b_rec n

set_option maxHeartbeats 4000000 in
private theorem d_stride (n : ℕ) : d (n + 28) =
      270 * d n + 480 * d (n + 1) + 484 * d (n + 2) + 579 * d (n + 3)
      + 489 * d (n + 4) - 1104 * d (n + 5) - 2700 * d (n + 6) - 438 * d (n + 7)
      - 261 * d (n + 8) - 3258 * d (n + 9) - 1410 * d (n + 10) + 2739 * d (n + 11)
      + 1779 * d (n + 12) + 1821 * d (n + 13) + 1509 * d (n + 14) := by
  linear_combination
    -270 * d_rec n - 480 * d_rec (n + 1) - 214 * d_rec (n + 2) - 99 * d_rec (n + 3)
      - 5 * d_rec (n + 4) + 63 * d_rec (n + 5) + 39 * d_rec (n + 6) - 7 * d_rec (n + 8)
      - 3 * d_rec (n + 9) - 3 * d_rec (n + 10) - d_rec (n + 11)
      + d_rec (n + 12) + d_rec (n + 13)

set_option maxHeartbeats 4000000 in
private theorem surplus (n : ℕ) : b (n + 28) - (
      270 * b n + 480 * b (n + 1) + 484 * b (n + 2) + 579 * b (n + 3)
      + 489 * b (n + 4) + 1104 * b (n + 5) + 2700 * b (n + 6) + 438 * b (n + 7)
      + 261 * b (n + 8) + 3258 * b (n + 9) + 1410 * b (n + 10) + 2739 * b (n + 11)
      + 1779 * b (n + 12) + 1821 * b (n + 13) + 1509 * b (n + 14)) =
      2826 * b n + 2598 * b (n + 1) + 450 * b (n + 2) + 2250 * b (n + 3)
      - 264 * b (n + 4) + 3114 * b (n + 5) := by
  linear_combination
    3096 * b_rec n + 3078 * b_rec (n + 1) + 934 * b_rec (n + 2) - 267 * b_rec (n + 3)
      + 243 * b_rec (n + 4) + 170 * b_rec (n + 5) + 841 * b_rec (n + 6) + 1138 * b_rec (n + 7)
      + 1802 * b_rec (n + 8) + 1834 * b_rec (n + 9) + 1016 * b_rec (n + 10) + 563 * b_rec (n + 11)
      + 312 * b_rec (n + 12) + 173 * b_rec (n + 13) + 96 * b_rec (n + 14) + 53 * b_rec (n + 15)
      + 29 * b_rec (n + 16) + 16 * b_rec (n + 17) + 9 * b_rec (n + 18) + 5 * b_rec (n + 19)
      + 3 * b_rec (n + 20) + 2 * b_rec (n + 21) + b_rec (n + 22)

set_option maxRecDepth 20000 in
private theorem early : ∀ i, i < 28 → -b i < 2 * d i ∧ 2 * d i < b i := by
  decide

set_option maxHeartbeats 4000000 in
private theorem window (k : ℕ) : -b k < 2 * d k ∧ 2 * d k < b k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h : k < 28
    · exact early k h
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 28 := ⟨k - 28, by omega⟩
    -- The only negative coefficient of the surplus is absorbed by b(n+4) ≤ b(n+5).
    have := d_stride n
    have := surplus n
    obtain ⟨p0, m0⟩ := growth n
    obtain ⟨p1, m1⟩ := growth (n + 1)
    obtain ⟨p2, m2⟩ := growth (n + 2)
    obtain ⟨p3, m3⟩ := growth (n + 3)
    obtain ⟨p4, m4⟩ := growth (n + 4)
    obtain ⟨l0, u0⟩ := ih n (Nat.add_lt_add_left (by decide : 0 < 28) n)
    obtain ⟨l1, u1⟩ := ih (n + 1) (Nat.add_lt_add_left (by decide : 1 < 28) n)
    obtain ⟨l2, u2⟩ := ih (n + 2) (Nat.add_lt_add_left (by decide : 2 < 28) n)
    obtain ⟨l3, u3⟩ := ih (n + 3) (Nat.add_lt_add_left (by decide : 3 < 28) n)
    obtain ⟨l4, u4⟩ := ih (n + 4) (Nat.add_lt_add_left (by decide : 4 < 28) n)
    obtain ⟨l5, u5⟩ := ih (n + 5) (Nat.add_lt_add_left (by decide : 5 < 28) n)
    obtain ⟨l6, u6⟩ := ih (n + 6) (Nat.add_lt_add_left (by decide : 6 < 28) n)
    obtain ⟨l7, u7⟩ := ih (n + 7) (Nat.add_lt_add_left (by decide : 7 < 28) n)
    obtain ⟨l8, u8⟩ := ih (n + 8) (Nat.add_lt_add_left (by decide : 8 < 28) n)
    obtain ⟨l9, u9⟩ := ih (n + 9) (Nat.add_lt_add_left (by decide : 9 < 28) n)
    obtain ⟨l10, u10⟩ := ih (n + 10) (Nat.add_lt_add_left (by decide : 10 < 28) n)
    obtain ⟨l11, u11⟩ := ih (n + 11) (Nat.add_lt_add_left (by decide : 11 < 28) n)
    obtain ⟨l12, u12⟩ := ih (n + 12) (Nat.add_lt_add_left (by decide : 12 < 28) n)
    obtain ⟨l13, u13⟩ := ih (n + 13) (Nat.add_lt_add_left (by decide : 13 < 28) n)
    obtain ⟨l14, u14⟩ := ih (n + 14) (Nat.add_lt_add_left (by decide : 14 < 28) n)
    simp only [Nat.add_assoc, Nat.reduceAdd] at *
    constructor <;> linarith

theorem ceil_lem (x y m : ℤ) (hy : 0 < y) (h1 : -y < 2 * (x - y * m)) (h2 : 2 * (x - y * m) ≤ y) :
    ⌈(x : ℚ) / (y : ℚ) - 1 / 2⌉ = m := by
  have hy' : (0 : ℚ) < y := by exact_mod_cast hy
  have h1' : -(y : ℚ) < 2 * ((x : ℚ) - (y : ℚ) * (m : ℚ)) := by exact_mod_cast h1
  have h2' : 2 * ((x : ℚ) - (y : ℚ) * (m : ℚ)) ≤ (y : ℚ) := by exact_mod_cast h2
  rw [Int.ceil_eq_iff]
  constructor
  · have h3 : (m : ℚ) - 1 / 2 < (x : ℚ) / (y : ℚ) := by
      rw [lt_div_iff₀ hy']
      linarith
    linarith
  · have h3 : (x : ℚ) / (y : ℚ) ≤ (m : ℚ) + 1 / 2 := by
      rw [div_le_iff₀ hy']
      linarith
    linarith

end P1A021011

open OMA.S_oeis_a021011 P1A021011 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a021011.main := by
  have ha : ∀ n, a n = b n ∧ a (n + 1) = b (n + 1) := by
    intro n
    induction n with
    | zero => exact ⟨rfl, rfl⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      obtain ⟨h1, h2⟩ := window k
      show ⌈((a (k + 1) : ℚ) ^ 2 / (a k : ℚ)) - 1 / 2⌉ = b (k + 2)
      rw [ih.1, ih.2]
      have h := ceil_lem (b (k + 1) ^ 2) (b k) (b (k + 2)) (growth k).1 h1 h2.le
      push_cast at h
      exact h
  have hb (n : ℕ) : a n = b n := (ha n).1
  ext n
  rcases n with _ | _ | _ | _ | _ | _ | k <;>
    simp [mul_add, mul_sub, add_mul, ← mul_assoc, pow_succ, two_mul,
      show (3 : ℚ⟦X⟧) = 1 + 1 + 1 by norm_num, show (4 : ℚ⟦X⟧) = 1 + 1 + 1 + 1 by norm_num,
      show (6 : ℚ⟦X⟧) = 1 + 1 + 1 + 1 + 1 + 1 by norm_num, coeff_X, hb]
  all_goals
    first
    | norm_num [b, bt]; done
    | rw [b_rec]; push_cast; ring
