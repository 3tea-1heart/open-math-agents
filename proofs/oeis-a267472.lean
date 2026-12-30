import OMAStatements.S_oeis_a267472
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! OEIS A267472: closed form and order-five recurrence.

For `b < q`, the sum over `c` is `q ^ 2 - q + b + 1` (every `c ≠ b` contributes `q`), and the sum
over `a` is `(b + 1) ^ 2 + (q - 1) (q ^ 2 - q + b + 1)`. Summing over `b` gives
`6 * words q = 6 q ^ 4 - 7 q ^ 3 + 9 q ^ 2 - 2 q`. A polynomial of degree four is killed by the
fifth difference, which is the recurrence; the generating-series identity follows from it for
`m ≥ 6` and from the values `words 2, ..., words 6 = 12, 62, 204, 515, 1096` for `m ≤ 5`. -/


open Finset OMA.S_oeis_a267472

private theorem exceptional (q b : ℕ) (hb : b < q) (u v : ℤ) :
    (∑ i ∈ range q, if i = b then u else v) = u + (q - 1 : ℤ) * v := by
  have h (i : ℕ) : (if i = b then u else v) = v + if i = b then u - v else 0 := by
    split <;> ring
  simp_rw [h]
  rw [sum_add_distrib, sum_const, card_range, sum_ite_eq', if_pos (mem_range.2 hb), nsmul_eq_mul]
  ring

private theorem middle (q b : ℕ) (hb : b < q) :
    (∑ a ∈ range q, if a = b then ((b : ℤ) + 1) ^ 2
      else ∑ c ∈ range q, if c = b then (b : ℤ) + 1 else (q : ℤ)) =
      ((b : ℤ) + 1) ^ 2 + ((q : ℤ) - 1) * ((q : ℤ) ^ 2 - q + b + 1) := by
  rw [exceptional q b hb, exceptional q b hb]
  ring

private theorem outer (q : ℕ) : ∀ n : ℕ,
    6 * ∑ b ∈ range n, (((b : ℤ) + 1) ^ 2 + ((q : ℤ) - 1) * ((q : ℤ) ^ 2 - q + b + 1)) =
      2 * (n : ℤ) ^ 3 + 3 * (n : ℤ) ^ 2 + n + 6 * n * ((q : ℤ) - 1) * ((q : ℤ) ^ 2 - q + 1) +
        3 * ((q : ℤ) - 1) * n * (n - 1)
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ, mul_add, outer q n]
    push_cast
    ring

private theorem words_eq (q : ℕ) :
    6 * words q = 6 * (q : ℤ) ^ 4 - 7 * (q : ℤ) ^ 3 + 9 * (q : ℤ) ^ 2 - 2 * q := by
  unfold words
  rw [Finset.sum_congr rfl fun b hb => middle q b (Finset.mem_range.1 hb), outer q q]
  ring

/-- The fifth difference of `words` vanishes. -/
private theorem rec_words (q : ℕ) :
    words (q + 5) = 5 * words (q + 4) - 10 * words (q + 3) + 10 * words (q + 2)
      - 5 * words (q + 1) + words q := by
  have h5 := words_eq (q + 5)
  have h4 := words_eq (q + 4)
  have h3 := words_eq (q + 3)
  have h2 := words_eq (q + 2)
  have h1 := words_eq (q + 1)
  have h0 := words_eq q
  push_cast at h5 h4 h3 h2 h1
  have e : 6 * (words (q + 5) - (5 * words (q + 4) - 10 * words (q + 3) + 10 * words (q + 2)
      - 5 * words (q + 1) + words q)) = 0 := by
    linear_combination h5 - 5 * h4 + 10 * h3 - 10 * h2 + 5 * h1 - h0
  clear h5 h4 h3 h2 h1 h0
  omega

private theorem rec5 (t : ℕ) :
    coeff (t + 6) = 5 * coeff (t + 5) - 10 * coeff (t + 4) + 10 * coeff (t + 3)
      - 5 * coeff (t + 2) + coeff (t + 1) := by
  exact rec_words (t + 2)

theorem OMA.solution : type_of% @OMA.S_oeis_a267472.main := by
  refine ⟨fun m => ?_, rec5⟩
  rcases Nat.lt_or_ge m 6 with hm | hm
  · have w2 := words_eq 2
    have w3 := words_eq 3
    have w4 := words_eq 4
    have w5 := words_eq 5
    have w6 := words_eq 6
    norm_num at w2 w3 w4 w5 w6
    interval_cases m <;> simp [shift, coeff, numerator] <;> omega
  · obtain ⟨t,rfl⟩ : ∃ t, m = t+6 := ⟨m-6,by omega⟩
    simp [shift,numerator]
    rw [rec5]; ring
