import OMAStatements.S_oeis_a203150
import Mathlib

/-! Two steps of the recurrence give the closed form at even indices,
`products (2k) = (2^k, 3k 2^k / 2)`; one more step gives odd indices. -/

open OMA.S_oeis_a203150 in
theorem OMA.solution : type_of% @OMA.S_oeis_a203150.main := by
  have h (k : ℕ) : (products (2*k)).1 = 2^k ∧ 2 * (products (2*k)).2 = 3 * (k : ℤ) * 2^k := by
    induction k with
    | zero => simp [products]
    | succ k ih =>
      rw [mul_add]
      simp [products, digit, Nat.add_mod, pow_succ, ih.1]
      grind
  rintro (_|n) hn
  · omega
  have sq : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  obtain ⟨k, rfl|rfl⟩ := Nat.even_or_odd' n <;>
    have hb : 2 * ((products (2*k)).2 : ℝ) = 3 * (k : ℝ) * 2^k := by exact_mod_cast (h k).2
  all_goals
    norm_num [a, products, digit, Nat.add_mod, (h k).1, pow_succ, pow_mul, sq]
    grind
