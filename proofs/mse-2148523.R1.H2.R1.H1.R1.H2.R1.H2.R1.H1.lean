import OMAReductions.R_mse_2148523_R1_H2_R1_H1_R1_H2_R1_H2_R1

/-!
# Factorials between consecutive pronic numbers, 601 through 1200

Credit: @yi908478-oss. Source: Math Stack Exchange 2148523,
statement by @jarrettbranch. This checks only the two-factor interval.

If n! = a(a+1), then 4 n! + 1 is a square. Search for a gap
between consecutive squares by integer Newton iteration. The cubic
in guess approximates the base-2 logarithm of the root for n = 601 + i.
It is just a speed hint. Correctness uses only exact inequalities
checked by the kernel, with no convergence or rounding assumptions.
-/

private def improve (m : ℕ) : ℕ → ℕ → ℕ
  | 0, y => y
  | k + 1, y => improve m k ((y + m / y) / 2)

private def guess (i : ℕ) : ℕ :=
  2345 + i * (4622700000 + i * (545100 - 154 * i)) / 1000000000

private def gap (i m : ℕ) : Bool :=
  let y := improve m 15 (2 ^ (guess i))
  decide (y * y < m ∧ m < (y + 1) * (y + 1))

private def checkRange : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k + 1, n, f =>
    let g := (n + 1) * f
    gap (n - 600) (4 * g + 1) && checkRange k (n + 1) g

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem batch : checkRange 600 600 (Nat.factorial 600) = true := by
  decide +kernel

private theorem gap_sound (i m : ℕ) (h : gap i m = true) (a : ℕ) : a * a ≠ m := by
  let y := improve m 15 (2 ^ (guess i))
  have hh : y * y < m ∧ m < (y + 1) * (y + 1) := of_decide_eq_true h
  intro he
  rcases Nat.lt_or_ge y a with hy | hy
  · have hle := Nat.mul_le_mul (show y + 1 ≤ a from hy) (show y + 1 ≤ a from hy)
    exact (Nat.not_le_of_lt hh.2) (he ▸ hle)
  · have hle := Nat.mul_le_mul hy hy
    exact (Nat.not_le_of_lt hh.1) (he ▸ hle)

private theorem soundRange (k n : ℕ)
    (h : checkRange k n n.factorial = true)
    (m : ℕ) (lo : n < m) (hi : m ≤ n + k) (a : ℕ) :
    a * a ≠ 4 * m.factorial + 1 := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    simp only [checkRange, ← Nat.factorial_succ, Bool.and_eq_true] at h
    by_cases e : m = n + 1
    · subst m
      exact gap_sound _ _ h.1 a
    · exact ih (n + 1) h.2 (by omega) (by omega)

theorem OMA.solution : OMA.R_mse_2148523_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n a hlo hhi _ _ he
  apply soundRange 600 600 batch n hlo hhi (2 * a + 1)
  rw [← he]
  ring
