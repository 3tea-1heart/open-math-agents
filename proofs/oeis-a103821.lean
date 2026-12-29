import OMAStatements.S_oeis_a103821

open OMA.S_oeis_a103821 Finset

-- The first difference is the weighted diagonal of Pascal's triangle.
private def term (n k : ℕ) : ℤ := (k.centralBinom : ℤ) * k.choose (n-k)
private def B (n : ℕ) : ℤ := ∑ k ∈ range (n+1), term n k

private theorem difference (n : ℕ) : a (n+1) = a n + B (n+1) := by
  unfold a B
  rw [sum_range_succ, sum_range_succ (n := n+1), ← add_assoc, ← sum_add_distrib]
  congr 1
  · apply sum_congr rfl
    intro k hk
    rw [sum_Icc_succ_top (show k ≤ n+1 by simp at hk; omega), mul_add]
    rfl
  · simp [term, Nat.centralBinom_eq_two_mul_choose]

private theorem cb (k : ℕ) :
    (k+1 : ℤ)*(k+1).centralBinom = 2*(2*k+1 : ℤ)*k.centralBinom := by
  exact_mod_cast Nat.succ_mul_centralBinom_succ k

private theorem adjacent (k j : ℕ) :
    (j+1 : ℤ)*k.choose (j+1) = (k-j : ℤ)*k.choose j := by
  by_cases h : j ≤ k
  · have e := congrArg (Nat.cast : ℕ → ℤ) (Nat.choose_succ_right_eq k j)
    push_cast [Nat.cast_sub h] at e
    linear_combination e
  · simp [Nat.choose_eq_zero_of_lt (by omega : k < j),
      Nat.choose_eq_zero_of_lt (by omega : k < j+1)]

private theorem step (n : ℕ) : (n+2 : ℤ)*B (n+2) =
    2*(2*n+3 : ℤ)*B (n+1) + 4*(n+1 : ℤ)*B n := by
  unfold B
  rw [sum_range_succ', sum_range_succ (n := n+1), sum_range_succ (n := n+1)]
  have boundary : (n+2 : ℤ)*term (n+2) (n+2) = 2*(2*n+3 : ℤ)*term (n+1) (n+1) := by
    have h := cb (n+1)
    simp [term] at h ⊢
    linear_combination h
  rw [show term (n+2) 0 = 0 by simp [term], add_zero, mul_add, boundary, mul_add (2*(2*n+3 : ℤ)),
    add_right_comm _ _ (4*(n+1 : ℤ)*_), add_left_inj, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro k hk
  let j := n-k
  have hn : n = k+j := by simp at hk; unfold j; omega
  have e : (j+1 : ℤ)*(k+1).choose (j+1) = (k+1 : ℤ)*k.choose j := by
    rw [mul_comm]
    exact_mod_cast (Nat.add_one_mul_choose_eq k j).symm
  unfold term
  rw [show n+2-(k+1) = j+1 by omega, show n+1-k = j+1 by omega, hn]
  rw [show k+j-k = j by omega]
  push_cast
  have pas : ((k+1).choose (j+1) : ℤ) = (k.choose j : ℤ) + k.choose (j+1) := by
    exact_mod_cast Nat.choose_succ_succ' k j
  linear_combination (k+1).centralBinom*(e + (k+1 : ℤ)*pas)
    + ((k.choose (j+1) : ℤ)+2*k.choose j)*cb k - 4*k.centralBinom*adjacent k j

theorem OMA.solution : type_of% @OMA.S_oeis_a103821.main := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h := step (m+1)
  simp [difference] at h ⊢
  linear_combination h
