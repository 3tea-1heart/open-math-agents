import OMAStatements.S_oeis_a113409

/-!
# A recurrence for OEIS A113409

Source: https://oeis.org/A113409/internal
The recurrence is due to R. J. Mathar (Nov 07 2012).
The upstream formal statement is by @hermitokatt.
Proof: @grp06.
The original generating-function argument is replaced here by finite differences.
-/

open OMA.S_oeis_a113409 Finset

private def central (k : ℕ) : ℤ := k.choose (k / 2)

private theorem centralStep (k : ℕ) :
    ((k : ℤ)+3)*central (k+2) = 2*central (k+1) + 4*(k+1 : ℤ)*central k := by
  have even (j : ℕ) : ((j : ℤ)+1)*central (2*j+1) = (2*j+1 : ℤ)*central (2*j) := by
    have h := Nat.choose_mul_succ_eq (2*j) j
    rw [show 2*j+1-j = j+1 by omega] at h
    unfold central
    rw [show (2*j+1)/2 = j by omega, show 2*j/2 = j by omega, mul_comm, mul_comm (2*j+1 : ℤ)]
    exact_mod_cast h.symm
  have odd (j : ℕ) : central (2*j+2) = 2*central (2*j+1) := by
    unfold central
    rw [show (2*j+2)/2 = j+1 by omega, show (2*j+1)/2 = j by omega,
      Nat.choose_succ_succ' (2*j+1) j,
      show (2*j+1).choose (j+1) = (2*j+1).choose j by apply Nat.choose_symm_of_eq_add; omega]
    push_cast
    ring
  obtain ⟨j,h⟩ : ∃ j, k = 2*j ∨ k = 2*j+1 := ⟨k/2, by omega⟩
  rcases h with rfl | rfl
  · push_cast
    linear_combination (2*j+3 : ℤ)*odd j + 4*even j
  · have h := even (j+1)
    rw [show 2*(j+1) = 2*j+2 by omega] at h
    push_cast at h ⊢
    linear_combination 2*h + (4*j+4 : ℤ)*odd j

private def b (n k : ℕ) : ℤ := (n-k).choose k

private theorem outside (n k : ℕ) (h : n < 2*k) : b n k = 0 := by
  simp [b, Nat.choose_eq_zero_of_lt (by omega : n-k < k)]

private theorem down (n k : ℕ) :
    (n+1-2*k : ℤ)*b (n+1) k = (n+1-k : ℤ)*b n k := by
  by_cases h : n+1 < 2*k
  · rw [outside _ _ h, outside _ _ (by omega), mul_zero, mul_zero]
  have e := congrArg (Nat.cast : ℕ → ℤ) (Nat.choose_mul_succ_eq (n-k) k)
  simp only [Nat.cast_mul, Nat.cast_sub (by omega : k ≤ n-k+1),
    Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega : k ≤ n)] at e
  unfold b
  rw [show n+1-k = n-k+1 by omega]
  linear_combination -e

private theorem diagonal (n k : ℕ) :
    (k+1 : ℤ)*b (n+1) (k+1) = (n-2*k : ℤ)*b n k := by
  by_cases h : n < 2*k
  · rw [outside _ _ (by omega), outside _ _ h, mul_zero, mul_zero]
  have e := congrArg (Nat.cast : ℕ → ℤ) (Nat.choose_succ_right_eq (n-k) k)
  simp only [Nat.cast_mul, Nat.cast_sub (by omega : k ≤ n-k),
    Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega : k ≤ n)] at e
  unfold b
  rw [Nat.add_sub_add_right]
  linear_combination e

private theorem pascal (n k : ℕ) : b (n+2) (k+1) = b (n+1) (k+1) + b n k := by
  by_cases h : k ≤ n
  · unfold b
    rw [show n+2-(k+1) = n-k+1 by omega, Nat.add_sub_add_right, Nat.choose_succ_succ']
    simp [add_comm]
  · rw [outside _ _ (by omega), outside _ _ (by omega), outside _ _ (by omega), add_zero]

theorem OMA.solution : type_of% @OMA.S_oeis_a113409.main := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have expand (j : ℕ) (hj : j ≤ m+4) :
      a j = ∑ k ∈ range (m+5), b j k * central k := by
    apply sum_subset (range_mono (by omega : j/2+1 ≤ m+5))
    intro k _ hk
    simp only [mem_range] at hk
    change b j k * central k = 0
    rw [outside _ _ (by omega), zero_mul]
  let w (k : ℕ) := 2*b (m+2) k - b (m+1) k
  let r (k : ℕ) := 2*b (m+4) k - 3*b (m+3) k + b (m+2) k
  have shift (k : ℕ) : r (k+1) = w k := by
    unfold r w
    linear_combination 2*pascal (m+2) k - pascal (m+1) k
  -- With these weights the entire recurrence is P(k) - P(k+1).
  let P (k : ℕ) := (k+1 : ℤ)*r k*central k +
    w k*((k+2 : ℤ)*central (k+1) - 2*central k)
  simp (disch := omega) only [expand, show m+4-1 = m+3 by omega,
    show m+4-2 = m+2 by omega, show m+4-3 = m+1 by omega, Nat.add_sub_cancel,
    mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  trans -(∑ k ∈ range (m+5), (P (k+1) - P k))
  · rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro k _
    have h := down (m+3) k
    have g := down (m+2) k
    have d := diagonal (m+1) k
    unfold P
    rw [shift]
    unfold r w
    push_cast at h g d ⊢
    linear_combination central k*(h-g+8*down m k+8*d-4*diagonal m k)
      + (2*b (m+2) (k+1)-b (m+1) (k+1))*centralStep k
  · rw [sum_range_sub]
    have z (j : ℕ) (h : j ≤ m+4) : b j (m+5) = 0 := outside _ _ (by omega)
    simp (disch := omega) only [P, r, w, z]
    simp [central, b]
