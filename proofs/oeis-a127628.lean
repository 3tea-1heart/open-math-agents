import OMAStatements.S_oeis_a127628

-- Incumbent proof: @sntntHb. The shift lemma combines the weighted reindexing steps.
-- Here a single finite difference accounts for both shifted sums.

open OMA.S_oeis_a127628 Finset Nat

private def B (n k : ℕ) : ℚ := ((2*n).choose (n+k) : ℚ) - (2*n).choose (n+k+1)

private theorem ballot (n k : ℕ) (hk : k ≤ n) :
    ((2*n).choose (n-k) : ℚ) * (2*k+1) * 5^k / (n+k+1 : ℚ) = B n k * 5^k := by
  have h := congrArg (Nat.cast : ℕ → ℚ) (choose_succ_right_eq (2*n) (n+k))
  rw [show 2*n-(n+k) = n-k by omega] at h
  push_cast [cast_sub hk] at h
  unfold B
  rw [choose_symm_of_eq_add (show 2*n = n-k + (n+k) by omega), div_eq_iff (by positivity)]
  linear_combination (5 : ℚ)^k * h

private theorem step (n : ℕ) : 5*a (n+1) = 36*a n - 6*B n 0 := by
  have head : B (n+1) 0 = B n 0 + B n 1 := by
    unfold B
    simp only [add_zero, show 2*(n+1) = 2*n+2 by ring]
    rw [choose_succ_succ' (2*n+1) n,
      show (2*n+1).choose n = (2*n+1).choose (n+1) by apply choose_symm_of_eq_add; omega]
    simp only [choose_succ_succ', cast_add]
    ring
  let f (m k : ℕ) := B m k * 5^k
  have expand (m : ℕ) : a m = ∑ k ∈ range (m+1), f m k :=
    sum_congr rfl fun k hk => ballot m k (by simp at hk; omega)
  let t (k : ℕ) := f n (k+1) + 11*f n k
  have sum : 5*(∑ k ∈ range (n+1), f (n+1) (k+1)) - 36*a n = t (n+1) - t 0 := by
    rw [expand, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_range_sub]
    apply sum_congr rfl
    intro k _
    have pas : B (n+1) (k+1) = B n (k+2) + 2*B n (k+1) + B n k := by
      simp only [B, show 2*(n+1) = 2*n+2 by ring, show n+1+(k+1) = n+k+2 by ring,
        choose_succ_succ', cast_add]
      ring
    simp only [t, f, pas, pow_succ]
    ring
  have z (k) (hk : n < k) : B n k = 0 := by
    simp [B, choose_eq_zero_of_lt (by omega : 2*n < n+k),
      choose_eq_zero_of_lt (by omega : 2*n < n+k+1)]
  have ht : t (n+1) = 0 := by simp [t, f, z _ (by omega : n < n+1+1), z _ (by omega : n < n+1)]
  rw [expand (n+1), sum_range_succ', show f (n+1) 0 = B n 0 + B n 1 by simpa [f] using head]
  rw [ht, show t 0 = B n 1 * 5 + 11*B n 0 by simp [t,f]] at sum
  linear_combination sum

theorem OMA.solution : type_of% @OMA.S_oeis_a127628.main := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have cat (k : ℕ) : B k 0 = (k.centralBinom : ℚ) / (k+1) := by
    simpa [centralBinom_eq_two_mul_choose] using (ballot k 0 (Nat.zero_le _)).symm
  have h : ((m : ℚ)+2)*B (m+1) 0 = 2*(2*m+1 : ℚ)*B m 0 := by
    rw [cat, cat]
    push_cast
    field_simp
    have c : ((m : ℚ)+1) * (m+1).centralBinom = 2*(2*m+1 : ℚ)*m.centralBinom := by
      exact_mod_cast succ_mul_centralBinom_succ m
    linear_combination ((m : ℚ)+2)*c
  simp
  linear_combination ((m : ℚ)+2)*step (m+1) - 6*h - 2*(2*m+1 : ℚ)*step m
