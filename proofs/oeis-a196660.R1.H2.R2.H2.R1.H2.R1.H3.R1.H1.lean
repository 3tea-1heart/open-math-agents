import OMAReductions.R_oeis_a196660_R1_H2_R2_H2_R1_H2_R1_H3_R1

-- Source: https://oeis.org/A196660
-- Credit: @PythonProgrammer77

/- The entry for n is a positive k for which k*n + (n-1) is prime.
   We verify the source condition on the entire interval. -/
private def checkKs (n : ℕ) : List ℕ → Bool
  | [] => true
  | k :: ks =>
    let p := k*n + (n-1)
    decide (0 < k ∧ k < n ∧ 2 ≤ p ∧ p.minFac = p) && checkKs (n+1) ks

private theorem checkKs_sound {n : ℕ} {ks : List ℕ} (h : checkKs n ks = true)
    (m : ℕ) (lo : n ≤ m) (hi : m < n + ks.length) :
    ∃ k : ℕ, 0 < k ∧ k < m ∧ Nat.Prime (k*m + (m-1)) := by
  induction ks generalizing n with
  | nil => simp at hi; omega
  | cons k ks ih =>
    simp only [checkKs, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨hk, hkn, hp⟩, tail⟩
    rcases lo.eq_or_lt with hnm | hnm
    · subst m
      exact ⟨k, hk, hkn, Nat.prime_def_minFac.mpr hp⟩
    · simp only [List.length_cons] at hi
      exact ih tail (by omega) (by omega)

private def multipliers : List ℕ :=
  [9, 5, 5, 4, 1, 2, 1, 5, 15, 2, 7, 23, 3, 2, 15, 1, 11, 3, 1, 1,
   23, 4, 7, 6, 21, 2, 3, 2, 7, 2, 11, 1, 9, 2, 5, 2, 3, 4, 5, 7,
   11, 3, 7, 1, 21, 6, 1, 3, 5, 1, 21, 3, 7, 2, 11, 1, 9, 3, 11, 3,
   9, 1, 3, 1, 1, 3, 5, 10, 5, 2, 41, 3, 7, 7, 11, 1, 1, 8, 5, 7,
   53, 1, 7, 2, 1, 2, 3, 14, 1, 5, 3, 4, 5, 4, 1, 17, 1, 2, 9, 17,
   7, 3, 15, 4, 9, 2, 1, 5, 15, 4, 23, 3, 5, 6, 5, 1, 21, 2, 1, 6,
   1, 4, 3, 6, 5, 11, 1, 2, 21, 4, 7, 3, 9, 4, 17, 7, 11, 2, 1, 4,
   11, 1, 13, 5, 1, 7, 15, 2, 31, 2, 3, 10, 3, 4, 5, 12, 3, 5, 9, 4,
   11, 8, 3, 14, 11, 2, 5, 3, 5, 2, 3, 1, 23, 2, 17, 1, 5, 5, 1, 2,
   1, 25, 9, 7, 13, 6, 3, 7, 9, 5, 7, 5, 5, 1, 3, 3, 5, 9, 7, 4,
   3, 4, 43, 2, 3, 2, 11, 2, 17, 5, 9, 1, 9, 1, 1, 2, 1, 4, 5, 2,
   13, 8, 7, 4, 5, 7, 19, 3, 7, 1, 3, 4, 17, 5, 7, 1, 5, 8, 7, 2,
   3, 1, 17, 1, 5, 2, 1, 5, 5, 1, 7, 9, 9, 1, 3, 3, 25, 2, 5, 1,
   3, 3, 5, 9, 1, 1, 11, 3, 11, 11, 3, 1, 5, 2, 19, 6, 5, 14, 17, 1,
   29, 8, 3, 4, 17, 4, 5, 5, 1, 2, 3, 1, 7, 5, 7, 1, 21, 4, 1, 2]

set_option maxHeartbeats 4000000 in
private theorem certified : checkKs 20001 multipliers = true := by
  decide +kernel

private theorem jackson_band (n : ℕ) (lo : 20000 < n) (hi : n ≤ 20300) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ Nat.Prime (k*n + (n-1)) := by
  have len : multipliers.length = 300 := by decide +kernel
  exact checkKs_sound certified n lo (by rw [len]; omega)

private theorem prime_for (n : ℕ) (lo : 20000 < n) (hi : n ≤ 20300) :
    ∃ p : ℕ, p.Prime ∧ n ∣ p + 1 ∧ p < n*n := by
  obtain ⟨k, _, hkn, hp⟩ := jackson_band n lo hi
  have h : k*n + (n-1) + 1 = n*(k+1) := by
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm n k]
    omega
  refine ⟨_, hp, ⟨k+1, h⟩, ?_⟩
  exact h.le.trans (Nat.mul_le_mul_left n hkn)

theorem OMA.solution : OMA.R_oeis_a196660_R1_H2_R2_H2_R1_H2_R1_H3_R1.H1 := by
  intro n lo hi _ _ _
  exact prime_for n lo hi
