import OMAReductions.R_Erdos677_erdos_677_R5_H4_R1_H4_R1

/-!
# Proof of `Erdos677.erdos_677.R5.H4.R1.H4.R1.H1` (single-prime cubic corridor)

Here `lcm(1, ..., k - 1) ∣ p * (m - n)` with `p * (m - n) ≤ 2 * k ^ 4`, while Mathlib's
`2 ^ (k - 1) ≤ k * lcm(1, ..., k - 1)` and `2 * k ^ 5 < 2 ^ (k - 1)` (for `26 ≤ k`) contradict this.
-/

private lemma two_mul_pow_five_lt : ∀ k : ℕ, 26 ≤ k → 2 * k ^ 5 < 2 ^ (k - 1) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have := Nat.pow_le_pow_left (show 8 * (k + 1) ≤ 9 * k by omega) 5
    rw [mul_pow, mul_pow] at this
    rw [show k + 1 - 1 = k - 1 + 1 by omega, pow_succ 2]
    omega

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R5_H4_R1_H4_R1.H1 := by
  intro m n k _ hmn _ _ hr3 _ _ _ _ hk26 hnk ⟨p, hp, hpk, hdvd⟩ _
  have h := Chebyshev.two_pow_le_mul_lcmUpto (k - 1)
  rw [show Nat.lcmUpto (k - 1) = Finset.lcmInterval 0 (k - 1) by
      simp [Finset.lcmInterval]; rfl,
    show k - 1 + 1 = k by omega] at h
  have := Nat.mul_le_mul_left k <|
    (Nat.le_of_dvd (Nat.mul_pos hp.pos (by omega : 0 < m - n)) hdvd).trans <|
      Nat.mul_le_mul hpk (by omega : m - n ≤ 2 * k ^ 3)
  have : k * (k * (2 * k ^ 3)) = 2 * k ^ 5 := by ring
  have := two_mul_pow_five_lt k hk26
  omega
