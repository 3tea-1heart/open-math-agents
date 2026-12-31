import OMAReductions.R_oeis_a238703_R1_H2_R1_H1_R1_H2_R1

-- Step oeis-a238703.R1.H2.R1.H1.R1.H2.R1.H1
-- Credit: @oneski

/-!
Write n = m*q + r. It suffices to find k with k*q+1 prime and m ≤ k*r < 2*m.
For each q we cover 1/150 ≤ r/m < 1/8 with five overlapping intervals [1/k, 2/k).
When an interval misses on the right, 2*m ≤ k*r becomes the next lower bound.
-/

namespace A238703SmallRemainder

private def covers (q a : ℕ) : List ℕ → Bool
  | [] => decide (a ≤ 16)
  | k :: ks =>
    decide (a ≤ 2 * k ∧ 0 < k ∧ k ≤ 158 ∧ Nat.Prime (k * q + 1)) && covers q k ks

private theorem choose {q m r a : ℕ} (ks : List ℕ) (hc : covers q a ks = true)
    (lo : 2 * m ≤ a * r) (hi : 8 * r < m) :
    ∃ k : ℕ, 0 < k ∧ k ≤ 158 ∧ Nat.Prime (k * q + 1) ∧ m ≤ k * r ∧ k * r < 2 * m := by
  induction ks generalizing a with
  | nil =>
    simp only [covers, decide_eq_true_eq] at hc
    have h := lo.trans (Nat.mul_le_mul_right r hc)
    omega
  | cons k ks ih =>
    simp only [covers, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨ha, hk, hk', hp⟩, rest⟩ := hc
    by_cases h : k * r < 2 * m
    · have low := lo.trans (Nat.mul_le_mul_right r ha)
      rw [Nat.mul_assoc] at low
      exact ⟨k, hk, hk', hp, by omega, h⟩
    · exact ih rest (Nat.le_of_not_gt h)

private theorem rows (q : ℕ) (h₁ : 4 ≤ q) (h₂ : q ≤ 11) (h₃ : ¬q.Prime) :
    ∃ ks : List ℕ, covers q 300 ks = true := by
  interval_cases q
  · exact ⟨[150, 78, 39, 22, 13], by decide +kernel⟩
  · exact (h₃ (by decide)).elim
  · exact ⟨[151, 76, 38, 21, 11], by decide +kernel⟩
  · exact (h₃ (by decide)).elim
  · exact ⟨[150, 75, 39, 24, 12], by decide +kernel⟩
  · exact ⟨[158, 82, 42, 22, 12], by decide +kernel⟩
  · exact ⟨[151, 76, 40, 21, 13], by decide +kernel⟩
  · exact (h₃ (by decide)).elim

end A238703SmallRemainder

open A238703SmallRemainder

theorem OMA.solution : OMA.R_oeis_a238703_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro n m hn hmax hm _ hcop _ hq hnp hq' hr
  have h₀ : n % m ≠ 0 := by
    intro h
    have he := Nat.eq_one_of_dvd_coprimes hcop (dvd_refl m) (Nat.dvd_of_mod_eq_zero h)
    omega
  have hm4 := (Nat.le_div_iff_mul_le (show 0 < m by omega)).mp hq
  have hlo : 2 * m ≤ 300 * (n % m) := by omega
  obtain ⟨ks, hc⟩ := rows (n / m) hq hq' hnp
  obtain ⟨k, hk, hk', hp, low, high⟩ := choose ks hc hlo hr
  refine ⟨k, hk, by omega, ?_⟩
  have he : k * n = k * (n / m) * m + k * (n % m) := calc
    k * n = k * (m * (n / m) + n % m) := congrArg (k * ·) (Nat.div_add_mod n m).symm
    _ = _ := by ring
  have hf : k * n / m = k * (n / m) + 1 := by
    apply Nat.div_eq_of_lt_le
    · rw [Nat.add_mul, Nat.one_mul]
      omega
    · rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
      omega
  rwa [hf]
