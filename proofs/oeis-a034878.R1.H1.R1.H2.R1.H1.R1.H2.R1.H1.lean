import OMAReductions.R_oeis_a034878_R1_H1_R1_H2_R1_H1_R1_H2_R1

-- Credit: @Rahpaka
-- Source: https://oeis.org/A034878

namespace A034878Interval

/-- Extending at either end of an interval gives a multiple of its product. -/
lemma subinterval {p k d n : ℕ} (h : p ≤ k - d) (hpk : 0 < p) (hn : k ≤ n) :
    k.descFactorial d ∣ n.descFactorial (n-p) := by
  have hdk : d ≤ k - p := by omega
  have hnk : n - k ≤ n - p := by omega
  apply dvd_trans (b := k.descFactorial (k-p))
  · rw [← Nat.descFactorial_mul_descFactorial hdk]
    exact dvd_mul_left _ _
  · rw [← Nat.descFactorial_mul_descFactorial hnk,
        show n - (n-k) = k by omega, show n - p - (n-k) = k-p by omega]
    exact dvd_mul_right _ _

/-- A prime-free interval ending before 904 cannot have a product divisible
by m! for m ≥ 22. We need neither the parity of k nor a length bound. -/
theorem factorial_bound {k d m : ℕ} (hk : 2 ≤ k) (hu : k < 904)
    (gap : ∀ q : ℕ, k - d < q → q ≤ k → ¬ q.Prime)
    (div : m.factorial ∣ k.descFactorial d) : m < 22 := by
  by_contra! hm
  have hv := (Nat.factorial_dvd_factorial hm).trans div
  -- If k has reached p, the interval must start strictly after this prime.
  -- Unless k reaches q, its product divides the product from p+1 to q-1.
  let jump := fun p q : ℕ =>
    if p.Prime ∧ ¬ (22 : ℕ).factorial ∣ (q-1).descFactorial (q-1-p) then q else 0
  have lower (qs : List ℕ) (p : ℕ) (hp : p ≤ k) : qs.foldl jump p ≤ k := by
    induction qs generalizing p with
    | nil => exact hp
    | cons q qs ih =>
      apply ih
      unfold jump
      split
      · rename_i good
        have cut : p ≤ k-d := le_of_not_gt fun h => gap p h hp good.1
        by_contra! small
        exact good.2 (hv.trans (subinterval cut good.1.pos (by omega)))
      · exact Nat.zero_le _
  let qs : List ℕ :=
    [23, 43, 61, 79, 97, 113, 131, 151, 167, 181, 199, 211, 229, 241, 251,
     269, 283, 293, 311, 317, 331, 349, 367, 383, 401, 419, 439, 457, 467,
     479, 491, 509, 523, 541, 557, 571, 587, 607, 619, 631, 647, 661, 677,
     691, 701, 719, 733, 751, 769, 787, 797, 811, 829, 839, 857, 863, 881,
     887, 904]
  have check : qs.foldl jump 2 = 904 := by
    unfold qs jump
    decide +kernel
  exact hu.not_ge (check ▸ lower qs 2 hk)

/-- The first possible endpoint is attained even for 23!, and the bound
on the factorial order below it is attained one endpoint earlier. -/
theorem sharp :
    (∀ q ∈ List.range 17, ¬ (888 + q).Prime) ∧
    (23 : ℕ).factorial ∣ (904 : ℕ).descFactorial 17 ∧
    (21 : ℕ).factorial ∣ (903 : ℕ).descFactorial 16 := by
  decide +kernel

end A034878Interval

theorem OMA.solution : OMA.R_oeis_a034878_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro k d p m _ hu hk _ _ _ gap hp hp19 _ hpm _ fact
  obtain ⟨l, hl⟩ := fact
  have hm : m < 22 := A034878Interval.factorial_bound (k := k) (d := d)
    (by omega) (by omega) gap (by rw [hl]; exact dvd_mul_right _ _)
  have : p = 20 ∨ p = 21 := by omega
  rcases this with rfl | rfl
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
