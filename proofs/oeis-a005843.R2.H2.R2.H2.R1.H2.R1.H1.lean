import OMAReductions.R_oeis_a005843_R2_H2_R2_H2_R1_H2_R1

-- Step oeis-a005843.R2.H2.R2.H2.R1.H2.R1.H1
-- Credit: @op200

namespace A005843

-- The same short list works for all n, regardless of the original prime p.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma witnesses : ∀ n ∈ List.range' 301 300,
    ∃ q ∈ ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 41, 43, 73] : List ℕ),
      q ≤ 73 ∧ q.Prime ∧ (2 * n - q).Coprime (Nat.factorial 34) := by
  decide +kernel

-- A semiprime up to 1200 has a prime factor below 35.
lemma small_factor {m : ℕ} (hm : m ≤ 1200) (hs : m.IsSemiprime) : m.minFac ≤ 34 := by
  have composite : ¬ m.Prime := by
    intro prime
    have bad : (1 : ℕ) = 2 := prime.isAlmostPrime_one.2.symm.trans hs.2
    omega
  have hsq := Nat.minFac_sq_le_self (Nat.pos_of_ne_zero hs.1) composite
  by_contra! h
  have : 35 ^ 2 ≤ 1200 := (Nat.pow_le_pow_left (show 35 ≤ m.minFac from h) 2).trans (hsq.trans hm)
  omega

end A005843

theorem OMA.solution : OMA.R_oeis_a005843_R2_H2_R2_H2_R1_H2_R1.H1 := by
  intro n p hl hu _ _ _ hs _
  have mem : n ∈ List.range' 301 300 := List.mem_range'_1.mpr (by omega)
  obtain ⟨q, _, hq, hprime, hc⟩ := A005843.witnesses n mem
  have high : 34 < (2 * n - q).minFac :=
    (Nat.coprime_factorial_iff (by omega : 2 * n - q ≠ 1)).mp hc
  exact ⟨q, by omega, hprime, lt_of_le_of_lt (A005843.small_factor (by omega) hs) high⟩
