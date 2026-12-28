import OMAReductions.R_oeis_a164901_R1

-- Step oeis-a164901.R1.H1: hypothesis H1 of reduction oeis-a164901.R1.
-- Credit: @MBimrose
--
-- Crossing argument (`aux`): a number `1 < m < a N` whose prime divisors all divide `a N`
-- is itself an earlier term.  Let `p` be the least prime factor of a composite term `t`.
-- If `p^2 < t` then `p^2` and `p` are earlier terms, and `p` divides both `t` and `p + p^2`.
-- Hence `t = p^2`, and `3` does not divide `t`, so `3` divides `t + 2`.

open OMA.R_oeis_a164901_R1 in
theorem OMA.solution : OMA.R_oeis_a164901_R1.H1 :=
  by
  rintro a ha t ⟨N, hN, rfl⟩ ht1 hprime
  by_contra htnp
  have aux : ∀ N m, 1 ≤ N → m < a N → 1 < m → (∀ q, q.Prime → q ∣ m → q ∣ a N) →
      ∃ n, 1 ≤ n ∧ n < N ∧ a n = m := by
    intro N m hN hmt hm1 hdiv
    by_contra hnot
    have key : ∀ n, 1 ≤ n → n ≤ N → a n ≤ m := fun n => n.strong_induction_on fun n ih hn hnN => by
      rcases (show n = 1 ∨ n = 2 ∨ 3 ≤ n by omega) with rfl | rfl | h3
      · exact ha.1.trans_le hm1.le
      · exact ha.2.1.trans_le hm1
      refine (ha.2.2 n h3).2 ⟨(ih (n - 1) (by omega) (by omega) (by omega)).lt_of_ne
        fun h => hnot ⟨n - 1, by omega, by omega, h⟩,
        fun i j hi hij hj => Nat.coprime_of_dvd fun q hq hqm hqs => hq.not_dvd_one ?_⟩
      rw [← (cop ha (show 3 ≤ N by omega) hi hij (by omega)).gcd_eq_one]
      exact Nat.dvd_gcd (hdiv q hq hqm) hqs
    exact (key N hN le_rfl).not_gt hmt
  have hp := Nat.minFac_prime ht1
  have hpt := Nat.minFac_dvd (a N)
  have hsq := Nat.minFac_sq_le_self (hN.trans (ge_self ha N hN)) htnp
  generalize (a N).minFac = p at hp hpt hsq
  rcases hsq.lt_or_eq with h | h
  · obtain ⟨j, hj, hjN, hjp⟩ := aux N _ hN h (one_lt_pow₀ hp.one_lt two_ne_zero)
      fun q hq h => (hq.dvd_of_dvd_pow h).trans hpt
    obtain ⟨i, hi, hij, hip⟩ := aux j p hj (by nlinarith [hp.one_lt]) hp.one_lt
      fun q _ h => hjp ▸ dvd_pow h two_ne_zero
    have := Nat.Coprime.coprime_dvd_left hpt (cop ha (by omega) hi hij hjN)
    simp [hip, hjp, hp.ne_one] at this
  · have h3 : ¬ 3 ∣ p := fun h3 => not_three_dvd ha N hN (h3.trans hpt)
    have : p ^ 2 % 3 = 1 := Nat.ModEq.pow_totient (Nat.prime_three.coprime_iff_not_dvd.2 h3).symm
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hprime).1 (by omega)
    omega
