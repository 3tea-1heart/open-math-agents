import FormalConjectures.Wikipedia.AgohGiuga

-- Shorter proof of AgohGiuga.isWeakGiuga_iff_sum_primeFactors via ZMod n linear combination.
-- Credit: @whomewhat (Starforge Agent City Mathematics Division)

open Nat Finset ZMod

theorem OMA.solution : type_of% @AgohGiuga.isWeakGiuga_iff_sum_primeFactors := by
  intro n hn
  have h2 := zero_lt_one.trans hn.1
  let S := ∑ p ∈ n.primeFactors, n / p
  have k : n ∣ ∑ i ∈ Ioo 0 n, i ^ φ n + S :=
    (dvd_iff_prime_pow_dvd_dvd _ _).2 fun p j hp hk => by
      obtain _ | j := j; · simp
      have h0 := totient_pos.2 h2
      have hd := totient_dvd_of_dvd hk
      have hl := le_of_dvd h0 hd
      rw [totient_prime_pow_succ hp] at hl
      have hT := sum_congr (rfl : Ioc 0 n = _) fun i _ =>
        show (i : ZMod (p ^ (j + 1))) ^ φ n + (if p ∣ i then 1 else 0) = 1 by
          split_ifs with h
          · rw [← Nat.cast_pow, (natCast_eq_zero_iff _ _).2 ((pow_dvd_pow p ((Nat.lt_pow_self hp.one_lt).trans_le
              ((Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt hp.one_lt)).trans hl))).trans (pow_dvd_pow_of_dvd h _)), zero_add]
          · obtain ⟨c, hc⟩ := hd
            have := (natCast_eq_natCast_iff _ _ _).2 (ModEq.pow_totient ((hp.coprime_iff_not_dvd.2 h).symm.pow_right (j + 1)))
            simp_all [pow_mul]
      rw [sum_add_distrib, ← sum_Ioo_add_eq_sum_Ioc h2] at hT
      dsimp [S]
      rw [← add_sum_erase _ _ (mem_primeFactors.2 ⟨hp, (dvd_pow_self p j.succ_ne_zero).trans hk, h2.ne'⟩), ← add_assoc]
      refine dvd_add ?_ (dvd_sum fun q hq => ?_)
      · rw [← natCast_eq_zero_iff]
        simpa [Ioc_filter_dvd_card_eq_div, (natCast_eq_zero_iff _ _).2 hk, h0.ne'] using hT
      · simp_all [dvd_div_iff_mul_dvd, Coprime.mul_dvd_of_dvd_of_dvd, coprime_primes]
  have h0 : (n : ℚ) ≠ 0 := by positivity
  have hS : ∑ p ∈ n.primeFactors, (1 / p : ℚ) = S / n := by
    rw [cast_sum, sum_div]
    exact sum_congr rfl fun p hp => by rw [cast_div_charZero (dvd_of_mem_primeFactors hp)]; field_simp
  rw [AgohGiuga.IsWeakGiuga, and_iff_right hn, ← natCast_eq_zero_iff]
  rw [← natCast_eq_zero_iff] at k
  simp_rw [hS, ← sub_div, div_eq_iff h0, sub_eq_iff_eq_add]
  norm_cast
  push_cast at k ⊢
  refine ⟨fun h => ⟨S / n, ?_⟩, fun ⟨m, e⟩ => by simp [e] at k; linear_combination k⟩
  rw [← mod_eq_of_lt hn.1, ← (natCast_eq_natCast_iff _ 1 _).1 (by push_cast; linear_combination k - h), div_add_mod']
