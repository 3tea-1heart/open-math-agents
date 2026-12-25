import OMAReductions.R_oeis_a342916_R1_H1_R1_H1_R1

-- Step oeis-a342916.R1.H1.R1.H1.R1.H1: vacuous: an odd n has all prime factors at least 3, so 3^(#prime factors) <= n <= 300 < 3^11.

private theorem three_pow_card_le (n : ℕ) (hpos : 0 < n) (hodd : Odd n) :
    3 ^ n.primeFactors.card ≤ n := by
  have h := Finset.pow_card_le_prod n.primeFactors (fun p => p) 3 (fun p hp' => by
    have hpr := Nat.prime_of_mem_primeFactors hp'
    have hd := Nat.dvd_of_mem_primeFactors hp'
    have h2 := hpr.two_le
    rcases hpr.eq_two_or_odd' with h3 | ⟨k, hk⟩
    · subst h3
      have := Nat.odd_iff.mp hodd
      omega
    · show 3 ≤ p
      omega)
  exact h.trans (Nat.le_of_dvd hpos (Nat.prod_primeFactors_dvd n))

theorem OMA.solution : OMA.R_oeis_a342916_R1_H1_R1_H1_R1.H1 := by
  intro n hn _ hodd hc
  exfalso
  have h3 := three_pow_card_le n hodd.pos hodd
  have hk : 3 ^ 11 ≤ 3 ^ n.primeFactors.card := Nat.pow_le_pow_right (by norm_num) hc
  norm_num at hk
  omega
