import OMAReductions.R_Fermat_infinite_fermat_composite_R2

theorem OMA.solution : OMA.R_Fermat_infinite_fermat_composite_R2.H1 := by
  intro n p hp _ hlt hord hprime
  haveI : Fact p.Prime := ⟨hp⟩
  have hsq : ((2 : ZMod p) ^ (2 ^ n)) ^ 2 = 1 := by
    rw [← pow_mul, ← pow_succ, ← hord, pow_orderOf_eq_one]
  have hne : (2 : ZMod p) ^ (2 ^ n) ≠ 1 := by
    intro h1
    have hdvd := orderOf_dvd_of_pow_eq_one h1
    rw [hord] at hdvd
    have hle := Nat.le_of_dvd (by positivity) hdvd
    have : 2 ^ n < 2 ^ (n + 1) := Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self n)
    omega
  have hneg : (2 : ZMod p) ^ (2 ^ n) = -1 := by
    rcases sq_eq_one_iff.mp hsq with h1 | hneg
    · exact absurd h1 hne
    · exact hneg
  have hzero : ((n.fermatNumber : ℕ) : ZMod p) = 0 := by
    simp only [Nat.fermatNumber, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    rw [hneg]
    ring
  have hdvd : p ∣ n.fermatNumber := (ZMod.natCast_eq_zero_iff n.fermatNumber p).mp hzero
  have hnat : n.fermatNumber.Prime := Nat.prime_iff.mpr hprime
  rcases hnat.eq_one_or_self_of_dvd p hdvd with h1 | heq
  · exact hp.ne_one h1
  · omega
