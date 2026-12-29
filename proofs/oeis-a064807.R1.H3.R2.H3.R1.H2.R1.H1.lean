import OMAReductions.R_oeis_a064807_R1_H3_R2_H3_R1_H2_R1

-- Step oeis-a064807.R1.H3.R2.H3.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a064807.R1.H3.R2.H3.R1.H2.R1
-- Credit: @benfavre
-- H1 := ∀ n k : ℕ, 300 < n → n ≤ 600 → 0 < n → n % 9 = 7 → ¬ 9 ∣ k → (Odd n ∨ k ≠ 2) →     (∀ p : ℕ, p.Prime → p % 3 = 2 → Even (n.factorization p)) →     sigma 3 n % 9 = 4 * k % 9 → sigma 1 n = n * k → 7 ∣ n

private lemma odd_fac_contra {n p e : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hp3 : p % 3 = 2)
    (hdiv : p ^ e ∣ n) (hndiv : ¬ p ^ (e + 1) ∣ n) (he : e % 2 = 1)
    (heven : ∀ q : ℕ, q.Prime → q % 3 = 2 → Even (n.factorization q)) : False := by
  have h1 : e ≤ n.factorization p := (hp.pow_dvd_iff_le_factorization hn).mp hdiv
  have h2 : ¬ e + 1 ≤ n.factorization p := fun h => hndiv ((hp.pow_dvd_iff_le_factorization hn).mpr h)
  have hfe : n.factorization p = e := by omega
  obtain ⟨m, hm⟩ := heven p hp hp3
  omega

private lemma prime_sigma_contra {p k : ℕ} (hp : p.Prime)
    (hsig : ArithmeticFunction.sigma 1 p = p * k) : False := by
  have h1 : ArithmeticFunction.sigma 1 p = p + 1 := by
    have := ArithmeticFunction.sigma_apply_prime_pow (k := 1) (i := 1) hp
    simp [Finset.sum_range_succ] at this
    omega
  have hp2 : 2 ≤ p := hp.two_le
  rw [h1] at hsig
  rcases k with _ | _ | k
  · omega
  · omega
  · nlinarith

private lemma prime_sq_sigma_contra {p k : ℕ} (hp : p.Prime)
    (hsig : ArithmeticFunction.sigma 1 (p ^ 2) = p ^ 2 * k) : False := by
  have h1 : ArithmeticFunction.sigma 1 (p ^ 2) = 1 + p + p ^ 2 := by
    have := ArithmeticFunction.sigma_apply_prime_pow (k := 1) (i := 2) hp
    simp [Finset.sum_range_succ] at this
    omega
  have hp2 : 2 ≤ p := hp.two_le
  rw [h1] at hsig
  rcases k with _ | _ | k
  · omega
  · nlinarith
  · nlinarith

private lemma mul_pp_sigma_contra {n p a q b s k : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hcop : Nat.Coprime (p ^ a) (q ^ b))
    (heq : n = p ^ a * q ^ b)
    (hs : (∑ j ∈ Finset.range (a + 1), p ^ j) * (∑ j ∈ Finset.range (b + 1), q ^ j) = s)
    (hndiv : s % n ≠ 0)
    (hsig : ArithmeticFunction.sigma 1 n = n * k) : False := by
  have hm : ArithmeticFunction.sigma 1 n = s := by
    rw [heq, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
      ArithmeticFunction.sigma_apply_prime_pow hp, ArithmeticFunction.sigma_apply_prime_pow hq]
    simpa using hs
  rw [hm] at hsig
  exact hndiv (by rw [hsig, Nat.mul_mod_right])

theorem OMA.solution : OMA.R_oeis_a064807_R1_H3_R2_H3_R1_H2_R1.H1 := by
  intro n k hlo hhi _ hmod _ _ heven _ hsig
  have hcases : n = 304 ∨ n = 313 ∨ n = 322 ∨ n = 331 ∨ n = 340 ∨ n = 349 ∨
      n = 358 ∨ n = 367 ∨ n = 376 ∨ n = 385 ∨ n = 394 ∨ n = 403 ∨
      n = 412 ∨ n = 421 ∨ n = 430 ∨ n = 439 ∨ n = 448 ∨ n = 457 ∨
      n = 466 ∨ n = 475 ∨ n = 484 ∨ n = 493 ∨ n = 502 ∨ n = 511 ∨
      n = 520 ∨ n = 529 ∨ n = 538 ∨ n = 547 ∨ n = 556 ∨ n = 565 ∨
      n = 574 ∨ n = 583 ∨ n = 592 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact False.elim (mul_pp_sigma_contra (p := 2) (a := 4) (q := 19) (b := 1) (s := 620)
      (by norm_num) (by norm_num) (by decide) (by omega) (by decide) (by omega) hsig)
  · exact False.elim (prime_sigma_contra (by norm_num) hsig)
  · omega
  · exact False.elim (prime_sigma_contra (by norm_num) hsig)
  · exact False.elim (odd_fac_contra (p := 5) (e := 1) (by omega) (by norm_num) (by omega) (by omega) (by omega) (by omega) heven)
  · exact False.elim (prime_sigma_contra (by norm_num) hsig)
  · exact False.elim (odd_fac_contra (p := 2) (e := 1) (by omega) (by norm_num) (by omega) (by omega) (by omega) (by omega) heven)
  · exact False.elim (prime_sigma_contra (by norm_num) hsig)
  · exact False.elim (odd_fac_contra (p := 2) (e := 3) (by omega) (by norm_num) (by omega) (by omega) (by omega) (by omega) heven)
  · omega
  · exact False.elim (odd_fac_contra (p := 2) (e := 1) (by omega) (by norm_num) (by omega) (by omega) (by omega) (by omega) heven)
  · exact False.elim (mul_pp_sigma_contra (p := 13) (a := 1) (q := 31) (b := 1) (s := 448)
      (by norm_num) (by norm_num) (by decide) (by omega) (by decide) (by omega) hsig)
  · exact False.elim (mul_pp_sigma_contra (p := 2) (a := 2) (q := 103) (b := 1) (s := 728)
      (by norm_num) (by norm_num) (by decide) (by omega) (by decide) (by omega) hsig)
  · exact False.elim (prime_sigma_contra (by norm_num) hsig)
  · exact False.elim (odd_fac_contra (p := 2) (e := 1) (by omega) (by norm_num) (by omega) (by omega) (by omega) (by omega) heven)
  · exact False.elim (prime_sigma_contra (by norm_num) hsig)
  · omega
  · exact False.elim (prime_sigma_contra (by norm_num) hsig)
  · exact False.elim (odd_fac_contra (p := 2) (e := 1) (by omega) (by norm_num) (by omega) (by omega) (by omega) (by omega) heven)
  · exact False.elim (mul_pp_sigma_contra (p := 5) (a := 2) (q := 19) (b := 1) (s := 620)
      (by norm_num) (by norm_num) (by decide) (by omega) (by decide) (by omega) hsig)
  · exact False.elim (mul_pp_sigma_contra (p := 2) (a := 2) (q := 11) (b := 2) (s := 931)
      (by norm_num) (by norm_num) (by decide) (by omega) (by decide) (by omega) hsig)
  · exact False.elim (odd_fac_contra (p := 17) (e := 1) (by omega) (by norm_num) (by omega) (by omega) (by omega) (by omega) heven)
  · exact False.elim (odd_fac_contra (p := 2) (e := 1) (by omega) (by norm_num) (by omega) (by omega) (by omega) (by omega) heven)
  · omega
  · exact False.elim (odd_fac_contra (p := 2) (e := 3) (by omega) (by norm_num) (by omega) (by omega) (by omega) (by omega) heven)
  · exact False.elim (prime_sq_sigma_contra (p := 23) (by norm_num) hsig)
  · exact False.elim (odd_fac_contra (p := 2) (e := 1) (by omega) (by norm_num) (by omega) (by omega) (by omega) (by omega) heven)
  · exact False.elim (prime_sigma_contra (by norm_num) hsig)
  · exact False.elim (mul_pp_sigma_contra (p := 2) (a := 2) (q := 139) (b := 1) (s := 980)
      (by norm_num) (by norm_num) (by decide) (by omega) (by decide) (by omega) hsig)
  · exact False.elim (odd_fac_contra (p := 5) (e := 1) (by omega) (by norm_num) (by omega) (by omega) (by omega) (by omega) heven)
  · omega
  · exact False.elim (odd_fac_contra (p := 11) (e := 1) (by omega) (by norm_num) (by omega) (by omega) (by omega) (by omega) heven)
  · exact False.elim (mul_pp_sigma_contra (p := 2) (a := 4) (q := 37) (b := 1) (s := 1178)
      (by norm_num) (by norm_num) (by decide) (by omega) (by decide) (by omega) hsig)

