import OMAReductions.R_oeis_a247821_R1_H2_R1_H1_R1_H2_R1

-- Step oeis-a247821.R1.H2.R1.H1.R1.H2.R1.H1
-- Credit: @oneski

/-!
For odd m, an odd divisor sum forces m to be a square. In the given
range the only odd squares are 361, 441 and 529. Their divisor sums
are 381, 741 and 553 respectively, none of which is a square.
-/

open ArithmeticFunction

-- Adapted to use the geometric sum parity lemma in the imported reduction.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2607008ea4c5c0fc1a0a86f1c1205dac8ed08fe2/proofs/oeis-a227759.R1.H2.R1.H1.R1.H2.R1.H1.lean#L23-L44 (via LTS Wiki)
private theorem square_of_odd_sigma {n : ℕ} (hn : Odd n) (hs : Odd (sigma 1 n)) : IsSquare n := by
  have hn0 : n ≠ 0 := by obtain ⟨k, hk⟩ := hn; omega
  have hσ := Nat.odd_iff.mp hs
  have factor : n = ∏ q ∈ n.primeFactors, q ^ n.factorization q :=
    Nat.prod_primeFactors_pow_factorization hn0
  rw [factor]
  apply Finset.isSquare_prod
  intro q hq
  have heven : Even (n.factorization q) := by
    apply Nat.even_iff.mpr
    by_contra he
    have hsum : (∑ i ∈ Finset.range (n.factorization q + 1), q ^ i) % 2 = 0 := by
      rw [OMA.R_oeis_a247821_R1.sum_pow_mod_two q
        (hn.of_dvd_nat (Nat.dvd_of_mem_primeFactors hq))]
      omega
    have hd : (∑ i ∈ Finset.range (n.factorization q + 1), q ^ i) ∣ sigma 1 n := by
      rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn0]
      simp only [mul_one]
      exact Finset.dvd_prod_of_mem _ hq
    have hz := Nat.mod_eq_zero_of_dvd ((Nat.dvd_of_mod_eq_zero hsum).trans hd)
    omega
  obtain ⟨k, hk⟩ := heven
  exact ⟨q ^ k, by rw [hk, pow_add]⟩

private theorem squareCheck :
    ∀ u : Fin 25, 300 < u.val * u.val → (u.val * u.val) % 2 = 1 →
      ¬ IsSquare (sigma 1 (u.val * u.val)) := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a247821_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro m r lo hi hm _ _ _ hr hs _ _
  have ho : Odd (sigma 1 m) := by rw [hs]; exact hr.pow
  obtain ⟨u, rfl⟩ := square_of_odd_sigma hm ho
  have hu : u < 25 := by
    by_contra! h
    have := Nat.mul_self_le_mul_self h
    omega
  exact (squareCheck ⟨u, hu⟩ lo (Nat.odd_iff.mp hm) ⟨r, hs.trans (pow_two r)⟩).elim
