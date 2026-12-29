import OMAReductions.R_AgrawalConjecture_agrawal_conjecture_R1_H2_R1_H1_R1

-- Step AgrawalConjecture.agrawal_conjecture.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction AgrawalConjecture.agrawal_conjecture.R1.H2.R1.H1.R1
-- Credit: @benfavre
-- H1 := ∀ n k : ℕ, n ≤ 300 → 1 < n → ¬ n.Prime → Odd n → 3 ≤ k →     2 ^ k ∣ n ^ 2 - 1 →     (2 ^ (k - 1) ∣ n - 1 ∨ 2 ^ (k - 1) ∣ n + 1) →     ((X : Polynomial (ZMod n)) ^ (2 ^ (k + 1)) - 1) ^ 2 ∣       ((X : Polynomial (ZMod n)) - 1) ^ n - ((X : Polynomial (ZMod n)) ^ n - 1) →     (∀ q : ℕ, q.Prime → q ∣ n →       ((X : Polynomial (ZMod q)) ^ (2 ^ (k + 1)) - 1) ^ 2 ∣         ((X : Polynomial (ZMod q)) - 1) ^ n - ((X : Polynomial (ZMod q)) ^ n - 1)) →     2 ^ (k + 1) ∣ n ^ 2 - 1

private lemma no_base2_pseudoprime_le_300 :
    ∀ n : Fin 301, 1 < n.val → n.val % 2 = 1 → n.val.minFac ≠ n.val →
      2 ^ n.val % n.val ≠ 2 := by
  decide +kernel

theorem OMA.solution : OMA.R_AgrawalConjecture_agrawal_conjecture_R1_H2_R1_H1_R1.H1 := by
  intro n k hn300 hn1 hnp hodd hk3 _ _ hdvd _
  exfalso
  obtain ⟨q, hq⟩ := hdvd
  have hev := congrArg (Polynomial.eval (-1 : ZMod n)) hq
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one] at hev
  have heven : Even (2 ^ (k + 1)) := by
    rw [pow_succ']
    exact even_two_mul _
  rw [heven.neg_one_pow, sub_self, zero_pow (by decide : 2 ≠ 0), zero_mul] at hev
  rw [hodd.neg_one_pow] at hev
  have h2 : (-2 : ZMod n) ^ n = (-2 : ZMod n) := by
    have h1 : (-1 : ZMod n) - 1 = -2 := by ring
    rw [h1] at hev
    linear_combination hev
  have h2' : (2 : ZMod n) ^ n = (2 : ZMod n) := by
    rw [show (-2 : ZMod n) = (-1) * 2 by ring, mul_pow, hodd.neg_one_pow] at h2
    linear_combination -h2
  have hcast : ((2 ^ n : ℕ) : ZMod n) = ((2 : ℕ) : ZMod n) := by
    simpa [Nat.cast_pow] using h2'
  have hmod : 2 ^ n % n = 2 % n := (ZMod.natCast_eq_natCast_iff' (2 ^ n) 2 n).mp hcast
  have h2lt : 2 % n = 2 := Nat.mod_eq_of_lt (by obtain ⟨t, ht⟩ := hodd; omega)
  rw [h2lt] at hmod
  have hmf : n.minFac ≠ n := fun h => hnp (h ▸ Nat.minFac_prime (by omega))
  exact no_base2_pseudoprime_le_300 ⟨n, by omega⟩ hn1 (Nat.odd_iff.mp hodd) hmf hmod

