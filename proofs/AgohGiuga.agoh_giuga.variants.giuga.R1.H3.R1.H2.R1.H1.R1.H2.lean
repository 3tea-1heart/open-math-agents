import OMAReductions.R_AgohGiuga_agoh_giuga_variants_giuga_R1_H3_R1_H2_R1_H1_R1
import Mathlib

namespace OMA_Helpers

lemma pair_sign {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp4 : p % 4 = 3) (hq4 : q % 4 = 3) (hne : p ≠ q) :
    jacobiSym (q : ℤ) p * jacobiSym (p : ℤ) q = -1 := by
  have hc : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hne
  have hg : (p : ℤ).gcd q = 1 := by
    simpa [Int.gcd_eq_natAbs] using hc.gcd_eq_one
  rw [jacobiSym.quadratic_reciprocity_three_mod_four hq4 hp4, neg_mul, ← sq,
    jacobiSym.sq_one hg]

lemma all_pairs (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ p % 4 = 3) :
    (∏ p ∈ s, ∏ q ∈ s.erase p, jacobiSym (q : ℤ) p) = (-1 : ℤ) ^ (s.card / 2) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hps := hs p (Finset.mem_insert_self _ _)
    have ht : ∀ q ∈ s, q.Prime ∧ q % 4 = 3 :=
      fun q hq => hs q (Finset.mem_insert_of_mem hq)
    have hrow : ∀ q ∈ s, (∏ r ∈ (insert p s).erase q, jacobiSym (r : ℤ) q) =
        jacobiSym (p : ℤ) q * ∏ r ∈ s.erase q, jacobiSym (r : ℤ) q := by
      intro q hq
      have hne : q ≠ p := fun h => hp (h ▸ hq)
      rw [Finset.erase_insert_of_ne hne.symm, Finset.prod_insert]
      exact fun h => hp (Finset.mem_of_mem_erase h)
    have hsign : (∏ q ∈ s, jacobiSym (q : ℤ) p * jacobiSym (p : ℤ) q) =
        ∏ _q ∈ s, (-1 : ℤ) := by
      refine Finset.prod_congr rfl fun q hq => ?_
      exact pair_sign hps.1 (ht q hq).1 hps.2 (ht q hq).2 (fun h => hp (h.symm ▸ hq))
    rw [Finset.prod_insert hp, Finset.erase_insert hp, Finset.prod_congr rfl hrow,
      Finset.prod_mul_distrib, ih ht, ← mul_assoc, ← Finset.prod_mul_distrib, hsign,
      Finset.prod_const, Finset.card_insert_of_notMem hp, ← pow_add]
    rw [show s.card + s.card / 2 = 2 * (s.card / 2) + (s.card + 1) / 2 by omega,
      pow_add, pow_mul]
    norm_num

lemma prod_left (p : ℕ) (s : Finset ℕ) :
    (∏ q ∈ s, jacobiSym (q : ℤ) p) = jacobiSym ((∏ q ∈ s, q : ℕ) : ℤ) p := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Nat.cast_mul, jacobiSym.mul_left, ih]

lemma row_one {n p : ℕ} (hf : Squarefree n)
    (hsum : (∑ q ∈ n.primeFactors, n / q) = n * 2 + 1) (hp : p ∈ n.primeFactors) :
    (∏ q ∈ n.primeFactors.erase p, jacobiSym (q : ℤ) p) = 1 := by
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpn := Nat.dvd_of_mem_primeFactors hp
  have hrest : p ∣ ∑ q ∈ n.primeFactors.erase p, n / q := by
    refine Finset.dvd_sum fun q hq => ?_
    obtain ⟨hne, hq⟩ := Finset.mem_erase.mp hq
    have hc := (Nat.coprime_primes hpp (Nat.prime_of_mem_primeFactors hq)).mpr hne.symm
    apply hc.dvd_of_dvd_mul_left
    rwa [Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hq)]
  have heq := (Finset.add_sum_erase n.primeFactors (fun q => n / q) hp).trans hsum
  have hmod := congrArg (fun x : ℕ => x % p) heq
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hrest, Nat.add_zero, Nat.mod_mod,
    Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hpn 2),
    Nat.zero_add, Nat.mod_mod] at hmod
  have hprod : (∏ q ∈ n.primeFactors.erase p, q) = n / p := by
    apply Nat.eq_of_mul_eq_mul_left hpp.pos
    rw [Nat.mul_div_cancel' hpn, Finset.mul_prod_erase _ (fun q => q) hp,
      Nat.prod_primeFactors_of_squarefree hf]
  rw [prod_left, hprod, ← jacobiSym.one_left p]
  apply jacobiSym.mod_left'
  exact_mod_cast hmod

end OMA_Helpers

theorem OMA.solution : OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro n hc _ hf _ hsum L _ _ _ _ _ _ _ _ _ _ _ hall _ hcard _ _ _
  have hs : ∀ p ∈ n.primeFactors, p.Prime ∧ p % 4 = 3 := by
    intro p hp
    refine ⟨Nat.prime_of_mem_primeFactors hp, ?_⟩
    rcases hall p hp with h | h <;> omega
  have h := OMA_Helpers.all_pairs n.primeFactors hs
  have hodd : Odd (n.primeFactors.card / 2) := ⟨n.primeFactors.card / 4, by omega⟩
  rw [hodd.neg_one_pow] at h
  have hrows : ∀ p ∈ n.primeFactors,
      (∏ q ∈ n.primeFactors.erase p, jacobiSym (q : ℤ) p) = 1 := by
    intro p hp
    exact OMA_Helpers.row_one hf hsum hp
  rw [Finset.prod_eq_one hrows] at h
  norm_num at h
