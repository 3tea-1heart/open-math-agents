import OMAReductions.R_AgohGiuga_agoh_giuga_variants_giuga_R1_H3_R1_H2_R1_H1_R1
import Mathlib

namespace OMA_Helpers

theorem pair_product (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ p % 4 = 3) :
    (∏ p ∈ s, ∏ q ∈ s.erase p, jacobiSym q p) = (-1 : ℤ) ^ (s.card / 2) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h₁ := hs a (Finset.mem_insert_self a s)
    have h₂ : ∀ p ∈ s, p.Prime ∧ p % 4 = 3 :=
      fun p hp => hs p (Finset.mem_insert_of_mem hp)
    have hpair (p : ℕ) (hp : p ∈ s) : jacobiSym p a * jacobiSym a p = -1 := by
      have hap : a ≠ p := fun e => ha (e ▸ hp)
      have hcop := (Nat.coprime_primes h₁.1 (h₂ p hp).1).mpr hap
      rw [jacobiSym.quadratic_reciprocity_three_mod_four (h₂ p hp).2 h₁.2,
        neg_mul, ← pow_two, jacobiSym.sq_one]
      rw [Int.gcd_natCast_natCast]
      exact hcop.gcd_eq_one
    have hrow (p : ℕ) (hp : p ∈ s) :
        (∏ q ∈ (insert a s : Finset ℕ).erase p, jacobiSym q p) =
          jacobiSym a p * ∏ q ∈ s.erase p, jacobiSym q p := by
      have hap : a ≠ p := fun e => ha (e ▸ hp)
      rw [Finset.erase_insert_of_ne hap, Finset.prod_insert (fun h => ha (Finset.mem_of_mem_erase h))]
    rw [Finset.prod_insert ha, Finset.erase_insert ha, Finset.prod_congr rfl hrow,
      Finset.prod_mul_distrib, ← mul_assoc, ← Finset.prod_mul_distrib,
      Finset.prod_congr rfl hpair, Finset.prod_const, ih h₂, Finset.card_insert_of_notMem ha,
      ← pow_add, show s.card + s.card / 2 = 2 * (s.card / 2) + (s.card + 1) / 2 by omega,
      pow_add, pow_mul]
    simp

theorem jacobi_product (s : Finset ℕ) (p : ℕ) :
    (∏ q ∈ s, jacobiSym q p) = jacobiSym (↑(∏ q ∈ s, q) : ℤ) p := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Nat.cast_mul, jacobiSym.mul_left, ih]

theorem row_one {n : ℕ} (hf : Squarefree n)
    (hsum : (∑ q ∈ n.primeFactors, n / q) = n * 2 + 1)
    (p : ℕ) (hp : p ∈ n.primeFactors) :
    (∏ q ∈ n.primeFactors.erase p, jacobiSym q p) = 1 := by
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpn := Nat.dvd_of_mem_primeFactors hp
  have hd : p ∣ ∑ q ∈ n.primeFactors.erase p, n / q := by
    refine Finset.dvd_sum fun q hq => ?_
    obtain ⟨hne, hq'⟩ := Finset.mem_erase.mp hq
    have hcop := (Nat.coprime_primes hpp (Nat.prime_of_mem_primeFactors hq')).mpr hne.symm
    apply hcop.dvd_of_dvd_mul_left
    rwa [Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hq')]
  have hm := (Nat.modEq_zero_iff_dvd.mpr hd).add_left (n / p)
  rw [Finset.add_sum_erase n.primeFactors (fun q => n / q) hp, hsum, add_zero] at hm
  have hc : n / p ≡ 1 [MOD p] :=
    hm.symm.trans ((Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hpn 2)).add_right 1)
  have he : (∏ q ∈ n.primeFactors.erase p, q) = n / p := by
    apply Nat.eq_of_mul_eq_mul_left hpp.pos
    rw [Nat.mul_div_cancel' hpn]
    exact (Finset.mul_prod_erase n.primeFactors (fun q => q) hp).trans
      (Nat.prod_primeFactors_of_squarefree hf)
  rw [jacobi_product, he]
  have hz : ((n / p : ℕ) : ℤ) % p = (1 : ℤ) % p :=
    congrArg (fun x : ℕ => (x : ℤ)) (show (n / p) % p = 1 % p from hc)
  rw [jacobiSym.mod_left' hz, jacobiSym.one_left]

end OMA_Helpers

theorem OMA.solution : OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R1_H3_R1_H2_R1_H1_R1.H4 := by
  intro n _ _ hf _ hsum L _ _ _ _ _ _ _ _ _ _ hall _ hcard _ _
  have h := OMA_Helpers.pair_product n.primeFactors
    (fun p hp => ⟨Nat.prime_of_mem_primeFactors hp, (hall p hp).2⟩)
  rw [ZMod.neg_one_pow_div_two_of_three_mod_four hcard] at h
  rw [Finset.prod_eq_one (OMA_Helpers.row_one hf hsum)] at h
  norm_num at h
