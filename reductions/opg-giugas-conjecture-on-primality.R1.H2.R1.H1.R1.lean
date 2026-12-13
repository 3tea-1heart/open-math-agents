import OMAReductions.R_opg_giugas_conjecture_on_primality_R1_H2_R1
import Mathlib

/-!
# Removing the largest prime in the index-one case

The predecessor divisibilities exclude prime factors dividing one another's
predecessors. This gives a finite reciprocal bound to test separately.

Write the number as b * p with p the largest prime, and let A be the sum
of the cofactors of b. Then p * (b - A) = b - 1. The missing prime is
determined by the smaller factors alone. In fact d = b - A is a multiple
of p - 1, so A - 1 lies between d and its square in the divisibility order.
-/

namespace OMA.R_opg_giugas_conjecture_on_primality_R1_H2_R1_H1_R1

open Finset

/-- A finite sieve bound. Split by membership of 3 and 5, charge each prime
1/400, then bound the excess by summing over the allowed primes below 400. -/
def H1 : Prop :=
  ∀ S : Finset ℕ, S.card ≤ 60 →
    (∀ q ∈ S, q.Prime ∧ 2 < q) →
    (∀ q ∈ S, ∀ r ∈ S, ¬ q ∣ r - 1) →
    (∑ q ∈ S, 1 / (q : ℚ)) ≤ 1

/-- Exclude large sets of smaller factors by testing their cofactor deficit
and the single candidate it leaves for the final prime. -/
def H2 : Prop :=
  ∀ T : Finset ℕ, 60 ≤ T.card →
    (∀ q ∈ T, q.Prime ∧ 2 < q) →
    (∀ q ∈ T, ∀ r ∈ T, ¬ q ∣ r - 1) →
    let b := ∏ q ∈ T, q
    let A := ∑ q ∈ T, b / q
    let d := b - A
    let p := (b - 1) / d
    1 < A → A < b → d ∣ A - 1 → A - 1 ∣ d ^ 2 →
    p.Prime → (∀ q ∈ T, q < p) →
    (∀ q ∈ T, q - 1 ∣ b * p - 1) → False

private lemma deficit {b A p : ℕ} (hp : 2 < p) (hb : 1 < b)
    (hs : A * p + b = b * p + 1) (hk : p - 1 ∣ b * p - 1) :
    1 < A ∧ A < b ∧ (b - A) ∣ A - 1 ∧ A - 1 ∣ (b - A) ^ 2 ∧
      (b - 1) / (b - A) = p := by
  have hlt : A < b := by
    by_contra! h
    have := Nat.mul_le_mul_right p h
    omega
  let d := b - A
  have hd : 0 < d := Nat.sub_pos_of_lt hlt
  have hprod : d * p = b - 1 := by
    unfold d
    rw [Nat.sub_mul]
    omega
  have hdiv : p - 1 ∣ b - 1 := by
    have haux : b * p - 1 = b * (p - 1) + (b - 1) := by
      rw [Nat.mul_sub, mul_one]
      have := Nat.mul_le_mul_left b (show 1 ≤ p by omega)
      omega
    rw [haux] at hk
    exact (Nat.dvd_add_right (dvd_mul_left _ _)).mp hk
  have hstep : p - 1 ∣ d := by
    rw [← hprod, show d * p = d * (p - 1) + d by
      rw [← Nat.mul_succ, show (p - 1).succ = p by omega]] at hdiv
    exact (Nat.dvd_add_right (dvd_mul_left _ _)).mp hdiv
  have ha : 0 < A := by
    by_contra! h
    rw [show A = 0 by omega, zero_mul] at hs
    have := Nat.mul_le_mul_left b (show 1 ≤ p by omega)
    omega
  have hmul : d * (p - 1) + 1 = A := by
    rw [Nat.mul_sub, mul_one, hprod]
    unfold d
    omega
  have hpos := Nat.mul_pos hd (show 0 < p - 1 by omega)
  refine ⟨by omega, hlt, ?_, ?_, ?_⟩
  · rw [← show d * (p - 1) = A - 1 by omega]
    exact dvd_mul_right _ _
  · rw [← show d * (p - 1) = A - 1 by omega, sq]
    exact Nat.mul_dvd_mul_left d hstep
  · change (b - 1) / d = p
    rw [← hprod, Nat.mul_div_cancel_left _ hd]

theorem main : H1 → H2 → OMA.R_opg_giugas_conjecture_on_primality_R1_H2_R1.H1 := by
  intro sieve exclude n hn hsq _ hodd _ hsum hlocal
  let S := n.primeFactors
  have primes (q : ℕ) (hq : q ∈ S) : q.Prime ∧ 2 < q := by
    have hpr := Nat.prime_of_mem_primeFactors hq
    refine ⟨hpr, ?_⟩
    have htwo := hpr.two_le
    by_contra! h
    have hd := Nat.dvd_of_mem_primeFactors hq
    rw [show q = 2 by omega, Nat.dvd_iff_mod_eq_zero] at hd
    rw [Nat.odd_iff] at hodd
    omega
  have pred (r : ℕ) (hr : r ∈ S) : r - 1 ∣ n - 1 :=
    (hlocal r (primes r hr).1 (Nat.dvd_of_mem_primeFactors hr)).1
  have avoid (q : ℕ) (hq : q ∈ S) (r : ℕ) (hr : r ∈ S) : ¬ q ∣ r - 1 := by
    intro hd
    have h := Nat.dvd_sub (Nat.dvd_of_mem_primeFactors hq) (hd.trans (pred r hr))
    rw [show n - (n - 1) = 1 by omega] at h
    exact (primes q hq).1.ne_one (Nat.eq_one_of_dvd_one h)
  have many : 60 < S.card := by
    by_contra! h
    have hle : ((∑ q ∈ S, n / q : ℕ) : ℚ) ≤ n := by
      rw [Nat.cast_sum]
      calc
        _ ≤ ∑ q ∈ S, (n : ℚ) * (1 / (q : ℚ)) := by
          apply sum_le_sum
          intro q hq
          rw [mul_one_div]
          apply (le_div_iff₀ (by exact_mod_cast (primes q hq).1.pos)).mpr
          exact_mod_cast Nat.div_mul_le_self n q
        _ = (n : ℚ) * ∑ q ∈ S, 1 / (q : ℚ) := (mul_sum ..).symm
        _ ≤ n := mul_le_of_le_one_right (by positivity) (sieve S h primes avoid)
    have : (∑ q ∈ n.primeFactors, n / q) ≤ n := by exact_mod_cast hle
    omega
  have hne : S.Nonempty := card_pos.mp (by omega)
  let p := S.max' hne
  have hp : p ∈ S := S.max'_mem hne
  let T := S.erase p
  have sub : T ⊆ S := erase_subset _ _
  have size : 60 ≤ T.card := by
    rw [show T = S.erase p from rfl, card_erase_of_mem hp]
    omega
  let b := ∏ q ∈ T, q
  have hnprod : b * p = n :=
    (prod_erase_mul _ _ hp).trans (Nat.prod_primeFactors_of_squarefree hsq)
  have hbd (q : ℕ) (hq : q ∈ T) : q ∣ b := dvd_prod_of_mem id hq
  have hb : 1 < b := by
    obtain ⟨q,hq⟩ := card_pos.mp (show 0 < T.card by omega)
    have hbpos : 0 < b := Nat.pos_of_ne_zero (by
      intro h
      rw [h, zero_mul] at hnprod
      omega)
    exact (primes q (sub hq)).1.one_lt.trans_le (Nat.le_of_dvd hbpos (hbd q hq))
  have hs : (∑ q ∈ T, b / q) * p + b = b * p + 1 := by
    have hterm (q : ℕ) (hq : q ∈ T) : b / q * p = n / q := by
      rw [← hnprod, mul_comm b p, Nat.mul_div_assoc _ (hbd q hq), mul_comm]
    rw [sum_mul, sum_congr rfl hterm, hnprod, ← hsum, ← sum_erase_add _ _ hp]
    congr 1
    exact (Nat.div_eq_of_eq_mul_left (primes p hp).1.pos hnprod.symm).symm
  obtain ⟨hA, hlt, hdiv, hsquare, heq⟩ :=
    deficit (primes p hp).2 hb hs (by rw [hnprod]; exact pred p hp)
  specialize exclude T size (fun q hq => primes q (sub hq))
    (fun q hq r hr => avoid q (sub hq) r (sub hr)) hA hlt hdiv hsquare
  change ((b - 1) / (b - ∑ q ∈ T, b / q)).Prime → _ at exclude
  rw [heq] at exclude
  refine exclude (primes p hp).1 (fun q hq => ?_) (fun q hq => ?_)
  · exact lt_of_le_of_ne (S.le_max' q (sub hq)) (mem_erase.mp hq).1
  · rw [hnprod]
    exact pred q (sub hq)

end OMA.R_opg_giugas_conjecture_on_primality_R1_H2_R1_H1_R1
