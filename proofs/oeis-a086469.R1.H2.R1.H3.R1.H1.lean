import OMAReductions.R_oeis_a086469_R1_H2_R1_H3_R1
import Mathlib

/-!
The prime multiplicity hypotheses already force n ≥ 1500. For the least
and greatest prime factors p and P, choose an intermediate prime q.
If the higher exponent occurs at P, then p² q P³ divides n. Otherwise
use the prime with the higher exponent as q, giving p² q³ P² instead.
-/

-- Credit: @qwe75983 with OpenAI Codex

namespace OMA.P_oeis_a086469_R1_H2_R1_H3_R1_H1

private theorem three_factors {n p q P e f : ℕ} (hn : n ≠ 0)
    (hp : p.Prime) (hq : q.Prime) (hP : P.Prime) (hpq : p < q) (hqP : q < P)
    (a : 2 ≤ n.factorization p) (b : e ≤ n.factorization q)
    (c : f ≤ n.factorization P) :
    2^2 * 3^e * 5^f ≤ n := by
  have h2 := hp.two_le
  have h3 : 3 ≤ q := by omega
  have h4 : P ≠ 4 := fun h => (by decide : ¬ Nat.Prime 4) (h ▸ hP)
  have h5 : 5 ≤ P := by omega
  have u := (Nat.coprime_primes hp hq).mpr hpq.ne
  have v := (Nat.coprime_primes hp hP).mpr (hpq.trans hqP).ne
  have w := (Nat.coprime_primes hq hP).mpr hqP.ne
  have d := ((u.pow_left 2).pow_right e).mul_dvd_of_dvd_of_dvd
    ((hp.pow_dvd_iff_le_factorization hn).mpr a)
    ((hq.pow_dvd_iff_le_factorization hn).mpr b)
  have t := (((v.pow_left 2).mul_left (w.pow_left e)).pow_right f).mul_dvd_of_dvd_of_dvd
    d ((hP.pow_dvd_iff_le_factorization hn).mpr c)
  exact le_trans (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.pow_le_pow_left h2 2) (Nat.pow_le_pow_left h3 e))
    (Nat.pow_le_pow_left h5 f)) (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) t)

theorem lower_bound {n P : ℕ} (hn : 1 < n) (hP : P ∈ n.primeFactors)
    (hmax : ∀ p ∈ n.primeFactors, p ≤ P)
    (hbig : 2 ≤ n.factorization P) (hcard : 3 ≤ n.primeFactors.card)
    (hsmall : 2 ≤ n.factorization n.minFac)
    (h : ∃ r : ℕ, r.Prime ∧ r ∣ n ∧ n.factorization n.minFac < n.factorization r) :
    1500 ≤ n := by
  obtain ⟨r, hr, hd, he⟩ := h
  have h0 : n ≠ 0 := by omega
  have p := Nat.minFac_prime hn.ne'
  have big := Nat.prime_of_mem_primeFactors hP
  have high : 3 ≤ n.factorization r := by omega
  by_cases eq : r = P
  · subst r
    have hc : ({n.minFac, P} : Finset ℕ).card < n.primeFactors.card := by
      have hle := Finset.card_insert_le n.minFac ({P} : Finset ℕ)
      rw [Finset.card_singleton] at hle
      exact lt_of_le_of_lt hle (by omega)
    obtain ⟨q,hq,hne⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hne
    obtain ⟨pr, dv, _⟩ := Nat.mem_primeFactors.mp hq
    have hl := lt_of_le_of_ne (Nat.minFac_le_of_dvd pr.two_le dv) (Ne.symm hne.1)
    have hu := lt_of_le_of_ne (hmax q hq) hne.2
    have one : 1 ≤ n.factorization q :=
      (pr.pow_dvd_iff_le_factorization h0).mp (by simpa using dv)
    exact three_factors h0 p pr big hl hu hsmall one high
  · have ne : n.minFac ≠ r := fun h => he.ne (congrArg n.factorization h)
    have hl := lt_of_le_of_ne (Nat.minFac_le_of_dvd hr.two_le hd) ne
    have hu := lt_of_le_of_ne (hmax r (Nat.mem_primeFactors.mpr ⟨hr,hd,h0⟩)) eq
    exact le_trans (by decide : 1500 ≤ 2^2 * 3^3 * 5^2)
      (three_factors h0 p hr big hl hu hsmall high hbig)

end OMA.P_oeis_a086469_R1_H2_R1_H3_R1_H1

theorem OMA.solution : OMA.R_oeis_a086469_R1_H2_R1_H3_R1.H1 := by
  intro n P h hn hP hmax hbig hcard hsmall he
  have hl := OMA.P_oeis_a086469_R1_H2_R1_H3_R1_H1.lower_bound hn hP hmax hbig hcard hsmall he
  omega
