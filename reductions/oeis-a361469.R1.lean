import OMAStatements.S_oeis_a361469

-- Reduction oeis-a361469.R1 of A361469: a(n) = bigomega(A249670(A003961(n))).
-- Credit: @djinyus
-- The conjecture (no term equals 1) follows from two classical statements about odd numbers:
-- H1: there is no odd perfect number; H2: no odd m has sigma(m) = q * m with q an odd prime.

namespace OMA.R_oeis_a361469_R1

open OMA.S_oeis_a361469

def H1 : Prop := ∀ m : ℕ, Odd m → ∑ d ∈ m.divisors, d ≠ 2 * m

def H2 : Prop := ∀ m q : ℕ, Odd m → q.Prime → Odd q → ∑ d ∈ m.divisors, d ≠ q * m

theorem nextPrime_odd (p : ℕ) (hp : p.Prime) : Odd (nextPrime p) := by
  have h := Nat.find_spec (Nat.exists_infinite_primes (p + 1))
  have h2 := hp.two_le
  have hq : (nextPrime p).Prime := h.2
  have hge : p + 1 ≤ nextPrime p := h.1
  exact hq.odd_of_ne_two (by omega)

theorem shift_odd (n : ℕ) : Odd (shift n) := by
  unfold shift Finsupp.prod
  apply Finset.prod_induction _ Odd (fun a b ha hb => ha.mul hb) odd_one
  intro x hx
  rw [Nat.support_factorization] at hx
  exact (nextPrime_odd x (Nat.prime_of_mem_primeFactors hx)).pow

theorem core (m : ℕ) (hm : Odd m) (h : (Nat.primeFactorsList (A249670 m)).length = 1) :
    ∃ q : ℕ, q.Prime ∧ ∑ d ∈ m.divisors, d = q * m := by
  have hpr : (A249670 m).Prime := by
    obtain ⟨p, hp⟩ := List.length_eq_one_iff.1 h
    have h0 : A249670 m ≠ 0 := by
      intro h0
      rw [h0] at hp
      simp at hp
    have hprod := Nat.prod_primeFactorsList h0
    rw [hp] at hprod
    have hpp : p.Prime := Nat.prime_of_mem_primeFactorsList (by rw [hp]; simp)
    simp at hprod
    rw [← hprod]
    exact hpp
  have hA : A249670 m = ((∑ d ∈ m.divisors, d) / Nat.gcd (∑ d ∈ m.divisors, d) m) *
      (m / Nat.gcd (∑ d ∈ m.divisors, d) m) := rfl
  rw [hA] at hpr
  have hmpos : 0 < m := hm.pos
  have hsm : m ≤ ∑ d ∈ m.divisors, d :=
    Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _)
      (Nat.mem_divisors_self m hmpos.ne')
  obtain ⟨s, hs⟩ : ∃ s, s = ∑ d ∈ m.divisors, d := ⟨_, rfl⟩
  rw [← hs] at hpr hsm ⊢
  have hg1 : Nat.gcd s m ∣ s := Nat.gcd_dvd_left s m
  have hg2 : Nat.gcd s m ∣ m := Nat.gcd_dvd_right s m
  rcases Nat.prime_mul_iff.1 hpr with ⟨hq, h1⟩ | ⟨hq, h1⟩
  · have hgm : Nat.gcd s m = m := Nat.eq_of_dvd_of_div_eq_one hg2 h1
    rw [hgm] at hq hg1
    exact ⟨s / m, hq, (Nat.div_mul_cancel hg1).symm⟩
  · have hgs : Nat.gcd s m = s := Nat.eq_of_dvd_of_div_eq_one hg1 h1
    rw [hgs] at hq hg2
    have hle : s ≤ m := Nat.le_of_dvd hmpos hg2
    have hsm' : s = m := le_antisymm hle hsm
    rw [hsm', Nat.div_self hmpos] at hq
    exact absurd hq Nat.not_prime_one

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a361469.main := by
  intro h1 h2 n _ ha
  obtain ⟨q, hq, hs⟩ := core (shift n) (shift_odd n) ha
  rcases hq.eq_two_or_odd' with rfl | hodd
  · exact h1 (shift n) (shift_odd n) hs
  · exact h2 (shift n) q (shift_odd n) hq hodd hs

end OMA.R_oeis_a361469_R1
