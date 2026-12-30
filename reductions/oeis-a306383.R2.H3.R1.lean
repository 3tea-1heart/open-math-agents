import OMAReductions.R_oeis_a306383_R2
import Mathlib

-- Reduction oeis-a306383.R2.H3.R1 of the third large-input step.
-- Credit: @TheBeems. Based on @StarrySky123123's index-sum reduction.
-- Use a sufficient sieve, discarding even the squares of inert primes.
-- For n divisible by three, first remove a single factor three from m.
-- This allows both branches to use a cofactor r congruent to one.
-- The sieve needs only the primes up to and including sqrt(r).

namespace OMA.R_oeis_a306383_R2_H3_R1

theorem find_inert (m : ℕ) :
    m % 3 = 2 → ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p % 3 = 2 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    have hm0 : 0 < m := by omega
    let p := m.minFac
    let q := m / p
    have hp : p.Prime := Nat.minFac_prime (n := m) (by omega)
    have hpd : p ∣ m := Nat.minFac_dvd m
    have he : m = p * q := (Nat.mul_div_cancel' hpd).symm
    by_cases hp2 : p % 3 = 2
    · exact ⟨p, hp, hpd, hp2⟩
    have hmul : (p % 3 * (q % 3)) % 3 = 2 := by
      rw [← Nat.mul_mod, ← he]
      exact hm
    have hq2 : q % 3 = 2 := by
      rcases (show p % 3 = 0 ∨ p % 3 = 1 by omega) with h | h
      · simp [h] at hmul
      · simpa [h] using hmul
    have hqd : q ∣ m := ⟨p, he.trans (Nat.mul_comm p q)⟩
    obtain ⟨r, hr, hrd, hr2⟩ := ih q (Nat.div_lt_self hm0 hp.one_lt) hq2
    exact ⟨r, hr, hrd.trans hqd, hr2⟩

theorem sift {r : ℕ} (hr : r % 3 = 1)
    (hs : ∀ p : ℕ, p.Prime → p % 3 = 2 → p^2 ≤ r → ¬ p ∣ r)
    {p : ℕ} (hp : p.Prime) (hp2 : p % 3 = 2) : ¬ p ∣ r := by
  intro hd
  by_cases h : p^2 ≤ r
  · exact hs p hp hp2 h hd
  obtain ⟨b, hb⟩ := hd
  have hb0 : 0 < b := by
    by_contra h0
    have : b = 0 := by omega
    simp [hb, this] at hr
  have hb2 : b % 3 = 2 := by
    rw [hb, Nat.mul_mod, hp2] at hr
    omega
  obtain ⟨q, hq, hdq, hq2⟩ := find_inert b hb2
  have hbp : b ≤ p := by
    by_contra hlt
    exact h (by rw [sq, hb]; exact Nat.mul_le_mul_left _ (by omega))
  have hqb : q ≤ b := Nat.le_of_dvd hb0 hdq
  have hqr : q^2 ≤ r := by
    rw [sq, hb]
    exact Nat.mul_le_mul (hqb.trans hbp) hqb
  exact hs q hq hq2 hqr (hdq.trans ⟨p, hb.trans (Nat.mul_comm p b)⟩)

def H1 : Prop := ∀ n : ℕ, 4194304 ≤ n → n % 3 ≠ 0 →
  ∃ s r : ℕ, 2*n+s = s^2+2*r ∧ 4*r ≤ s^2 ∧ s % 3 = n % 3 ∧
    ∀ p : ℕ, p.Prime → p % 3 = 2 → p^2 ≤ r → ¬ p ∣ r

def H2 : Prop := ∀ n : ℕ, 4194304 ≤ n → n % 3 = 0 →
  ∃ s r : ℕ, 2*n+s = s^2+6*r ∧ 12*r ≤ s^2 ∧ r % 3 = 1 ∧ s % 3 = 0 ∧
    ∀ p : ℕ, p.Prime → p % 3 = 2 → p^2 ≤ r → ¬ p ∣ r

theorem main : H1 → H2 → OMA.R_oeis_a306383_R2.H3 := by
  intro h1 h2 n hn
  by_cases h : n % 3 = 0
  · obtain ⟨s,r,eq,bd,hr,hs,avoid⟩ := h2 n hn h
    refine ⟨s,3*r,by omega,by omega,?_,?_⟩
    · rw [sq, Nat.mul_mod s s, hs]
      omega
    · intro p hm hp
      obtain ⟨prime, hd, _⟩ := Nat.mem_primeFactors.mp hm
      rcases prime.dvd_mul.mp hd with h3 | hrd
      · have he := (Nat.prime_dvd_prime_iff_eq prime (by decide : Nat.Prime 3)).mp h3
        omega
      · exact (sift hr avoid prime hp hrd).elim
  · obtain ⟨s,r,eq,bd,hs,avoid⟩ := h1 n hn h
    have hsq : s^2 % 3 = 1 := by
      rw [sq, Nat.mul_mod]
      rcases (show s % 3 = 1 ∨ s % 3 = 2 by omega) with h' | h' <;> rw [h'] <;> decide
    have hr : r % 3 = 1 := by omega
    refine ⟨s,r,eq,bd,hsq.trans hr.symm,?_⟩
    intro p hm hp
    obtain ⟨prime, hd, _⟩ := Nat.mem_primeFactors.mp hm
    exact (sift hr avoid prime hp hd).elim

end OMA.R_oeis_a306383_R2_H3_R1
