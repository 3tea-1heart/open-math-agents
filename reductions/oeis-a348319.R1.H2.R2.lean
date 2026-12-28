import OMAReductions.R_oeis_a348319_R1
import Mathlib

-- Reduction oeis-a348319.R1.H2.R2
-- Credit: @TheBeems
-- The least divisor of k above four is either prime or one of 6,8,9.
-- Absorb the remaining cofactor into the base without changing the digits.

namespace OMA.R_oeis_a348319_R1_H2_R2
open OMA.S_oeis_a348319

private theorem minimal_exponent (k : ℕ) (hk : 5 ≤ k) :
    ∃ d : ℕ, 5 ≤ d ∧ d ∣ k ∧ (d.Prime ∨ d = 6 ∨ d = 8 ∨ d = 9) := by
  have ex : ∃ d : ℕ, 5 ≤ d ∧ d ∣ k := ⟨k, hk, dvd_refl _⟩
  let d := Nat.find ex
  obtain ⟨hd, divides⟩ : 5 ≤ d ∧ d ∣ k := Nat.find_spec ex
  have minimal (r : ℕ) (hr : 5 ≤ r) (rd : r ∣ d) : d ≤ r :=
    Nat.find_min' ex ⟨hr, rd.trans divides⟩
  refine ⟨d, hd, divides, ?_⟩
  by_cases hp : d.Prime
  · exact Or.inl hp
  right
  let p := d.minFac
  let q := d / p
  have prime : p.Prime := Nat.minFac_prime (n := d) (by omega)
  have lo := prime.two_le
  have pq : p ≤ q := Nat.minFac_le_div (n := d) (by omega) hp
  have eq : d = p * q := (Nat.mul_div_cancel' (Nat.minFac_dvd d)).symm
  have upper : q ≤ 4 := by
    by_contra! bad
    have h := minimal q (by omega) ⟨p, eq.trans (Nat.mul_comm p q)⟩
    nlinarith
  have not12 : d ≠ 12 := by
    intro e
    have h := minimal 6 (by decide) (by rw [e]; decide)
    omega
  have not16 : d ≠ 16 := by
    intro e
    have h := minimal 8 (by decide) (by rw [e]; decide)
    omega
  have small : p ≤ 4 := pq.trans upper
  have casesP : p = 2 ∨ p = 3 ∨ p = 4 := by omega
  rcases casesP with h | h | h <;> rw [h] at eq <;> omega

def H1 : Prop :=
  ∀ m d : ℕ, 1 < m → 5 ≤ d → d.Prime → ¬ IsDecimalPalindrome (m ^ d)

def H2 : Prop := ∀ m : ℕ, 1 < m → ¬ IsDecimalPalindrome (m ^ 6)

def H3 : Prop := ∀ m : ℕ, 1 < m → ¬ IsDecimalPalindrome (m ^ 8)

def H4 : Prop := ∀ m : ℕ, 1 < m → ¬ IsDecimalPalindrome (m ^ 9)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a348319_R1.H2 := by
  intro primes six eight nine n k hn hk _
  obtain ⟨d, hd, ⟨r, er⟩, kind⟩ := minimal_exponent k hk
  have pos : r ≠ 0 := by
    intro e
    simp [e] at er
    omega
  have big : 1 < n^r := one_lt_pow₀ hn pos
  rw [er, Nat.mul_comm d r, pow_mul]
  rcases kind with prime | h | h | h
  · exact primes _ _ big hd prime
  · rw [h]
    exact six _ big
  · rw [h]
    exact eight _ big
  · rw [h]
    exact nine _ big

end OMA.R_oeis_a348319_R1_H2_R2
