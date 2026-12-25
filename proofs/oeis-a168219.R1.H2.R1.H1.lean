import OMAReductions.R_oeis_a168219_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/- An explicit member much larger than 300: 2^42. The predecessor of
   the candidate prime has just two distinct prime factors. Thus three
   checked power residues suffice for the Lucas primality criterion. -/
namespace CubicPrime
open OMA.S_oeis_a168219

private def p : ℕ := 1 + 10 * (2^42)^3

private def residue (m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | k+1, n =>
    let r := residue m k (n/2)
    r*r*(17^(n%2)) % m

private theorem residue_eq (m k n : ℕ) (hn : n < 2^k) :
    residue m k n = 17^n % m := by
  induction k generalizing n with
  | zero =>
    have : n = 0 := by simpa using hn
    simp [this, residue]
  | succ k ih =>
    rw [pow_succ] at hn
    have hr : residue m k (n/2) ≡ 17^(n/2) [MOD m] := by
      unfold Nat.ModEq
      rw [ih _ (by omega), Nat.mod_mod]
    have hs := ((hr.mul hr).mul_right (17^(n%2)))
    rw [← pow_add, ← pow_add, show n/2+n/2+n%2=n by omega] at hs
    exact hs

private lemma one (n : ℕ) (hn : n < 2^131) :
    (↑(17 : ℕ) : ZMod p) ^ n = 1 ↔ residue p 131 n = 1 := by
  rw [← Nat.cast_pow, ← Nat.cast_one (R := ZMod p), ZMod.natCast_eq_natCast_iff,
    residue_eq p 131 n hn]
  unfold Nat.ModEq
  rw [Nat.mod_eq_of_lt (show 1 < p by decide)]

private theorem candidate : p.Prime := by
  apply lucas_primality p (↑(17 : ℕ))
  · exact (one _ (by decide)).mpr (by decide +kernel)
  intro q hq hd
  rw [show p - 1 = 2^127 * 5 by decide] at hd
  rcases hq.dvd_mul.mp hd with h | h
  · rw [(Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h),
      ne_eq, one _ (by decide)]
    decide +kernel
  · rw [(Nat.prime_dvd_prime_iff_eq hq Nat.prime_five).mp h,
      ne_eq, one _ (by decide)]
    decide +kernel

private theorem member : 2^42 ∈ a168219Set := candidate

end CubicPrime

theorem OMA.solution : OMA.R_oeis_a168219_R1_H2_R1.H1 := by
  intro n hi _
  exact ⟨2^42, by omega, CubicPrime.member⟩
