import OMAReductions.R_oeis_a344620_R2
import Mathlib

/-!
# A344620 step H1: two sign patterns settled by a = 2 and a = 7

For a prime p > 828 write χ(q) for the Jacobi (Legendre) symbol J(q | p).

* If χ(3) = χ(5) = 1, then a = 2 works: 2a = 4 = 2^2, a^2 - 1 = 3, a^2 + 1 = 5 < 4p.
* If χ(2) = χ(3) = χ(7) = 1, then a = 7 works: 2a = 14 = 2·7, a^2 - 1 = 48 = 4^2·3,
  a^2 + 1 = 50 = 5^2·2 < 4p.

Both cases are proved here. The rest of the step splits into
* H1: χ(3) ≠ 1 (half of all primes, by Dirichlet density);
* H2: χ(3) = 1, χ(5) ≠ 1 and not both χ(2) = 1 and χ(7) = 1.
-/

namespace OMA.R_oeis_a344620_R2_H1_R2

def H1 : Prop := ∀ p : ℕ, p.Prime → 828 < p → jacobiSym 3 p ≠ 1 → ∃ a : ℕ,
  2 ≤ a ∧ a^2+1 < 4*p ∧ jacobiSym (2*a : ℕ) p=1 ∧
  jacobiSym (a^2-1 : ℕ) p=1 ∧ jacobiSym (a^2+1 : ℕ) p=1

def H2 : Prop := ∀ p : ℕ, p.Prime → 828 < p → jacobiSym 3 p = 1 → jacobiSym 5 p ≠ 1 →
  ¬ (jacobiSym 2 p = 1 ∧ jacobiSym 7 p = 1) → ∃ a : ℕ,
  2 ≤ a ∧ a^2+1 < 4*p ∧ jacobiSym (2*a : ℕ) p=1 ∧
  jacobiSym (a^2-1 : ℕ) p=1 ∧ jacobiSym (a^2+1 : ℕ) p=1

lemma sq_sym (q p : ℕ) (hp : p.Prime) (hq : 0 < q) (hqp : q < p) :
    jacobiSym ((q : ℤ) ^ 2) p = 1 := by
  apply jacobiSym.sq_one'
  rw [Int.gcd_natCast_natCast]
  have h : ¬ p ∣ q := fun h => by have := Nat.le_of_dvd hq h; omega
  exact (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).2 h))

/-- a = 2 settles χ(3) = χ(5) = 1. -/
theorem case_two (p : ℕ) (hp : p.Prime) (hbig : 828 < p)
    (h3 : jacobiSym 3 p = 1) (h5 : jacobiSym 5 p = 1) : ∃ a : ℕ,
  2 ≤ a ∧ a^2+1 < 4*p ∧ jacobiSym (2*a : ℕ) p=1 ∧
  jacobiSym (a^2-1 : ℕ) p=1 ∧ jacobiSym (a^2+1 : ℕ) p=1 := by
  have h4 : jacobiSym 4 p = 1 := by
    have := sq_sym 2 p hp (by norm_num) (by omega)
    norm_num at this
    exact this
  refine ⟨2, le_refl _, by omega, ?_, ?_, ?_⟩
  · norm_num; exact h4
  · norm_num; exact h3
  · norm_num; exact h5

/-- a = 7 settles χ(2) = χ(3) = χ(7) = 1. -/
theorem case_seven (p : ℕ) (hp : p.Prime) (hbig : 828 < p)
    (h2 : jacobiSym 2 p = 1) (h3 : jacobiSym 3 p = 1) (h7 : jacobiSym 7 p = 1) : ∃ a : ℕ,
  2 ≤ a ∧ a^2+1 < 4*p ∧ jacobiSym (2*a : ℕ) p=1 ∧
  jacobiSym (a^2-1 : ℕ) p=1 ∧ jacobiSym (a^2+1 : ℕ) p=1 := by
  have h16 : jacobiSym 16 p = 1 := by
    have := sq_sym 4 p hp (by norm_num) (by omega)
    norm_num at this
    exact this
  have h25 : jacobiSym 25 p = 1 := by
    have := sq_sym 5 p hp (by norm_num) (by omega)
    norm_num at this
    exact this
  refine ⟨7, by norm_num, by omega, ?_, ?_, ?_⟩
  · have : ((2 * 7 : ℕ) : ℤ) = 2 * 7 := by norm_num
    rw [this, jacobiSym.mul_left, h2, h7]; norm_num
  · have : ((7 ^ 2 - 1 : ℕ) : ℤ) = 16 * 3 := by norm_num
    rw [this, jacobiSym.mul_left, h16, h3]; norm_num
  · have : ((7 ^ 2 + 1 : ℕ) : ℤ) = 25 * 2 := by norm_num
    rw [this, jacobiSym.mul_left, h25, h2]; norm_num

theorem main : H1 → H2 → OMA.R_oeis_a344620_R2.H1 := by
  intro hH1 hH2
  unfold OMA.R_oeis_a344620_R2.H1
  intro p hp hbig
  by_cases h3 : jacobiSym 3 p = 1
  · by_cases h5 : jacobiSym 5 p = 1
    · exact case_two p hp hbig h3 h5
    · by_cases h27 : jacobiSym 2 p = 1 ∧ jacobiSym 7 p = 1
      · exact case_seven p hp hbig h27.1 h3 h27.2
      · exact hH2 p hp hbig h3 h5 h27
  · exact hH1 p hp hbig h3

end OMA.R_oeis_a344620_R2_H1_R2
