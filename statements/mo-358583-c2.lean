-- corrects: mo-358583
import Mathlib

/-!
# An explicit form of the smallest solution of a x = b (mod p)

Source: https://mathoverflow.net/questions/358583
Credit: @yhay81

The source notes that for primes `p ≥ 5` the smallest `x` with `1 ≤ x ≤ p - 1` and
`24 x ≡ -1 (mod p)` is `(p^2 - 1)/24 - p [p/24]`, where `[.]` is the integral part. It then asks for
an explicit form, similar to this one, of the smallest `x` for a general congruence
`a x ≡ b (mod p)`, for primes `p` with `(p, ab) = 1` and fixed `a`, `b`. This is its only question.

The former edition states only the case `a = 24`, `b = -1`, which the source already gives.

This edition states an explicit form for all integers `a`, `b` and all primes `p` not dividing `ab`:
  `x = b (1 - p^n)/a - p [b (1 - p^n)/(a p)]`  with `n = φ(|a|)`, Euler's totient,
so for fixed `a`, `b` it uses only `p`, the four operations, a fixed power and the integral part.
The second part says that any exponent `n ≥ 1` with `a ∣ p^n - 1` may be used. The third part says
that `n = 2` is such an exponent for `a = 24`, and that the form with `a = 24`, `b = -1`, `n = 2` is
the one quoted in the source.

Conventions: the form is computed in the rational numbers, with exact division and the floor function;
`IsSmallestSolution a b p r` says that the rational number `r` is an integer `x` with
`1 ≤ x ≤ p - 1` and `a x ≡ b (mod p)`, and that no positive solution is smaller. The condition that
`p` does not divide `ab` excludes `a = 0`.

The posted answer by Qiping Zhou gives the solution, for `a ≥ 2`, as `(c + k p)/a`, where `c` is the residue of `b`
modulo `p` and `k` is the residue of `-c q` modulo `a`, for an inverse `q` of `p` modulo `a`.
-/

namespace OMA.S_mo_358583_c2

/-- The explicit form `b (1 - p^n)/a - p [b (1 - p^n)/(a p)]`, computed in `ℚ`. -/
def explicitForm (a b : ℤ) (p n : ℕ) : ℚ :=
  (b : ℚ) * (1 - (p : ℚ) ^ n) / a - p * ⌊(b : ℚ) * (1 - (p : ℚ) ^ n) / (a * p)⌋

/-- `r` is an integer in `[1, p - 1]` and is the smallest positive solution of `a x ≡ b (mod p)`. -/
def IsSmallestSolution (a b : ℤ) (p : ℕ) (r : ℚ) : Prop :=
  ∃ x : ℤ, (x : ℚ) = r ∧ 1 ≤ x ∧ x ≤ p - 1 ∧ a * x ≡ b [ZMOD p] ∧
    ∀ y : ℤ, 1 ≤ y → a * y ≡ b [ZMOD p] → x ≤ y

theorem main :
    (∀ (a b : ℤ) (p : ℕ), p.Prime → ¬ (p : ℤ) ∣ a * b →
      IsSmallestSolution a b p (explicitForm a b p (Nat.totient a.natAbs))) ∧
    (∀ (a b : ℤ) (p n : ℕ), p.Prime → ¬ (p : ℤ) ∣ a * b → 1 ≤ n → a ∣ (p : ℤ) ^ n - 1 →
      IsSmallestSolution a b p (explicitForm a b p n)) ∧
    (∀ p : ℕ, p.Prime → 5 ≤ p → (24 : ℤ) ∣ (p : ℤ) ^ 2 - 1 ∧
      explicitForm 24 (-1) p 2 = ((p : ℚ) ^ 2 - 1) / 24 - p * ⌊(p : ℚ) / 24⌋) := by
  sorry

end OMA.S_mo_358583_c2
