-- corrects: mo-176831
import Mathlib

/-!
# Lower bounds for the degrees of the irreducible factors of X^n - a over ℚ

Source: https://mathoverflow.net/questions/176831
Credit: @yhay81

The question asks, for a nonzero rational a, for a lower bound on the degrees of the irreducible
factors of X^n - a in ℚ[X] (`there is a factor of size at least ...`), and what happens when the
hypotheses of the irreducibility criterion in Lang's Algebra (Theorem VI.9.1) fail.

Let m be the largest divisor of n such that |a| is the m-th power of a rational number.
The theorem states, for all n ≥ 1 and a ≠ 0:

1. every irreducible factor has degree divisible by n/m, hence at least n/m;
   if a > 0 or m is odd, some irreducible factor has degree exactly n/m;
2. some irreducible factor has degree at least (n/m) φ(m) / 2, with φ Euler's function;
3. if a < 0 and m is even, some irreducible factor has degree at least (n/m) φ(m), twice the bound
   in 2;
4. the bound in 2 is attained with m and n/m both arbitrarily large: for every N there are n, a and m
   with m ≥ N and n/m ≥ N such that no irreducible factor has degree above (n/m) φ(m) / 2, so by 2
   the largest degree is exactly (n/m) φ(m) / 2;
5. if a is a p-th power for a prime p dividing n, or 4 divides n and a is in -4 ℚ^4, then X^n - a is
   reducible.

The former edition only stated that X^4 + 4q^4 is reducible and that -4q^4 is not a square; it had no
bound on degrees.

Not treated: the request for a reference in the literature (a comment by Gerry Myerson names a paper by
J. H. Davenport), an explicit list of the irreducible factors, the exact largest degree, the exact
smallest degree when a < 0 and m is even, whether the bound in 3 is best possible, and the related
question on elements of finite order of PGL(n, ℚ) mentioned in the postscript. The case n = 0 is
excluded.

The page contains no proof of these bounds. The proof given with this edition looks at the constant
terms of the factors and uses that cyclotomic fields are abelian over ℚ. For 4 it takes a prime
p ≡ 1 mod 4, a = p^p and n = 2tp, where m = p and √p lies in the p-th cyclotomic field.
-/

namespace OMA.S_mo_176831_c2

open Polynomial

/-- The divisors `m` of `n` such that `|a|` is the `m`-th power of a rational number. -/
def powerDivisors (n : ℕ) (a : ℚ) : Set ℕ :=
  {m : ℕ | m ∣ n ∧ ∃ b : ℚ, |a| = b ^ m}

theorem main :
    (∀ n : ℕ, 0 < n → ∀ a : ℚ, a ≠ 0 → ∃ m : ℕ, IsGreatest (powerDivisors n a) m ∧
      (∀ f : ℚ[X], Irreducible f → f ∣ X ^ n - C a →
        n / m ∣ f.natDegree ∧ n / m ≤ f.natDegree) ∧
      (0 < a ∨ Odd m →
        ∃ f : ℚ[X], Irreducible f ∧ f ∣ X ^ n - C a ∧ f.natDegree = n / m) ∧
      (∃ f : ℚ[X], Irreducible f ∧ f ∣ X ^ n - C a ∧
        ((n / m : ℕ) : ℝ) * (Nat.totient m : ℝ) / 2 ≤ (f.natDegree : ℝ)) ∧
      (a < 0 → Even m →
        ∃ f : ℚ[X], Irreducible f ∧ f ∣ X ^ n - C a ∧ n / m * Nat.totient m ≤ f.natDegree)) ∧
    (∀ N : ℕ, ∃ n : ℕ, 0 < n ∧ ∃ a : ℚ, a ≠ 0 ∧ ∃ m : ℕ, IsGreatest (powerDivisors n a) m ∧
      N ≤ m ∧ N ≤ n / m ∧
        ∀ f : ℚ[X], Irreducible f → f ∣ X ^ n - C a →
          (f.natDegree : ℝ) ≤ ((n / m : ℕ) : ℝ) * (Nat.totient m : ℝ) / 2) ∧
    (∀ n : ℕ, 0 < n → ∀ a : ℚ, a ≠ 0 →
      ((∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ∃ c : ℚ, a = c ^ p) ∨ (4 ∣ n ∧ ∃ c : ℚ, a = -4 * c ^ 4)) →
        ¬ Irreducible (X ^ n - C a : ℚ[X])) := by
  sorry

end OMA.S_mo_176831_c2
