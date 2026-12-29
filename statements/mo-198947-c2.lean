-- corrects: mo-198947
import Mathlib

/-!
# Primes in integral domains

Source: https://mathoverflow.net/questions/198947
Credit: @yhay81

The question: is there any integral domain in which the finitude or infinitude of the set of
(non-associated) prime elements is open, or at least very difficult to prove?

A comment under the question proposes the ring of rational numbers whose denominator is coprime
to all twin primes. The theorem below says that this ring `R` is such an example, relative to the
twin prime conjecture: `R` is an integral domain, and it has infinitely many prime elements up to
associates if and only if there are infinitely many primes `p` such that `p + 2` is prime.
So deciding whether `R` has finitely or infinitely many primes is the same as deciding the twin
prime conjecture.

Conventions: a twin prime is a prime `p` such that `p + 2` or `p - 2` is also prime. Prime elements
are counted by their classes in `Associates R`. That a problem is open or very difficult is not a
formal notion; the equivalence with the twin prime conjecture is what is stated.

The former edition stated only a remark from the question, that `x` is the only prime of `F[[x]]`
up to associates. The commenter describes such encodings as somewhat silly and asks whether natural
examples are wanted; the question asks for any integral domain, and naturality is not treated here.
-/

namespace OMA.S_mo_198947_c2

/-- `p` is a twin prime: `p` is prime and `p + 2` or `p - 2` is prime. -/
def IsTwin (p : ℕ) : Prop := p.Prime ∧ ∃ q : ℕ, q.Prime ∧ (q = p + 2 ∨ p = q + 2)

/-- The ring of rational numbers whose denominator is divisible by no twin prime. -/
def R : Subring ℚ where
  carrier := {x | ∀ p : ℕ, IsTwin p → ¬ p ∣ x.den}
  mul_mem' {a b} ha hb p hp h := by
    rcases (hp.1.dvd_mul).1 (h.trans (Rat.mul_den_dvd a b)) with h | h
    exacts [ha p hp h, hb p hp h]
  add_mem' {a b} ha hb p hp h := by
    rcases (hp.1.dvd_mul).1 (h.trans (Rat.add_den_dvd a b)) with h | h
    exacts [ha p hp h, hb p hp h]
  one_mem' p hp h := hp.1.one_lt.ne' (Nat.dvd_one.1 h)
  zero_mem' p hp h := hp.1.one_lt.ne' (Nat.dvd_one.1 h)
  neg_mem' {a} ha := by simpa using ha

/-- `R` is an integral domain, and it has infinitely many prime elements up to associates if and
only if there are infinitely many pairs of twin primes. -/
theorem main :
    IsDomain R ∧
      ((Associates.mk '' {x : R | Prime x}).Infinite ↔
        {p : ℕ | p.Prime ∧ (p + 2).Prime}.Infinite) := by
  sorry

end OMA.S_mo_198947_c2
