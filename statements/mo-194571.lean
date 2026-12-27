import Mathlib.Init

namespace OMA.S_mo_194571

/-- Binomial coefficient C(n, k) used for ranks of Ω^p(p) on P^n in the Beilinson resolution. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

/-- Alternating sum ∑_{p=0}^m (-1)^p C(n, p), governing the Euler characteristic of the
    Beilinson E_1 complex resolving the diagonal on P^n × P^n. -/
def altBinomSum (n : Nat) : Nat → Int
  | 0 => (binom n 0 : Int)
  | m + 1 =>
    altBinomSum n m + (if (m + 1) % 2 = 0 then (binom n (m + 1) : Int) else -(binom n (m + 1) : Int))

/-- Fundamental Beilinson rank identity: for every n ≥ 1, the alternating sum of the ranks
    of Ω^p(p) on P^n vanishes identically, while for n = 0 it equals 1. -/
theorem main :
    altBinomSum 0 0 = 1 ∧
    (∀ n : Nat, n ≥ 1 → altBinomSum n n = 0) := by sorry

end OMA.S_mo_194571
