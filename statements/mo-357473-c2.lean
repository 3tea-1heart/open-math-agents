-- corrects: mo-357473
import Mathlib

/-!
# Is there an r such that every product of r distinct odd primes is of the form n + φ(n)?

Source: https://mathoverflow.net/questions/357473

The source asks: "Is there a smallest natural number r such that n + φ(n) = ∏ q_i has solutions
for every choice of mutually different r odd primes q_i?" As a comment notes, "smallest r such
that ..." is the same as "some r such that ...", by well-ordering, so the question is whether
such an r exists at all.

The statement on main only checks the reported least counterexample products for r = 1, 2, 3.

Stated here in the positive direction: there is r ≥ 1 such that for every r-tuple of pairwise
distinct odd primes, their product equals n + φ(n) for some natural number n.
r ≥ 1 matters: for r = 0 the empty product is 1, and n + φ(n) ≥ 2 for every n ≥ 1
(and 0 + φ(0) = 0), so r = 0 never works and must not be admitted.
"Mutually different" is injectivity of the tuple; "odd prime" is prime and different from 2.
-/

namespace OMA.S_mo_357473_c2

theorem main : ∃ r : ℕ, 1 ≤ r ∧ ∀ q : Fin r → ℕ,
    (∀ i, Nat.Prime (q i) ∧ q i ≠ 2) → Function.Injective q →
    ∃ n : ℕ, n + Nat.totient n = ∏ i, q i := by
  sorry

end OMA.S_mo_357473_c2
