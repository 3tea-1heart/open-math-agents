-- corrects: oeis-a262443
import Mathlib

/-!
# Products of prime counts in OEIS A262443

Source: https://oeis.org/A262443 (OEIS Foundation, CC BY-SA 4.0).
Formalized by @Qwer2077.

The two conjectures of Zhi-Wei Sun on the page:
1. infinitely many positive integers `m` satisfy `π(m^2) = π(j^2) π(k^2)` for some `0 < j < k < m`;
2. infinitely many positive integers `m` satisfy this equality for no `0 < j ≤ k < m`.

What changed: the original statement also contained a claim on the powers of degree at least three,
which the page does not ask. That claim is left out.

Each conjecture can be answered separately: they are the two conjuncts of `main`, in this order.

`Nat.primeCounting t` counts primes up to and including `t`.
-/

namespace OMA.S_oeis_a262443_c2

open Nat (primeCounting)

theorem main :
    Set.Infinite {m : ℕ | ∃ j k : ℕ, 0 < j ∧ j < k ∧ k < m ∧
      primeCounting (m ^ 2) = primeCounting (j ^ 2) * primeCounting (k ^ 2)} ∧
    Set.Infinite {m : ℕ | 0 < m ∧ ¬ ∃ j k : ℕ, 0 < j ∧ j ≤ k ∧ k < m ∧
      primeCounting (m ^ 2) = primeCounting (j ^ 2) * primeCounting (k ^ 2)} := by
  sorry

end OMA.S_oeis_a262443_c2
