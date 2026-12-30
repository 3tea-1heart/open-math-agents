-- corrects: oeis-a251239
import Mathlib

/-!
# OEIS A251239: indices of the primes in the Yellowstone permutation

Source: https://oeis.org/A251239
Credit: Sudharsan Rajendiran

A098550 is the Yellowstone permutation: a(n) = n for n ≤ 3, otherwise the smallest number not
occurring earlier having a common factor with a(n-2) but none with a(n-1). A251239(n) is the index
at which the n-th prime appears in A098550, and A251541(n) is the index of the first term of A098550
divisible by the n-th prime. The two questions of the page:
1. do the primes appear in increasing order in A098550?
2. is A251239(n) = A251541(n) + 2 for n > 4?

What changed: the original statement was the second question only. The first one is the main
question of the page.

Each question can be answered separately: they are the two conjuncts of `main`, in this order. The
first one reads: if p < q are primes at the indices i and j, then i < j. That every prime appears is
known. The second one reads: for n > 4, with p the n-th prime and i the least index of a multiple of
p, the term at index i + 2 is p, and p occurs at no other index.

Conventions: A098550 is 1-based and built as a list (seeded [1, 2, 3]); Nat.nth Nat.Prime (n - 1)
is the n-th prime.
-/

namespace OMA.S_oeis_a251239_c2

/-- The next Yellowstone term after the list L. -/
noncomputable def next (L : List ℕ) : ℕ :=
  sInf {m : ℕ | m ∉ L ∧ Nat.gcd (L.getLastD 0) m = 1 ∧ 1 < Nat.gcd (L.dropLast.getLastD 0) m}

/-- The first k + 3 terms of A098550. -/
noncomputable def rowList : ℕ → List ℕ
  | 0 => [1, 2, 3]
  | k + 1 => rowList k ++ [next (rowList k)]

/-- A098550(k), 1-based. -/
noncomputable def Y (k : ℕ) : ℕ := (rowList k).getD (k - 1) 0

/-- The least index i ≥ 1 with p ∣ A098550(i). -/
noncomputable def first (p : ℕ) : ℕ := sInf {i | 1 ≤ i ∧ p ∣ Y i}

theorem main :
    (∀ i j : ℕ, 1 ≤ i → 1 ≤ j → (Y i).Prime → (Y j).Prime → Y i < Y j → i < j) ∧
    ∀ n : ℕ, 4 < n →
      Y (first (Nat.nth Nat.Prime (n - 1)) + 2) = Nat.nth Nat.Prime (n - 1) ∧
      ∀ i : ℕ, 1 ≤ i → Y i = Nat.nth Nat.Prime (n - 1) →
        i = first (Nat.nth Nat.Prime (n - 1)) + 2 := by
  sorry

end OMA.S_oeis_a251239_c2
