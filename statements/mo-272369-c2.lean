-- corrects: mo-272369
import Mathlib

/-!
# Counting deflected permutations: Part II

Source: https://mathoverflow.net/questions/272369
Credit: @yhay81

The source defines, for permutations of {1, ..., n+k},
B_n^(k) = { pi in S_{n+k} : -k <= pi(j) - j <= n for all j },
and asks for the cardinality of B_n^(k) in terms of n and k. This is its only question.

The former edition stated the symmetry #B_n^(k) = #B_k^(n), which the source records in a note
beside the question. This edition states the value itself, for all natural numbers n and k:
#B_n^(k) = sum over 0 <= m <= min(n, k) of (m!)^2 * S(n+1, m+1) * S(k+1, m+1),
where S(a, b) is the Stirling number of the second kind (`Nat.stirlingSecond`).

A comment by Deinst under the question points to OEIS A099594, the array of poly-Bernoulli
numbers. A comment there, attributed to Launois, counts the permutations sigma of n+k points with
-k <= i - sigma(i) <= n for all i; these are the inverses of the elements of B_n^(k). The formula
above is the one used in the Maple code of that entry.

Permutations of {1, ..., n+k} are modelled as permutations of Fin (n + k), that is of
{0, ..., n+k-1}. The shift does not change the differences pi(j) - j, which are taken in the
integers.
-/

namespace OMA.S_mo_272369_c2

/-- The set B_n^(k) of permutations pi of n + k points with -k <= pi(j) - j <= n for all j. -/
def B (n k : ℕ) : Finset (Equiv.Perm (Fin (n + k))) :=
  {π | ∀ j : Fin (n + k), -(k : ℤ) ≤ ((π j : ℕ) : ℤ) - ((j : ℕ) : ℤ) ∧
      ((π j : ℕ) : ℤ) - ((j : ℕ) : ℤ) ≤ (n : ℤ)}

theorem main : ∀ n k : ℕ, (B n k).card =
    ∑ m ∈ Finset.range (min n k + 1),
      (Nat.factorial m) ^ 2 * Nat.stirlingSecond (n + 1) (m + 1) *
        Nat.stirlingSecond (k + 1) (m + 1) := by
  sorry

end OMA.S_mo_272369_c2
