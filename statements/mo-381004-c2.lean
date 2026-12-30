-- corrects: mo-381004
import Mathlib

/-!
# Counting the number of weakly separated pairs

Source: https://mathoverflow.net/questions/381004
Credit: @yhay81

The source asks for a method to count the number N of weakly separated pairs of k-subsets I, J of
{1, ..., n}. By its edit, I and J are distinct, neither is of the form a, a+1, ... (mod n), and
(I, J) and (J, I) count as one pair.

The former edition stated only the value N = 54 for k = 3, n = 6. This edition states a formula for
N for all n and k with 1 ≤ k < n:
N = ∑_s s * n! / ((k-s)! (2s)! (n-k-s)!) - (n choose 2) - n (n choose k) + n^2.
The formula is the one that the asker, Jianrong Li, gives in a comment; it is based on the sum
which Fedor Petrov gives in his comments, together with the reason for it.

Conventions. `Prec A B` is max A < min B, read as true when A or B is empty, so that a part of the
partition in the definition may be empty. The sum runs over 1 ≤ s ≤ min(k, n-k); the comment has
1 ≤ s ≤ k, and the multinomial coefficient is zero for s > n-k. For k = 3 and
n = 6, 7, 8, 9 the formula gives the values 54, 224, 652, 1557 listed in the source. The cases k = 0 and k = n are left
out: there is then only one k-subset, hence no pair.

The case k = 2. Here the formula counts the pairs of distinct non-crossing diagonals of an n-gon
(0, 5, 21 for n = 4, 5, 6). The source describes N in this case as the number of diagonal
dissections of an n-gon into two regions; such a dissection is given by a single diagonal. With the
definition and the edit of the source, that description does not match N: for n = 6 there are 21
pairs and 9 such dissections.
-/

namespace OMA.S_mo_381004_c2

open Finset Nat

/-- `A ≺ B`: every element of `A` is smaller than every element of `B`. -/
def Prec (A B : Finset ℕ) : Prop := ∀ a ∈ A, ∀ b ∈ B, a < b

/-- `Y` is a disjoint union of `Y'` and `Y''` with `Y' ≺ X ≺ Y''`. -/
def Surrounds (Y X : Finset ℕ) : Prop :=
  ∃ Y' Y'' : Finset ℕ, Disjoint Y' Y'' ∧ Y' ∪ Y'' = Y ∧ Prec Y' X ∧ Prec X Y''

/-- Weak separation, conditions (1) and (2) of the source. -/
def WeaklySeparated (I J : Finset ℕ) : Prop :=
  Surrounds (J \ I) (I \ J) ∨ Surrounds (I \ J) (J \ I)

/-- `I` consists of `k` cyclically consecutive elements of `{1, ..., n}`. -/
def IsCyclicInterval (n k : ℕ) (I : Finset ℕ) : Prop :=
  ∃ a : ℕ, I = (range k).image fun i => (a + i) % n + 1

/-- The `k`-subsets of `{1, ..., n}` that are not cyclic intervals. -/
def Admissible (n k : ℕ) (I : Finset ℕ) : Prop :=
  I ⊆ Icc 1 n ∧ I.card = k ∧ ¬ IsCyclicInterval n k I

/-- The number `N` of unordered pairs of distinct admissible weakly separated sets. -/
noncomputable def pairCount (n k : ℕ) : ℕ :=
  Set.ncard {p : Sym2 (Finset ℕ) | ∃ I J : Finset ℕ, p = s(I, J) ∧ I ≠ J ∧
    Admissible n k I ∧ Admissible n k J ∧ WeaklySeparated I J}

theorem main : ∀ n k : ℕ, 1 ≤ k → k < n →
    (pairCount n k : ℤ) =
      ((∑ s ∈ Icc 1 (min k (n - k)), s * (n ! / ((k - s)! * (2 * s)! * (n - k - s)!)) : ℕ) : ℤ)
        - (n.choose 2 : ℤ) - (n : ℤ) * (n.choose k : ℤ) + (n : ℤ) ^ 2 := by
  sorry

end OMA.S_mo_381004_c2
