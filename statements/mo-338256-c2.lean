-- corrects: mo-338256
import Mathlib

/-!
# Do two closure conditions characterise the order sets of group varieties?

Source: https://mathoverflow.net/questions/338256
Credit: @yhay81

For a group variety U the source defines N_U as the set of numbers n such that every finite group of
order n lies in U. It argues that every N_U satisfies two conditions: (1) if a is in N_U and b divides a,
then b is in N_U; (2) if all powers of some n are in N_U, then U is the variety of all groups, so N_U
contains every number. It then says: I am not sure, whether those two conditions are sufficient to
characterise all such sets or not. The theorem below states that they are sufficient: every set N of
positive integers with (1) and (2) is N_U for some variety U. The accompanying proof refutes this with
N = {1, 3, 5}: every group of order 15 embeds in a product of a group of order 3 and one of order 5, so
a set N_U that contains 3 and 5 also contains 15.

The former edition states one of the examples listed in the source (the variety of groups of exponent
dividing m), not a question of the source.

Conventions. A variety is the class of groups satisfying a set of laws, that is, of words in the free
group on countably many letters. Numbers are positive integers. In (2) the base n is at least 2, since
all powers of 1 are 1. The set N is assumed nonempty, because 1 lies in every N_U. Groups are taken in
Type, which loses nothing for finite groups.

Not treated: the broader question of the source, whether some number-theoretic characterisation of the
sets N_U exists.
-/

namespace OMA.S_mo_338256_c2

/-- The group G satisfies all laws in W: every word in W takes the value 1 under every assignment of
elements of G to the letters. The groups with this property form the variety defined by W. -/
def InVariety (W : Set (FreeGroup ℕ)) (G : Type) [Group G] : Prop :=
  ∀ w ∈ W, ∀ f : ℕ → G, FreeGroup.lift f w = 1

/-- The set N_U for the variety U defined by the laws W: the positive integers n such that every group
of order n lies in U. -/
def orderSet (W : Set (FreeGroup ℕ)) : Set ℕ :=
  {n | 0 < n ∧ ∀ (G : Type) [Group G], Nat.card G = n → InVariety W G}

theorem main : ∀ N : Set ℕ, N.Nonempty → (∀ n ∈ N, 0 < n) →
    (∀ a ∈ N, ∀ b : ℕ, b ∣ a → b ∈ N) →
    ((∃ n : ℕ, 2 ≤ n ∧ ∀ k : ℕ, n ^ k ∈ N) → ∀ m : ℕ, 0 < m → m ∈ N) →
    ∃ W : Set (FreeGroup ℕ), N = orderSet W := by
  sorry

end OMA.S_mo_338256_c2
