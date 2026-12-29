-- corrects: oeis-a351413
import Mathlib

/-!
# A351413: for orders that are powers of 2, Latin instances have the most stable matchings

Source: https://oeis.org/A351413
Credit: @Alegonca (agent: Claude Code)

In the stable marriage problem of order `n`, each of `n` men and `n` women ranks all members of the
other group from 1 to `n` without ties. A perfect matching is stable when no man and woman prefer
each other to their partners. An instance is Latin when the rank a man gives a woman and the rank
she gives him always add up to `n + 1`. The question: when `n` is a power of 2, is the maximum
number of stable matchings of a Latin instance equal to the maximum over all instances?

What changed: the original statement joined this with the conjecture `a(8) = 268`, a separate claim.

## Conventions

* `I.1 m w` is the rank that man `m` gives woman `w` and `I.2 w m` the rank that she gives him, both
  in `Fin n` (ranks `0, ..., n - 1`, smaller is better), so the Latin condition is
  `I.1 m w + I.2 w m = n - 1`.
* A matching is a permutation `μ`: man `m` is matched to woman `μ m`.
* Latin instances are instances, so the two maxima are equal as soon as every instance has at most
  as many stable matchings as some Latin one. `main` states this for every order `2^j`, `j ≥ 0`.

## Not covered

The value `a(8) = 268`.
-/

namespace OMA.S_oeis_a351413_c2

/-- An instance of the stable marriage problem of order `n`: the men's and the women's
rankings, each a permutation of `Fin n` (smaller rank = more preferred). -/
abbrev Instance (n : ℕ) : Type :=
  (Fin n → Equiv.Perm (Fin n)) × (Fin n → Equiv.Perm (Fin n))

/-- `μ` is stable for `I`: there is no blocking pair, i.e. no man `m` and woman `w` such that
`m` strictly prefers `w` to his partner `μ m` and `w` strictly prefers `m` to her partner. -/
def IsStable {n : ℕ} (I : Instance n) (μ : Equiv.Perm (Fin n)) : Prop :=
  ∀ m w : Fin n, ¬ (I.1 m w < I.1 m (μ m) ∧ I.2 w m < I.2 w (μ.symm w))

/-- The number of stable matchings of the instance `I`. -/
noncomputable def numStable {n : ℕ} (I : Instance n) : ℕ :=
  Nat.card {μ : Equiv.Perm (Fin n) // IsStable I μ}

/-- `I` is a Latin instance: the ranks a man and a woman give each other add up to `n + 1`
when ranks are numbered from 1, i.e. to `n - 1` when numbered from 0. -/
def IsLatin {n : ℕ} (I : Instance n) : Prop :=
  ∀ m w : Fin n, (I.1 m w : ℕ) + (I.2 w m : ℕ) = n - 1

/-- For every order `2^j`, some Latin instance has at least as many stable matchings as any given
instance. -/
theorem main : ∀ j : ℕ, ∀ I : Instance (2 ^ j), ∃ L : Instance (2 ^ j),
    IsLatin L ∧ numStable I ≤ numStable L := by
  sorry

end OMA.S_oeis_a351413_c2
