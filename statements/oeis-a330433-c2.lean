-- corrects: oeis-a330433
import Mathlib

/-!
# A330433: prime partitions with a given least part

Source: https://oeis.org/A330433
Credit: @jagraj28

The sequence lists the integers `k ≥ 2` such that, whenever `k` has a prime partition with least
part `p`, it has another prime partition with the same least part `p`. The question: is every term
an odd composite number, without assuming Goldbach's conjecture?

What changed: the original statement took Goldbach's conjecture as a hypothesis. The page gives
that conditional claim as known, and asks for a proof without it.

A prime partition of `k` is a partition of `k` whose parts are all prime. A term is at least 2, so
it is composite when it is not prime.
-/

namespace OMA.S_oeis_a330433_c2

/-- `π` is a prime partition of `k` with least part `p`. -/
def IsPrimePartitionWithLeast {k : ℕ} (π : Nat.Partition k) (p : ℕ) : Prop :=
  (∀ i ∈ π.parts, i.Prime) ∧ p ∈ π.parts ∧ ∀ i ∈ π.parts, p ≤ i

/-- `k` is a term of A330433: `k >= 2` and every least part `p` that occurs in some prime
partition of `k` occurs in at least one other prime partition of `k`. -/
def IsTerm (k : ℕ) : Prop :=
  2 ≤ k ∧ ∀ p : ℕ, ∀ π : Nat.Partition k, IsPrimePartitionWithLeast π p →
    ∃ π' : Nat.Partition k, π' ≠ π ∧ IsPrimePartitionWithLeast π' p

/-- Every term is an odd composite number. -/
theorem main :
    ∀ k : ℕ, IsTerm k → Odd k ∧ ¬ k.Prime := by
  sorry

end OMA.S_oeis_a330433_c2
