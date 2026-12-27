import OMAReductions.R_mo_146359_R1

/-!
# Reduction of mo-146359.R1.H1 to cutoffs `3 ≤ N`

Since `Fintype.card (Nat.Partition 0) = 1` and `Fintype.card (Nat.Partition 1) = 1` are both odd,
the even-partition-count filter on `Finset.range N` is empty for every `N ≤ 2`, making the group
algebra product equal to `1 ≠ 0`.
-/

namespace OMA.R_mo_146359_R1_H1_R1

open Finset
open scoped BigOperators

/-- Exact odd partition counts at `n = 0, 1` and nonvanishing of the empty even-filter product for `N ≤ 2`. -/
def H1 : Prop :=
  Fintype.card (Nat.Partition 0) = 1 ∧
  Fintype.card (Nat.Partition 1) = 1 ∧
  ∀ N : ℕ, N ≤ 2 →
    let G := ℕ × ℕ →₀ ZMod 2
    let R := AddMonoidAlgebra ℤ G
    let a := fun n : ℕ => Fintype.card (Nat.Partition n)
    let X := fun n : ℕ => ∑ p : Nat.Partition n, ∏ k ∈ p.parts.toFinset,
      (AddMonoidAlgebra.single (Finsupp.single (k, p.parts.count k) 1 : G) 1 : R)
    let P := fun n : ℕ => ∏ j ∈ range (a n / 2),
      (((a n : R) - 2 * (j : R)) ^ 2 - X n ^ 2)
    (∏ n ∈ (range N).filter (fun i => a i % 2 = 0), P n) ≠ 0

/-- Simultaneous nonvanishing of the even-partition-count sieve product for `3 ≤ N`. -/
def H2 : Prop :=
  ∀ N : ℕ, 3 ≤ N →
    let G := ℕ × ℕ →₀ ZMod 2
    let R := AddMonoidAlgebra ℤ G
    let a := fun n : ℕ => Fintype.card (Nat.Partition n)
    let X := fun n : ℕ => ∑ p : Nat.Partition n, ∏ k ∈ p.parts.toFinset,
      (AddMonoidAlgebra.single (Finsupp.single (k, p.parts.count k) 1 : G) 1 : R)
    let P := fun n : ℕ => ∏ j ∈ range (a n / 2),
      (((a n : R) - 2 * (j : R)) ^ 2 - X n ^ 2)
    (∏ n ∈ (range N).filter (fun i => a i % 2 = 0), P n) ≠ 0

theorem main : H1 → H2 → OMA.R_mo_146359_R1.H1 := by
  rintro ⟨_, _, hsmall⟩ hlarge
  dsimp only [OMA.R_mo_146359_R1.H1]
  intro N
  by_cases hle : N ≤ 2
  · exact hsmall N hle
  · exact hlarge N (by omega)

end OMA.R_mo_146359_R1_H1_R1
