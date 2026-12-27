import OMAReductions.R_mo_342618_R1

/-!
Split H2 at p = 300.
-/

namespace OMA.R_mo_342618_R1_H2_R1

open OMA.S_mo_342618 (groupLength normalizedUnits)
open scoped commutatorElement
open OMA.S_mo_342618 (augmentation)

def H1 : Prop :=
  ∀ (p : ℕ), p ≤ 300 → ∀ (_hp : p.Prime) (K : Type) [Field K] [Finite K] [CharP K p],
    ∃ B : ℕ, ∀ (G : Type) [Group G] [Finite G],
      IsPGroup p G → (∃ x y : G, x * y ≠ y * x) →
      16 < (Subgroup.center G).index →
      (groupLength (normalizedUnits K G) = groupLength G ∨
        LieAlgebra.derivedLength K (MonoidAlgebra K (normalizedUnits K G)) =
          LieAlgebra.derivedLength K (MonoidAlgebra K G)) →
      Nat.card (commutator G) ≤ B

def H2 : Prop :=
  ∀ (p : ℕ), 300 < p → ∀ (_hp : p.Prime) (K : Type) [Field K] [Finite K] [CharP K p],
    ∃ B : ℕ, ∀ (G : Type) [Group G] [Finite G],
      IsPGroup p G → (∃ x y : G, x * y ≠ y * x) →
      16 < (Subgroup.center G).index →
      (groupLength (normalizedUnits K G) = groupLength G ∨
        LieAlgebra.derivedLength K (MonoidAlgebra K (normalizedUnits K G)) =
          LieAlgebra.derivedLength K (MonoidAlgebra K G)) →
      Nat.card (commutator G) ≤ B

theorem main : H1 → H2 → OMA.R_mo_342618_R1.H2 := by
  intro h1 h2 p
  by_cases h : p ≤ 300
  · exact h1 p h
  · exact h2 p (Nat.lt_of_not_ge h)

end OMA.R_mo_342618_R1_H2_R1
