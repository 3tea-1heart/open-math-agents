import OMAReductions.R_wp_gold_partition_conjecture_R1

/-!
Split H1 at Fintype.card α = 10.
-/

namespace OMA.R_wp_gold_partition_conjecture_R1_H1_R1

open OMA.S_wp_gold_partition_conjecture

def H1 : Prop :=
  ∀ (α : Type) [Fintype α] [PartialOrder α] (x y : α), Fintype.card α ≤ 10 → 2 ≤ numExt α [(x, y)] →
    ∃ u v : α, u ≠ v ∧
      11 * numExt α [(x, y), (u, v)] ≤ 8 * numExt α [(x, y)] ∧
      11 * numExt α [(x, y), (v, u)] ≤ 8 * numExt α [(x, y)]

def H2 : Prop :=
  ∀ (α : Type) [Fintype α] [PartialOrder α] (x y : α), 10 < Fintype.card α → 2 ≤ numExt α [(x, y)] →
    ∃ u v : α, u ≠ v ∧
      11 * numExt α [(x, y), (u, v)] ≤ 8 * numExt α [(x, y)] ∧
      11 * numExt α [(x, y), (v, u)] ≤ 8 * numExt α [(x, y)]

theorem main : H1 → H2 → OMA.R_wp_gold_partition_conjecture_R1.H1 := by
  intro h1 h2 α _ _ x y
  by_cases h : Fintype.card α ≤ 10
  · exact h1 α x y h
  · exact h2 α x y (Nat.lt_of_not_ge h)

end OMA.R_wp_gold_partition_conjecture_R1_H1_R1
