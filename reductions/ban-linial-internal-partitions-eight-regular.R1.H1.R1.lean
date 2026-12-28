import OMAReductions.R_ban_linial_internal_partitions_eight_regular_R1

namespace OMA.R_ban_linial_internal_partitions_eight_regular_R1_H1_R1
open Finset OMA.S_ban_linial_internal_partitions_eight_regular
open scoped Classical

def H1 : Prop :=
  ∀ (V : Type) [Finite V] (G : SimpleGraph V),
    Nat.card V = 16 ∨ Nat.card V = 18 →
    (∀ x, Nat.card {y : V // G.Adj x y} = 8) →
    ∃ part : V → Bool, IsInternal G part

def H2 : Prop :=
  ∀ (V : Type) [Finite V] (G : SimpleGraph V),
    Nat.card V = 17 →
    (∀ x, Nat.card {y : V // G.Adj x y} = 8) →
    ∃ part : V → Bool, IsInternal G part

theorem main : H1 → H2 → OMA.R_ban_linial_internal_partitions_eight_regular_R1.H1 := by
  intro u v V _ G range h
  by_cases p : Nat.card V = 17
  · exact v V G p h
  exact u V G (by omega) h
end OMA.R_ban_linial_internal_partitions_eight_regular_R1_H1_R1
