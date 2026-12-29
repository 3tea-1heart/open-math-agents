import OMAReductions.R_mse_23945_R2

/-!
Split H3 at Fintype.card V = 10.
-/

namespace OMA.R_mse_23945_R2_H3_R1

open OMA.S_mse_23945

def H1 : Prop :=
  ∀ (V : Type) [Fintype V], Fintype.card V ≤ 10 → 4 ≤ Fintype.card V →
    ∀ G H : SimpleGraph V,
      ¬ HasK4Minor G → ¬ HasK4Minor H → SameDeck G H →
      G.Connected → Gᶜ.Connected →
      (∀ c : V, (G.induce {u : V | u ≠ c}).Connected) →
      Nonempty (G ≃g H)

def H2 : Prop :=
  ∀ (V : Type) [Fintype V], 10 < Fintype.card V → 4 ≤ Fintype.card V →
    ∀ G H : SimpleGraph V,
      ¬ HasK4Minor G → ¬ HasK4Minor H → SameDeck G H →
      G.Connected → Gᶜ.Connected →
      (∀ c : V, (G.induce {u : V | u ≠ c}).Connected) →
      Nonempty (G ≃g H)

theorem main : H1 → H2 → OMA.R_mse_23945_R2.H3 := by
  intro h1 h2 V _
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V h
  · exact h2 V (Nat.lt_of_not_ge h)

end OMA.R_mse_23945_R2_H3_R1
