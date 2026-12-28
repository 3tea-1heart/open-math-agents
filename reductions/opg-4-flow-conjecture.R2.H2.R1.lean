import OMAReductions.R_opg_4_flow_conjecture_R2

/-!
Split H2 by Fintype.card V ≤ 10 vs 10 < Fintype.card V.
-/

namespace OMA.R_opg_4_flow_conjecture_R2_H2_R1

open OMA.S_opg_4_flow_conjecture

def H1 : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] (tail head : E → V), Fintype.card V ≤ 10 → Bridgeless tail head → ¬ HasMinor tail head petersen →
    ¬ (∀ S : Finset E, S.card < 4 → ∀ u w : V,
      Relation.ReflTransGen
        (fun x y => ∃ e : E, e ∉ S ∧ ((tail e = x ∧ head e = y) ∨ (tail e = y ∧ head e = x)))
        u w) →
    ∃ f : E → ℤ, IsNowhereZeroFlow tail head 4 f

def H2 : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] (tail head : E → V), 10 < Fintype.card V → Bridgeless tail head → ¬ HasMinor tail head petersen →
    ¬ (∀ S : Finset E, S.card < 4 → ∀ u w : V,
      Relation.ReflTransGen
        (fun x y => ∃ e : E, e ∉ S ∧ ((tail e = x ∧ head e = y) ∨ (tail e = y ∧ head e = x)))
        u w) →
    ∃ f : E → ℤ, IsNowhereZeroFlow tail head 4 f

theorem main : H1 → H2 → OMA.R_opg_4_flow_conjecture_R2.H2 := by
  intro h1 h2 V E _ _ _ tail head
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V E tail head h
  · exact h2 V E tail head (Nat.lt_of_not_ge h)

end OMA.R_opg_4_flow_conjecture_R2_H2_R1
