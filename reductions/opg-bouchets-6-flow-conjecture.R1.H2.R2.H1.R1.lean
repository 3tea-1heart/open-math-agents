import OMAReductions.R_opg_bouchets_6_flow_conjecture_R1_H2_R2

/-!
Split H1 by Fintype.card V ≤ 10 vs 10 < Fintype.card V.
-/

namespace OMA.R_opg_bouchets_6_flow_conjecture_R1_H2_R2_H1_R1

open OMA.S_opg_bouchets_6_flow_conjecture

def H1 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (src tgt : E → V)
    (s t : E → Bool), Fintype.card V ≤ 10 → (∃ (k : ℕ) (f : E → ℤ), IsNowhereZeroFlow src tgt s t k f) →
      ∃ f : E → ℤ, IsNowhereZeroFlow src tgt s t 8 f

def H2 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (src tgt : E → V)
    (s t : E → Bool), 10 < Fintype.card V → (∃ (k : ℕ) (f : E → ℤ), IsNowhereZeroFlow src tgt s t k f) →
      ∃ f : E → ℤ, IsNowhereZeroFlow src tgt s t 8 f

theorem main : H1 → H2 → OMA.R_opg_bouchets_6_flow_conjecture_R1_H2_R2.H1 := by
  intro h1 h2 V E _ _ _ src tgt s t
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V E src tgt s t h
  · exact h2 V E src tgt s t (Nat.lt_of_not_ge h)

end OMA.R_opg_bouchets_6_flow_conjecture_R1_H2_R2_H1_R1
