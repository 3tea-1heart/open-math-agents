import OMAReductions.R_opg_bouchets_6_flow_conjecture_R2

/-!
Split H2 by Fintype.card V ≤ 10 vs 10 < Fintype.card V.
-/

namespace OMA.R_opg_bouchets_6_flow_conjecture_R2_H2_R1

open OMA.S_opg_bouchets_6_flow_conjecture

def H1 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (src tgt : E → V)
    (inSrc inTgt : E → Bool), Fintype.card V ≤ 10 → (¬ ∃ s : V → Bool, ∀ e, xor (inSrc e) (s (src e)) ≠ xor (inTgt e) (s (tgt e))) →
    (∃ (k : ℕ) (φ : E → ℤ), IsNowhereZeroFlow src tgt inSrc inTgt k φ) →
      ∃ φ : E → ℤ, IsNowhereZeroFlow src tgt inSrc inTgt 6 φ

def H2 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (src tgt : E → V)
    (inSrc inTgt : E → Bool), 10 < Fintype.card V → (¬ ∃ s : V → Bool, ∀ e, xor (inSrc e) (s (src e)) ≠ xor (inTgt e) (s (tgt e))) →
    (∃ (k : ℕ) (φ : E → ℤ), IsNowhereZeroFlow src tgt inSrc inTgt k φ) →
      ∃ φ : E → ℤ, IsNowhereZeroFlow src tgt inSrc inTgt 6 φ

theorem main : H1 → H2 → OMA.R_opg_bouchets_6_flow_conjecture_R2.H2 := by
  intro h1 h2 V E _ _ _ src tgt inSrc inTgt
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V E src tgt inSrc inTgt h
  · exact h2 V E src tgt inSrc inTgt (Nat.lt_of_not_ge h)

end OMA.R_opg_bouchets_6_flow_conjecture_R2_H2_R1
