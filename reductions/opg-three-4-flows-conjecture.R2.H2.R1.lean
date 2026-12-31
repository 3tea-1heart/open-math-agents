import OMAReductions.R_opg_three_4_flows_conjecture_R2

/-!
Split H2 by Fintype.card V ≤ 10 vs 10 < Fintype.card V.
-/

namespace OMA.R_opg_three_4_flows_conjecture_R2_H2_R1

open OMA.S_opg_three_4_flows_conjecture
open OMA.S_opg_three_4_flows_conjecture

def H1 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (ends : E → V × V), Fintype.card V ≤ 10 → (∀ e, (ends e).1 ≠ (ends e).2) → Bridgeless (fun e => s((ends e).1, (ends e).2)) →
    ¬ HasNZ4Flow (fun e => s((ends e).1, (ends e).2)) Set.univ →
    (∀ s : V → Bool, 2 ≤ Fintype.card {v // s v = true} →
      2 ≤ Fintype.card {v // s v = false} → 4 ≤ (Finset.univ.filter (fun e : E => s (ends e).1 ≠ s (ends e).2)).card) →
    (∃ s : V → Bool, 2 ≤ Fintype.card {v // s v = true} ∧
      2 ≤ Fintype.card {v // s v = false} ∧ (Finset.univ.filter (fun e : E => s (ends e).1 ≠ s (ends e).2)).card = 4) →
    ∃ A : E → Fin 3, ∀ i, HasNZ4Flow (fun e => s((ends e).1, (ends e).2)) {e | A e ≠ i}

def H2 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (ends : E → V × V), 10 < Fintype.card V → (∀ e, (ends e).1 ≠ (ends e).2) → Bridgeless (fun e => s((ends e).1, (ends e).2)) →
    ¬ HasNZ4Flow (fun e => s((ends e).1, (ends e).2)) Set.univ →
    (∀ s : V → Bool, 2 ≤ Fintype.card {v // s v = true} →
      2 ≤ Fintype.card {v // s v = false} → 4 ≤ (Finset.univ.filter (fun e : E => s (ends e).1 ≠ s (ends e).2)).card) →
    (∃ s : V → Bool, 2 ≤ Fintype.card {v // s v = true} ∧
      2 ≤ Fintype.card {v // s v = false} ∧ (Finset.univ.filter (fun e : E => s (ends e).1 ≠ s (ends e).2)).card = 4) →
    ∃ A : E → Fin 3, ∀ i, HasNZ4Flow (fun e => s((ends e).1, (ends e).2)) {e | A e ≠ i}

theorem main : H1 → H2 → OMA.R_opg_three_4_flows_conjecture_R2.H2 := by
  intro h1 h2 V E _ _ _ ends
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V E ends h
  · exact h2 V E ends (Nat.lt_of_not_ge h)

end OMA.R_opg_three_4_flows_conjecture_R2_H2_R1
