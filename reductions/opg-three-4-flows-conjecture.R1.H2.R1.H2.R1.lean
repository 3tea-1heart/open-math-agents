import OMAReductions.R_opg_three_4_flows_conjecture_R1_H2_R1

/-!
Split H2 by Fintype.card V ≤ 10 vs 10 < Fintype.card V.
-/

namespace OMA.R_opg_three_4_flows_conjecture_R1_H2_R1_H2_R1

open OMA.S_opg_three_4_flows_conjecture

def H1 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (ends : E → Sym2 V), Fintype.card V ≤ 10 → 11 ≤ Fintype.card V → 2 ≤ Fintype.card E →
    (∀ v : V, (Finset.univ.filter (fun e : E => v ∈ ends e)).card ≠ 1) →
    (∀ e, ¬ (ends e).IsDiag) → Bridgeless ends → ¬ HasNZ4Flow ends Set.univ →
      ∃ A : E → Fin 3, ∀ i : Fin 3, HasNZ4Flow ends {e | A e ≠ i}

def H2 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (ends : E → Sym2 V), 10 < Fintype.card V → 11 ≤ Fintype.card V → 2 ≤ Fintype.card E →
    (∀ v : V, (Finset.univ.filter (fun e : E => v ∈ ends e)).card ≠ 1) →
    (∀ e, ¬ (ends e).IsDiag) → Bridgeless ends → ¬ HasNZ4Flow ends Set.univ →
      ∃ A : E → Fin 3, ∀ i : Fin 3, HasNZ4Flow ends {e | A e ≠ i}

theorem main : H1 → H2 → OMA.R_opg_three_4_flows_conjecture_R1_H2_R1.H2 := by
  intro h1 h2 V E _ _ _ ends
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V E ends h
  · exact h2 V E ends (Nat.lt_of_not_ge h)

end OMA.R_opg_three_4_flows_conjecture_R1_H2_R1_H2_R1
