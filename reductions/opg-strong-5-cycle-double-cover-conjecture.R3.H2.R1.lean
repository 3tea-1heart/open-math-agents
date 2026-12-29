import OMAReductions.R_opg_strong_5_cycle_double_cover_conjecture_R3

/-!
Split H2 by Fintype.card V ≤ 10 vs 10 < Fintype.card V.
-/

namespace OMA.R_opg_strong_5_cycle_double_cover_conjecture_R3_H2_R1

open OMA.S_opg_strong_5_cycle_double_cover_conjecture

def H1 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (ends : E → Sym2 V), Fintype.card V ≤ 10 → (∀ e, ¬ (ends e).IsDiag) →
    (∀ v, (Finset.univ.filter fun e => v ∈ ends e).card = 3) → Bridgeless ends →
    ∀ C : Finset E, IsCircuit ends C →
    (∀ A B : Finset E, IsEven ends A → IsEven ends B → ∃ e, e ∉ C ∧ e ∉ A ∧ e ∉ B) →
      ∃ D : Fin 5 → Finset E, (∀ i, IsEven ends (D i)) ∧
        (∀ e, (Finset.univ.filter fun i => e ∈ D i).card = 2) ∧ ∃ i, C ⊆ D i

def H2 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (ends : E → Sym2 V), 10 < Fintype.card V → (∀ e, ¬ (ends e).IsDiag) →
    (∀ v, (Finset.univ.filter fun e => v ∈ ends e).card = 3) → Bridgeless ends →
    ∀ C : Finset E, IsCircuit ends C →
    (∀ A B : Finset E, IsEven ends A → IsEven ends B → ∃ e, e ∉ C ∧ e ∉ A ∧ e ∉ B) →
      ∃ D : Fin 5 → Finset E, (∀ i, IsEven ends (D i)) ∧
        (∀ e, (Finset.univ.filter fun i => e ∈ D i).card = 2) ∧ ∃ i, C ⊆ D i

theorem main : H1 → H2 → OMA.R_opg_strong_5_cycle_double_cover_conjecture_R3.H2 := by
  intro h1 h2 V E _ _ _ _ ends
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V E ends h
  · exact h2 V E ends (Nat.lt_of_not_ge h)

end OMA.R_opg_strong_5_cycle_double_cover_conjecture_R3_H2_R1
