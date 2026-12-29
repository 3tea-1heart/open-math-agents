import OMAReductions.R_opg_domination_in_cubic_graphs_R3_H1_R1

/-!
Split H2 at Fintype.card V = 10.
-/

namespace OMA.R_opg_domination_in_cubic_graphs_R3_H1_R1_H2_R1

open OMA.S_opg_domination_in_cubic_graphs (IsDominating IsKConnected)

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Fintype.card V ≤ 10 → G.IsRegularOfDegree 3 → IsKConnected G 3 → 6 ∣ Fintype.card V → G.Colorable 2 →
    (¬ ∃ (I : Type) (_ : Fintype I) (k : I → ℕ) (e : (Σ i, Fin (3*k i)) ≃ V),
      ∀ (i : I) (a b : Fin (3*k i)),
        ((a.val+1) % (3*k i) = b.val ∨ (b.val+1) % (3*k i) = a.val) →
        G.Adj (e ⟨i,a⟩) (e ⟨i,b⟩)) →
    (∃ f : Fin 4 ↪ V, ∀ a : Fin 4, G.Adj (f a) (f (a+1))) →
    ∃ D : Finset V, IsDominating G D ∧ D.card ≤ (Fintype.card V + 2) / 3

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], 10 < Fintype.card V → G.IsRegularOfDegree 3 → IsKConnected G 3 → 6 ∣ Fintype.card V → G.Colorable 2 →
    (¬ ∃ (I : Type) (_ : Fintype I) (k : I → ℕ) (e : (Σ i, Fin (3*k i)) ≃ V),
      ∀ (i : I) (a b : Fin (3*k i)),
        ((a.val+1) % (3*k i) = b.val ∨ (b.val+1) % (3*k i) = a.val) →
        G.Adj (e ⟨i,a⟩) (e ⟨i,b⟩)) →
    (∃ f : Fin 4 ↪ V, ∀ a : Fin 4, G.Adj (f a) (f (a+1))) →
    ∃ D : Finset V, IsDominating G D ∧ D.card ≤ (Fintype.card V + 2) / 3

theorem main : H1 → H2 → OMA.R_opg_domination_in_cubic_graphs_R3_H1_R1.H2 := by
  intro h1 h2 V _ _ G _
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V G h
  · exact h2 V G (Nat.lt_of_not_ge h)

end OMA.R_opg_domination_in_cubic_graphs_R3_H1_R1_H2_R1
