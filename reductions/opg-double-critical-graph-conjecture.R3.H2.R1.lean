import OMAReductions.R_opg_double_critical_graph_conjecture_R3

/-!
Split H2 at Fintype.card V = 10.
-/

namespace OMA.R_opg_double_critical_graph_conjecture_R3_H2_R1

open SimpleGraph Function OMA.S_opg_double_critical_graph_conjecture
open scoped Classical

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (k : ℕ), Fintype.card V ≤ 10 → IsDoubleCritical G → G.chromaticNumber = (↑k : ℕ∞) + 2 → G.CliqueFree (k+1) →
    (∀ x y, G.Adj x y →
      k ≤ Nat.card {z : V // G.Adj x z ∧ G.Adj z y} ∧
      ∀ C : (G.induce ({x,y} : Set V)ᶜ).Coloring (Fin k), ∀ m : ℕ,
      ∃ P : (Fin (m+1) ↪ Fin k) → (Fin (m+1) → ↥(({x,y} : Set V)ᶜ)),
        Injective P ∧ ∀ s, Injective (P s) ∧ (∀ i, C (P s i) = s i) ∧
          G.Adj x (P s 0).val ∧ G.Adj (P s (Fin.last m)).val y ∧
          ∀ i : Fin m, G.Adj (P s i.castSucc).val (P s i.succ).val) →
    (∀ x y, G.Adj x y → k < Nat.card {z : V // G.Adj x z ∧ G.Adj z y}) →
    False

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (k : ℕ), 10 < Fintype.card V → IsDoubleCritical G → G.chromaticNumber = (↑k : ℕ∞) + 2 → G.CliqueFree (k+1) →
    (∀ x y, G.Adj x y →
      k ≤ Nat.card {z : V // G.Adj x z ∧ G.Adj z y} ∧
      ∀ C : (G.induce ({x,y} : Set V)ᶜ).Coloring (Fin k), ∀ m : ℕ,
      ∃ P : (Fin (m+1) ↪ Fin k) → (Fin (m+1) → ↥(({x,y} : Set V)ᶜ)),
        Injective P ∧ ∀ s, Injective (P s) ∧ (∀ i, C (P s i) = s i) ∧
          G.Adj x (P s 0).val ∧ G.Adj (P s (Fin.last m)).val y ∧
          ∀ i : Fin m, G.Adj (P s i.castSucc).val (P s i.succ).val) →
    (∀ x y, G.Adj x y → k < Nat.card {z : V // G.Adj x z ∧ G.Adj z y}) →
    False

theorem main : H1 → H2 → OMA.R_opg_double_critical_graph_conjecture_R3.H2 := by
  intro h1 h2 V _ G k
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V G k h
  · exact h2 V G k (Nat.lt_of_not_ge h)

end OMA.R_opg_double_critical_graph_conjecture_R3_H2_R1
