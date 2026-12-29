import OMAReductions.R_Erdos23_erdos_23_R1_H1_R1_H1_R1

/-!
Split H1 at n = 300.
-/

namespace OMA.R_Erdos23_erdos_23_R1_H1_R1_H1_R1_H1_R1

open SimpleGraph Finset
open scoped Classical

def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 300 → ∀ (V : Type) [Fintype V], Fintype.card V = 5 * n →
    ∀ G : SimpleGraph V, G.CliqueFree 3 →
      (∀ L : SimpleGraph V, G ≤ L → L.CliqueFree 3 → L = G) →
      2 * n ^ 2 ≤ G.edgeFinset.card → G.edgeFinset.card ≤ 3 * n ^ 2 + 2 →
      (¬ ∃ c : V → Fin 3, ∀ x y, G.Adj x y → c x ≠ c y) →
      ∃ f : V → Fin 5, ∀ x y, G.Adj x y → f x + 1 = f y ∨ f y + 1 = f x

def H2 : Prop :=
  ∀ (n : ℕ), 300 < n → ∀ (V : Type) [Fintype V], Fintype.card V = 5 * n →
    ∀ G : SimpleGraph V, G.CliqueFree 3 →
      (∀ L : SimpleGraph V, G ≤ L → L.CliqueFree 3 → L = G) →
      2 * n ^ 2 ≤ G.edgeFinset.card → G.edgeFinset.card ≤ 3 * n ^ 2 + 2 →
      (¬ ∃ c : V → Fin 3, ∀ x y, G.Adj x y → c x ≠ c y) →
      ∃ f : V → Fin 5, ∀ x y, G.Adj x y → f x + 1 = f y ∨ f y + 1 = f x

theorem main : H1 → H2 → OMA.R_Erdos23_erdos_23_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 n
  by_cases h : n ≤ 300
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_Erdos23_erdos_23_R1_H1_R1_H1_R1_H1_R1
