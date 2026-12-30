import OMAReductions.R_Erdos64_erdos_64_R1_H2_R1_H1_R2_H1_R1

/-!
Split H2 at Fintype.card V = 10.
-/

namespace OMA.R_Erdos64_erdos_64_R1_H2_R1_H1_R2_H1_R1_H2_R1

open scoped BigOperators

def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (T : Finset V), Fintype.card V ≤ 10 → T.card = 3 →
    (∀ x, G.degree x = if x ∈ T then 2 else 3) →
    (∀ U : Finset V, 1 < U.card → U ≠ Finset.univ →
      4 ≤ ∑ x ∈ U, (((G.neighborFinset x).filter (fun y => y ∉ U)).card +
        (if x ∈ T then 1 else 0))) →
    (∃ f : V → Bool, (∀ x y, G.Adj x y → f x ≠ f y) ∧
      (∀ x ∈ T, ∀ y ∈ T, f x = f y)) →
    (¬ ∃ (x : V) (c : G.Walk x x), c.IsCycle ∧ c.length = 4) →
    (∃ u ∈ T, ∃ v ∈ T, u ≠ v ∧ ∃ z, G.Adj u z ∧ G.Adj v z) →
    ∃ (k : ℕ) (x : V) (c : G.Walk x x), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

set_option maxHeartbeats 8000000 in

def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (T : Finset V), 10 < Fintype.card V → T.card = 3 →
    (∀ x, G.degree x = if x ∈ T then 2 else 3) →
    (∀ U : Finset V, 1 < U.card → U ≠ Finset.univ →
      4 ≤ ∑ x ∈ U, (((G.neighborFinset x).filter (fun y => y ∉ U)).card +
        (if x ∈ T then 1 else 0))) →
    (∃ f : V → Bool, (∀ x y, G.Adj x y → f x ≠ f y) ∧
      (∀ x ∈ T, ∀ y ∈ T, f x = f y)) →
    (¬ ∃ (x : V) (c : G.Walk x x), c.IsCycle ∧ c.length = 4) →
    (∃ u ∈ T, ∃ v ∈ T, u ≠ v ∧ ∃ z, G.Adj u z ∧ G.Adj v z) →
    ∃ (k : ℕ) (x : V) (c : G.Walk x x), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

set_option maxHeartbeats 8000000 in

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R1_H2_R1_H1_R2_H1_R1.H2 := by
  intro h1 h2 V G _ _ _ T
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V G T h
  · exact h2 V G T (Nat.lt_of_not_ge h)

end OMA.R_Erdos64_erdos_64_R1_H2_R1_H1_R2_H1_R1_H2_R1
