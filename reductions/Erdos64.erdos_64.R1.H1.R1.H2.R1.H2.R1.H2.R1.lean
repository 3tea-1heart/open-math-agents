import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H2_R1_H2_R1

/-!
Split H2 at Fintype.card V = 10.
-/

namespace OMA.R_Erdos64_erdos_64_R1_H1_R1_H2_R1_H2_R1_H2_R1

open SimpleGraph
open scoped Classical

def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (x y : V), Fintype.card V ≤ 10 → x ≠ y → ¬ G.Adj x y → G.degree x = 2 → G.degree y = 2 →
    (∀ v, v ≠ x → v ≠ y → G.degree v = 3) →
    (∀ (S : Set V), S.Nonempty → Sᶜ.Nonempty → ∀ a b : V,
      ∃ u ∈ S, ∃ v ∉ S, G.Adj u v ∧ ((x ∈ S ↔ y ∈ S) → s(u,v) ≠ s(a,b))) →
    (∃ (p q : G.Walk x y) (j : ℕ), p.IsPath ∧ q.IsPath ∧
      2*p.length < q.length ∧ p.length < j ∧ j+1 < q.length ∧ j ≤ 2*p.length ∧
      ∀ r : G.Walk x y, r.IsPath → r.length ≠ j ∧ r.length ≠ j+1) →
    (∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2^k) ∨
      ∃ (k : ℕ) (p : G.Walk x y), 2 ≤ k ∧ p.IsPath ∧ (p.length + 3 = 2^k ∨ p.length + 4 = 2^k)

def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (x y : V), 10 < Fintype.card V → x ≠ y → ¬ G.Adj x y → G.degree x = 2 → G.degree y = 2 →
    (∀ v, v ≠ x → v ≠ y → G.degree v = 3) →
    (∀ (S : Set V), S.Nonempty → Sᶜ.Nonempty → ∀ a b : V,
      ∃ u ∈ S, ∃ v ∉ S, G.Adj u v ∧ ((x ∈ S ↔ y ∈ S) → s(u,v) ≠ s(a,b))) →
    (∃ (p q : G.Walk x y) (j : ℕ), p.IsPath ∧ q.IsPath ∧
      2*p.length < q.length ∧ p.length < j ∧ j+1 < q.length ∧ j ≤ 2*p.length ∧
      ∀ r : G.Walk x y, r.IsPath → r.length ≠ j ∧ r.length ≠ j+1) →
    (∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2^k) ∨
      ∃ (k : ℕ) (p : G.Walk x y), 2 ≤ k ∧ p.IsPath ∧ (p.length + 3 = 2^k ∨ p.length + 4 = 2^k)

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 V G _ _ x y
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V G x y h
  · exact h2 V G x y (Nat.lt_of_not_ge h)

end OMA.R_Erdos64_erdos_64_R1_H1_R1_H2_R1_H2_R1_H2_R1
