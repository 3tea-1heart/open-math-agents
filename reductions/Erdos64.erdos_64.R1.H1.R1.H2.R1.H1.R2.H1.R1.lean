import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H2_R1_H1_R2

/-!
Split H1 at Fintype.card V = 10.
-/

namespace OMA.R_Erdos64_erdos_64_R1_H1_R1_H2_R1_H1_R2_H1_R1

open SimpleGraph
open scoped Classical

def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (x y : V), Fintype.card V ≤ 10 → x ≠ y → ¬ G.Adj x y → G.degree x = 2 → G.degree y = 2 →
    (∀ v, v ≠ x → v ≠ y → G.degree v = 3) →
    (∀ (S : Set V), S.Nonempty → Sᶜ.Nonempty → ∀ a b : V,
      ∃ u ∈ S, ∃ v ∉ S, G.Adj u v ∧ ((x ∈ S ↔ y ∈ S) → s(u,v) ≠ s(a,b))) →
    ∃ (p : Bool) (a b : V) (S : ℕ → Finset (Sym2 V)) (w : ℕ → ℕ)
      (m lo h j k : ℕ), a ≠ b ∧ 2 ≤ k ∧ 0 < h ∧
      (p = true → a = x ∧ b = y) ∧ (p = false → G.Adj a b) ∧
      (∀ i ≤ m, S i ⊆ G.edgeFinset ∧ (p = false → s(a,b) ∉ S i) ∧
        (∀ v : V, Odd ((S i).filter fun e => v ∈ e).card ↔ v = a ∨ v = b) ∧
        (∀ T ⊆ S i, (∀ v : V, Even (T.filter fun e => v ∈ e).card) → T = ∅) ∧
        (S i).card + (if p then 2 else 1) = lo + h * w i) ∧
      w 0 ≤ j ∧ j ≤ w m ∧ (∀ i < m, w (i+1) ≤ w i + 1) ∧ lo + h*j = 2^k

def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (x y : V), 10 < Fintype.card V → x ≠ y → ¬ G.Adj x y → G.degree x = 2 → G.degree y = 2 →
    (∀ v, v ≠ x → v ≠ y → G.degree v = 3) →
    (∀ (S : Set V), S.Nonempty → Sᶜ.Nonempty → ∀ a b : V,
      ∃ u ∈ S, ∃ v ∉ S, G.Adj u v ∧ ((x ∈ S ↔ y ∈ S) → s(u,v) ≠ s(a,b))) →
    ∃ (p : Bool) (a b : V) (S : ℕ → Finset (Sym2 V)) (w : ℕ → ℕ)
      (m lo h j k : ℕ), a ≠ b ∧ 2 ≤ k ∧ 0 < h ∧
      (p = true → a = x ∧ b = y) ∧ (p = false → G.Adj a b) ∧
      (∀ i ≤ m, S i ⊆ G.edgeFinset ∧ (p = false → s(a,b) ∉ S i) ∧
        (∀ v : V, Odd ((S i).filter fun e => v ∈ e).card ↔ v = a ∨ v = b) ∧
        (∀ T ⊆ S i, (∀ v : V, Even (T.filter fun e => v ∈ e).card) → T = ∅) ∧
        (S i).card + (if p then 2 else 1) = lo + h * w i) ∧
      w 0 ≤ j ∧ j ≤ w m ∧ (∀ i < m, w (i+1) ≤ w i + 1) ∧ lo + h*j = 2^k

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R1_H1_R1_H2_R1_H1_R2.H1 := by
  intro h1 h2 V G _ _ x y
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V G x y h
  · exact h2 V G x y (Nat.lt_of_not_ge h)

end OMA.R_Erdos64_erdos_64_R1_H1_R1_H2_R1_H1_R2_H1_R1
