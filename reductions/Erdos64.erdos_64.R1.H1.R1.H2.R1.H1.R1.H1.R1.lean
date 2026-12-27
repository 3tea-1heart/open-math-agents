import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H2_R1_H1_R1

/-!
Split H1 at Fintype.card V = 10.
-/

namespace OMA.R_Erdos64_erdos_64_R1_H1_R1_H2_R1_H1_R1_H1_R1

open SimpleGraph
open scoped Classical

def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (x y : V), Fintype.card V ≤ 10 → x ≠ y → ¬ G.Adj x y → G.degree x = 2 → G.degree y = 2 →
    (∀ v, v ≠ x → v ≠ y → G.degree v = 3) →
    (∀ (S : Set V), S.Nonempty → Sᶜ.Nonempty → ∀ a b : V,
      ∃ u ∈ S, ∃ v ∉ S, G.Adj u v ∧ ((x ∈ S ↔ y ∈ S) → s(u,v) ≠ s(a,b))) →
    ∃ (b : Bool) (S : Finset (Sym2 V)) (k : ℕ), 2 ≤ k ∧ S ⊆ G.edgeFinset ∧
      (∀ v : V, Odd (S.filter fun e => v ∈ e).card ↔ b = true ∧ (v = x ∨ v = y)) ∧
      (S.powerset.filter fun T => ∀ v : V, Even (T.filter fun e => v ∈ e).card).card % (if b then 2 else 4) =
        (if b then 1 else 2) ∧
      S.card + (if b then 2 else 0) = 2^k

def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (x y : V), 10 < Fintype.card V → x ≠ y → ¬ G.Adj x y → G.degree x = 2 → G.degree y = 2 →
    (∀ v, v ≠ x → v ≠ y → G.degree v = 3) →
    (∀ (S : Set V), S.Nonempty → Sᶜ.Nonempty → ∀ a b : V,
      ∃ u ∈ S, ∃ v ∉ S, G.Adj u v ∧ ((x ∈ S ↔ y ∈ S) → s(u,v) ≠ s(a,b))) →
    ∃ (b : Bool) (S : Finset (Sym2 V)) (k : ℕ), 2 ≤ k ∧ S ⊆ G.edgeFinset ∧
      (∀ v : V, Odd (S.filter fun e => v ∈ e).card ↔ b = true ∧ (v = x ∨ v = y)) ∧
      (S.powerset.filter fun T => ∀ v : V, Even (T.filter fun e => v ∈ e).card).card % (if b then 2 else 4) =
        (if b then 1 else 2) ∧
      S.card + (if b then 2 else 0) = 2^k

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 V G _ _ x y
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V G x y h
  · exact h2 V G x y (Nat.lt_of_not_ge h)

end OMA.R_Erdos64_erdos_64_R1_H1_R1_H2_R1_H1_R1_H1_R1
