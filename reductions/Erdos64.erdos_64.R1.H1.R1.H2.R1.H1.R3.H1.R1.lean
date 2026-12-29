import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H2_R1_H1_R3

/-!
Split H1 at Fintype.card V = 10.
-/

namespace OMA.R_Erdos64_erdos_64_R1_H1_R1_H2_R1_H1_R3_H1_R1

open SimpleGraph Finset
open scoped Classical BigOperators

def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (x y : V), Fintype.card V ≤ 10 → x ≠ y → ¬ G.Adj x y → G.degree x = 2 → G.degree y = 2 →
    (∀ v, v ≠ x → v ≠ y → G.degree v = 3) →
    (∀ (S : Set V), S.Nonempty → Sᶜ.Nonempty → ∀ a b : V,
      ∃ u ∈ S, ∃ v ∉ S, G.Adj u v ∧ ((x ∈ S ↔ y ∈ S) → s(u,v) ≠ s(a,b))) →
    ∃ (k d : ℕ) (a b : V) (S : Finset (Sym2 V)), 2 ≤ k ∧ a ≠ b ∧
      (∀ e ∈ S, e ∈ G.edgeSet) ∧ S.card = d ∧
      (∀ v, (S.filter (fun e => v ∈ e)).card ≤ 3) ∧
      (S.filter (fun e => a ∈ e)).card ≤ 2 ∧ (S.filter (fun e => b ∈ e)).card ≤ 2 ∧
      (∑ T ∈ S.powerset, (Matrix.of (fun i j : V => if s(i,j) ∈ T then (1 : ZMod 2) else 0) ^ d) a b) ≠ 0 ∧
      ((G.Adj b a ∧ d + 1 = 2^k) ∨ (a = x ∧ b = y ∧ d + 2 = 2^k))

def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (x y : V), 10 < Fintype.card V → x ≠ y → ¬ G.Adj x y → G.degree x = 2 → G.degree y = 2 →
    (∀ v, v ≠ x → v ≠ y → G.degree v = 3) →
    (∀ (S : Set V), S.Nonempty → Sᶜ.Nonempty → ∀ a b : V,
      ∃ u ∈ S, ∃ v ∉ S, G.Adj u v ∧ ((x ∈ S ↔ y ∈ S) → s(u,v) ≠ s(a,b))) →
    ∃ (k d : ℕ) (a b : V) (S : Finset (Sym2 V)), 2 ≤ k ∧ a ≠ b ∧
      (∀ e ∈ S, e ∈ G.edgeSet) ∧ S.card = d ∧
      (∀ v, (S.filter (fun e => v ∈ e)).card ≤ 3) ∧
      (S.filter (fun e => a ∈ e)).card ≤ 2 ∧ (S.filter (fun e => b ∈ e)).card ≤ 2 ∧
      (∑ T ∈ S.powerset, (Matrix.of (fun i j : V => if s(i,j) ∈ T then (1 : ZMod 2) else 0) ^ d) a b) ≠ 0 ∧
      ((G.Adj b a ∧ d + 1 = 2^k) ∨ (a = x ∧ b = y ∧ d + 2 = 2^k))

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R1_H1_R1_H2_R1_H1_R3.H1 := by
  intro h1 h2 V G _ _ x y
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V G x y h
  · exact h2 V G x y (Nat.lt_of_not_ge h)

end OMA.R_Erdos64_erdos_64_R1_H1_R1_H2_R1_H1_R3_H1_R1
