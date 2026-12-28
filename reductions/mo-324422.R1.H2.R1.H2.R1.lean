import OMAReductions.R_mo_324422_R1_H2_R1

/-!
Split H2 at Fintype.card V = 10.
-/

namespace OMA.R_mo_324422_R1_H2_R1_H2_R1

open OMA.S_mo_324422 (TotalColoring)
open Relation

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ), Fintype.card V ≤ 10 → G.IsRegularOfDegree Δ → Δ + 1 < Fintype.card V → ¬ G.Colorable 2 →
    ∃ (c : Sym2 V → Fin (Δ + 2)) (s : V → Bool → Fin (Δ + 2)),
      (∀ e f, e ∈ G.edgeSet → f ∈ G.edgeSet → e ≠ f →
        (∃ v, v ∈ e ∧ v ∈ f) → c e ≠ c f) ∧ (∀ v, s v false ≠ s v true) ∧
      (∀ e ∈ G.edgeSet, ∀ v ∈ e, ∀ b, c e ≠ s v b) ∧
      ∀ v, ¬ (ReflTransGen (fun x y : V × Bool =>
            G.Adj x.1 y.1 ∧ s x.1 x.2 = s y.1 (!y.2)) (v, false) (v, true) ∧
               ReflTransGen (fun x y : V × Bool =>
            G.Adj x.1 y.1 ∧ s x.1 x.2 = s y.1 (!y.2)) (v, true) (v, false))

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ), 10 < Fintype.card V → G.IsRegularOfDegree Δ → Δ + 1 < Fintype.card V → ¬ G.Colorable 2 →
    ∃ (c : Sym2 V → Fin (Δ + 2)) (s : V → Bool → Fin (Δ + 2)),
      (∀ e f, e ∈ G.edgeSet → f ∈ G.edgeSet → e ≠ f →
        (∃ v, v ∈ e ∧ v ∈ f) → c e ≠ c f) ∧ (∀ v, s v false ≠ s v true) ∧
      (∀ e ∈ G.edgeSet, ∀ v ∈ e, ∀ b, c e ≠ s v b) ∧
      ∀ v, ¬ (ReflTransGen (fun x y : V × Bool =>
            G.Adj x.1 y.1 ∧ s x.1 x.2 = s y.1 (!y.2)) (v, false) (v, true) ∧
               ReflTransGen (fun x y : V × Bool =>
            G.Adj x.1 y.1 ∧ s x.1 x.2 = s y.1 (!y.2)) (v, true) (v, false))

theorem main : H1 → H2 → OMA.R_mo_324422_R1_H2_R1.H2 := by
  intro h1 h2 V _ G _ Δ
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V G Δ h
  · exact h2 V G Δ (Nat.lt_of_not_ge h)

end OMA.R_mo_324422_R1_H2_R1_H2_R1
