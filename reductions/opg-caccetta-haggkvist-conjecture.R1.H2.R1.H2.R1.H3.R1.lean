import OMAReductions.R_opg_caccetta_haggkvist_conjecture_R1_H2_R1_H2_R1

/-!
Split H3 at Fintype.card V = 10.
-/

namespace OMA.R_opg_caccetta_haggkvist_conjecture_R1_H2_R1_H2_R1_H3_R1

open Finset OMA.S_opg_caccetta_haggkvist_conjecture OMA.R_opg_caccetta_haggkvist_conjecture_R1
open scoped BigOperators
open scoped Classical

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj] (r : ℕ), Fintype.card V ≤ 10 → 7 ≤ r → (Fintype.card V ≤ r*(2*r-7) ∨ Fintype.card V = r*(2*r-6)) →
    (∀ x, ¬ G.Adj x x) → (∀ x, outdegree G x = r) →
    (∀ x y, Relation.ReflTransGen G.Adj x y) →
    3 * ((Fintype.card V : ℤ) + 1) * ((r : ℤ) + 1) ≤
      ((Fintype.card V : ℤ) + 1)^2 + ((r : ℤ) + 1)^2 + 1 →

    (¬ ∃ k ≤ 3, HasDirectedCycleOfLength G k) →
    (∀ v : V, ∃ S E : Finset V, ⌈(Fintype.card V : ℚ) / r⌉₊ < S.card ∧
      E.card + 1 = r ∧ v ∉ S ∧ v ∉ E ∧
      (∀ y, y ∈ E ↔ y ∉ S ∧ ∃ x ∈ S, G.Adj x y) ∧
      (∀ U : Finset V, U.Nonempty → U ⊂ S →
        r ≤ (Finset.univ.filter (fun y => y ∉ U ∧ ∃ x ∈ U, G.Adj x y)).card) ∧
      ∀ x y : S, Relation.ReflTransGen (fun a b : S => G.Adj a.1 b.1) x y) →
    (∀ (W : Type) [Fintype W] (D : Digraph W) [DecidableRel D.Adj]
      (v : W) (F : Finset W) (e : W ↪ V),
      (∀ w, ¬ D.Adj w w) → (∀ w, ∃ σ : D.Adj ≃r D.Adj, σ v = w) →
      r ≤ outdegree D v → F.card * ⌈(Fintype.card W : ℚ) / r⌉₊ < Fintype.card W →
      ¬ (∀ x ∉ F, ∀ y ∉ F, D.Adj x y → G.Adj (e x) (e y))) →
    ∃ k, k ≤ ⌈(Fintype.card V : ℚ) / r⌉₊ ∧ HasDirectedCycleOfLength G k

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj] (r : ℕ), 10 < Fintype.card V → 7 ≤ r → (Fintype.card V ≤ r*(2*r-7) ∨ Fintype.card V = r*(2*r-6)) →
    (∀ x, ¬ G.Adj x x) → (∀ x, outdegree G x = r) →
    (∀ x y, Relation.ReflTransGen G.Adj x y) →
    3 * ((Fintype.card V : ℤ) + 1) * ((r : ℤ) + 1) ≤
      ((Fintype.card V : ℤ) + 1)^2 + ((r : ℤ) + 1)^2 + 1 →

    (¬ ∃ k ≤ 3, HasDirectedCycleOfLength G k) →
    (∀ v : V, ∃ S E : Finset V, ⌈(Fintype.card V : ℚ) / r⌉₊ < S.card ∧
      E.card + 1 = r ∧ v ∉ S ∧ v ∉ E ∧
      (∀ y, y ∈ E ↔ y ∉ S ∧ ∃ x ∈ S, G.Adj x y) ∧
      (∀ U : Finset V, U.Nonempty → U ⊂ S →
        r ≤ (Finset.univ.filter (fun y => y ∉ U ∧ ∃ x ∈ U, G.Adj x y)).card) ∧
      ∀ x y : S, Relation.ReflTransGen (fun a b : S => G.Adj a.1 b.1) x y) →
    (∀ (W : Type) [Fintype W] (D : Digraph W) [DecidableRel D.Adj]
      (v : W) (F : Finset W) (e : W ↪ V),
      (∀ w, ¬ D.Adj w w) → (∀ w, ∃ σ : D.Adj ≃r D.Adj, σ v = w) →
      r ≤ outdegree D v → F.card * ⌈(Fintype.card W : ℚ) / r⌉₊ < Fintype.card W →
      ¬ (∀ x ∉ F, ∀ y ∉ F, D.Adj x y → G.Adj (e x) (e y))) →
    ∃ k, k ≤ ⌈(Fintype.card V : ℚ) / r⌉₊ ∧ HasDirectedCycleOfLength G k

theorem main : H1 → H2 → OMA.R_opg_caccetta_haggkvist_conjecture_R1_H2_R1_H2_R1.H3 := by
  intro h1 h2 V _ _ G _ r
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V G r h
  · exact h2 V G r (Nat.lt_of_not_ge h)

end OMA.R_opg_caccetta_haggkvist_conjecture_R1_H2_R1_H2_R1_H3_R1
