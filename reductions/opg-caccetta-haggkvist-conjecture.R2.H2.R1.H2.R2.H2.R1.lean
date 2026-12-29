import OMAReductions.R_opg_caccetta_haggkvist_conjecture_R2_H2_R1_H2_R2

/-!
Split H2 at Fintype.card V = 10.
-/

namespace OMA.R_opg_caccetta_haggkvist_conjecture_R2_H2_R1_H2_R2_H2_R1

open OMA.S_opg_caccetta_haggkvist_conjecture
open scoped Pointwise

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj] (r : ℕ), Fintype.card V ≤ 10 → 3 ≤ r → (∀ u v, G.Adj u v → ¬ G.Adj v u) →
    (∀ u v, Relation.ReflTransGen G.Adj u v) →
    (∀ v, outdegree G v = r) → 2 * r < Fintype.card V →
    (¬ (Fintype.card V).Prime) →
    (¬ ∃ (p : ℕ) (hp : p.Prime) (e : ZMod p ↪ V) (S : Finset (ZMod p)) (d : ℕ),
      letI : NeZero p := ⟨hp.ne_zero⟩
      0 ∉ S ∧ r ≤ S.card ∧ d * ⌈(p : ℚ) / r⌉₊ < p ∧
        ∀ s ∈ S, (Finset.univ.filter (fun x : ZMod p => ¬ G.Adj (e x) (e (x + s)))).card ≤ d) →
    ∃ k, k ≤ ⌈(Fintype.card V : ℚ) / r⌉₊ ∧ HasDirectedCycleOfLength G k

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj] (r : ℕ), 10 < Fintype.card V → 3 ≤ r → (∀ u v, G.Adj u v → ¬ G.Adj v u) →
    (∀ u v, Relation.ReflTransGen G.Adj u v) →
    (∀ v, outdegree G v = r) → 2 * r < Fintype.card V →
    (¬ (Fintype.card V).Prime) →
    (¬ ∃ (p : ℕ) (hp : p.Prime) (e : ZMod p ↪ V) (S : Finset (ZMod p)) (d : ℕ),
      letI : NeZero p := ⟨hp.ne_zero⟩
      0 ∉ S ∧ r ≤ S.card ∧ d * ⌈(p : ℚ) / r⌉₊ < p ∧
        ∀ s ∈ S, (Finset.univ.filter (fun x : ZMod p => ¬ G.Adj (e x) (e (x + s)))).card ≤ d) →
    ∃ k, k ≤ ⌈(Fintype.card V : ℚ) / r⌉₊ ∧ HasDirectedCycleOfLength G k

theorem main : H1 → H2 → OMA.R_opg_caccetta_haggkvist_conjecture_R2_H2_R1_H2_R2.H2 := by
  intro h1 h2 V _ _ G _ r
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V G r h
  · exact h2 V G r (Nat.lt_of_not_ge h)

end OMA.R_opg_caccetta_haggkvist_conjecture_R2_H2_R1_H2_R2_H2_R1
