import OMAReductions.R_Erdos64_erdos_64_R3_H2_R1_H1_R2_H1_R1_H2_R1

/-!
Split H1 at Fintype.card V = 10.
-/

namespace OMA.R_Erdos64_erdos_64_R3_H2_R1_H1_R2_H1_R1_H2_R1_H1_R1

open SimpleGraph Finset

def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (r : V), Fintype.card V ≤ 10 → (∀ v, 3 ≤ G.degree v) → 4 ≤ G.degree r →
    (∀ u v, u ≠ r → v ≠ r → G.Adj u v → G.degree u = 3 ∨ G.degree v = 3) →
    (G.degree r = 4 ∨ ∀ u, G.Adj r u → G.degree u = 3) →
    (∀ a b c d : V, a ≠ c → b ≠ d → G.Adj a b → G.Adj c b → G.Adj a d → ¬ G.Adj c d) →
    (∃ color : V → Bool,
      (∀ u v, u ≠ r → v ≠ r → G.Adj u v → color u ≠ color v) ∧
      2 ≤ (Finset.univ.filter (fun u => G.Adj r u ∧ color u = false)).card ∧
      2 ≤ (Finset.univ.filter (fun u => G.Adj r u ∧ color u = true)).card) →
    (∃ u v, G.Adj r u ∧ G.Adj r v ∧ u ≠ v ∧ G.Adj u v) →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2^k

def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (r : V), 10 < Fintype.card V → (∀ v, 3 ≤ G.degree v) → 4 ≤ G.degree r →
    (∀ u v, u ≠ r → v ≠ r → G.Adj u v → G.degree u = 3 ∨ G.degree v = 3) →
    (G.degree r = 4 ∨ ∀ u, G.Adj r u → G.degree u = 3) →
    (∀ a b c d : V, a ≠ c → b ≠ d → G.Adj a b → G.Adj c b → G.Adj a d → ¬ G.Adj c d) →
    (∃ color : V → Bool,
      (∀ u v, u ≠ r → v ≠ r → G.Adj u v → color u ≠ color v) ∧
      2 ≤ (Finset.univ.filter (fun u => G.Adj r u ∧ color u = false)).card ∧
      2 ≤ (Finset.univ.filter (fun u => G.Adj r u ∧ color u = true)).card) →
    (∃ u v, G.Adj r u ∧ G.Adj r v ∧ u ≠ v ∧ G.Adj u v) →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2^k

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R3_H2_R1_H1_R2_H1_R1_H2_R1.H1 := by
  intro h1 h2 V G _ _ r
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V G r h
  · exact h2 V G r (Nat.lt_of_not_ge h)

end OMA.R_Erdos64_erdos_64_R3_H2_R1_H1_R2_H1_R1_H2_R1_H1_R1
