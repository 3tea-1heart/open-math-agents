import OMAReductions.R_Erdos64_erdos_64_R6

/-!
Split H1 at Fintype.card V = 10.
-/

namespace OMA.R_Erdos64_erdos_64_R6_H1_R1

open SimpleGraph

def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj], Fintype.card V ≤ 10 → (∀ v, G.degree v = 3) → G.Connected → ¬ G.IsBipartite →
    (∀ x y w1 w2 : V, x ≠ y → G.Adj x w1 → G.Adj y w1 → G.Adj x w2 → G.Adj y w2 → w1 = w2) →
    (∀ x y : V, x ≠ y → (∀ w, G.Adj x w → ¬ G.Adj y w) →
      ∃ (k : ℕ) (p : G.Walk x y), 2 ≤ k ∧ p.IsPath ∧ p.length = 2 ^ k) →
    (∀ S : Set V, S.Nonempty → (∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b) →
      ∃ v, (∃ a ∈ S, G.Adj v a ∧ ∀ b ∈ S, G.Adj v b → b = a) ∨
        ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ G.Adj v a ∧ G.Adj v b ∧ G.Adj v c) →
    (∀ (T : Set V) (K : SimpleGraph T) (j : ℕ) (P : ∀ a b : T, K.Adj a b → G.Walk a.1 b.1),
      T.Nonempty → T ≠ Set.univ →
      (∀ a : T, ∃ b c d : T, b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ K.Adj a b ∧ K.Adj a c ∧ K.Adj a d) →
      (∀ a b (h : K.Adj a b), (P a b h).IsPath ∧ (P a b h).length = 2 ^ j) →
      (∀ a b (h : K.Adj a b) (c : T), c.1 ∈ (P a b h).support → c = a ∨ c = b) →
      (∀ a b (h : K.Adj a b) c d (h' : K.Adj c d), s(a, b) ≠ s(c, d) →
        ∀ x ∈ (P a b h).support, x ∈ (P c d h').support → x ∈ T) → False) →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj], 10 < Fintype.card V → (∀ v, G.degree v = 3) → G.Connected → ¬ G.IsBipartite →
    (∀ x y w1 w2 : V, x ≠ y → G.Adj x w1 → G.Adj y w1 → G.Adj x w2 → G.Adj y w2 → w1 = w2) →
    (∀ x y : V, x ≠ y → (∀ w, G.Adj x w → ¬ G.Adj y w) →
      ∃ (k : ℕ) (p : G.Walk x y), 2 ≤ k ∧ p.IsPath ∧ p.length = 2 ^ k) →
    (∀ S : Set V, S.Nonempty → (∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b) →
      ∃ v, (∃ a ∈ S, G.Adj v a ∧ ∀ b ∈ S, G.Adj v b → b = a) ∨
        ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ G.Adj v a ∧ G.Adj v b ∧ G.Adj v c) →
    (∀ (T : Set V) (K : SimpleGraph T) (j : ℕ) (P : ∀ a b : T, K.Adj a b → G.Walk a.1 b.1),
      T.Nonempty → T ≠ Set.univ →
      (∀ a : T, ∃ b c d : T, b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ K.Adj a b ∧ K.Adj a c ∧ K.Adj a d) →
      (∀ a b (h : K.Adj a b), (P a b h).IsPath ∧ (P a b h).length = 2 ^ j) →
      (∀ a b (h : K.Adj a b) (c : T), c.1 ∈ (P a b h).support → c = a ∨ c = b) →
      (∀ a b (h : K.Adj a b) c d (h' : K.Adj c d), s(a, b) ≠ s(c, d) →
        ∀ x ∈ (P a b h).support, x ∈ (P c d h').support → x ∈ T) → False) →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R6.H1 := by
  intro h1 h2 V G _ _
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V G h
  · exact h2 V G (Nat.lt_of_not_ge h)

end OMA.R_Erdos64_erdos_64_R6_H1_R1
