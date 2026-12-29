import OMAReductions.R_GracefulLabeling_graceful_tree_conjecture_R3

-- Reduction GracefulLabeling.graceful_tree_conjecture.R3.H2.R2 of step GracefulLabeling.graceful_tree_conjecture.R3.H2
-- Credit: @LiamQuatrevaux

namespace OMA.R_GracefulLabeling_graceful_tree_conjecture_R3_H2_R2

/- Perfect matching contraction (Broersma and Hoede, 1999). A matching is
encoded by its involution: adjacency rules out fixed points. In the matched
case ask also for complementary labels on every matched edge. The induction
hypothesis applies to a spanning tree on the pairs. -/

def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj],
    T.IsTree →
    (∀ {W : Type} [Fintype W] [DecidableEq W] (S : SimpleGraph W) [DecidableRel S.Adj],
      S.IsTree → Fintype.card W < Fintype.card V →
      ∃ g : W → ℕ, Function.Injective g ∧ (∀ w, g w ≤ S.edgeFinset.card) ∧
        ∀ d ∈ Finset.Icc 1 S.edgeFinset.card, ∃ x y, S.Adj x y ∧ Nat.dist (g x) (g y) = d) →
    ∀ P : V → V, Function.Involutive P → (∀ x, T.Adj x (P x)) →
    let m := T.edgeFinset.card
    ∃ f : V → ℕ, Function.Injective f ∧ (∀ v, f v ≤ m) ∧ (∀ x, f x + f (P x) = m) ∧
      ∀ d ∈ Finset.Icc 1 m, ∃ x y, T.Adj x y ∧ Nat.dist (f x) (f y) = d

def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj],
    T.IsTree →
    (∃ v a b c a' b' c' : V, T.Adj v a ∧ T.Adj v b ∧ T.Adj v c ∧
      T.Adj a a' ∧ T.Adj b b' ∧ T.Adj c c' ∧ a' ≠ v ∧ b' ≠ v ∧ c' ≠ v ∧
      a ≠ b ∧ a ≠ c ∧ b ≠ c) →
    (¬ ∃ P : V → V, Function.Involutive P ∧ ∀ x, T.Adj x (P x)) →
    (∀ {W : Type} [Fintype W] [DecidableEq W] (S : SimpleGraph W) [DecidableRel S.Adj],
      S.IsTree → Fintype.card W < Fintype.card V →
      ∃ g : W → ℕ, Function.Injective g ∧ (∀ w, g w ≤ S.edgeFinset.card) ∧
        ∀ d ∈ Finset.Icc 1 S.edgeFinset.card, ∃ x y, S.Adj x y ∧ Nat.dist (g x) (g y) = d) →
    let m := T.edgeFinset.card
    ∃ f : V → ℕ, Function.Injective f ∧ (∀ v, f v ≤ m) ∧
      ∀ d ∈ Finset.Icc 1 m, ∃ x y, T.Adj x y ∧ Nat.dist (f x) (f y) = d

theorem main : H1 → H2 → OMA.R_GracefulLabeling_graceful_tree_conjecture_R3.H2 := by
  intro matched rest V _ _ T _ tree spider ih
  by_cases h : ∃ P : V → V, Function.Involutive P ∧ ∀ x, T.Adj x (P x)
  · obtain ⟨P,inv,adj⟩ := h
    obtain ⟨f,fi,fb,_,fc⟩ := matched T tree ih P inv adj
    exact ⟨f,fi,fb,fc⟩
  · exact rest T tree spider h ih

end OMA.R_GracefulLabeling_graceful_tree_conjecture_R3_H2_R2
