import OMAReductions.R_GracefulLabeling_graceful_tree_conjecture_R3_H2_R2_H2_R1

-- Reduction GracefulLabeling.graceful_tree_conjecture.R3.H2.R2.H2.R1.H2.R4 of step GracefulLabeling.graceful_tree_conjecture.R3.H2.R2.H2.R1.H2
-- Credit: @LiamQuatrevaux

namespace OMA.R_GracefulLabeling_graceful_tree_conjecture_R3_H2_R2_H2_R1_H2_R4

/-- Diameter-five trees: a central edge covers both radius-two balls. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj],
    T.IsTree →
    (∃ a b : V, T.Adj a b ∧ ∀ v : V, T.dist a v ≤ 2 ∨ T.dist b v ≤ 2) →
    (¬ ∃ c : V, ∀ v : V, T.dist c v ≤ 2) →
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

/-- The remainder without such a central edge. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj],
    T.IsTree →
    ¬ (∃ a b : V, T.Adj a b ∧ ∀ v : V, T.dist a v ≤ 2 ∨ T.dist b v ≤ 2) →
    (¬ ∃ c : V, ∀ v : V, T.dist c v ≤ 2) →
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

theorem main : H1 → H2 → OMA.R_GracefulLabeling_graceful_tree_conjecture_R3_H2_R2_H2_R1.H2 := by
  intro h1 h2 V _ _ T _ tree nr spider noMatch ih
  by_cases hd : ∃ a b : V, T.Adj a b ∧ ∀ v : V, T.dist a v ≤ 2 ∨ T.dist b v ≤ 2
  · exact h1 (V := V) T tree hd nr spider noMatch ih
  · exact h2 (V := V) T tree hd nr spider noMatch ih

end OMA.R_GracefulLabeling_graceful_tree_conjecture_R3_H2_R2_H2_R1_H2_R4
