import OMAReductions.R_GracefulLabeling_graceful_tree_conjecture_R3_H2_R2_H2_R1

-- Reduction GracefulLabeling.graceful_tree_conjecture.R3.H2.R2.H2.R1.H2.R6 of step GracefulLabeling.graceful_tree_conjecture.R3.H2.R2.H2.R1.H2
-- Credit: @LiamQuatrevaux

namespace OMA.R_GracefulLabeling_graceful_tree_conjecture_R3_H2_R2_H2_R1_H2_R6

/-- The four-leg family S(1^a,2^b,3^c,4^d) with b even positive and d = 2c +- 1. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj],
    T.IsTree →
    (∃ (a b c d : ℕ) (φ : V → ℕ), (Even b ∧ 0 < b ∧ (d + 1 = 2 * c ∨ d = 2 * c + 1)) ∧
      Function.Injective φ ∧
      (∀ v, φ v ≤ a + 2 * b + 3 * c + 4 * d) ∧
      (∀ p ≤ a + 2 * b + 3 * c + 4 * d, ∃ v, φ v = p) ∧
      let E := fun x y : ℕ => (x = 0 ∧ 1 ≤ y ∧ y ≤ a + b + c + d) ∨
        (a < x ∧ x ≤ a + b + c + d ∧ y = x + b + c + d) ∨
        (a + 2 * b + c + d < x ∧ x ≤ a + 2 * b + 2 * c + 2 * d ∧ y = x + c + d) ∨
        (a + 2 * b + 3 * c + 2 * d < x ∧ x ≤ a + 2 * b + 3 * c + 3 * d ∧ y = x + d)
      ∀ u v, T.Adj u v ↔ E (φ u) (φ v) ∨ E (φ v) (φ u)) →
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

/-- The remainder excluding that family. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj],
    T.IsTree →
    ¬ ((∃ (a b c d : ℕ) (φ : V → ℕ), (Even b ∧ 0 < b ∧ (d + 1 = 2 * c ∨ d = 2 * c + 1)) ∧
      Function.Injective φ ∧
      (∀ v, φ v ≤ a + 2 * b + 3 * c + 4 * d) ∧
      (∀ p ≤ a + 2 * b + 3 * c + 4 * d, ∃ v, φ v = p) ∧
      let E := fun x y : ℕ => (x = 0 ∧ 1 ≤ y ∧ y ≤ a + b + c + d) ∨
        (a < x ∧ x ≤ a + b + c + d ∧ y = x + b + c + d) ∨
        (a + 2 * b + c + d < x ∧ x ≤ a + 2 * b + 2 * c + 2 * d ∧ y = x + c + d) ∨
        (a + 2 * b + 3 * c + 2 * d < x ∧ x ≤ a + 2 * b + 3 * c + 3 * d ∧ y = x + d)
      ∀ u v, T.Adj u v ↔ E (φ u) (φ v) ∨ E (φ v) (φ u))) →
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
  by_cases hsp : ∃ (a b c d : ℕ) (φ : V → ℕ), (Even b ∧ 0 < b ∧ (d + 1 = 2 * c ∨ d = 2 * c + 1)) ∧
      Function.Injective φ ∧
      (∀ v, φ v ≤ a + 2 * b + 3 * c + 4 * d) ∧
      (∀ p ≤ a + 2 * b + 3 * c + 4 * d, ∃ v, φ v = p) ∧
      let E := fun x y : ℕ => (x = 0 ∧ 1 ≤ y ∧ y ≤ a + b + c + d) ∨
        (a < x ∧ x ≤ a + b + c + d ∧ y = x + b + c + d) ∨
        (a + 2 * b + c + d < x ∧ x ≤ a + 2 * b + 2 * c + 2 * d ∧ y = x + c + d) ∨
        (a + 2 * b + 3 * c + 2 * d < x ∧ x ≤ a + 2 * b + 3 * c + 3 * d ∧ y = x + d)
      ∀ u v, T.Adj u v ↔ E (φ u) (φ v) ∨ E (φ v) (φ u)
  · exact h1 (V := V) T tree hsp nr spider noMatch ih
  · exact h2 (V := V) T tree hsp nr spider noMatch ih

end OMA.R_GracefulLabeling_graceful_tree_conjecture_R3_H2_R2_H2_R1_H2_R6
