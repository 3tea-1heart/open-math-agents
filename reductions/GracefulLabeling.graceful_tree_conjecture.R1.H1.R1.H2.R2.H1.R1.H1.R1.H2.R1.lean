import OMAReductions.R_GracefulLabeling_graceful_tree_conjecture_R1_H1_R1_H2_R2_H1_R1_H1_R1

-- Reduction GracefulLabeling.graceful_tree_conjecture.R1.H1.R1.H2.R2.H1.R1.H1.R1.H2.R1 of step GracefulLabeling.graceful_tree_conjecture.R1.H1.R1.H2.R2.H1.R1.H1.R1.H2
-- Credit: @LiamQuatrevaux

namespace OMA.R_GracefulLabeling_graceful_tree_conjecture_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1

/-- Radius at most two in the non-caterpillar boundary obstruction. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj] (K : ℕ),
    T.IsTree → (∃ c : V, ∀ v : V, T.dist c v ≤ 2) → ¬ (∀ v a b c a' b' c' : V, T.Adj v a → T.Adj v b → T.Adj v c →
      T.Adj a a' → T.Adj b b' → T.Adj c c' → a' ≠ v → b' ≠ v → c' ≠ v →
      a = b ∨ a = c ∨ b = c) → 5 ≤ T.edgeFinset.card → (∀ c : V, ∃ v : V, v ≠ c ∧ ¬ T.Adj c v) →
    T.edgeFinset.card + 2 ≤ K → K ≤ T.edgeFinset.card + (T.edgeFinset.card - 1) / 2 →
    let valid := fun f : V → ℕ => Function.Injective f ∧ (∀ v, f v ≤ K) ∧
      ∀ d ∈ Finset.Icc 1 T.edgeFinset.card, ∃ a b, T.Adj a b ∧ Nat.dist (f a) (f b) = d
    (∃ f, valid f ∧ ∃ u p, f u = 0 ∧ T.Adj u p ∧ ∀ y, T.Adj u y → y = p) →
    (∀ f, valid f → ∀ u p, f u = 0 → T.Adj u p → (∀ y, T.Adj u y → y = p) → K < 2 * f p) →
    ∃ g : V → ℕ, Function.Injective g ∧ (∀ v, g v ≤ K - 1) ∧
      ∀ d ∈ Finset.Icc 1 T.edgeFinset.card, ∃ a b, T.Adj a b ∧ Nat.dist (g a) (g b) = d

/-- Radius at least three in the non-caterpillar boundary obstruction. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj] (K : ℕ),
    T.IsTree → (¬ ∃ c : V, ∀ v : V, T.dist c v ≤ 2) → ¬ (∀ v a b c a' b' c' : V, T.Adj v a → T.Adj v b → T.Adj v c →
      T.Adj a a' → T.Adj b b' → T.Adj c c' → a' ≠ v → b' ≠ v → c' ≠ v →
      a = b ∨ a = c ∨ b = c) → 5 ≤ T.edgeFinset.card → (∀ c : V, ∃ v : V, v ≠ c ∧ ¬ T.Adj c v) →
    T.edgeFinset.card + 2 ≤ K → K ≤ T.edgeFinset.card + (T.edgeFinset.card - 1) / 2 →
    let valid := fun f : V → ℕ => Function.Injective f ∧ (∀ v, f v ≤ K) ∧
      ∀ d ∈ Finset.Icc 1 T.edgeFinset.card, ∃ a b, T.Adj a b ∧ Nat.dist (f a) (f b) = d
    (∃ f, valid f ∧ ∃ u p, f u = 0 ∧ T.Adj u p ∧ ∀ y, T.Adj u y → y = p) →
    (∀ f, valid f → ∀ u p, f u = 0 → T.Adj u p → (∀ y, T.Adj u y → y = p) → K < 2 * f p) →
    ∃ g : V → ℕ, Function.Injective g ∧ (∀ v, g v ≤ K - 1) ∧
      ∀ d ∈ Finset.Icc 1 T.edgeFinset.card, ∃ a b, T.Adj a b ∧ Nat.dist (g a) (g b) = d

theorem main : H1 → H2 → OMA.R_GracefulLabeling_graceful_tree_conjecture_R1_H1_R1_H2_R2_H1_R1_H1_R1.H2 := by
  intro h1 h2 V _ _ T _ K tree ncat m5 ns hK1 hK2
  by_cases hr : ∃ c : V, ∀ v : V, T.dist c v ≤ 2
  · exact h1 (V := V) T K tree hr ncat m5 ns hK1 hK2
  · exact h2 (V := V) T K tree hr ncat m5 ns hK1 hK2

end OMA.R_GracefulLabeling_graceful_tree_conjecture_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1
