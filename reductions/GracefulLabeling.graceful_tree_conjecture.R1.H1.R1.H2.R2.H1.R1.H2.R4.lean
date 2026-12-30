import OMAReductions.R_GracefulLabeling_graceful_tree_conjecture_R1_H1_R1_H2_R2_H1_R1

-- Reduction GracefulLabeling.graceful_tree_conjecture.R1.H1.R1.H2.R2.H1.R1.H2.R4 of step GracefulLabeling.graceful_tree_conjecture.R1.H1.R1.H2.R2.H1.R1.H2
-- Credit: @LiamQuatrevaux

namespace OMA.R_GracefulLabeling_graceful_tree_conjecture_R1_H1_R1_H2_R2_H1_R1_H2_R4

open Finset SimpleGraph

/-- The even-b spider family in the interior obstruction. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj] (K : ℕ),
    T.IsTree → (∃ (a b c : ℕ) (φ : V → ℕ), (Even b ∧ 0 < b) ∧ Function.Injective φ ∧
      (∀ v, φ v ≤ a + 2 * b + 3 * c) ∧ (∀ p ≤ a + 2 * b + 3 * c, ∃ v, φ v = p) ∧
      let E := fun x y : ℕ => (x = 0 ∧ 1 ≤ y ∧ y ≤ a + b + c) ∨
        (a < x ∧ x ≤ a + b + c ∧ y = x + b + c) ∨
        (a + 2 * b + c < x ∧ x ≤ a + 2 * b + 2 * c ∧ y = x + c)
      ∀ u v, T.Adj u v ↔ E (φ u) (φ v) ∨ E (φ v) (φ u)) → 5 ≤ T.edgeFinset.card → (∀ c : V, ∃ v : V, v ≠ c ∧ ¬ T.Adj c v) →
    T.edgeFinset.card + 2 ≤ K → K ≤ T.edgeFinset.card + (T.edgeFinset.card - 1) / 2 →
    ∀ f : V → ℕ, Function.Injective f → (∀ v, f v ≤ K) →
    (∀ d ∈ Finset.Icc 1 T.edgeFinset.card, ∃ a b, T.Adj a b ∧ Nat.dist (f a) (f b) = d) →
    ∀ u p, f u = 0 → T.Adj u p → (∀ y, T.Adj u y → y = p) → 2 * f p ≤ K →
    ∀ S : Finset V, u ∈ S → 2 ≤ S.card →
    (∀ x ∈ S, ∀ q, T.Adj x q → (∀ y, T.Adj x y → y = q) →
      ∀ n ∈ Icc 1 K, f x + n = 2 * f q → ∃ y ∈ S, f y = n) →
    ∃ g : V → ℕ, Function.Injective g ∧ (∀ v, g v ≤ K - 1) ∧
      ∀ d ∈ Finset.Icc 1 T.edgeFinset.card, ∃ a b, T.Adj a b ∧ Nat.dist (g a) (g b) = d

/-- The remainder excluding that family. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj] (K : ℕ),
    T.IsTree → ¬ ((∃ (a b c : ℕ) (φ : V → ℕ), (Even b ∧ 0 < b) ∧ Function.Injective φ ∧
      (∀ v, φ v ≤ a + 2 * b + 3 * c) ∧ (∀ p ≤ a + 2 * b + 3 * c, ∃ v, φ v = p) ∧
      let E := fun x y : ℕ => (x = 0 ∧ 1 ≤ y ∧ y ≤ a + b + c) ∨
        (a < x ∧ x ≤ a + b + c ∧ y = x + b + c) ∨
        (a + 2 * b + c < x ∧ x ≤ a + 2 * b + 2 * c ∧ y = x + c)
      ∀ u v, T.Adj u v ↔ E (φ u) (φ v) ∨ E (φ v) (φ u))) → 5 ≤ T.edgeFinset.card → (∀ c : V, ∃ v : V, v ≠ c ∧ ¬ T.Adj c v) →
    T.edgeFinset.card + 2 ≤ K → K ≤ T.edgeFinset.card + (T.edgeFinset.card - 1) / 2 →
    ∀ f : V → ℕ, Function.Injective f → (∀ v, f v ≤ K) →
    (∀ d ∈ Finset.Icc 1 T.edgeFinset.card, ∃ a b, T.Adj a b ∧ Nat.dist (f a) (f b) = d) →
    ∀ u p, f u = 0 → T.Adj u p → (∀ y, T.Adj u y → y = p) → 2 * f p ≤ K →
    ∀ S : Finset V, u ∈ S → 2 ≤ S.card →
    (∀ x ∈ S, ∀ q, T.Adj x q → (∀ y, T.Adj x y → y = q) →
      ∀ n ∈ Icc 1 K, f x + n = 2 * f q → ∃ y ∈ S, f y = n) →
    ∃ g : V → ℕ, Function.Injective g ∧ (∀ v, g v ≤ K - 1) ∧
      ∀ d ∈ Finset.Icc 1 T.edgeFinset.card, ∃ a b, T.Adj a b ∧ Nat.dist (g a) (g b) = d

theorem main : H1 → H2 → OMA.R_GracefulLabeling_graceful_tree_conjecture_R1_H1_R1_H2_R2_H1_R1.H2 := by
  intro h1 h2 V _ _ T _ K tree m5 ns hK1 hK2 f fi fb fc u p hu hp only low S mem card closed
  by_cases hsp : ∃ (a b c : ℕ) (φ : V → ℕ), (Even b ∧ 0 < b) ∧ Function.Injective φ ∧
      (∀ v, φ v ≤ a + 2 * b + 3 * c) ∧ (∀ p ≤ a + 2 * b + 3 * c, ∃ v, φ v = p) ∧
      let E := fun x y : ℕ => (x = 0 ∧ 1 ≤ y ∧ y ≤ a + b + c) ∨
        (a < x ∧ x ≤ a + b + c ∧ y = x + b + c) ∨
        (a + 2 * b + c < x ∧ x ≤ a + 2 * b + 2 * c ∧ y = x + c)
      ∀ u v, T.Adj u v ↔ E (φ u) (φ v) ∨ E (φ v) (φ u)
  · exact h1 (V := V) T K tree hsp m5 ns hK1 hK2 f fi fb fc u p hu hp only low S mem card closed
  · exact h2 (V := V) T K tree hsp m5 ns hK1 hK2 f fi fb fc u p hu hp only low S mem card closed

end OMA.R_GracefulLabeling_graceful_tree_conjecture_R1_H1_R1_H2_R2_H1_R1_H2_R4
