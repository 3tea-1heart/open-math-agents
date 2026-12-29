import OMAReductions.R_Erdos568_erdos_568_R3

/-!
Split H2 at Fintype.card V = 10.
-/

namespace OMA.R_Erdos568_erdos_568_R3_H2_R1

open Finset SimpleGraph
open scoped Classical

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), Fintype.card V ≤ 10 → (∃ c > (0 : ℝ), ∀ n : ℕ,
      (graphRamsey G (completeGraph (Fin n)) : ℝ) ≤ c * (n : ℝ) ^ 2) →
    ∀ b ℓ : ℕ, ∃ a ≥ ℓ, ∀ L : ℕ, ∃ t ≥ L, ∀ (p : ℕ) (U W : Type) [Fintype U] [Fintype W]
      (J : SimpleGraph U) (R : SimpleGraph W) [DecidableRel J.Adj] [DecidableRel R.Adj]
      (X A : Finset U),
      t * p ≤ Fintype.card W → ¬ G.IsContained R → (∀ w, R.degree w ≤ b * p) →
      A ⊆ X → a ≤ A.card → (X.card+1) * A.card ≤ p →
      X.card + (∑ x ∈ X, (X.filter (J.Adj x)).card) < p →
      (∀ y ∈ X, A.card ≤ (X.filter (J.Adj y)).card + 1) →
      (∃ S ⊆ X, S.Nonempty ∧ ∀ y ∈ S, a * p < (X.card+1) * (S.filter (J.Adj y)).card) →
      (∀ S ⊆ X, ∀ Z : Finset W,
        t * (S.card + ∑ y ∈ S, (S.filter (J.Adj y)).card) ≤ Z.card →
        (J.induce (S : Set U)).IsContained (R.induce (Z : Set W))ᶜ) →
      ∃ f : U → W, Set.InjOn f (X : Set U) ∧
        (∀ y ∈ X, ∀ z ∈ X, J.Adj y z → Rᶜ.Adj (f y) (f z)) ∧
        X.card < (univ.filter fun w => ∀ y ∈ A, Rᶜ.Adj w (f y)).card

variable {V U W : Type} [Fintype V] [Fintype U] [Fintype W]

omit [Fintype U] in

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), 10 < Fintype.card V → (∃ c > (0 : ℝ), ∀ n : ℕ,
      (graphRamsey G (completeGraph (Fin n)) : ℝ) ≤ c * (n : ℝ) ^ 2) →
    ∀ b ℓ : ℕ, ∃ a ≥ ℓ, ∀ L : ℕ, ∃ t ≥ L, ∀ (p : ℕ) (U W : Type) [Fintype U] [Fintype W]
      (J : SimpleGraph U) (R : SimpleGraph W) [DecidableRel J.Adj] [DecidableRel R.Adj]
      (X A : Finset U),
      t * p ≤ Fintype.card W → ¬ G.IsContained R → (∀ w, R.degree w ≤ b * p) →
      A ⊆ X → a ≤ A.card → (X.card+1) * A.card ≤ p →
      X.card + (∑ x ∈ X, (X.filter (J.Adj x)).card) < p →
      (∀ y ∈ X, A.card ≤ (X.filter (J.Adj y)).card + 1) →
      (∃ S ⊆ X, S.Nonempty ∧ ∀ y ∈ S, a * p < (X.card+1) * (S.filter (J.Adj y)).card) →
      (∀ S ⊆ X, ∀ Z : Finset W,
        t * (S.card + ∑ y ∈ S, (S.filter (J.Adj y)).card) ≤ Z.card →
        (J.induce (S : Set U)).IsContained (R.induce (Z : Set W))ᶜ) →
      ∃ f : U → W, Set.InjOn f (X : Set U) ∧
        (∀ y ∈ X, ∀ z ∈ X, J.Adj y z → Rᶜ.Adj (f y) (f z)) ∧
        X.card < (univ.filter fun w => ∀ y ∈ A, Rᶜ.Adj w (f y)).card

variable {V U W : Type} [Fintype V] [Fintype U] [Fintype W]

omit [Fintype U] in

theorem main : H1 → H2 → OMA.R_Erdos568_erdos_568_R3.H2 := by
  intro h1 h2 V _ G
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V G h
  · exact h2 V G (Nat.lt_of_not_ge h)

end OMA.R_Erdos568_erdos_568_R3_H2_R1
