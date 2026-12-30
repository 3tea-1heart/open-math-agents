import OMAReductions.R_opg_seymours_self_minor_conjecture_R3_H3_R3_H1_R1

/-!
Split H2 by Nat.card A ≤ 10 vs 10 < Nat.card A.
-/

namespace OMA.R_opg_seymours_self_minor_conjecture_R3_H3_R3_H1_R1_H2_R1

open Set SimpleGraph

def H1 : Prop :=
  ∀ (V A : Type) [Finite A] (G : SimpleGraph V) (s : ℕ → Set V) (c : ℕ → V → A), Nat.card A ≤ 10 → (∀ i, (s i).Finite) → (∀ i, (G.induce (s i)).Connected) →
    (∀ i r, r ∈ s i → ∃ p : ℕ → V, p 0 = r ∧ Set.InjOn p (Set.Iic i) ∧
      (∀ k ≤ i, p k ∈ s i) ∧ ∀ k < i, G.Adj (p k) (p (k+1))) →
    (∀ i, c i '' s i = c 0 '' s 0) →
    (∀ i, ∃ B : Fin i → Set V,
      (∀ a, (G.induce (B a)).Connected ∧ B a ⊆ s i) ∧
      (Pairwise fun a b => Disjoint (B a) (B b)) ∧
      (∀ a b, a ≠ b → ∃ x ∈ B a, ∃ y ∈ B b, G.Adj x y)) →
    (∃ k : ℕ, ∀ i, ¬ ∃ B : Fin k → Set V,
      (∀ a, (G.induce (B a)).Connected ∧ B a ⊆ s i) ∧
      (Pairwise fun a b => Disjoint (B a) (B b)) ∧
      (∀ a b, a ≠ b → ∃ x ∈ B a, ∃ y ∈ B b, G.Adj x y) ∧
      ∀ a, ∀ z ∈ c i '' s i, ∃ x ∈ B a, c i x = z) →
    ∃ i j, i < j ∧ ∃ M : V → Set V,
      (∀ x ∈ s i, (G.induce (M x)).Connected ∧ M x ⊆ s j) ∧
      (∀ x ∈ s i, ∀ y ∈ s i, x ≠ y → Disjoint (M x) (M y)) ∧
      (∀ x ∈ s i, ∀ y ∈ s i, G.Adj x y → ∃ z ∈ M x, ∃ w ∈ M y, G.Adj z w) ∧
      ∀ x ∈ s i, ∃ y ∈ M x, c i x = c j y

variable {V A : Type} {G : SimpleGraph V}

def H2 : Prop :=
  ∀ (V A : Type) [Finite A] (G : SimpleGraph V) (s : ℕ → Set V) (c : ℕ → V → A), 10 < Nat.card A → (∀ i, (s i).Finite) → (∀ i, (G.induce (s i)).Connected) →
    (∀ i r, r ∈ s i → ∃ p : ℕ → V, p 0 = r ∧ Set.InjOn p (Set.Iic i) ∧
      (∀ k ≤ i, p k ∈ s i) ∧ ∀ k < i, G.Adj (p k) (p (k+1))) →
    (∀ i, c i '' s i = c 0 '' s 0) →
    (∀ i, ∃ B : Fin i → Set V,
      (∀ a, (G.induce (B a)).Connected ∧ B a ⊆ s i) ∧
      (Pairwise fun a b => Disjoint (B a) (B b)) ∧
      (∀ a b, a ≠ b → ∃ x ∈ B a, ∃ y ∈ B b, G.Adj x y)) →
    (∃ k : ℕ, ∀ i, ¬ ∃ B : Fin k → Set V,
      (∀ a, (G.induce (B a)).Connected ∧ B a ⊆ s i) ∧
      (Pairwise fun a b => Disjoint (B a) (B b)) ∧
      (∀ a b, a ≠ b → ∃ x ∈ B a, ∃ y ∈ B b, G.Adj x y) ∧
      ∀ a, ∀ z ∈ c i '' s i, ∃ x ∈ B a, c i x = z) →
    ∃ i j, i < j ∧ ∃ M : V → Set V,
      (∀ x ∈ s i, (G.induce (M x)).Connected ∧ M x ⊆ s j) ∧
      (∀ x ∈ s i, ∀ y ∈ s i, x ≠ y → Disjoint (M x) (M y)) ∧
      (∀ x ∈ s i, ∀ y ∈ s i, G.Adj x y → ∃ z ∈ M x, ∃ w ∈ M y, G.Adj z w) ∧
      ∀ x ∈ s i, ∃ y ∈ M x, c i x = c j y

variable {V A : Type} {G : SimpleGraph V}

theorem main : H1 → H2 → OMA.R_opg_seymours_self_minor_conjecture_R3_H3_R3_H1_R1.H2 := by
  intro h1 h2 V A _ G s c
  by_cases h : Nat.card A ≤ 10
  · exact h1 V A G s c h
  · exact h2 V A G s c (Nat.lt_of_not_ge h)

end OMA.R_opg_seymours_self_minor_conjecture_R3_H3_R3_H1_R1_H2_R1
