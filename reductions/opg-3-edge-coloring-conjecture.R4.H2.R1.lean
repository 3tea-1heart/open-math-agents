import OMAReductions.R_opg_3_edge_coloring_conjecture_R4

/-!
Split H2 by Fintype.card V ≤ 10 vs 10 < Fintype.card V.
-/

namespace OMA.R_opg_3_edge_coloring_conjecture_R4_H2_R1

open OMA.S_opg_3_edge_coloring_conjecture

def H1 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (src tgt : E → V), Fintype.card V ≤ 10 → (underlying src tgt).Connected → 4 ≤ Fintype.card V → Even (Fintype.card V) →
    (∀ e : E, src e ≠ tgt e) →
    (∀ e₁ e₂ : E, e₁ ≠ e₂ →
      ¬ ((src e₁ = src e₂ ∧ tgt e₁ = tgt e₂) ∨ (src e₁ = tgt e₂ ∧ tgt e₁ = src e₂))) →
    (∀ a b c : V, (underlying src tgt).Adj a b → (underlying src tgt).Adj b c →
      ¬ (underlying src tgt).Adj c a) →
    (¬ ∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ (underlying src tgt).Adj a b ∧
      (underlying src tgt).Adj b c ∧ (underlying src tgt).Adj c d ∧ (underlying src tgt).Adj d a) →
    (∀ v : V, (Finset.univ.filter fun e => src e = v).card +
      (Finset.univ.filter fun e => tgt e = v).card = 3) →
    (∃ f : E → ℤ, (∀ d, 0 < |f d| ∧ |f d| < 4) ∧ IsConservative src tgt f) →
    (∃ c : E → Fin 3, (∀ d₁ d₂ : E, d₁ ≠ d₂ →
      (src d₁ = src d₂ ∨ src d₁ = tgt d₂ ∨ tgt d₁ = src d₂ ∨ tgt d₁ = tgt d₂) → c d₁ ≠ c d₂)) →
    (∀ c : E → Fin 3, (∀ d₁ d₂ : E, d₁ ≠ d₂ →
      (src d₁ = src d₂ ∨ src d₁ = tgt d₂ ∨ tgt d₁ = src d₂ ∨ tgt d₁ = tgt d₂) → c d₁ ≠ c d₂) →
      ∀ e : E, ¬ (SimpleGraph.fromRel fun u₁ u₂ => ∃ d, c d ≠ (c e) ∧ src d = u₁ ∧ tgt d = u₂).Reachable (src e) (tgt e)) →
      ∃ e : E, ∃ f : E → ℤ, f e = 0 ∧ (∀ d, d ≠ e → 0 < |f d| ∧ |f d| < 4) ∧
        IsConservative src tgt f

def H2 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (src tgt : E → V), 10 < Fintype.card V → (underlying src tgt).Connected → 4 ≤ Fintype.card V → Even (Fintype.card V) →
    (∀ e : E, src e ≠ tgt e) →
    (∀ e₁ e₂ : E, e₁ ≠ e₂ →
      ¬ ((src e₁ = src e₂ ∧ tgt e₁ = tgt e₂) ∨ (src e₁ = tgt e₂ ∧ tgt e₁ = src e₂))) →
    (∀ a b c : V, (underlying src tgt).Adj a b → (underlying src tgt).Adj b c →
      ¬ (underlying src tgt).Adj c a) →
    (¬ ∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ (underlying src tgt).Adj a b ∧
      (underlying src tgt).Adj b c ∧ (underlying src tgt).Adj c d ∧ (underlying src tgt).Adj d a) →
    (∀ v : V, (Finset.univ.filter fun e => src e = v).card +
      (Finset.univ.filter fun e => tgt e = v).card = 3) →
    (∃ f : E → ℤ, (∀ d, 0 < |f d| ∧ |f d| < 4) ∧ IsConservative src tgt f) →
    (∃ c : E → Fin 3, (∀ d₁ d₂ : E, d₁ ≠ d₂ →
      (src d₁ = src d₂ ∨ src d₁ = tgt d₂ ∨ tgt d₁ = src d₂ ∨ tgt d₁ = tgt d₂) → c d₁ ≠ c d₂)) →
    (∀ c : E → Fin 3, (∀ d₁ d₂ : E, d₁ ≠ d₂ →
      (src d₁ = src d₂ ∨ src d₁ = tgt d₂ ∨ tgt d₁ = src d₂ ∨ tgt d₁ = tgt d₂) → c d₁ ≠ c d₂) →
      ∀ e : E, ¬ (SimpleGraph.fromRel fun u₁ u₂ => ∃ d, c d ≠ (c e) ∧ src d = u₁ ∧ tgt d = u₂).Reachable (src e) (tgt e)) →
      ∃ e : E, ∃ f : E → ℤ, f e = 0 ∧ (∀ d, d ≠ e → 0 < |f d| ∧ |f d| < 4) ∧
        IsConservative src tgt f

theorem main : H1 → H2 → OMA.R_opg_3_edge_coloring_conjecture_R4.H2 := by
  intro h1 h2 V E _ _ _ src tgt
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V E src tgt h
  · exact h2 V E src tgt (Nat.lt_of_not_ge h)

end OMA.R_opg_3_edge_coloring_conjecture_R4_H2_R1
