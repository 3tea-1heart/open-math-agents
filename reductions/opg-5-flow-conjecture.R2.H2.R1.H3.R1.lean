import OMAReductions.R_opg_5_flow_conjecture_R2_H2_R1

/-!
Split H3 by Fintype.card V ≤ 10 vs 10 < Fintype.card V.
-/

namespace OMA.R_opg_5_flow_conjecture_R2_H2_R1_H3_R1

open OMA.S_opg_5_flow_conjecture

def H1 : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] (tail head : E → V), Fintype.card V ≤ 10 → Bridgeless tail head →
    (∀ e : E, tail e ≠ head e) →
    (∀ e₁ e₂ : E, e₁ ≠ e₂ →
      ¬ ((tail e₂ = tail e₁ ∧ head e₂ = head e₁) ∨ (tail e₂ = head e₁ ∧ head e₂ = tail e₁))) →
    (∀ x : V, (Finset.univ.filter (fun e : E => tail e = x ∨ head e = x)).card = 3) →
    (∀ X : Finset V, X.Nonempty → (Finset.univ \ X).Nonempty →
      3 ≤ (Finset.univ.filter
        (fun e : E => (tail e ∈ X ∧ head e ∉ X) ∨ (tail e ∉ X ∧ head e ∈ X))).card) →
    (∀ (k : ℕ) (hk : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7),
      ¬ ∃ v : Fin k → V, Function.Injective v ∧ ∀ i : Fin k, ∃ e : E,
        (tail e = v i ∧ head e =
           v ⟨(i.val + 1) % k, Nat.mod_lt _ (by rcases hk with rfl | rfl | rfl | rfl | rfl <;> omega)⟩) ∨
        (tail e = v ⟨(i.val + 1) % k, Nat.mod_lt _ (by rcases hk with rfl | rfl | rfl | rfl | rfl <;> omega)⟩ ∧
           head e = v i)) →
    ¬ (∃ c : E → Fin 3, ∀ e₁ e₂ : E, e₁ ≠ e₂ →
      (tail e₁ = tail e₂ ∨ tail e₁ = head e₂ ∨ head e₁ = tail e₂ ∨ head e₁ = head e₂) →
      c e₁ ≠ c e₂) →
    ∃ f : E → ℤ, IsNowhereZeroFlow tail head 5 f

def H2 : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] (tail head : E → V), 10 < Fintype.card V → Bridgeless tail head →
    (∀ e : E, tail e ≠ head e) →
    (∀ e₁ e₂ : E, e₁ ≠ e₂ →
      ¬ ((tail e₂ = tail e₁ ∧ head e₂ = head e₁) ∨ (tail e₂ = head e₁ ∧ head e₂ = tail e₁))) →
    (∀ x : V, (Finset.univ.filter (fun e : E => tail e = x ∨ head e = x)).card = 3) →
    (∀ X : Finset V, X.Nonempty → (Finset.univ \ X).Nonempty →
      3 ≤ (Finset.univ.filter
        (fun e : E => (tail e ∈ X ∧ head e ∉ X) ∨ (tail e ∉ X ∧ head e ∈ X))).card) →
    (∀ (k : ℕ) (hk : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7),
      ¬ ∃ v : Fin k → V, Function.Injective v ∧ ∀ i : Fin k, ∃ e : E,
        (tail e = v i ∧ head e =
           v ⟨(i.val + 1) % k, Nat.mod_lt _ (by rcases hk with rfl | rfl | rfl | rfl | rfl <;> omega)⟩) ∨
        (tail e = v ⟨(i.val + 1) % k, Nat.mod_lt _ (by rcases hk with rfl | rfl | rfl | rfl | rfl <;> omega)⟩ ∧
           head e = v i)) →
    ¬ (∃ c : E → Fin 3, ∀ e₁ e₂ : E, e₁ ≠ e₂ →
      (tail e₁ = tail e₂ ∨ tail e₁ = head e₂ ∨ head e₁ = tail e₂ ∨ head e₁ = head e₂) →
      c e₁ ≠ c e₂) →
    ∃ f : E → ℤ, IsNowhereZeroFlow tail head 5 f

theorem main : H1 → H2 → OMA.R_opg_5_flow_conjecture_R2_H2_R1.H3 := by
  intro h1 h2 V E _ _ _ tail head
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V E tail head h
  · exact h2 V E tail head (Nat.lt_of_not_ge h)

end OMA.R_opg_5_flow_conjecture_R2_H2_R1_H3_R1
