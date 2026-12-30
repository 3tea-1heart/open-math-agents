import OMAReductions.R_mo_332985_R1

/-!
Split H2 at d = 300.
-/

namespace OMA.R_mo_332985_R1_H2_R1

open OMA.S_mo_332985

def H1 : Prop :=
  ∀ d : ℕ, d ≤ 300 → ∃ s r : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (F : Finset (Finset V)),
    HasPolychromatic 2 3 F → (∀ f ∈ F, r ≤ f.card) →
    Minimal (fun G : Finset (Finset V) =>
      ¬ ∃ c : V → Fin 3, ∀ f ∈ G, ∀ i, ∃ v ∈ f, c v = i) F →
    (∀ M ⊆ F, (∀ a ∈ M, ∀ b ∈ M, a ≠ b → Disjoint a b) → M.card ≤ d) →
    ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).card ≤ s

variable {V : Type} [DecidableEq V]

def H2 : Prop :=
  ∀ d : ℕ, 300 < d → ∃ s r : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (F : Finset (Finset V)),
    HasPolychromatic 2 3 F → (∀ f ∈ F, r ≤ f.card) →
    Minimal (fun G : Finset (Finset V) =>
      ¬ ∃ c : V → Fin 3, ∀ f ∈ G, ∀ i, ∃ v ∈ f, c v = i) F →
    (∀ M ⊆ F, (∀ a ∈ M, ∀ b ∈ M, a ≠ b → Disjoint a b) → M.card ≤ d) →
    ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).card ≤ s

variable {V : Type} [DecidableEq V]

theorem main : H1 → H2 → OMA.R_mo_332985_R1.H2 := by
  intro h1 h2 d
  by_cases h : d ≤ 300
  · exact h1 d h
  · exact h2 d (Nat.lt_of_not_ge h)

end OMA.R_mo_332985_R1_H2_R1
