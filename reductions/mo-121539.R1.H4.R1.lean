import OMAReductions.R_mo_121539_R1

/-!
Split H4 by Nat.card V ≤ 10 vs 10 < Nat.card V.
-/

namespace OMA.R_mo_121539_R1_H4_R1

open OMA.S_mo_121539
open SemidirectProduct

def H1 : Prop :=
  ∀ (V : Type) [Finite V] (Γ : SimpleGraph V) (m : Sym2 V → ℕ) (n : V → ℕ), Nat.card V ≤ 10 → (∀ e ∈ Γ.edgeSet, 2 ≤ m e) → (∀ x, 2 ≤ n x) → (∃ x, Odd (n x)) →
      Group.ResiduallyFinite (VonDyckGroup Γ m n)

def H2 : Prop :=
  ∀ (V : Type) [Finite V] (Γ : SimpleGraph V) (m : Sym2 V → ℕ) (n : V → ℕ), 10 < Nat.card V → (∀ e ∈ Γ.edgeSet, 2 ≤ m e) → (∀ x, 2 ≤ n x) → (∃ x, Odd (n x)) →
      Group.ResiduallyFinite (VonDyckGroup Γ m n)

theorem main : H1 → H2 → OMA.R_mo_121539_R1.H4 := by
  intro h1 h2 V _ Γ m n
  by_cases h : Nat.card V ≤ 10
  · exact h1 V Γ m n h
  · exact h2 V Γ m n (Nat.lt_of_not_ge h)

end OMA.R_mo_121539_R1_H4_R1
