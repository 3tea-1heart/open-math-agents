import OMAReductions.R_mo_242299_R3_H1_R1

/-!
Split H2 at Nat.card G = 100.
-/

namespace OMA.R_mo_242299_R3_H1_R1_H2_R1

open scoped BigOperators Pointwise
open Classical in
open Classical in
open Classical in
open Classical in
open scoped BigOperators
open Classical in
open Classical in
open Classical in
open Classical in
open Classical in
open Classical in
open Classical in
open Classical in
open Classical in
open Classical in
open Classical in
open Classical in
open Classical in
open Classical in
open scoped BigOperators
open Classical in
open Classical in
open Classical in

def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (H : Subgroup G), Nat.card G ≤ 100 → Group.IsSolvable G →
    (¬ H.Normal ∧
      (∀ p a : ℕ, p.Prime → H.index ≠ p ^ a) ∧
      (∀ P : Subgroup G, (∀ g : G, ∃ x ∈ P, ∃ h ∈ H, x * h = g) → P = ⊤)) →
    ¬ Squarefree H.index →
    2 < H.index.primeFactors.card →
    ∃ (Γ : Type) (_ : Group Γ), Nat.card Γ = H.index ∧
      Nat.card {K : Subgroup G // H ≤ K} ≤ Nat.card (Subgroup Γ)

def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (H : Subgroup G), 100 < Nat.card G → Group.IsSolvable G →
    (¬ H.Normal ∧
      (∀ p a : ℕ, p.Prime → H.index ≠ p ^ a) ∧
      (∀ P : Subgroup G, (∀ g : G, ∃ x ∈ P, ∃ h ∈ H, x * h = g) → P = ⊤)) →
    ¬ Squarefree H.index →
    2 < H.index.primeFactors.card →
    ∃ (Γ : Type) (_ : Group Γ), Nat.card Γ = H.index ∧
      Nat.card {K : Subgroup G // H ≤ K} ≤ Nat.card (Subgroup Γ)

theorem main : H1 → H2 → OMA.R_mo_242299_R3_H1_R1.H2 := by
  intro h1 h2 G _ _ H
  by_cases h : Nat.card G ≤ 100
  · exact h1 G H h
  · exact h2 G H (Nat.lt_of_not_ge h)

end OMA.R_mo_242299_R3_H1_R1_H2_R1
