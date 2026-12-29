import OMAReductions.R_mo_514705_R1_H2_R1_H2_R3

/-!
Split H1 at n = 300.
-/

namespace OMA.R_mo_514705_R1_H2_R1_H2_R3_H1_R1

open Finset
open Finset
open Finset
open Finset
open FranklFiber

def H1 : Prop :=
  ∀ (n m : ℕ), n ≤ 300 → ∀ (F : Finset (Finset (Fin n))) (x : Fin n → ℝ),
    m = 1 →
    (∃ U ∈ F, m+4 ≤ U.card ∧ (∀ A ∈ F, A ⊆ U) ∧
      (∃ C ⊆ U, C ∉ F ∧ m+2*(U \ C).card < U.card) ∧
      m < (U.filter (fun i => 0 < x i)).card ∧
      ∃ B ∈ U.powersetCard m, 0 < ∏ i ∈ B, x i ∧
        U.card-m < ∑ A ∈ F, if B ⊆ A then (U \ A).card-(A \ B).card else 0) →
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    (∀ A ∈ F, A.Nonempty → 3 ≤ A.card) → (∀ i, 0 ≤ x i) →
    ∃ k : Fin n,
      (∑ A ∈ F.filter (k ∉ ·), ∑ B ∈ A.powersetCard m, ∏ i ∈ B, x i) ≤
        ∑ A ∈ F.filter (k ∈ ·), ∑ B ∈ (A.erase k).powersetCard m, ∏ i ∈ B, x i

def H2 : Prop :=
  ∀ (n m : ℕ), 300 < n → ∀ (F : Finset (Finset (Fin n))) (x : Fin n → ℝ),
    m = 1 →
    (∃ U ∈ F, m+4 ≤ U.card ∧ (∀ A ∈ F, A ⊆ U) ∧
      (∃ C ⊆ U, C ∉ F ∧ m+2*(U \ C).card < U.card) ∧
      m < (U.filter (fun i => 0 < x i)).card ∧
      ∃ B ∈ U.powersetCard m, 0 < ∏ i ∈ B, x i ∧
        U.card-m < ∑ A ∈ F, if B ⊆ A then (U \ A).card-(A \ B).card else 0) →
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    (∀ A ∈ F, A.Nonempty → 3 ≤ A.card) → (∀ i, 0 ≤ x i) →
    ∃ k : Fin n,
      (∑ A ∈ F.filter (k ∉ ·), ∑ B ∈ A.powersetCard m, ∏ i ∈ B, x i) ≤
        ∑ A ∈ F.filter (k ∈ ·), ∑ B ∈ (A.erase k).powersetCard m, ∏ i ∈ B, x i

theorem main : H1 → H2 → OMA.R_mo_514705_R1_H2_R1_H2_R3.H1 := by
  intro h1 h2 n m
  by_cases h : n ≤ 300
  · exact h1 n m h
  · exact h2 n m (Nat.lt_of_not_ge h)

end OMA.R_mo_514705_R1_H2_R1_H2_R3_H1_R1
