import OMAReductions.R_Erdos25_erdos_25_R1_H2_R1

/-!
Split H2 by d 1 ≤ 1 vs 1 < d 1.
-/

namespace OMA.R_Erdos25_erdos_25_R1_H2_R1_H2_R1

open Finset
open scoped BigOperators Classical

def H1 : Prop :=
  ∀ (d r : ℕ → ℕ), d 1 ≤ 1 → (∀ i, 0 < d i) → StrictMono d → (∀ i, r i < d i) →
    ¬ Summable (fun i => (d i : ℝ)⁻¹) →
    CauchySeq (fun n : ℕ =>
      (∑ k ∈ (Iic n).filter (fun k => ∀ i, k < d i ∨ k % d i ≠ r i), (k : ℝ)⁻¹) / Real.log n)

def H2 : Prop :=
  ∀ (d r : ℕ → ℕ), 1 < d 1 → (∀ i, 0 < d i) → StrictMono d → (∀ i, r i < d i) →
    ¬ Summable (fun i => (d i : ℝ)⁻¹) →
    CauchySeq (fun n : ℕ =>
      (∑ k ∈ (Iic n).filter (fun k => ∀ i, k < d i ∨ k % d i ≠ r i), (k : ℝ)⁻¹) / Real.log n)

theorem main : H1 → H2 → OMA.R_Erdos25_erdos_25_R1_H2_R1.H2 := by
  intro h1 h2 d r
  by_cases h : d 1 ≤ 1
  · exact h1 d r h
  · exact h2 d r (Nat.lt_of_not_ge h)

end OMA.R_Erdos25_erdos_25_R1_H2_R1_H2_R1
