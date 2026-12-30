import OMAReductions.R_oeis_a243700_R2

/-!
Split H1 by a 1 ≤ 1 vs 1 < a 1.
-/

namespace OMA.R_oeis_a243700_R2_H1_R1

open OMA.S_oeis_a243700
open Filter
open OMA.S_oeis_a243700 Filter Finset
open scoped Topology
open Filter
open OMA.S_oeis_a243700
open Filter Finset
open scoped Topology
open OMA.S_oeis_a243700 Filter
open scoped Topology
open Finset

def H1 : Prop :=
  ∀ (a : ℕ → ℕ), a 1 ≤ 1 → IsA243700 a →
      Tendsto (fun n : ℕ => ((∑ k ∈ Finset.Icc 1 n, a k : ℕ) : ℝ)/(n : ℝ)^2)
        atTop (𝓝 (Real.sqrt 3 / 6 + 1 / 2))

def H2 : Prop :=
  ∀ (a : ℕ → ℕ), 1 < a 1 → IsA243700 a →
      Tendsto (fun n : ℕ => ((∑ k ∈ Finset.Icc 1 n, a k : ℕ) : ℝ)/(n : ℝ)^2)
        atTop (𝓝 (Real.sqrt 3 / 6 + 1 / 2))

theorem main : H1 → H2 → OMA.R_oeis_a243700_R2.H1 := by
  intro h1 h2 a
  by_cases h : a 1 ≤ 1
  · exact h1 a h
  · exact h2 a (Nat.lt_of_not_ge h)

end OMA.R_oeis_a243700_R2_H1_R1
