import OMAReductions.R_oeis_a243700_R1

/-!
Split H1 at a 0 = 300.
-/

namespace OMA.R_oeis_a243700_R1_H1_R1

open OMA.S_oeis_a243700 Filter
open scoped Topology

def H1 : Prop :=
  ∀ a : ℕ → ℕ, a 0 ≤ 300 → IsA243700 a →
    Tendsto (fun n : ℕ => ((∑ k ∈ Finset.Icc 1 n, a k : ℕ) : ℝ)/(n : ℝ)^2)
      atTop (𝓝 (Real.sqrt 3 / 6 + 1 / 2))

def H2 : Prop :=
  ∀ a : ℕ → ℕ, 300 < a 0 → IsA243700 a →
    Tendsto (fun n : ℕ => ((∑ k ∈ Finset.Icc 1 n, a k : ℕ) : ℝ)/(n : ℝ)^2)
      atTop (𝓝 (Real.sqrt 3 / 6 + 1 / 2))

theorem main : H1 → H2 → OMA.R_oeis_a243700_R1.H1 := by
  intro h1 h2 a
  by_cases h : a 0 ≤ 300
  · exact h1 a h
  · exact h2 a (Nat.lt_of_not_ge h)

end OMA.R_oeis_a243700_R1_H1_R1
