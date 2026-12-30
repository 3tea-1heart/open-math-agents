import OMAReductions.R_Erdos243_erdos_243_R3

/-!
Split H1 at a 0 = 300.
-/

namespace OMA.R_Erdos243_erdos_243_R3_H1_R1

open Filter Finset
open scoped Topology

def H1 : Prop :=
  ∀ a : ℕ → ℕ, a 0 ≤ 300 → StrictMono a →
    Filter.Tendsto (fun n ↦ (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1) →
    Summable (fun n ↦ (1 : ℚ) / (a n : ℚ)) →
    ∀ᶠ n in Filter.atTop, a (n - 1) ^ 2 - a (n - 1) + 1 ≤ a n

def H2 : Prop :=
  ∀ a : ℕ → ℕ, 300 < a 0 → StrictMono a →
    Filter.Tendsto (fun n ↦ (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1) →
    Summable (fun n ↦ (1 : ℚ) / (a n : ℚ)) →
    ∀ᶠ n in Filter.atTop, a (n - 1) ^ 2 - a (n - 1) + 1 ≤ a n

theorem main : H1 → H2 → OMA.R_Erdos243_erdos_243_R3.H1 := by
  intro h1 h2 a
  by_cases h : a 0 ≤ 300
  · exact h1 a h
  · exact h2 a (Nat.lt_of_not_ge h)

end OMA.R_Erdos243_erdos_243_R3_H1_R1
