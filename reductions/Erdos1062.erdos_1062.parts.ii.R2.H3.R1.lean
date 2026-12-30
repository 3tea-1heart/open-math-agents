import OMAReductions.R_Erdos1062_erdos_1062_parts_ii_R2

/-!
Split H3 by c 0 ≤ 1 vs 1 < c 0.
-/

namespace OMA.R_Erdos1062_erdos_1062_parts_ii_R2_H3_R1

open Erdos1062 Filter
open scoped Classical Topology

def H1 : Prop :=
  ∀ (c : ℕ → ℝ), c 0 ≤ 1 → (∀ m : ℕ, Tendsto (fun n : ℕ =>
      (Nat.findGreatest (fun k =>
        ∃ A ⊆ Set.Ioc (n / (m + 4)) n, ForkFree A ∧ A.ncard = k) n : ℝ) / n)
      atTop (𝓝 (c m))) → Irrational (⨆ m, c m)

def H2 : Prop :=
  ∀ (c : ℕ → ℝ), 1 < c 0 → (∀ m : ℕ, Tendsto (fun n : ℕ =>
      (Nat.findGreatest (fun k =>
        ∃ A ⊆ Set.Ioc (n / (m + 4)) n, ForkFree A ∧ A.ncard = k) n : ℝ) / n)
      atTop (𝓝 (c m))) → Irrational (⨆ m, c m)

theorem main : H1 → H2 → OMA.R_Erdos1062_erdos_1062_parts_ii_R2.H3 := by
  intro h1 h2 c
  by_cases h : c 0 ≤ 1
  · exact h1 c h
  · exact h2 c (lt_of_not_ge h)

end OMA.R_Erdos1062_erdos_1062_parts_ii_R2_H3_R1
