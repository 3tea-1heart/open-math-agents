import OMAReductions.R_Erdos263_erdos_263_parts_i_R4_H1_R1

/-!
Split H2 at b 0 = 300.
-/

namespace OMA.R_Erdos263_erdos_263_parts_i_R4_H1_R1_H2_R1

open Filter Topology OMA.R_Erdos263_erdos_263_parts_i_R2
open Filter Topology

def H1 : Prop :=
  ∀ b : ℕ → ℕ, b 0 ≤ 300 → (∀ i, 0 < b i) →
    (∀ C : ℝ, 0 < C → ∃ N : ℕ, ∀ n ≥ N,
      C * ((2 ^ 2 ^ n : ℕ) : ℝ) < (((Finset.range n).lcm b : ℕ) : ℝ)) →
    Tendsto (fun n : ℕ => ((2 ^ 2 ^ n : ℕ) : ℝ) / b n) atTop (𝓝 1) →
    Irrational (∑' n : ℕ, (1 : ℝ) / b n)

def H2 : Prop :=
  ∀ b : ℕ → ℕ, 300 < b 0 → (∀ i, 0 < b i) →
    (∀ C : ℝ, 0 < C → ∃ N : ℕ, ∀ n ≥ N,
      C * ((2 ^ 2 ^ n : ℕ) : ℝ) < (((Finset.range n).lcm b : ℕ) : ℝ)) →
    Tendsto (fun n : ℕ => ((2 ^ 2 ^ n : ℕ) : ℝ) / b n) atTop (𝓝 1) →
    Irrational (∑' n : ℕ, (1 : ℝ) / b n)

theorem main : H1 → H2 → OMA.R_Erdos263_erdos_263_parts_i_R4_H1_R1.H2 := by
  intro h1 h2 b
  by_cases h : b 0 ≤ 300
  · exact h1 b h
  · exact h2 b (Nat.lt_of_not_ge h)

end OMA.R_Erdos263_erdos_263_parts_i_R4_H1_R1_H2_R1
