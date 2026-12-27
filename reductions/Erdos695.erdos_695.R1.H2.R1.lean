import OMAReductions.R_Erdos695_erdos_695_R1

/-!
Split H2 at q 0 = 300.
-/

namespace OMA.R_Erdos695_erdos_695_R1_H2_R1

open Filter Topology Finset

def H1 : Prop :=
  ∀ q : ℕ → ℕ, q 0 ≤ 300 → StrictMono q → (∀ i, (q i).Prime) → (∀ i, q (i + 1) % q i = 1) →
    ∀ m : ℕ, m ≠ 2 →
    Tendsto (fun N : ℕ =>
      ((((range N).filter (fun i => q (i + 1) = m * q i + 1)).card : ℕ) : ℝ) / N)
      atTop (𝓝 0)

def H2 : Prop :=
  ∀ q : ℕ → ℕ, 300 < q 0 → StrictMono q → (∀ i, (q i).Prime) → (∀ i, q (i + 1) % q i = 1) →
    ∀ m : ℕ, m ≠ 2 →
    Tendsto (fun N : ℕ =>
      ((((range N).filter (fun i => q (i + 1) = m * q i + 1)).card : ℕ) : ℝ) / N)
      atTop (𝓝 0)

theorem main : H1 → H2 → OMA.R_Erdos695_erdos_695_R1.H2 := by
  intro h1 h2 q
  by_cases h : q 0 ≤ 300
  · exact h1 q h
  · exact h2 q (Nat.lt_of_not_ge h)

end OMA.R_Erdos695_erdos_695_R1_H2_R1
