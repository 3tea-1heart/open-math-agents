import OMAReductions.R_Erdos770_erdos_770_parts_i_R1_H2_R1

/-!
Split H2 at p = 300.
-/

namespace OMA.R_Erdos770_erdos_770_parts_i_R1_H2_R1_H2_R1

open Filter
open scoped Classical Topology

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → p.Prime → 3 < p → ∃ a : ℝ, Tendsto
    (fun M : ℕ => (((Finset.range M).filter fun n => 1 ≤ n ∧
      (∀ q : ℕ, q.Prime → p < q → ∃ i : ℕ, 2 ≤ i ∧ i ≤ p ∧ i ^ n % q ≠ 1) ∧
      (p = 3 ∨ ∃ q : ℕ, q.Prime ∧ p ≤ q ∧ ∀ i : ℕ, 2 ≤ i → i ≤ p - 1 →
        i ^ n % q = 1)).card : ℝ) / M) atTop (𝓝 a)

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p.Prime → 3 < p → ∃ a : ℝ, Tendsto
    (fun M : ℕ => (((Finset.range M).filter fun n => 1 ≤ n ∧
      (∀ q : ℕ, q.Prime → p < q → ∃ i : ℕ, 2 ≤ i ∧ i ≤ p ∧ i ^ n % q ≠ 1) ∧
      (p = 3 ∨ ∃ q : ℕ, q.Prime ∧ p ≤ q ∧ ∀ i : ℕ, 2 ≤ i → i ≤ p - 1 →
        i ^ n % q = 1)).card : ℝ) / M) atTop (𝓝 a)

theorem main : H1 → H2 → OMA.R_Erdos770_erdos_770_parts_i_R1_H2_R1.H2 := by
  intro h1 h2 p
  by_cases hle : p ≤ 300
  · exact h1 p hle
  · exact h2 p (by omega)

end OMA.R_Erdos770_erdos_770_parts_i_R1_H2_R1_H2_R1
