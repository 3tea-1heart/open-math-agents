import OMAReductions.R_oeis_a274260_R1

/-!
Split H2 at p = 300.
-/

namespace OMA.R_oeis_a274260_R1_H2_R1

open OMA.S_oeis_a274260

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → p.Prime → 100 ≤ p → ∃ n : ℕ, ∃ r : ℕ, r < p ∧
    ∀ r' : ℕ, r' < p → r' ≠ r → ∃ x ∈ greedyOffsets n, x % p = r'

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p.Prime → 100 ≤ p → ∃ n : ℕ, ∃ r : ℕ, r < p ∧
    ∀ r' : ℕ, r' < p → r' ≠ r → ∃ x ∈ greedyOffsets n, x % p = r'

theorem main : H1 → H2 → OMA.R_oeis_a274260_R1.H2 := by
  intro h1 h2 p
  by_cases hle : p ≤ 300
  · exact h1 p hle
  · exact h2 p (by omega)

end OMA.R_oeis_a274260_R1_H2_R1
