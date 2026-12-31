import OMAReductions.R_oeis_a400000_R1_H2_R1

/-!
Split H1 at a 0 = 300.
-/

namespace OMA.R_oeis_a400000_R1_H2_R1_H1_R1

open Filter Classical

def H1 : Prop :=
  ∀ a : ℕ → ℕ, a 0 ≤ 300 → OMA.S_oeis_a400000.IsCityBuildingSeq a →
    ∀ᶠ n : ℕ in Filter.atTop, (∑ k ∈ Finset.range n, a k : ℕ) ≤ 4 * n

def H2 : Prop :=
  ∀ a : ℕ → ℕ, 300 < a 0 → OMA.S_oeis_a400000.IsCityBuildingSeq a →
    ∀ᶠ n : ℕ in Filter.atTop, (∑ k ∈ Finset.range n, a k : ℕ) ≤ 4 * n

theorem main : H1 → H2 → OMA.R_oeis_a400000_R1_H2_R1.H1 := by
  intro h1 h2 a
  by_cases h : a 0 ≤ 300
  · exact h1 a h
  · exact h2 a (Nat.lt_of_not_ge h)

end OMA.R_oeis_a400000_R1_H2_R1_H1_R1
