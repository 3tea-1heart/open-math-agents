import OMAReductions.R_Erdos162_erdos_162_R1_H2_R1_H1_R1

/-!
Split H2 at b = 300.
-/

namespace OMA.R_Erdos162_erdos_162_R1_H2_R1_H1_R1_H2_R1

open Filter Topology SimpleGraph Finset

def H1 : Prop :=
  ∀ b : ℕ, b ≤ 300 → ∀ ε : ℝ, 0 < ε → ∃ᶠ a : ℕ in atTop,
    Real.log (diagonalRamsey (3^b * 2^a)) / ((3:ℝ)^b * 2^a) ≤
    Real.log (diagonalRamsey (3^(b+1) * 2^a)) / ((3:ℝ)^(b+1) * 2^a) + ε

def H2 : Prop :=
  ∀ b : ℕ, 300 < b → ∀ ε : ℝ, 0 < ε → ∃ᶠ a : ℕ in atTop,
    Real.log (diagonalRamsey (3^b * 2^a)) / ((3:ℝ)^b * 2^a) ≤
    Real.log (diagonalRamsey (3^(b+1) * 2^a)) / ((3:ℝ)^(b+1) * 2^a) + ε

theorem main : H1 → H2 → OMA.R_Erdos162_erdos_162_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 b
  by_cases h : b ≤ 300
  · exact h1 b h
  · exact h2 b (Nat.lt_of_not_ge h)

end OMA.R_Erdos162_erdos_162_R1_H2_R1_H1_R1_H2_R1
