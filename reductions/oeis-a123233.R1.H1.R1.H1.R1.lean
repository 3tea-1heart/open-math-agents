import OMAReductions.R_oeis_a123233_R1_H1_R1

/-!
Split H1 at ε = 0.
-/

namespace OMA.R_oeis_a123233_R1_H1_R1_H1_R1

open OMA.S_oeis_a123233

def H1 : Prop :=
  ∀ ε : ℝ, ε ≤ 0 → 0 < ε → ∃ C : ℝ, ∀ N : ℕ,
    -(C + ε * Real.log ((N : ℝ)+1)) ≤
    ∑ n ∈ Finset.range N,
      (((10 : ℝ)^n - (Nat.primeCounting (round (Rinv (10^n))).toNat : ℝ)) /
      Real.sqrt (((n : ℝ)+1)*10^n))

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → 0 < ε → ∃ C : ℝ, ∀ N : ℕ,
    -(C + ε * Real.log ((N : ℝ)+1)) ≤
    ∑ n ∈ Finset.range N,
      (((10 : ℝ)^n - (Nat.primeCounting (round (Rinv (10^n))).toNat : ℝ)) /
      Real.sqrt (((n : ℝ)+1)*10^n))

theorem main : H1 → H2 → OMA.R_oeis_a123233_R1_H1_R1.H1 := by
  intro h1 h2 ε
  rcases le_or_gt ε 0 with hle | hgt
  · exact h1 ε hle
  · exact h2 ε hgt

end OMA.R_oeis_a123233_R1_H1_R1_H1_R1
