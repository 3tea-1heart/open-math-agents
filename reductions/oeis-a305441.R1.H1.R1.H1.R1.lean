import OMAReductions.R_oeis_a305441_R1_H1_R1

/-!
Bisect H1 band (10316, 536876070] at n = 268443193.
-/

namespace OMA.R_oeis_a305441_R1_H1_R1_H1_R1

open OMA.S_oeis_a305441 Polynomial Finset

def H1 : Prop :=
  ∀ n : ℕ, 10316 < n → n ≤ 268443193 → n ≤ 1073741824 →
    (∏ j ∈ Icc 1 32768,(1-(X:(ZMod 4294967296)[X])^(j*(3*j-1)/2))).coeff n ≠ 0

def H2 : Prop :=
  ∀ n : ℕ, 268443193 < n → n ≤ 536876070 → n ≤ 1073741824 →
    (∏ j ∈ Icc 1 32768,(1-(X:(ZMod 4294967296)[X])^(j*(3*j-1)/2))).coeff n ≠ 0

theorem main : H1 → H2 → OMA.R_oeis_a305441_R1_H1_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 268443193
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a305441_R1_H1_R1_H1_R1
