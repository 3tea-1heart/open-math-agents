import OMAReductions.R_SierpinskiNumber_selfridge_conjecture_R1_H1_R1

/-!
Split H4 at k = 39781.
-/

namespace OMA.R_SierpinskiNumber_selfridge_conjecture_R1_H1_R1_H4_R1

def H1 : Prop :=
  ∀ k ∈ ([4847,5359,7013,19249,25819,27653,27923,28433,33661,34999,39781,44131,46157,46187,46471,
      48833,54767,59569,60443,60541,65567,69109,74269] : List ℕ), k ≤ 39781 → ∃ n : ℕ, (k * 2 ^ n + 1).Prime

def H2 : Prop :=
  ∀ k ∈ ([4847,5359,7013,19249,25819,27653,27923,28433,33661,34999,39781,44131,46157,46187,46471,
      48833,54767,59569,60443,60541,65567,69109,74269] : List ℕ), 39781 < k → ∃ n : ℕ, (k * 2 ^ n + 1).Prime

theorem main : H1 → H2 → OMA.R_SierpinskiNumber_selfridge_conjecture_R1_H1_R1.H4 := by
  intro h1 h2 k hmem
  by_cases h : k ≤ 39781
  · exact h1 k hmem h
  · exact h2 k hmem (Nat.lt_of_not_ge h)

end OMA.R_SierpinskiNumber_selfridge_conjecture_R1_H1_R1_H4_R1
