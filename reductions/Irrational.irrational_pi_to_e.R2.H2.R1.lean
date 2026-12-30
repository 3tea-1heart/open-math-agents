import OMAReductions.R_Irrational_irrational_pi_to_e_R2

/-!
Split H2 at q = 0.
-/

namespace OMA.R_Irrational_irrational_pi_to_e_R2_H2_R1

open Real Finset

def H1 : Prop :=
  ∀ q : ℚ, q ≤ 0 → 22.45915771836104547337 < (q : ℝ) →
    (q : ℝ) < 22.45915771836104547358 →
    IntermediateField.adjoin ℚ ({exp 1} : Set ℝ) ⊓
      IntermediateField.adjoin ℚ ({log (q : ℝ), log π} : Set ℝ) ≤
      IntermediateField.adjoin ℚ ({log (q : ℝ)} : Set ℝ)

def H2 : Prop :=
  ∀ q : ℚ, 0 < q → 22.45915771836104547337 < (q : ℝ) →
    (q : ℝ) < 22.45915771836104547358 →
    IntermediateField.adjoin ℚ ({exp 1} : Set ℝ) ⊓
      IntermediateField.adjoin ℚ ({log (q : ℝ), log π} : Set ℝ) ≤
      IntermediateField.adjoin ℚ ({log (q : ℝ)} : Set ℝ)

theorem main : H1 → H2 → OMA.R_Irrational_irrational_pi_to_e_R2.H2 := by
  intro h1 h2 q
  rcases le_or_gt q 0 with hle | hgt
  · exact h1 q hle
  · exact h2 q hgt

end OMA.R_Irrational_irrational_pi_to_e_R2_H2_R1
