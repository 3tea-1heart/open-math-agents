import OMAReductions.R_Irrational_irrational_ln_pi_R1

/-!
Split H1 at n = 300.
-/

namespace OMA.R_Irrational_irrational_ln_pi_R1_H1_R1

def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 300 → ∀ (z : Fin n → ℂ), LinearIndependent ℚ z →
    (n : Cardinal) ≤ Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z)))

def H2 : Prop :=
  ∀ (n : ℕ), 300 < n → ∀ (z : Fin n → ℂ), LinearIndependent ℚ z →
    (n : Cardinal) ≤ Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z)))

theorem main : H1 → H2 → OMA.R_Irrational_irrational_ln_pi_R1.H1 := by
  intro h1 h2 n
  by_cases h : n ≤ 300
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_Irrational_irrational_ln_pi_R1_H1_R1
