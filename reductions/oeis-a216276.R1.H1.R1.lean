import OMAReductions.R_oeis_a216276_R1

/-!
Split H1 at a = 300.
-/

namespace OMA.R_oeis_a216276_R1_H1_R1

open OMA.S_oeis_a216276

def H1 : Prop :=
  ∀ a : ℕ, a ≤ 300 → IsBaseTwoFermatPseudoprime a →
    Set.Infinite {C : ℕ | IsBaseTwoFermatPseudoprime C ∧
      ∃ n : ℕ, 1 < n ∧ ¬ IsPrimePow (n + 1) ∧ (n + 1) * C = a ^ n + n * a}

def H2 : Prop :=
  ∀ a : ℕ, 300 < a → IsBaseTwoFermatPseudoprime a →
    Set.Infinite {C : ℕ | IsBaseTwoFermatPseudoprime C ∧
      ∃ n : ℕ, 1 < n ∧ ¬ IsPrimePow (n + 1) ∧ (n + 1) * C = a ^ n + n * a}

theorem main : H1 → H2 → OMA.R_oeis_a216276_R1.H1 := by
  intro h1 h2 a
  by_cases hle : a ≤ 300
  · exact h1 a hle
  · exact h2 a (by omega)

end OMA.R_oeis_a216276_R1_H1_R1
