import OMAReductions.R_Erdos282_erdos_282_R1

/-!
# Parity split of the coprime odd-denominator termination core

Splits `Erdos282.erdos_282.R1.H2` by the parity of the numerator `a` in the reduced
fraction `a / b`.
-/

namespace OMA.R_Erdos282_erdos_282_R1_H2_R1

open Filter

/-- Finite-step greedy odd unit-fraction termination for even numerators. -/
def H1 : Prop :=
  ∀ a b : ℕ, 0 < a → a < b → Odd b → Nat.Coprime a b → Even a →
    ∃ t : ℕ, Erdos282.greedyUnitFractionRem {n | Odd n} ((a : ℚ) / (b : ℚ)) t = 0

/-- Finite-step greedy odd unit-fraction termination for odd numerators. -/
def H2 : Prop :=
  ∀ a b : ℕ, 0 < a → a < b → Odd b → Nat.Coprime a b → Odd a →
    ∃ t : ℕ, Erdos282.greedyUnitFractionRem {n | Odd n} ((a : ℚ) / (b : ℚ)) t = 0

theorem main : H1 → H2 → OMA.R_Erdos282_erdos_282_R1.H2 := by
  intro h1 h2 a b h0 hab hb hc
  rcases Nat.even_or_odd a with he | ho
  · exact h1 a b h0 hab hb hc he
  · exact h2 a b h0 hab hb hc ho

end OMA.R_Erdos282_erdos_282_R1_H2_R1
