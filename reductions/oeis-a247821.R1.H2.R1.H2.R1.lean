import OMAReductions.R_oeis_a247821_R1_H2_R1

/-!
Split H2 at m = 300.
-/

namespace OMA.R_oeis_a247821_R1_H2_R1_H2_R1

open ArithmeticFunction

def H1 : Prop :=
  ∀ m r e : ℕ, m ≤ 300 → Odd m → 1 < m → ¬ IsPrimePow m → r.Prime → Odd r → Even e →
    4 ≤ e → sigma 1 m = r ^ e → ¬ r ∣ m → (e + 1).Prime → ¬ (e + 1) ∣ r - 1 →
    ¬ (sigma 1 (r ^ e)).Prime

def H2 : Prop :=
  ∀ m r e : ℕ, 300 < m → Odd m → 1 < m → ¬ IsPrimePow m → r.Prime → Odd r → Even e →
    4 ≤ e → sigma 1 m = r ^ e → ¬ r ∣ m → (e + 1).Prime → ¬ (e + 1) ∣ r - 1 →
    ¬ (sigma 1 (r ^ e)).Prime

theorem main : H1 → H2 → OMA.R_oeis_a247821_R1_H2_R1.H2 := by
  intro h1 h2 m r e
  by_cases h : m ≤ 300
  · exact h1 m r e h
  · exact h2 m r e (Nat.lt_of_not_ge h)

end OMA.R_oeis_a247821_R1_H2_R1_H2_R1
