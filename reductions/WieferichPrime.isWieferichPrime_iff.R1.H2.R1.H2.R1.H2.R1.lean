import OMAReductions.R_WieferichPrime_isWieferichPrime_iff_R1_H2_R1_H2_R1

/-!
Refine H2 at p = 600.
-/

namespace OMA.R_WieferichPrime_isWieferichPrime_iff_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ p e : ℕ, 300 < p → p ≤ 600 → 2 ^ 64 ≤ p → p.Prime →
    orderOf (2 : ZMod p) = 2 * e → 64 ≤ e → 2 * e ∣ p - 1 →
    p ^ 2 ∣ 2 ^ e + 1 → False

def H2 : Prop :=
  ∀ p e : ℕ, 600 < p → 2 ^ 64 ≤ p → p.Prime →
    orderOf (2 : ZMod p) = 2 * e → 64 ≤ e → 2 * e ∣ p - 1 →
    p ^ 2 ∣ 2 ^ e + 1 → False

theorem main : H1 → H2 → OMA.R_WieferichPrime_isWieferichPrime_iff_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 p e hlo
  by_cases h : p ≤ 600
  · exact h1 p e hlo h
  · exact h2 p e (Nat.lt_of_not_ge h)

end OMA.R_WieferichPrime_isWieferichPrime_iff_R1_H2_R1_H2_R1_H2_R1
