import OMAReductions.R_oeis_a308617_R1_H1_R3

namespace OMA.R_oeis_a308617_R1_H1_R3_H1_R1

open Nat Finset OMA.S_oeis_a308617

/-- Initial window `p ≤ 11 ∧ i ≤ 100` (`p = 11`, `33 ≤ i ≤ 100`): intervening primes separate distinct multiples of 11. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 8 < p → ∀ i ∈ ((Icc 1 p).lcm id).divisors,
    (p ≤ 11 ∧ i ≤ 100) →
    i.factorization p = 1 → a088387 i = p → 3 * p ≤ i →
    (((Icc (i / 2) (2 * i)).filter (fun x => p ∣ x ∧ a088387 x = p ∧
      ∀ t ∈ Icc (min i x) (max i x), ¬ t.Prime))).card ≤ 2

/-- Remaining parameters `¬ (p ≤ 11 ∧ i ≤ 100)`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 8 < p → ∀ i ∈ ((Icc 1 p).lcm id).divisors,
    ¬ (p ≤ 11 ∧ i ≤ 100) →
    i.factorization p = 1 → a088387 i = p → 3 * p ≤ i →
    (((Icc (i / 2) (2 * i)).filter (fun x => p ∣ x ∧ a088387 x = p ∧
      ∀ t ∈ Icc (min i x) (max i x), ¬ t.Prime))).card ≤ 2

theorem main : H1 → H2 → OMA.R_oeis_a308617_R1_H1_R3.H1 := by
  intro h1 h2 p hp h8 i hi hfac ha h3p
  by_cases hc : p ≤ 11 ∧ i ≤ 100
  · exact h1 p hp h8 i hi hc hfac ha h3p
  · exact h2 p hp h8 i hi hc hfac ha h3p

end OMA.R_oeis_a308617_R1_H1_R3_H1_R1
