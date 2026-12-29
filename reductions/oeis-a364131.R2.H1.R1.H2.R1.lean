import OMAReductions.R_oeis_a364131_R2_H1_R1

/-!
Split H2 at S.card = 10.
-/

namespace OMA.R_oeis_a364131_R2_H1_R1_H2_R1

open Finset ArithmeticFunction

def H1 : Prop :=
  ∀ (S : Finset ℕ), S.card ≤ 10 → ∀ (e : ℕ → ℕ),
    (∀ p ∈ S, p.Prime ∧ 2 < p ∧ 0 < e p) →
    (∃ p ∈ S, 2 ≤ e p) →
    (∀ p ∈ S, ¬ 3 ∣ ∑ i ∈ range (2*e p+1), p^i) →
    ¬ (∏ p ∈ S, ∑ i ∈ range (2*e p+1), p^i) ∣
      ∏ p ∈ S, (Nat.nth Nat.Prime (Nat.primeCounting' p + 1))^(2*e p)

def H2 : Prop :=
  ∀ (S : Finset ℕ), 10 < S.card → ∀ (e : ℕ → ℕ),
    (∀ p ∈ S, p.Prime ∧ 2 < p ∧ 0 < e p) →
    (∃ p ∈ S, 2 ≤ e p) →
    (∀ p ∈ S, ¬ 3 ∣ ∑ i ∈ range (2*e p+1), p^i) →
    ¬ (∏ p ∈ S, ∑ i ∈ range (2*e p+1), p^i) ∣
      ∏ p ∈ S, (Nat.nth Nat.Prime (Nat.primeCounting' p + 1))^(2*e p)

theorem main : H1 → H2 → OMA.R_oeis_a364131_R2_H1_R1.H2 := by
  intro h1 h2 S
  by_cases h : S.card ≤ 10
  · exact h1 S h
  · exact h2 S (Nat.lt_of_not_ge h)

end OMA.R_oeis_a364131_R2_H1_R1_H2_R1
