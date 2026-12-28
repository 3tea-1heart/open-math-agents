import OMAReductions.R_oeis_a364131_R2_H1_R1

/-!
Split H1 by 2 ∈ S vs 2 ∉ S.
-/

namespace OMA.R_oeis_a364131_R2_H1_R1_H1_R1

open Finset ArithmeticFunction

def H1 : Prop :=
  ∀ (S : Finset ℕ), 2 ∈ S → 4 ≤ S.card →
    (∀ p ∈ S, p.Prime ∧ 17 ≤ p ∧ p % 3 ≠ 1) →
    (∃ m ∈ S, (∀ p ∈ S, m ≤ p) ∧
      m^2+m+1 ≤ Nat.nth Nat.Prime (Nat.primeCounting' m + 1) * 4^(S.card-1)) →
    ¬ (∏ p ∈ S, (p^2+p+1)) ∣
      ∏ p ∈ S, (Nat.nth Nat.Prime (Nat.primeCounting' p + 1))^2

def H2 : Prop :=
  ∀ (S : Finset ℕ), 2 ∉ S → 4 ≤ S.card →
    (∀ p ∈ S, p.Prime ∧ 17 ≤ p ∧ p % 3 ≠ 1) →
    (∃ m ∈ S, (∀ p ∈ S, m ≤ p) ∧
      m^2+m+1 ≤ Nat.nth Nat.Prime (Nat.primeCounting' m + 1) * 4^(S.card-1)) →
    ¬ (∏ p ∈ S, (p^2+p+1)) ∣
      ∏ p ∈ S, (Nat.nth Nat.Prime (Nat.primeCounting' p + 1))^2

theorem main : H1 → H2 → OMA.R_oeis_a364131_R2_H1_R1.H1 := by
  intro h1 h2 S
  by_cases h : 2 ∈ S
  · exact h1 S h
  · exact h2 S (h)

end OMA.R_oeis_a364131_R2_H1_R1_H1_R1
