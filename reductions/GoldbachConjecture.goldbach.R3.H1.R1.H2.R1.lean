import OMAReductions.R_GoldbachConjecture_goldbach_R3_H1_R1

/-!
Split H2 at n = 50300.
-/

namespace OMA.R_GoldbachConjecture_goldbach_R3_H1_R1_H2_R1

open Finset ArithmeticFunction

def H1 : Prop :=
  ∀ n : ℕ, 50000 < n → n ≤ 50300 → Even n →
    ∑ k ∈ (Finset.Icc 1 ((n - 1) / (Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)) + 1))).filter
        (fun k => Nat.Coprime k n),
      ∑ x ∈ (Finset.Icc 1 (n - 2)).filter
          (fun x => Nat.Prime x ∧ Nat.Coprime x n ∧ k ∣ (n - x) ∧
            x + k * Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)) < n),
        Real.log (x : ℝ) * (ArithmeticFunction.moebius ((n - x) / k) : ℝ) *
          Real.log (((n - x) / k : ℕ) : ℝ) ≤
      (1 : ℝ) / 2 * n

def H2 : Prop :=
  ∀ n : ℕ, 50300 < n → Even n →
    ∑ k ∈ (Finset.Icc 1 ((n - 1) / (Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)) + 1))).filter
        (fun k => Nat.Coprime k n),
      ∑ x ∈ (Finset.Icc 1 (n - 2)).filter
          (fun x => Nat.Prime x ∧ Nat.Coprime x n ∧ k ∣ (n - x) ∧
            x + k * Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)) < n),
        Real.log (x : ℝ) * (ArithmeticFunction.moebius ((n - x) / k) : ℝ) *
          Real.log (((n - x) / k : ℕ) : ℝ) ≤
      (1 : ℝ) / 2 * n

theorem main : H1 → H2 → OMA.R_GoldbachConjecture_goldbach_R3_H1_R1.H2 := by
  intro h1 h2 n hn
  by_cases h : n ≤ 50300
  · exact h1 n hn h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_GoldbachConjecture_goldbach_R3_H1_R1_H2_R1
