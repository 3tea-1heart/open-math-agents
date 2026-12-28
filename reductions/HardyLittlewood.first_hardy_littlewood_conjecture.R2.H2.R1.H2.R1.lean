import OMAReductions.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R1

/-!
Split H2 at k = 300.
-/

namespace OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R1_H2_R1

open Filter HardyLittlewood MeasureTheory
open scoped Topology

def H1 : Prop :=
  ∀ {k : ℕ}, k ≤ 300 → ∀ (m : Fin (k + 2) → ℕ), m 0 = 0 → (∀ i ≠ 0, Even (m i)) →
    Function.Injective m →
    (∀ q : {q : ℕ // q.Prime ∧ 3 ≤ q}, ¬ Function.Surjective (fun i => (m i : ZMod q))) →
    Tendsto (fun x : ℝ => (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, (x - (n : ℝ)) *
      ∏ i : Fin (k + 2), ArithmeticFunction.vonMangoldt (n + m i)) / x ^ 2)
      atTop (𝓝 ((2 ^ (k + 1) * ∏' (q : {q : ℕ // q.Prime ∧ 3 ≤ q}),
        (1 - (Nat.numResidues q m : ℝ) / q) / (1 - 1 / q) ^ (k + 2)) / 2))

def H2 : Prop :=
  ∀ {k : ℕ}, 300 < k → ∀ (m : Fin (k + 2) → ℕ), m 0 = 0 → (∀ i ≠ 0, Even (m i)) →
    Function.Injective m →
    (∀ q : {q : ℕ // q.Prime ∧ 3 ≤ q}, ¬ Function.Surjective (fun i => (m i : ZMod q))) →
    Tendsto (fun x : ℝ => (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, (x - (n : ℝ)) *
      ∏ i : Fin (k + 2), ArithmeticFunction.vonMangoldt (n + m i)) / x ^ 2)
      atTop (𝓝 ((2 ^ (k + 1) * ∏' (q : {q : ℕ // q.Prime ∧ 3 ≤ q}),
        (1 - (Nat.numResidues q m : ℝ) / q) / (1 - 1 / q) ^ (k + 2)) / 2))

theorem main : H1 → H2 → OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R1.H2 := by
  intro h1 h2 k
  by_cases h : k ≤ 300
  · exact h1 h
  · exact h2 (Nat.lt_of_not_ge h)

end OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R1_H2_R1
