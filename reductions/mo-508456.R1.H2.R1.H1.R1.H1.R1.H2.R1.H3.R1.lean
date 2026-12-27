import OMAReductions.R_mo_508456_R1_H2_R1_H1_R1_H1_R1_H2_R1

/-!
Split H3 at x 0 = 300.
-/

namespace OMA.R_mo_508456_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1

open MeasureTheory Set

def H1 : Prop :=
  ∀ x : ℕ → ℕ, x 0 ≤ 300 → StrictMono x → (∀ i, 0 < x i) →
    Summable (fun i ↦ 1 / (x i : ℝ)) →
    (∀ q : ℝ, 1 < q → ∃ i, (x (i + 1) : ℝ) < q * (x i : ℝ)) →
    ¬ (∀ C : ℕ, 0 < C → ∃ e : ℕ, 0 < e ∧ ∀ j : ℕ, 0 < j → j < C →
      C ^ 3 * e * x (j * (C * e)) ≤ x (j * (C * e) + e)) →
    ¬ (∀ M : ℕ, 0 < M → ∃ C : ℕ, 0 < C ∧ ∀ start : ℕ, ∃ n : ℕ, start ≤ n ∧ ∃ a d : ℕ, 0 < d ∧
      ∃ E : Finset ℕ, M * E.card ≤ n ∧ ∀ i < n, i ∉ E → ∃ j : ℕ, j < C * n ∧ x i = a + d * j) →
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, ENNReal.ofReal c ≤ volume {a : ℝ | a ∈ Ioo (0 : ℝ) 1 ∧
      ∃ n : ℕ, k ≤ n ∧ ∃ l r : ℝ, 0 ≤ l ∧ l ≤ r ∧ r ≤ 1 ∧
        (∀ i < n, Int.fract (a * (x i : ℝ)) ∉ Ioo l r) ∧
        2 * (k : ℝ) + 1 < (n : ℝ) * (r - l)}

def H2 : Prop :=
  ∀ x : ℕ → ℕ, 300 < x 0 → StrictMono x → (∀ i, 0 < x i) →
    Summable (fun i ↦ 1 / (x i : ℝ)) →
    (∀ q : ℝ, 1 < q → ∃ i, (x (i + 1) : ℝ) < q * (x i : ℝ)) →
    ¬ (∀ C : ℕ, 0 < C → ∃ e : ℕ, 0 < e ∧ ∀ j : ℕ, 0 < j → j < C →
      C ^ 3 * e * x (j * (C * e)) ≤ x (j * (C * e) + e)) →
    ¬ (∀ M : ℕ, 0 < M → ∃ C : ℕ, 0 < C ∧ ∀ start : ℕ, ∃ n : ℕ, start ≤ n ∧ ∃ a d : ℕ, 0 < d ∧
      ∃ E : Finset ℕ, M * E.card ≤ n ∧ ∀ i < n, i ∉ E → ∃ j : ℕ, j < C * n ∧ x i = a + d * j) →
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, ENNReal.ofReal c ≤ volume {a : ℝ | a ∈ Ioo (0 : ℝ) 1 ∧
      ∃ n : ℕ, k ≤ n ∧ ∃ l r : ℝ, 0 ≤ l ∧ l ≤ r ∧ r ≤ 1 ∧
        (∀ i < n, Int.fract (a * (x i : ℝ)) ∉ Ioo l r) ∧
        2 * (k : ℝ) + 1 < (n : ℝ) * (r - l)}

theorem main : H1 → H2 → OMA.R_mo_508456_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro h1 h2 x
  by_cases h : x 0 ≤ 300
  · exact h1 x h
  · exact h2 x (Nat.lt_of_not_ge h)

end OMA.R_mo_508456_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
