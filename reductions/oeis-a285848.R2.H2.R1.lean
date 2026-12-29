import OMAReductions.R_oeis_a285848_R2

/-!
Split H2 at a 0 = 300.
-/

namespace OMA.R_oeis_a285848_R2_H2_R1

open OMA.S_oeis_a285848 Filter Finset

def H1 : Prop :=
  ∀ a : ℕ → ℕ, a 0 ≤ 300 → ((∀ i, 0 < i → Odd (a i) ∧ (1 < i → i < a i)) ∧
    (∀ i j, 0 < i → 0 < j → a i = a j → i = j) ∧
    (∀ i m, 0 < i → i < m → (∀ j, 0 < j → j ≤ i → a j ≠ m) →
      ((Icc 1 i).filter (fun j => m < a j)).card ≤
        ((Icc 1 i).filter (fun j => ¬ Nat.Coprime m j)).card) ∧
    (∀ j n, 0 < j → j < n → Even j → Nat.Coprime (a n) j → a j < a n)) →
  Tendsto (fun n : ℕ =>
    ((((Icc 1 n).filter (fun j => 2*n < a j)).card:ℝ) / n)) atTop (nhds 0) →
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    (∀ j, 0 < j → j ≤ n → (a j:ℝ) ≤ (2+ε)*n) ∧
    (∀ j, a j ≤ 2*n → (j:ℝ) ≤ (1+ε)*n)

def H2 : Prop :=
  ∀ a : ℕ → ℕ, 300 < a 0 → ((∀ i, 0 < i → Odd (a i) ∧ (1 < i → i < a i)) ∧
    (∀ i j, 0 < i → 0 < j → a i = a j → i = j) ∧
    (∀ i m, 0 < i → i < m → (∀ j, 0 < j → j ≤ i → a j ≠ m) →
      ((Icc 1 i).filter (fun j => m < a j)).card ≤
        ((Icc 1 i).filter (fun j => ¬ Nat.Coprime m j)).card) ∧
    (∀ j n, 0 < j → j < n → Even j → Nat.Coprime (a n) j → a j < a n)) →
  Tendsto (fun n : ℕ =>
    ((((Icc 1 n).filter (fun j => 2*n < a j)).card:ℝ) / n)) atTop (nhds 0) →
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    (∀ j, 0 < j → j ≤ n → (a j:ℝ) ≤ (2+ε)*n) ∧
    (∀ j, a j ≤ 2*n → (j:ℝ) ≤ (1+ε)*n)

theorem main : H1 → H2 → OMA.R_oeis_a285848_R2.H2 := by
  intro h1 h2 a
  by_cases h : a 0 ≤ 300
  · exact h1 a h
  · exact h2 a (Nat.lt_of_not_ge h)

end OMA.R_oeis_a285848_R2_H2_R1
