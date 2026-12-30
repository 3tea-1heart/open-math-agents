import OMAReductions.R_Schinzel_schinzel_conjecture_R1_H2_R1_H2_R1_H2_R1

/-!
Split H1 at fs.card = 10.
-/

namespace OMA.R_Schinzel_schinzel_conjecture_R1_H2_R1_H2_R1_H2_R1_H1_R1

open Polynomial Finset Filter
open scoped Classical

def H1 : Prop :=
  ∀ (fs : Finset ℤ[X]), fs.card ≤ 10 → ∀ (D : ℕ),
    (∀ f ∈ fs, 1 ≤ f.natDegree ∧ f.natDegree ≤ D ∧ Irreducible f ∧ 0 < f.leadingCoeff) →
    (∀ p : ℕ, p.Prime → ∃ r : ℕ, r < p ∧ ∀ f ∈ fs, ¬ (p : ℤ) ∣ f.eval (r : ℤ)) →
    2 ≤ fs.card → ∀ c : ℕ, ∃ᶠ j : ℕ in atTop,
      c * 2 ^ ((2 * D + 2) * j) < ((Ioc (2 ^ ((2 * D + 3) * j) / 2)
        (2 ^ ((2 * D + 3) * j))).filter fun (n : ℕ) =>
        ∀ f ∈ fs, ∃ p k : ℕ, p.Prime ∧ 0 < k ∧ f.eval (n : ℤ) = (p : ℤ) ^ k).card

def H2 : Prop :=
  ∀ (fs : Finset ℤ[X]), 10 < fs.card → ∀ (D : ℕ),
    (∀ f ∈ fs, 1 ≤ f.natDegree ∧ f.natDegree ≤ D ∧ Irreducible f ∧ 0 < f.leadingCoeff) →
    (∀ p : ℕ, p.Prime → ∃ r : ℕ, r < p ∧ ∀ f ∈ fs, ¬ (p : ℤ) ∣ f.eval (r : ℤ)) →
    2 ≤ fs.card → ∀ c : ℕ, ∃ᶠ j : ℕ in atTop,
      c * 2 ^ ((2 * D + 2) * j) < ((Ioc (2 ^ ((2 * D + 3) * j) / 2)
        (2 ^ ((2 * D + 3) * j))).filter fun (n : ℕ) =>
        ∀ f ∈ fs, ∃ p k : ℕ, p.Prime ∧ 0 < k ∧ f.eval (n : ℤ) = (p : ℤ) ^ k).card

theorem main : H1 → H2 → OMA.R_Schinzel_schinzel_conjecture_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 fs
  by_cases h : fs.card ≤ 10
  · exact h1 fs h
  · exact h2 fs (Nat.lt_of_not_ge h)

end OMA.R_Schinzel_schinzel_conjecture_R1_H2_R1_H2_R1_H2_R1_H1_R1
