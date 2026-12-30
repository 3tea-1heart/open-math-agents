import OMAReductions.R_Schinzel_schinzel_conjecture_R1_H2_R2

/-!
Split H1 by fs.card ≤ 2 vs 2 < fs.card.
-/

namespace OMA.R_Schinzel_schinzel_conjecture_R1_H2_R2_H1_R1

open Polynomial

def H1 : Prop :=
  ∀ (fs : Finset ℤ[X]), fs.card ≤ 2 → (∀ f ∈ fs, BunyakovskyCondition f) → 2 ≤ fs.card →
    (∀ f ∈ fs, f.natDegree = 1) →
    (∀ p ≤ ∑ f ∈ fs, f.natDegree, p.Prime → ∀ f ∈ fs, ¬ (p : ℤ) ∣ f.coeff 0) →
    ∃ n : ℕ, ∀ f ∈ fs, (f.eval (n : ℤ)).natAbs.Prime

def H2 : Prop :=
  ∀ (fs : Finset ℤ[X]), 2 < fs.card → (∀ f ∈ fs, BunyakovskyCondition f) → 2 ≤ fs.card →
    (∀ f ∈ fs, f.natDegree = 1) →
    (∀ p ≤ ∑ f ∈ fs, f.natDegree, p.Prime → ∀ f ∈ fs, ¬ (p : ℤ) ∣ f.coeff 0) →
    ∃ n : ℕ, ∀ f ∈ fs, (f.eval (n : ℤ)).natAbs.Prime

theorem main : H1 → H2 → OMA.R_Schinzel_schinzel_conjecture_R1_H2_R2.H1 := by
  intro h1 h2 fs
  by_cases h : fs.card ≤ 2
  · exact h1 fs h
  · exact h2 fs (Nat.lt_of_not_ge h)

end OMA.R_Schinzel_schinzel_conjecture_R1_H2_R2_H1_R1
