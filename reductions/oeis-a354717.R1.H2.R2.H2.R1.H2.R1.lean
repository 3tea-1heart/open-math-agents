import OMAReductions.R_oeis_a354717_R1_H2_R2_H2_R1

/-!
Split H2 at a 0 = 300.
-/

namespace OMA.R_oeis_a354717_R1_H2_R2_H2_R1_H2_R1

open OMA.S_oeis_a354717 Finset

def H1 : Prop :=
  ∀ a : ℕ → ℕ, a 0 ≤ 300 → LexLeast a → ∀ D : ℕ, ∃ B : ℕ, ∀ p > B, Nat.Prime p →
    ∀ S : Finset ℕ, (∀ q ∈ S, Nat.Prime q ∧ p < q ∧ q ≤ 2*p ∧
      ∃ i j, i < j ∧ j ≤ i+3 ∧ (i%4 = 0 ∨ j%4 = 0) ∧
        ((p ∣ a i ∧ q ∣ a j ∧ a j ≤ D*q) ∨
         (q ∣ a i ∧ p ∣ a j ∧ a j ≤ D*p))) → S.card ≤ Nat.sqrt p

def H2 : Prop :=
  ∀ a : ℕ → ℕ, 300 < a 0 → LexLeast a → ∀ D : ℕ, ∃ B : ℕ, ∀ p > B, Nat.Prime p →
    ∀ S : Finset ℕ, (∀ q ∈ S, Nat.Prime q ∧ p < q ∧ q ≤ 2*p ∧
      ∃ i j, i < j ∧ j ≤ i+3 ∧ (i%4 = 0 ∨ j%4 = 0) ∧
        ((p ∣ a i ∧ q ∣ a j ∧ a j ≤ D*q) ∨
         (q ∣ a i ∧ p ∣ a j ∧ a j ≤ D*p))) → S.card ≤ Nat.sqrt p

theorem main : H1 → H2 → OMA.R_oeis_a354717_R1_H2_R2_H2_R1.H2 := by
  intro h1 h2 a
  by_cases h : a 0 ≤ 300
  · exact h1 a h
  · exact h2 a (Nat.lt_of_not_ge h)

end OMA.R_oeis_a354717_R1_H2_R2_H2_R1_H2_R1
