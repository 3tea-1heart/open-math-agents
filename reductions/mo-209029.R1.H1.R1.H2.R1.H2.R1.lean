import OMAReductions.R_mo_209029_R1_H1_R1_H2_R1

/-!
Split H2 by a 0 = 0 vs a 0 ≠ 0.
-/

namespace OMA.R_mo_209029_R1_H1_R1_H2_R1_H2_R1

open Finset
open Classical

def H1 : Prop :=
  ∀ (a d : ℕ → ℤ), a 0 = 0 → a 0 = 0 → d 0 = 0 →
    (∀ k : ℕ, IsLeast {h : ℤ | -a k < h ∧ (∀ i ≤ k, d i ≠ h) ∧ ∀ i ≤ k, a i ≠ a k + h}
    (d (k + 1)) ∧ a (k + 1) = a k + d (k + 1)) →
    ∀ τ : ℕ → ℕ, (∀ n : ℕ, 0 < n → a (τ n) = (n : ℤ)) →
    ∀ z : ℕ, 4096 < z →
    ((range (400 * z + 200 + 1)).filter (fun n : ℕ =>
      0 < n ∧ d (τ n) < 0 ∧ ∃ i < τ n, d i = d (τ n) - z)).card ≤ z

def H2 : Prop :=
  ∀ (a d : ℕ → ℤ), a 0 ≠ 0 → a 0 = 0 → d 0 = 0 →
    (∀ k : ℕ, IsLeast {h : ℤ | -a k < h ∧ (∀ i ≤ k, d i ≠ h) ∧ ∀ i ≤ k, a i ≠ a k + h}
    (d (k + 1)) ∧ a (k + 1) = a k + d (k + 1)) →
    ∀ τ : ℕ → ℕ, (∀ n : ℕ, 0 < n → a (τ n) = (n : ℤ)) →
    ∀ z : ℕ, 4096 < z →
    ((range (400 * z + 200 + 1)).filter (fun n : ℕ =>
      0 < n ∧ d (τ n) < 0 ∧ ∃ i < τ n, d i = d (τ n) - z)).card ≤ z

theorem main : H1 → H2 → OMA.R_mo_209029_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 a d
  by_cases h : a 0 = 0
  · exact h1 a d h
  · exact h2 a d (h)

end OMA.R_mo_209029_R1_H1_R1_H2_R1_H2_R1
