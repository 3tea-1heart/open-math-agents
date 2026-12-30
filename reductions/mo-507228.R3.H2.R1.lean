import OMAReductions.R_mo_507228_R3
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_507228_R3_H2_R1

open OMA.S_mo_507228

-- The reciprocal condition excludes candidates using an arbitrary multiplier m.
-- For example, it excludes n = 24194849 with m = 18 and p = 1213.

def H1 : Prop :=
  ∀ n : ℕ, 24 ≤ n → (n % 7 ≠ 0 ∨
    ¬ ((((n - 2)^2 + (n - 2) + 1).Prime ∧ ((n + 1)^2 + (n + 1) + 1).Prime ∧
        (if n % 2 = 0 then n^2 + 3 else (n / 2)^2 + n / 2 + 1).Prime) ∧ (2 * (n + 3)^2 - 1).Prime ∧ (2 * (n - 3)^2 - 1).Prime ∧
        (if n % 2 = 0 then (n^2 - 2) / 2 else n^2 - 2).Prime ∧
        (∀ p : ℕ, p.Prime → p % 3 = 1 → p + 6 ≤ 2 * n →
          ¬ ((p : ℤ) ∣ 3 * (n : ℤ)^2 + 27 * n + 55 ∨
             (p : ℤ) ∣ 3 * (n : ℤ)^2 - 27 * n + 55 ∨
             (p : ℤ) ∣ 3 * (n : ℤ)^2 - 23))) ∨
    (∃ (m u v i j k : ℤ) (p : ℕ), 1 < m ∧ 0 < u ∧ 0 < v ∧
        ((i = 0 ∧ j = 2 ∧ k = 1) ∨ (i = 0 ∧ j = 1 ∧ k = 2) ∨
        (i = 1 ∧ j = 0 ∧ k = 2)) ∧ p.Prime ∧ 2 * p ≤ n ∧
        (p : ℤ) = m * u ^ 2 + u * v + m ^ 2 * v ^ 2 ∧
        let s := m * (n : ℤ) - (j - i)
        let e := k - i
        (p : ℤ) ∣ s ^ 2 + e * s + m ^ 3 * e ^ 2)) →
    sumWithProduct 3 n

def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, B ≤ n → n % 7 = 0 →
    ((((n - 2)^2 + (n - 2) + 1).Prime ∧ ((n + 1)^2 + (n + 1) + 1).Prime ∧
        (if n % 2 = 0 then n^2 + 3 else (n / 2)^2 + n / 2 + 1).Prime) ∧ (2 * (n + 3)^2 - 1).Prime ∧ (2 * (n - 3)^2 - 1).Prime ∧
        (if n % 2 = 0 then (n^2 - 2) / 2 else n^2 - 2).Prime ∧
        (∀ p : ℕ, p.Prime → p % 3 = 1 → p + 6 ≤ 2 * n →
          ¬ ((p : ℤ) ∣ 3 * (n : ℤ)^2 + 27 * n + 55 ∨
             (p : ℤ) ∣ 3 * (n : ℤ)^2 - 27 * n + 55 ∨
             (p : ℤ) ∣ 3 * (n : ℤ)^2 - 23))) →
    ¬ (∃ (m u v i j k : ℤ) (p : ℕ), 1 < m ∧ 0 < u ∧ 0 < v ∧
        ((i = 0 ∧ j = 2 ∧ k = 1) ∨ (i = 0 ∧ j = 1 ∧ k = 2) ∨
        (i = 1 ∧ j = 0 ∧ k = 2)) ∧ p.Prime ∧ 2 * p ≤ n ∧
        (p : ℤ) = m * u ^ 2 + u * v + m ^ 2 * v ^ 2 ∧
        let s := m * (n : ℤ) - (j - i)
        let e := k - i
        (p : ℤ) ∣ s ^ 2 + e * s + m ^ 3 * e ^ 2) →
    sumWithProduct 3 n

theorem main : H1 → H2 → OMA.R_mo_507228_R3.H2 := by
  rintro close ⟨B, residual⟩
  refine ⟨1, max B 24, by decide, ?_⟩
  intro n hn _
  by_contra hgap
  have hnone := mt (close n (show 24 ≤ n by omega)) hgap
  obtain ⟨h7, hrest⟩ := not_or.mp hnone
  obtain ⟨hprime, hrec⟩ := not_or.mp hrest
  exact hgap (residual n (by omega) (not_not.mp h7) (not_not.mp hprime) hrec)

end OMA.R_mo_507228_R3_H2_R1
