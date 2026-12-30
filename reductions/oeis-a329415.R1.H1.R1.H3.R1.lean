import OMAReductions.R_oeis_a329415_R1_H1_R1

/-!
Split H3 at s 0 = 300.
-/

namespace OMA.R_oeis_a329415_R1_H1_R1_H3_R1

open OMA.S_oeis_a329415 OMA.R_oeis_a329415_R1

def H1 : Prop :=
  ∀ s : ℕ → ℕ, s 0 ≤ 300 → IsValid s → ∀ m K : ℕ, 0 < m → 8 ≤ K →
    (∀ n : ℕ, s n ≠ m) → (∀ k ≥ K, m < s k) →
    (∀ k ≥ K,
      ((Finset.Icc 1 6).filter (fun j => (s (k - j) + s k).Prime)).card = 1 ∨
      ((Finset.Icc 1 6).filter (fun j => (s (k - j) + s k).Prime)).card = 2) →
    (∀ K' ≥ K, ∃ k ≥ K',
      ((Finset.Icc 1 6).filter (fun j => (s (k - j) + s k).Prime)).card = 2) →
    (∀ K' ≥ K, ∃ k ≥ K',
      ((Finset.Icc 1 6).filter (fun j => (s (k - j) + s k).Prime)).card = 1) →
    (∀ k ≥ K,
      ((Finset.Icc 1 6).filter (fun j => (s (k - j) + s k).Prime)).card = 2 →
      ((Finset.Icc 1 6).filter (fun j => (s (k + 1 - j) + s (k + 1)).Prime)).card = 1) →
    (∀ k ≥ K + 1,
      ((Finset.Icc 1 6).filter (fun j => (s (k - j) + s k).Prime)).card = 2 →
      ((Finset.Icc 1 6).filter (fun j => (s (k - 1 - j) + s (k - 1)).Prime)).card = 1) →
    ∃ k : ℕ, 6 ≤ k ∧ m < s k ∧
      ((Finset.Icc 1 6).filter (fun j => (s (k - j) + m).Prime)).card =
      ((Finset.Icc 1 6).filter (fun j => (s (k - j) + s k).Prime)).card

def H2 : Prop :=
  ∀ s : ℕ → ℕ, 300 < s 0 → IsValid s → ∀ m K : ℕ, 0 < m → 8 ≤ K →
    (∀ n : ℕ, s n ≠ m) → (∀ k ≥ K, m < s k) →
    (∀ k ≥ K,
      ((Finset.Icc 1 6).filter (fun j => (s (k - j) + s k).Prime)).card = 1 ∨
      ((Finset.Icc 1 6).filter (fun j => (s (k - j) + s k).Prime)).card = 2) →
    (∀ K' ≥ K, ∃ k ≥ K',
      ((Finset.Icc 1 6).filter (fun j => (s (k - j) + s k).Prime)).card = 2) →
    (∀ K' ≥ K, ∃ k ≥ K',
      ((Finset.Icc 1 6).filter (fun j => (s (k - j) + s k).Prime)).card = 1) →
    (∀ k ≥ K,
      ((Finset.Icc 1 6).filter (fun j => (s (k - j) + s k).Prime)).card = 2 →
      ((Finset.Icc 1 6).filter (fun j => (s (k + 1 - j) + s (k + 1)).Prime)).card = 1) →
    (∀ k ≥ K + 1,
      ((Finset.Icc 1 6).filter (fun j => (s (k - j) + s k).Prime)).card = 2 →
      ((Finset.Icc 1 6).filter (fun j => (s (k - 1 - j) + s (k - 1)).Prime)).card = 1) →
    ∃ k : ℕ, 6 ≤ k ∧ m < s k ∧
      ((Finset.Icc 1 6).filter (fun j => (s (k - j) + m).Prime)).card =
      ((Finset.Icc 1 6).filter (fun j => (s (k - j) + s k).Prime)).card

theorem main : H1 → H2 → OMA.R_oeis_a329415_R1_H1_R1.H3 := by
  intro h1 h2 s
  by_cases h : s 0 ≤ 300
  · exact h1 s h
  · exact h2 s (Nat.lt_of_not_ge h)

end OMA.R_oeis_a329415_R1_H1_R1_H3_R1
