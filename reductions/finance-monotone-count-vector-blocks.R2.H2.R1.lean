import OMAReductions.R_finance_monotone_count_vector_blocks_R2
import Mathlib

-- Credit: @bigdegenenergy

open Finset
open OMA.S_finance_monotone_count_vector_blocks

namespace OMA.R_finance_monotone_count_vector_blocks_R2_H2_R1

/-- A large stock of prefixes forces an integral cut. -/
def H1 : Prop :=
  ∀ n K m c : ℕ, 0 < n → 0 < m → ∀ y : ℕ → ℕ,
    (∀ v < K, y (v+1) ≤ y v) →
    ∑ v ∈ range (K+1), y v = n*m →
    ∑ v ∈ range (K+1), v*y v = c*m →
    n*(K*(K+1)+1) < y 0 →
    ∃ (r : ℕ) (x z : ℕ → ℕ), 0 < r ∧ r < m ∧
      (∀ v ≤ K, y v = x v + z v) ∧
      (∀ v < K, x (v+1) ≤ x v) ∧ (∀ v < K, z (v+1) ≤ z v) ∧
      ∑ v ∈ range (K+1), x v = n*r ∧ ∑ v ∈ range (K+1), v*x v = c*r

/-- The remaining search has a cubic row limit and a direct bound on the
number of prefixes. These bounds shorten the finite search for each K. -/
def H2 : Prop :=
  ∀ n K m c : ℕ, 3 ≤ n → n + 5 ≤ 4*K → 1 ≤ K → 3 ≤ m →
    m ≤ (K+1)*(K*(K+1)+1) → K < c →
    ∀ y : ℕ → ℕ, y 0 ≤ n*(K*(K+1)+1) →
      0 < y K → (∀ v, v < K → y (v+1) ≤ y v) →
      ∑ v ∈ range (K+1), y v = n*m →
      ∑ v ∈ range (K+1), v*y v = c*m →
      (∑ i ∈ range ((K+1)/2), y (2*i+1)/m) < K-1 →
      (∀ v ≤ K, K+v ≤ c → m ≤ y v → v < K ∧ y v < y (v+1)+m) →
      (¬ ∃ (r : ℕ) (x z : ℕ → ℕ), 0 < r ∧ r < m ∧
        (∀ v ≤ K, y v = x v + z v) ∧ (∀ v < K, x (v+1) ≤ x v) ∧
        (∀ v < K, z (v+1) ≤ z v) ∧
        ∑ v ∈ range (K+1), x v = n*r ∧ ∑ v ∈ range (K+1), v*x v = c*r) →
      ∃ blocks : Fin m → Multiset ℕ, (∀ i, IsBlock n K c (blocks i)) ∧
        ∑ i, blocks i = countMultiset K y

theorem main : H1 → H2 → OMA.R_finance_monotone_count_vector_blocks_R2.H2 := by
  intro cut pack n K m c hn hw hK hm _ hslack y hy mono mass moment thin columns irr
  have head : y 0 ≤ n*(K*(K+1)+1) :=
    Nat.le_of_not_lt fun big => irr (cut n K m c (by omega) (by omega) y mono mass moment big)
  have top (v : ℕ) (hv : v ≤ K) : y v ≤ y 0 := by
    induction v with
    | zero => exact le_rfl
    | succ v ih =>
      exact (mono v (by omega)).trans (ih (by omega))
  have rows : m ≤ (K+1)*(K*(K+1)+1) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < n by omega)
    calc
      n*m = ∑ v ∈ range (K+1), y v := mass.symm
      _ ≤ ∑ _v ∈ range (K+1), n*(K*(K+1)+1) :=
        sum_le_sum fun v hv => (top v (Nat.le_of_lt_succ (mem_range.mp hv))).trans head
      _ = _ := by simp only [sum_const, card_range, smul_eq_mul]; ring
  exact pack n K m c hn hw hK hm rows hslack y head hy mono mass moment thin columns irr

end OMA.R_finance_monotone_count_vector_blocks_R2_H2_R1
