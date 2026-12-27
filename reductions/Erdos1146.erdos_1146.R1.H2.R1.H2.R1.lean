import OMAReductions.R_Erdos1146_erdos_1146_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_Erdos1146_erdos_1146_R1_H2_R1_H2_R1

open scoped Classical

-- An interval with a small boundary yields a dyadic cyclic set with a small boundary.
def H1 : Prop :=
  ∀ q d L : ℕ, 0 < q → 0 < d → 0 < L →
    ∃ K : ℕ, 0 < K ∧ ∀ (n : ℕ) (B : Set ℕ), 1 ≤ n →
      (∀ i : ℕ, 1 ≤ i → i ≤ n →
        i ≤ q * ((Finset.Ioc 0 i).filter fun x => x ∈ B).card) →
      n ≤ d * (n - ((Finset.Ioc 0 n).filter fun x => x ∈ B).card) →
      K * ((Finset.Ioc 0 n).filter fun x =>
        x ∉ B ∧ ∃ y a b : ℕ, (y = 0 ∨ y ∈ B) ∧ x = y + 2 ^ a * 3 ^ b).card < n →
      ∃ (a : ℕ) (X : Finset ℕ),
        X ⊆ Finset.range (2 ^ a) ∧
        2 ^ a ≤ (2 * q) * X.card ∧
        2 ^ a ≤ (4 * d) * (2 ^ a - X.card) ∧
        L * ((Finset.range (2 ^ a)).filter fun r =>
          r ∉ X ∧ ∃ x ∈ X, ∃ u v : ℕ,
            2 ^ u * 3 ^ v < 2 ^ a ∧ r = (x + 2 ^ u * 3 ^ v) % (2 ^ a)).card < 2 ^ a

-- The remaining estimate concerns one subset of a dyadic cyclic group.
-- Translation preserves cardinality and can be analyzed by cyclic Fourier methods.
def H2 : Prop :=
  ∀ P D : ℕ, 0 < P → 0 < D →
    ∃ L : ℕ, 0 < L ∧ ∀ (a : ℕ) (X : Finset ℕ),
      X ⊆ Finset.range (2 ^ a) →
      2 ^ a ≤ P * X.card →
      2 ^ a ≤ D * (2 ^ a - X.card) →
      2 ^ a ≤ L * ((Finset.range (2 ^ a)).filter fun r =>
        r ∉ X ∧ ∃ x ∈ X, ∃ u v : ℕ,
          2 ^ u * 3 ^ v < 2 ^ a ∧ r = (x + 2 ^ u * 3 ^ v) % (2 ^ a)).card

theorem main : H1 → H2 → OMA.R_Erdos1146_erdos_1146_R1_H2_R1.H2 := by
  intro lift expand p q d hp hq hd
  obtain ⟨L, hL, he⟩ := expand (2 * q) (4 * d) (by omega) (by omega)
  obtain ⟨K, hK, transfer⟩ := lift q d L hq hd hL
  refine ⟨K, hK, ?_⟩
  intro n B hn density holes
  by_contra! small
  obtain ⟨a, X, hX, hlo, hhi, hsmall⟩ := transfer n B hn
    (fun i hi hin => (by simpa using Nat.mul_le_mul_right i hp : i ≤ p * i).trans
      (density i hi hin))
    holes small
  exact (not_lt_of_ge (he a X hX hlo hhi)) hsmall

end OMA.R_Erdos1146_erdos_1146_R1_H2_R1_H2_R1
