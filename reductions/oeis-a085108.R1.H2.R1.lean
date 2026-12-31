import OMAReductions.R_oeis_a085108_R1

/-!
Split H2 at k = 300.
-/

namespace OMA.R_oeis_a085108_R1_H2_R1

open Filter Topology
open OMA.S_oeis_a085108

def H1 : Prop :=
  ∀ (k : ℕ), k ≤ 300 → 2 ≤ k → ∀ (w : Fin k → Fin 2) (j : ℕ),
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      j * N ≤ (j + 1) * 2 ^ k *
        ((Finset.range N).filter (fun i =>
          ∀ t : Fin k, OMA.S_oeis_a085108.fracDigit 2 OMA.S_oeis_a085108.artinConstant (i + t.val) = (w t).val)).card

def H2 : Prop :=
  ∀ (k : ℕ), 300 < k → 2 ≤ k → ∀ (w : Fin k → Fin 2) (j : ℕ),
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      j * N ≤ (j + 1) * 2 ^ k *
        ((Finset.range N).filter (fun i =>
          ∀ t : Fin k, OMA.S_oeis_a085108.fracDigit 2 OMA.S_oeis_a085108.artinConstant (i + t.val) = (w t).val)).card

theorem main : H1 → H2 → OMA.R_oeis_a085108_R1.H2 := by
  intro h1 h2 k
  by_cases h : k ≤ 300
  · exact h1 k h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_oeis_a085108_R1_H2_R1
