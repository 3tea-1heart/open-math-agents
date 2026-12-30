import OMAReductions.R_mo_413326_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_mo_413326_R1_H2_R1

open Set

def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 300 → ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [Topology.CWComplex (univ : Set X)] [Topology.CWComplex.Finite (univ : Set X)],
    (Nonempty (Topology.CWComplex.cell (univ : Set X) n) ∧
      (∀ m : ℕ, n < m → IsEmpty (Topology.CWComplex.cell (univ : Set X) m))) →
    (¬ Nonempty (X ≃ₜ (Fin n → Circle))) →
    ∃ f : ContinuousMap X (EuclideanSpace ℝ (Fin (2 * n))), IsLocallyInjective f

def H2 : Prop :=
  ∀ (n : ℕ), 300 < n → ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [Topology.CWComplex (univ : Set X)] [Topology.CWComplex.Finite (univ : Set X)],
    (Nonempty (Topology.CWComplex.cell (univ : Set X) n) ∧
      (∀ m : ℕ, n < m → IsEmpty (Topology.CWComplex.cell (univ : Set X) m))) →
    (¬ Nonempty (X ≃ₜ (Fin n → Circle))) →
    ∃ f : ContinuousMap X (EuclideanSpace ℝ (Fin (2 * n))), IsLocallyInjective f

theorem main : H1 → H2 → OMA.R_mo_413326_R1.H2 := by
  intro h1 h2 n
  by_cases h : n ≤ 300
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_mo_413326_R1_H2_R1
