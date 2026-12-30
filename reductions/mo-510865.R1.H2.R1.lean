import OMAReductions.R_mo_510865_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_mo_510865_R1_H2_R1

open OMA.S_mo_510865 Set Topology

def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 300 → ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace (LocalModel n) X],
    (¬ ∃ (m : ℕ) (e : X ≃ₜ ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1)),
      ∀ x : X, x ∈ manifoldBoundary X n ↔ ‖(e x).val‖ = 1) →
    ∃ (Y : Type) (t : TopologicalSpace Y),
      letI := t
      T2Space Y ∧ Nonempty (Topology.CWComplex (Set.univ : Set Y)) ∧
        Nonempty (ContinuousMap.HomotopyEquiv
          (BoundaryFixingHomeomorphs X (manifoldBoundary X n)) Y)

def H2 : Prop :=
  ∀ (n : ℕ), 300 < n → ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace (LocalModel n) X],
    (¬ ∃ (m : ℕ) (e : X ≃ₜ ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1)),
      ∀ x : X, x ∈ manifoldBoundary X n ↔ ‖(e x).val‖ = 1) →
    ∃ (Y : Type) (t : TopologicalSpace Y),
      letI := t
      T2Space Y ∧ Nonempty (Topology.CWComplex (Set.univ : Set Y)) ∧
        Nonempty (ContinuousMap.HomotopyEquiv
          (BoundaryFixingHomeomorphs X (manifoldBoundary X n)) Y)

theorem main : H1 → H2 → OMA.R_mo_510865_R1.H2 := by
  intro h1 h2 n
  by_cases h : n ≤ 300
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_mo_510865_R1_H2_R1
