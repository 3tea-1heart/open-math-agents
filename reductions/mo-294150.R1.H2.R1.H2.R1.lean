import OMAReductions.R_mo_294150_R1_H2_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_mo_294150_R1_H2_R1_H2_R1

open Filter Topology
open OMA.S_mo_294150 (ClosedRiemannian Alexandrov BundlesOver)

def H1 : Prop :=
  ∀ (n m : ℕ), n ≤ 300 → ∀ (k : ℝ), 1 ≤ m → m < n →
    ∀ (Y : Type) [MetricSpace Y] [CompactSpace Y] [Nonempty Y],
      ClosedRiemannian m Y →
      ∀ (X : ℕ → Type) [∀ i, MetricSpace (X i)] [∀ i, CompactSpace (X i)]
        [∀ i, Nonempty (X i)],
        (∀ i, Alexandrov n k (X i)) →
        Tendsto (fun i => GromovHausdorff.ghDist (X i) Y) atTop (𝓝 0) →
        ¬ (m = 1 ∧ Nonempty (Y ≃ₜ AddCircle (1 : ℝ)) ∧
          ∀ᶠ i in atTop, ∃ e : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ),
            Nonempty (X i ≃ₜ ((Fin n → ℝ) ⧸
              (AddSubgroup.pi Set.univ (fun _ : Fin n => AddSubgroup.zmultiples (1 : ℝ))).map
                e.toLinearEquiv.toAddEquiv.toAddMonoidHom))) →
        ∀ᶠ i in atTop, BundlesOver (X i) Y

def H2 : Prop :=
  ∀ (n m : ℕ), 300 < n → ∀ (k : ℝ), 1 ≤ m → m < n →
    ∀ (Y : Type) [MetricSpace Y] [CompactSpace Y] [Nonempty Y],
      ClosedRiemannian m Y →
      ∀ (X : ℕ → Type) [∀ i, MetricSpace (X i)] [∀ i, CompactSpace (X i)]
        [∀ i, Nonempty (X i)],
        (∀ i, Alexandrov n k (X i)) →
        Tendsto (fun i => GromovHausdorff.ghDist (X i) Y) atTop (𝓝 0) →
        ¬ (m = 1 ∧ Nonempty (Y ≃ₜ AddCircle (1 : ℝ)) ∧
          ∀ᶠ i in atTop, ∃ e : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ),
            Nonempty (X i ≃ₜ ((Fin n → ℝ) ⧸
              (AddSubgroup.pi Set.univ (fun _ : Fin n => AddSubgroup.zmultiples (1 : ℝ))).map
                e.toLinearEquiv.toAddEquiv.toAddMonoidHom))) →
        ∀ᶠ i in atTop, BundlesOver (X i) Y

theorem main : H1 → H2 → OMA.R_mo_294150_R1_H2_R1.H2 := by
  intro h1 h2 n m
  by_cases h : n ≤ 300
  · exact h1 n m h
  · exact h2 n m (Nat.lt_of_not_ge h)

end OMA.R_mo_294150_R1_H2_R1_H2_R1
