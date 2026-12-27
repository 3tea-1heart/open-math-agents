import OMAReductions.R_Kaplansky_idempotent_conjecture_R1_H2_R1_H1_R1

/-!
Split H1 at D = 300.
-/

namespace OMA.R_Kaplansky_idempotent_conjecture_R1_H2_R1_H1_R1_H1_R1

open MeasureTheory Finsupp exteriorPower
open scoped Classical

def H1 : Prop :=
  ∀ (D n : ℕ), D ≤ 300 → 2 ≤ D → (4 * D ^ 3 + D + 3) ^ 2 ≤ n →
    ∀ (H Y X : Type) [Group H] [MulAction H Y] [Countable H] [Countable Y] [IsCancelSMul H Y]
      [TopologicalSpace X] [T2Space X] [CompactSpace X] [TotallyDisconnectedSpace X] [MulAction H X]
      [ContinuousConstSMul H X] [IsCancelSMul H X] [MeasurableSpace X] [BorelSpace X]
      (μ : Measure X), IsProbabilityMeasure μ → (∀ h : H, MeasurePreserving (h • · : X → X) μ μ) →
    ∀ Γ : SimpleGraph Y, Γ.Connected → (∀ y, (Γ.neighborSet y).Finite ∧ (Γ.neighborSet y).ncard ≤ D) →
      (∀ (h : H) (u v : Y), Γ.Adj (h • u) (h • v) ↔ Γ.Adj u v) →
    ∀ K : PreAbstractSimplicialComplex Y, (∀ (h : H), ∀ s ∈ K.faces, s.image (h • ·) ∈ K.faces) →
      (∀ s ∈ K.faces, ∃ σ ∈ K.faces, s ⊆ σ ∧ σ.card = n + 1 ∧ (Γ.induce (σ : Set Y)).Connected) →
      (∃ F : Finset (Finset Y), ∀ s ∈ K.faces, ∃ h : H, ∃ τ ∈ F, τ ∈ K.faces ∧ s = τ.image (h • ·)) →
    ∀ ψ : ⋀[ℂ]^(n + 1) (Y →₀ ℂ) →ₗ[ℂ] ℂ,
      (∀ (h : H) c, ψ (exteriorPower.map (n + 1) (Finsupp.lmapDomain ℂ ℂ (h • · : Y → Y)) c) = ψ c) →
      (∀ w : Fin (n + 2) → Y, ∑ i : Fin (n + 2), (-1 : ℂ) ^ (i : ℕ) *
        ψ (ιMulti ℂ (n + 1) fun j => single (w (i.succAbove j)) (1 : ℂ)) = 0) →
    ∀ (c : (Fin (n + 1) → Y) →₀ ℂ) (r : H × (Fin n → Y) →₀ ℂ),
      (∀ v ∈ c.support, Finset.univ.image v ∈ K.faces) →
      (∀ p ∈ r.support, Finset.univ.image p.2 ∈ insert ∅ K.faces) →
      (c.sum fun v a => a • ∑ i : Fin (n + 1), (-1 : ℂ) ^ (i : ℕ) •
        ιMulti ℂ n fun j => single (v (i.succAbove j)) (1 : ℂ)) =
      (r.sum fun p a => a • (ιMulti ℂ n (fun j => single (p.1 • p.2 j) (1 : ℂ)) -
        ιMulti ℂ n fun j => single (p.2 j) (1 : ℂ))) →
      ψ (c.sum fun v a => a • ιMulti ℂ (n + 1) fun j => single (v j) (1 : ℂ)) = 0

def H2 : Prop :=
  ∀ (D n : ℕ), 300 < D → 2 ≤ D → (4 * D ^ 3 + D + 3) ^ 2 ≤ n →
    ∀ (H Y X : Type) [Group H] [MulAction H Y] [Countable H] [Countable Y] [IsCancelSMul H Y]
      [TopologicalSpace X] [T2Space X] [CompactSpace X] [TotallyDisconnectedSpace X] [MulAction H X]
      [ContinuousConstSMul H X] [IsCancelSMul H X] [MeasurableSpace X] [BorelSpace X]
      (μ : Measure X), IsProbabilityMeasure μ → (∀ h : H, MeasurePreserving (h • · : X → X) μ μ) →
    ∀ Γ : SimpleGraph Y, Γ.Connected → (∀ y, (Γ.neighborSet y).Finite ∧ (Γ.neighborSet y).ncard ≤ D) →
      (∀ (h : H) (u v : Y), Γ.Adj (h • u) (h • v) ↔ Γ.Adj u v) →
    ∀ K : PreAbstractSimplicialComplex Y, (∀ (h : H), ∀ s ∈ K.faces, s.image (h • ·) ∈ K.faces) →
      (∀ s ∈ K.faces, ∃ σ ∈ K.faces, s ⊆ σ ∧ σ.card = n + 1 ∧ (Γ.induce (σ : Set Y)).Connected) →
      (∃ F : Finset (Finset Y), ∀ s ∈ K.faces, ∃ h : H, ∃ τ ∈ F, τ ∈ K.faces ∧ s = τ.image (h • ·)) →
    ∀ ψ : ⋀[ℂ]^(n + 1) (Y →₀ ℂ) →ₗ[ℂ] ℂ,
      (∀ (h : H) c, ψ (exteriorPower.map (n + 1) (Finsupp.lmapDomain ℂ ℂ (h • · : Y → Y)) c) = ψ c) →
      (∀ w : Fin (n + 2) → Y, ∑ i : Fin (n + 2), (-1 : ℂ) ^ (i : ℕ) *
        ψ (ιMulti ℂ (n + 1) fun j => single (w (i.succAbove j)) (1 : ℂ)) = 0) →
    ∀ (c : (Fin (n + 1) → Y) →₀ ℂ) (r : H × (Fin n → Y) →₀ ℂ),
      (∀ v ∈ c.support, Finset.univ.image v ∈ K.faces) →
      (∀ p ∈ r.support, Finset.univ.image p.2 ∈ insert ∅ K.faces) →
      (c.sum fun v a => a • ∑ i : Fin (n + 1), (-1 : ℂ) ^ (i : ℕ) •
        ιMulti ℂ n fun j => single (v (i.succAbove j)) (1 : ℂ)) =
      (r.sum fun p a => a • (ιMulti ℂ n (fun j => single (p.1 • p.2 j) (1 : ℂ)) -
        ιMulti ℂ n fun j => single (p.2 j) (1 : ℂ))) →
      ψ (c.sum fun v a => a • ιMulti ℂ (n + 1) fun j => single (v j) (1 : ℂ)) = 0

theorem main : H1 → H2 → OMA.R_Kaplansky_idempotent_conjecture_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 D n
  by_cases h : D ≤ 300
  · exact h1 D n h
  · exact h2 D n (Nat.lt_of_not_ge h)

end OMA.R_Kaplansky_idempotent_conjecture_R1_H2_R1_H1_R1_H1_R1
