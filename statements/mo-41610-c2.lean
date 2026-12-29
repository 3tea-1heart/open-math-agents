-- corrects: mo-41610
import Mathlib

/-! Source: https://mathoverflow.net/questions/41610
A topological flow with monodromy h whose flow lines are integral curves of a nowhere-zero continuous vector field. -/
namespace OMA.S_mo_41610_c2

open scoped Manifold ContDiff

/-- All fibres are global sections, and g is the first positive return
on the fibre over b in the coordinates i. -/
def hasReturn {W L : Type*} [TopologicalSpace W] (p : W → Circle)
    (b : Circle) (i : L → W) (φ : Flow ℝ W) (g : L → L) : Prop :=
  (∀ z : Circle,
    IsLocalHomeomorph (fun a : ℝ × {w : W // p w = z} => φ a.1 a.2.val) ∧
    ∀ w : W, (∃ t : ℝ, t < 0 ∧ p (φ t w) = z) ∧
      (∃ t : ℝ, 0 < t ∧ p (φ t w) = z)) ∧
  ∀ x : L, ∃ t : ℝ, 0 < t ∧ φ t (i x) = i (g x) ∧
    ∀ s : ℝ, 0 < s → s < t → p (φ s (i x)) ≠ b

/-- A smooth circle fibration with a marked identification of one fibre. -/
def fibred {W L : Type*} [TopologicalSpace W] [TopologicalSpace L]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) W]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) L]
    (p : W → Circle) (b : Circle) (i : L → W) : Prop :=
  ∀ z : Circle, ∃ (U : Set Circle) (e : OpenPartialHomeomorph (Circle × L) W),
    IsOpen U ∧ z ∈ U ∧ e.source = {a | a.1 ∈ U} ∧ e.target = p ⁻¹' U ∧
    ContMDiffOn ((𝓡 1).prod (𝓡 2)) (𝓡 3) ∞ e e.source ∧
    ContMDiffOn (𝓡 3) ((𝓡 1).prod (𝓡 2)) ∞ e.symm e.target ∧
    (∀ a ∈ e.source, p (e a) = a.1) ∧
    (z = b → ∀ x : L, e (b, x) = i x)

theorem main :
    ∀ (W L : Type*) [TopologicalSpace W] [TopologicalSpace L]
      [T2Space W] [SecondCountableTopology W] [T2Space L] [SecondCountableTopology L]
      [Nonempty L] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) W]
      [ChartedSpace (EuclideanSpace ℝ (Fin 2)) L]
      [IsManifold (𝓡 3) ∞ W] [IsManifold (𝓡 2) ∞ L]
      (p : W → Circle) (b : Circle) (i : L → W) (φ : Flow ℝ W)
      (f : L ≃ₘ⟮𝓡 2, 𝓡 2⟯ L) (h : L ≃ₜ L),
    fibred p b i →
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun a : ℝ × W => φ a.1 a.2) →
    (∀ w : W, mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (fun t : ℝ => p (φ t w)) 0 ≠ 0) →
    hasReturn p b i φ f →
    (∃ H : (ℝ × L) ≃ₜ (ℝ × L), (∀ a, (H a).1 = a.1) ∧
      (∀ x, H (0, x) = (0, f x)) ∧ (∀ x, H (1, x) = (1, h x))) →
    ∃ (ψ : Flow ℝ W) (v : (w : W) → TangentSpace (𝓡 3) w),
      hasReturn p b i ψ h ∧
      Continuous (fun w : W => (⟨w, v w⟩ : TangentBundle (𝓡 3) W)) ∧
      (∀ w, v w ≠ 0) ∧
      ∀ w : W, ∃ r : ℝ ≃ₜ ℝ, StrictMono r ∧ r 0 = 0 ∧
        IsMIntegralCurveAt (I := 𝓡 3) (fun t => ψ (r t) w) v 0 := by sorry

end OMA.S_mo_41610_c2
