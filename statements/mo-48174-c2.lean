-- corrects: mo-48174
import Mathlib

/-! Source: https://mathoverflow.net/questions/48174
Regularity of locally minimizing harmonic maps into SU(N), N ≥ 3, stated for maps on all of ℝ³
(a singular point on a smaller domain gives, by blow-up, a singular minimizing map on ℝ³). -/
namespace OMA.S_mo_48174_c2

open MeasureTheory
open scoped ContDiff

theorem main :
    ∀ N : ℕ, 3 ≤ N →
    let E := EuclideanSpace ℝ (Fin 3)
    let M := Matrix (Fin N) (Fin N) ℂ
    let admissible : (E → M) → (Fin 3 → E → M) → Prop := fun u D =>
      (∀ᵐ x ∂volume, u x ∈ Matrix.specialUnitaryGroup (Fin N) ℂ) ∧
      (∀ (a : E) (r : ℝ), 0 < r → ∀ i j : Fin N,
        MemLp (fun x => u x i j) 2 (volume.restrict (Metric.ball a r)) ∧
        ∀ k : Fin 3, MemLp (fun x => D k x i j) 2 (volume.restrict (Metric.ball a r))) ∧
      ∀ (k : Fin 3) (i j : Fin N) (φ : E → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
        (∫ x, (fderiv ℝ φ x (EuclideanSpace.single k (1 : ℝ))) • u x i j) =
          -(∫ x, φ x • D k x i j)
    let energy : (Fin 3 → E → M) → E → ℝ → ℝ := fun D a r =>
      ∫ x in Metric.ball a r, ∑ k : Fin 3, ∑ i : Fin N, ∑ j : Fin N, ‖D k x i j‖ ^ 2
    ∀ (u : E → M) (D : Fin 3 → E → M), admissible u D →
      (∀ (a : E) (r : ℝ), 0 < r → ∀ (v : E → M) (F : Fin 3 → E → M),
        admissible v F → (∀ᵐ x ∂volume, x ∉ Metric.ball a r → v x = u x) →
          energy D a r ≤ energy F a r) →
      ∃ w : E → M, w =ᵐ[volume] u ∧
        (∀ x, w x ∈ Matrix.specialUnitaryGroup (Fin N) ℂ) ∧
        ∀ i j : Fin N, AnalyticOnNhd ℝ (fun x => w x i j) Set.univ := by sorry

end OMA.S_mo_48174_c2
