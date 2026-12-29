import Mathlib

namespace OMA.S_mo_410326

open Set Metric
open scoped ContDiff

/-- 凸多面体边界的径向光滑化及其同伦。中心沿线段移动，整个柱体上的映射
是保持时间的同胚。任一边界单形（更一般地，任一凸子集）都包含在一个支撑
超平面内，在该超平面上径向投影有显式的光滑左逆，且两者关于时间也光滑。 -/
theorem main :
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (K : Set E), Convex ℝ K → IsCompact K →
    ∀ a ∈ interior K, ∀ b ∈ interior K,
    let c := fun t : ℝ => (1 - t) • a + t • b
    let F := fun p : ℝ × E => NormedSpace.normalize (p.2 - c p.1)
    (∃ H : (unitInterval × ↥(frontier K)) ≃ₜ (unitInterval × ↥(sphere (0 : E) 1)),
      ∀ (t : unitInterval) (x : frontier K),
        (H (t, x)).1 = t ∧ ((H (t, x)).2 : E) = F (t, x)) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ frontier K, ContDiffAt ℝ ∞ F (t, x)) ∧
    ∀ σ : Set E, Convex ℝ σ → σ ⊆ frontier K →
      ∃ (L : E →L[ℝ] ℝ) (r : ℝ),
        (∀ z ∈ interior K, L z < r) ∧ (∀ x ∈ σ, L x = r) ∧
        let G := fun p : ℝ × E => c p.1 + ((r - L (c p.1)) / L p.2) • p.2
        ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : E, L x = r →
          ContDiffAt ℝ ∞ G (t, F (t, x)) ∧ G (t, F (t, x)) = x := by sorry

end OMA.S_mo_410326
