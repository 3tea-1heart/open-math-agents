import OMAReductions.R_mo_492925_R1_H2_R2
import Mathlib

-- Credit: @bigdegenenergy

open Set Filter Topology

namespace OMA.R_mo_492925_R1_H2_R2_H2_R1

private theorem derivativeEquiv {n : ℕ} (w : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ w.source)
    (hw : DifferentiableAt ℝ w x) (hs : DifferentiableAt ℝ w.symm (w x)) :
    ∃ L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n), HasFDerivAt w (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) x := by
  let A := fderiv ℝ w x
  let B := fderiv ℝ w.symm (w x)
  have ht := w.map_source hx
  have hl : B.comp A = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
    have hg : HasFDerivAt (w.symm ∘ w) (B.comp A) x :=
      hs.hasFDerivAt.comp x hw.hasFDerivAt
    have he : (w.symm ∘ w) =ᶠ[𝓝 x] id := by
      filter_upwards [w.open_source.mem_nhds hx] with y hy
      exact w.left_inv hy
    exact (hg.congr_of_eventuallyEq he.symm).unique (hasFDerivAt_id x)
  have hr : A.comp B = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
    have hw' : HasFDerivAt w A (w.symm (w x)) := by
      rw [w.left_inv hx]
      exact hw.hasFDerivAt
    have hg : HasFDerivAt (w ∘ w.symm) (A.comp B) (w x) :=
      hw'.comp (w x) hs.hasFDerivAt
    have he : (w ∘ w.symm) =ᶠ[𝓝 (w x)] id := by
      filter_upwards [w.open_target.mem_nhds ht] with y hy
      exact w.right_inv hy
    exact (hg.congr_of_eventuallyEq he.symm).unique (hasFDerivAt_id (w x))
  exact ⟨ContinuousLinearEquiv.equivOfInverse' A B hr hl, hw.hasFDerivAt⟩

def H1 : Prop :=
  ∀ (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)), IsProperMap f → IsLocalHomeomorph f →
    ∃ u : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n), (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) = f

/-- Construct a proper forward map with a local homeomorphism at each point.
Only the forward map and two forward C¹ germs require construction.
Global injectivity, surjectivity and all inverse regularity follow separately. -/
def H2 : Prop :=
  ∀ (n : ℕ) (w : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))),
    DifferentiableOn ℝ w w.source → DifferentiableOn ℝ w.symm w.target →
    ∀ K D : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → IsCompact D → K ⊆ w.source →
    (∀ y ∈ K ∩ D, ContDiffAt ℝ 1 w y) →
    ∃ f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n), IsProperMap f ∧ IsLocalHomeomorph f ∧
      (∀ x, ∃ L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n), HasFDerivAt f (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) x) ∧
      (∀ x ∈ D, ContDiffAt ℝ 1 f x) ∧
      ∀ x ∈ K, ContDiffAt ℝ 1 (f ∘ w.symm) (w x)

theorem main : H1 → H2 → OMA.R_mo_492925_R1_H2_R2.H2 := by
  intro h₁ h₂ n w hw hs K D hK hD hsrc hKD
  obtain ⟨f, hproper, hlocal, hderiv, hreg, hcomp⟩ :=
    h₂ n w hw hs K D hK hD hsrc (fun x hx => (hKD x hx).1)
  obtain ⟨u, hu⟩ := h₁ n f hproper hlocal
  have du (x : EuclideanSpace ℝ (Fin n)) : ∃ L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
      HasFDerivAt u (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) x := by
    rw [hu]
    exact hderiv x
  refine ⟨u, fun x => ?_, fun y => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨L, hL⟩ := du x
    exact hL.differentiableAt
  · obtain ⟨L, hL⟩ := du (u.symm y)
    exact (u.toOpenPartialHomeomorph.hasFDerivAt_symm (mem_univ y) hL).differentiableAt
  · have hc : ContDiffAt ℝ 1 u x := by rw [hu]; exact hreg x hx
    obtain ⟨L, hL⟩ := du x
    refine ⟨hc, u.toOpenPartialHomeomorph.contDiffAt_symm (f₀' := L) (mem_univ (u x)) ?_ ?_⟩
    · change HasFDerivAt u (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (u.symm (u x))
      rw [u.symm_apply_apply]
      exact hL
    · change ContDiffAt ℝ 1 u (u.symm (u x))
      rw [u.symm_apply_apply]
      exact hc
  · let v := w.symm.trans u.toOpenPartialHomeomorph
    have hxw := hsrc hx
    have hxt := w.map_source hxw
    have hvs : w x ∈ v.source := by
      simp [v, hxt]
    have hvx : v (w x) = u x := by
      change u (w.symm (w x)) = u x
      rw [w.left_inv hxw]
    have hvt : u x ∈ v.target := hvx ▸ v.map_source hvs
    have hvinv : v.symm (u x) = w x := by rw [← hvx, v.left_inv hvs]
    have hvc : ContDiffAt ℝ 1 v (w x) := by
      change ContDiffAt ℝ 1 (u ∘ w.symm) (w x)
      rw [hu]
      exact hcomp x hx
    obtain ⟨A, hA⟩ := derivativeEquiv w.symm hxt
      ((hs (w x) hxt).differentiableAt (w.open_target.mem_nhds hxt))
      (by rw [w.symm_symm, w.left_inv hxw]
          exact (hw x hxw).differentiableAt (w.open_source.mem_nhds hxw))
    obtain ⟨B, hB⟩ := du x
    have hB' : HasFDerivAt u (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (w.symm (w x)) := by
      rw [w.left_inv hxw]
      exact hB
    have hdv : HasFDerivAt v ((A.trans B : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
        (v.symm (u x)) := by
      rw [hvinv]
      exact hB'.comp (w x) hA
    refine ⟨v.contDiffAt_symm hvt hdv (hvinv.symm ▸ hvc), ?_⟩
    exact hvc

end OMA.R_mo_492925_R1_H2_R2_H2_R1
