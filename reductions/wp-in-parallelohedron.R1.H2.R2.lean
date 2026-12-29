import OMAReductions.R_wp_in_parallelohedron_R1
import Mathlib

-- Reduction wp-in-parallelohedron.R1.H2.R2
-- Credit: @TheBeems
-- Following the squared norm comparison in @Dugongue's parent R1.
-- A closed covering subset of the cell must be the entire cell:
-- every strict radial contraction has only the zero translate available.

namespace OMA.R_wp_in_parallelohedron_R1_H2_R2
open OMA.S_wp_in_parallelohedron Set

private theorem radial {d : ℕ} (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (Q : Set (EuclideanSpace ℝ (Fin d))) (closed : IsClosed Q)
    (inside : Q ⊆ voronoiCell b)
    (cover : ∀ x, ∃ v ∈ lattice b, x - v ∈ Q) : Q = voronoiCell b := by
  refine Set.Subset.antisymm inside ?_
  intro x hx
  have shrink (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : t • x ∈ Q := by
    obtain ⟨v, hv, hq⟩ := cover (t • x)
    by_cases zero : v = 0
    · simpa [zero] using hq
    have neg : -v ∈ lattice b := (Submodule.span ℤ (Set.range b)).neg_mem hv
    have rev : ‖t • x - v‖ ≤ ‖t • x‖ := by
      simpa only [sub_neg_eq_add, sub_add_cancel] using inside hq (-v) neg
    have a := (sq_le_sq₀ (norm_nonneg x) (norm_nonneg (x-v))).2 (hx v hv)
    have c := (sq_le_sq₀ (norm_nonneg (t • x - v)) (norm_nonneg (t • x))).2 rev
    rw [norm_sub_sq_real] at a
    rw [norm_sub_sq_real, inner_smul_left, RCLike.conj_to_real] at c
    have pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr zero)
    nlinarith [mul_le_mul_of_nonneg_left
      (show 2 * inner ℝ x v ≤ ‖v‖ ^ 2 by linarith) ht.1.le,
      mul_lt_mul_of_pos_right ht.2 pos]
  have cts : Continuous (fun t : ℝ => t • x) := by fun_prop
  have inc : Ioo (0 : ℝ) 1 ⊆ (fun t : ℝ => t • x) ⁻¹' Q := fun t ht => shrink t ht
  have full := closure_minimal inc (closed.preimage cts)
  rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)] at full
  have h : (1 : ℝ) • x ∈ Q := full (right_mem_Icc.mpr zero_le_one)
  simpa using h


def H1 : Prop :=
  ∀ d : ℕ, 6 ≤ d → ∀ P : Set (EuclideanSpace ℝ (Fin d)),
    IsParallelohedron P → (0 : EuclideanSpace ℝ (Fin d)) ∈ interior P →
    ∃ c : EuclideanSpace ℝ (Fin d), ∀ x ∈ P, c + c - x ∈ P

def H2 : Prop :=
  ∀ d : ℕ, 6 ≤ d → ∀ P : Set (EuclideanSpace ℝ (Fin d)),
    IsParallelohedron P → (0 : EuclideanSpace ℝ (Fin d)) ∈ interior P →
    ∀ c : EuclideanSpace ℝ (Fin d), (∀ x ∈ P, c + c - x ∈ P) →
    ∃ (A : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
      (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
      (S : Finset (EuclideanSpace ℝ (Fin d))),
      A '' P = convexHull ℝ (S : Set _) ∧
      (∀ y ∈ S, y ∈ voronoiCell b) ∧
      (∀ x, ∃ v ∈ lattice b, x - v ∈ A '' P)

theorem main : H1 → H2 → OMA.R_wp_in_parallelohedron_R1.H2 := by
  intro sym cert d hd props P hp ho
  obtain ⟨c, hc⟩ := sym d hd P hp ho
  obtain ⟨A, b, S, eq, inc, cover⟩ := cert d hd P hp ho c hc
  refine ⟨A, b, radial b (A '' P) ?_ ?_ cover⟩
  · rw [eq]
    exact (S.finite_toSet.isCompact_convexHull ℝ).isClosed
  · rw [eq]
    exact convexHull_min (fun y hy => inc y hy) (props b).2.1

end OMA.R_wp_in_parallelohedron_R1_H2_R2
