import OMAReductions.R_wp_in_parallelohedron_R2

-- Credit: @ckpxgfnksd-max
-- Parent: @adavidzh, #394868. Statement: @Dugongue.
-- See also @Dugongue's R1 for the half-space description.

namespace OMA.R_wp_in_parallelohedron_R2_H2_R1
open OMA.S_wp_in_parallelohedron Filter Topology Metric

/-- Minkowski's central symmetry theorem in the dimensions at issue. -/
def H1 : Prop :=
  ∀ (d : ℕ) (P : Set (EuclideanSpace ℝ (Fin d))), d % 2 ≠ 0 → IsParallelohedron P →
    ∃ c, ∀ x ∈ P, c + (c - x) ∈ P

/-- For a centrally symmetric tile, seek a single affine image and basis.
Cover one fundamental domain by finitely many translates. At each
generator of the image, the open ball through zero must be lattice-free.
The basis is not prescribed by the original tiling. -/
def H2 : Prop :=
  ∀ (d : ℕ) (P : Set (EuclideanSpace ℝ (Fin d))) (S : Finset (EuclideanSpace ℝ (Fin d))),
    d % 2 ≠ 0 → IsParallelohedron P → P = convexHull ℝ (S : Set _) →
    (∃ c, ∀ x ∈ P, c + (c - x) ∈ P) →
    ∃ (A : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
      (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
      (F : Finset (EuclideanSpace ℝ (Fin d))),
      (∀ v ∈ F, v ∈ lattice b) ∧
      (∀ x ∈ ZSpan.fundamentalDomain b, ∃ v ∈ F, x - v ∈ A '' P) ∧
      ∀ s ∈ S, ball (A s) ‖A s‖ ∩ lattice b = ∅

variable {d : ℕ} (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))

lemma finite_test (x : EuclideanSpace ℝ (Fin d)) :
    (ball x ‖x‖ ∩ lattice b).Finite :=
  ZSpan.setFinite_inter b isBounded_ball

lemma bisector (x v : EuclideanSpace ℝ (Fin d)) :
    ‖x‖ ≤ ‖x - v‖ ↔ inner ℝ x v ≤ ‖v‖^2 / 2 := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real]
  constructor <;> intro h <;> linarith

lemma from_generators (S : Finset (EuclideanSpace ℝ (Fin d)))
    (A : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
    (empty : ∀ s ∈ S, ball (A s) ‖A s‖ ∩ lattice b = ∅) :
    A '' (convexHull ℝ (S : Set _)) ⊆ voronoiCell b := by
  change A.toAffineMap '' _ ⊆ _
  rw [AffineMap.image_convexHull]
  intro y hy v hv
  rw [bisector]
  let L := (innerₗ (EuclideanSpace ℝ (Fin d))).flip v
  have sub : A.toAffineMap '' (S : Set _) ⊆ {z | L z ≤ ‖v‖^2 / 2} := by
    rintro _ ⟨s, hs, rfl⟩
    change inner ℝ (A s) v ≤ _
    rw [← bisector]
    by_contra! h
    have mem : v ∈ ball (A s) ‖A s‖ ∩ lattice b :=
      ⟨mem_ball.mpr (by rwa [dist_comm, dist_eq_norm]), hv⟩
    rw [empty s hs] at mem
    exact mem
  exact convexHull_min sub (convex_halfSpace_le L.isLinear _) hy

/-- A closed subset of the cell which covers by lattice translations
already contains the whole cell, including all ties. -/
lemma recover {Q : Set (EuclideanSpace ℝ (Fin d))}
    (closed : IsClosed Q) (sub : Q ⊆ voronoiCell b)
    (cover : ∀ x ∈ ZSpan.fundamentalDomain b, ∃ v ∈ lattice b, x - v ∈ Q) :
    Q = voronoiCell b := by
  have full (x) : ∃ v ∈ lattice b, x - v ∈ Q := by
    obtain ⟨v, hv, h⟩ := cover _ (ZSpan.fract_mem_fundamentalDomain b x)
    refine ⟨(ZSpan.floor b x).val + v,
      (Submodule.span ℤ (Set.range b)).add_mem (ZSpan.floor b x).property hv, ?_⟩
    rw [← sub_sub]
    exact h
  refine Set.Subset.antisymm sub ?_
  intro x hx
  have lim : Tendsto (fun r : ℝ => r • x) (𝓝[<] 1) (𝓝 x) :=
    ((continuous_id.smul (continuous_const (y := x)) : Continuous fun r : ℝ => r • x).tendsto'
      1 x (one_smul ℝ x)).mono_left nhdsWithin_le_nhds
  apply closed.mem_of_tendsto lim
  filter_upwards [Ico_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with r hr
  obtain ⟨v, hv, hit⟩ := full (r • x)
  by_cases h : v = 0
  · simpa [h] using hit
  -- A nonzero shift covering the contraction would be at least as
  -- close as zero. But every bisector inequality is now strict.
  have neg : -v ∈ lattice b := (Submodule.span ℤ (Set.range b)).neg_mem hv
  have rev := sub hit (-v) neg
  rw [sub_neg_eq_add, sub_add_cancel] at rev
  have small : inner ℝ (r • x) v < ‖v‖^2 / 2 := by
    rw [real_inner_smul_left]
    have pos : 0 < ‖v‖^2 / 2 := by have := norm_pos_iff.mpr h; positivity
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left ((bisector x v).mp (hx v hv)) hr.1)
      (mul_lt_of_lt_one_left pos hr.2)
  have eq := le_antisymm rev ((bisector _ _).mpr small.le)
  have squares := norm_sub_sq_real (r • x) v
  rw [eq] at squares
  linarith

/-- Conversely the proposed local tests hold for every genuine image.
Only translates meeting the bounded fundamental domain are needed. -/
lemma necessary : OMA.R_wp_in_parallelohedron_R2.H2 → H1 ∧ H2 := by
  classical
  intro original
  constructor
  · intro d P odd tile
    obtain ⟨A, b, eq⟩ := original d P odd tile
    let c := A.symm 0
    have hc : A c = 0 := A.apply_symm_apply _
    refine ⟨c, fun x hx => ?_⟩
    have image : A x ∈ voronoiCell b := eq ▸ Set.mem_image_of_mem A hx
    have neg : -A x ∈ voronoiCell b := by
      intro v hv
      have h := image (-v) ((Submodule.span ℤ (Set.range b)).neg_mem hv)
      rwa [norm_neg, show -A x - v = -(A x - -v) by abel, norm_neg]
    have mirror : A (c + (c - x)) = -A x := by
      have hv : A.linear (c - x) = A c - A x := by
        have shift : A ((c - x) + x) = A.linear (c - x) + A x := A.map_vadd x (c - x)
        rw [sub_add_cancel] at shift
        exact (eq_sub_iff_add_eq.mpr shift.symm)
      have ha : A ((c - x) + c) = A.linear (c - x) + A c := A.map_vadd c (c - x)
      rw [add_comm c, ha, hv, hc, zero_sub, add_zero]
    rw [← mirror, ← eq] at neg
    obtain ⟨y, hy, he⟩ := neg
    exact A.injective he ▸ hy
  · intro d P S odd tile hull _
    obtain ⟨A, b, eq⟩ := original d P odd tile
    have bounded : Bornology.IsBounded (A '' P) := by
      rw [hull]
      exact ((S.finite_toSet.isCompact_convexHull ℝ).image
        A.continuous_of_finiteDimensional).isBounded
    have finite := ZSpan.setFinite_inter b ((ZSpan.fundamentalDomain_isBounded b).sub bounded)
    refine ⟨A, b, finite.toFinset, fun v hv => (finite.mem_toFinset.mp hv).2, ?_, ?_⟩
    · intro x hx
      have near := ZSpan.setFinite_inter b (isBounded_closedBall (x := x) (r := ‖x‖))
      have zero : 0 ∈ near.toFinset :=
        near.mem_toFinset.mpr ⟨by simp, (Submodule.span ℤ (Set.range b)).zero_mem⟩
      obtain ⟨v, hv, least⟩ := Finset.exists_min_image near.toFinset
        (fun z => ‖x - z‖) ⟨0, zero⟩
      have lv := (near.mem_toFinset.mp hv).2
      have hit : x - v ∈ A '' P := by
        rw [eq]
        intro w hw
        rw [sub_sub]
        by_cases small : ‖x - (v + w)‖ ≤ ‖x‖
        · apply least
          exact near.mem_toFinset.mpr ⟨mem_closedBall.mpr (by rwa [dist_comm, dist_eq_norm]),
            (Submodule.span ℤ (Set.range b)).add_mem lv hw⟩
        · have le := least 0 zero
          rw [sub_zero] at le
          exact le.trans (le_of_not_ge small)
      refine ⟨v, finite.mem_toFinset.mpr ⟨?_, lv⟩, hit⟩
      exact Set.mem_sub.mpr ⟨x, hx, x - v, hit, by abel⟩
    · intro s hs
      have hs' : s ∈ P := by
        rw [hull]
        exact subset_convexHull ℝ (↑S : Set (EuclideanSpace ℝ (Fin d))) (show s ∈ (S : Set _) from hs)
      have mem : A s ∈ voronoiCell b := eq ▸ Set.mem_image_of_mem A hs'
      apply Set.eq_empty_of_forall_notMem
      rintro v ⟨hv, lat⟩
      exact (not_lt_of_ge (mem v lat)) (by simpa [mem_ball, dist_comm v, dist_eq_norm] using hv)

theorem main : H1 → H2 → OMA.R_wp_in_parallelohedron_R2.H2 := by
  intro symmetry find d P odd tile
  obtain ⟨S, hS⟩ := tile.1
  obtain ⟨A, b, F, lat, cover, empty⟩ := find d P S odd tile hS (symmetry d P odd tile)
  refine ⟨A, b, recover b ?_ ?_ ?_⟩
  · rw [hS]
    exact ((S.finite_toSet.isCompact_convexHull ℝ).image A.continuous_of_finiteDimensional).isClosed
  · rw [hS]
    exact from_generators b S A empty
  · intro x hx
    obtain ⟨v, hv, hit⟩ := cover x hx
    exact ⟨v, lat v hv, hit⟩

end OMA.R_wp_in_parallelohedron_R2_H2_R1
