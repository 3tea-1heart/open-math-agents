-- Credit: @longvvy
import OMAReductions.R_lennard_jones_cluster_minimal_pair_distance_R3_H2_R2

/-!
Inversion puts all the disjoint half-unit balls into a ball of radius 2/5.
In units of the volume of a half-unit ball this bounds the sum of r⁻⁶ by
64/125. The points with axial projection at least 1/2 can be packed together
with their negatives, so their share is at most 32/125.

The factor multiplying r⁻⁶ in the force is at most 1/3 everywhere and at
most 1/18 below that projection threshold. This gives 112/1125 in total.
-/

open Finset
open scoped RealInnerProductSpace
open OMA.R_lennard_jones_cluster_minimal_pair_distance_R3 (inverted_budget whole_ball)

namespace LJTail

private abbrev Point := EuclideanSpace ℝ (Fin 3)

/-- The inverse sixth moment outside radius three, with arbitrary finite indices. -/
private lemma radial {ι : Type*} [Fintype ι] (x : ι → Point)
    (hr : ∀ a, 3 ≤ ‖x a‖) (sep : ∀ a b, a ≠ b → 1 ≤ dist (x a) (x b)) :
    (∑ a, (‖x a‖ ^ 6)⁻¹) ≤ 8 * (2/5 : ℝ)^3 := by
  let e := (Fintype.equivFin ι).symm
  have h1 (a) (_ : a ∈ univ) : 1 ≤ ‖x (e a)‖ := by linarith only [hr (e a)]
  have hd (a b) (hne : a ≠ b) := sep (e a) (e b) (e.injective.ne hne)
  rw [← e.sum_comp (fun a => (‖x a‖ ^ 6)⁻¹)]
  apply le_trans _ (inverted_budget univ (fun a => x (e a)) h1 hd (by norm_num : 0 < (2/5 : ℝ)))
  refine sum_le_sum fun a ha => whole_ball (x (e a)) (h1 a ha) ?_
  rw [inv_le_comm₀ (by linarith only [hr (e a)]) (by norm_num)]
  norm_num
  linarith only [hr (e a)]

/-- Across the two copies, the separation follows from the axial gap alone. -/
private lemma doubled {ι : Type*} [Fintype ι] (x : ι → Point) (u : Point) (hu : ‖u‖ = 1)
    (hr : ∀ a, 3 ≤ ‖x a‖) (sep : ∀ a b, a ≠ b → 1 ≤ dist (x a) (x b))
    (hp : ∀ a, 1/2 ≤ ⟪x a, u⟫) :
    2 * (∑ a, (‖x a‖ ^ 6)⁻¹) ≤ 8 * (2/5 : ℝ)^3 := by
  let z : ι ⊕ ι → Point := Sum.elim x (fun a => -x a)
  have cross (a b) : 1 ≤ dist (x a) (-x b) := by
    rw [dist_eq_norm, sub_neg_eq_add]
    have h := real_inner_le_norm (x a + x b) u
    rw [inner_add_left, hu, mul_one] at h
    linarith only [hp a, hp b, h]
  have hz : ∀ a, 3 ≤ ‖z a‖ := by
    rintro (a | a) <;> simpa [z] using hr a
  have hd : ∀ a b, a ≠ b → 1 ≤ dist (z a) (z b) := by
    rintro (a | a) (b | b) hne
    · exact sep a b (fun h => hne (congrArg Sum.inl h))
    · exact cross a b
    · rw [dist_comm]
      exact cross b a
    · change 1 ≤ dist (-x a) (-x b)
      rw [dist_neg_neg]
      exact sep a b (fun h => hne (congrArg Sum.inr h))
  simpa only [Fintype.sum_sum_type, z, Sum.elim_inl, Sum.elim_inr, norm_neg, two_mul]
    using radial z hz hd

private lemma term {r p : ℝ} (hr : 3 ≤ r) (hp : p ≤ r) :
    18 * (max 0 p / r^8) ≤ (r^6)⁻¹ + 5 * (if 1/2 ≤ p then (r^6)⁻¹ else 0) := by
  have hr0 : 0 < r := by linarith only [hr]
  by_cases h : 1/2 ≤ p
  · rw [if_pos h, max_eq_right (by linarith only [h] : 0 ≤ p)]
    field_simp
    linarith only [hp, mul_le_mul_of_nonneg_right hr hr0.le]
  · rw [if_neg h, mul_zero, add_zero]
    have hm : max 0 p ≤ 1/2 := max_le (by norm_num) (le_of_not_ge h)
    field_simp
    linarith only [hm, pow_le_pow_left₀ (by norm_num) hr 2]

private lemma bound {ι : Type*} (s : Finset ι) (x : ι → Point) (u : Point) (hu : ‖u‖ = 1)
    (hr : ∀ a ∈ s, 3 ≤ ‖x a‖) (sep : ∀ a b, a ≠ b → 1 ≤ dist (x a) (x b)) :
    (∑ a ∈ s, max 0 ⟪x a, u⟫ / ‖x a‖^8) ≤ (112 : ℝ)/1125 := by
  let t := s.filter fun a => 1/2 ≤ ⟪x a, u⟫
  have hd (v : Finset ι) (a b : v) (hne : a ≠ b) :=
    sep a b (fun h => hne (Subtype.ext h))
  have hall : (∑ a ∈ s, (‖x a‖ ^ 6)⁻¹) ≤ 8 * (2/5 : ℝ)^3 := by
    rw [← sum_coe_sort s]
    exact radial (fun a : s => x a) (fun a => hr a a.property) (hd s)
  have hhalf : 2 * (∑ a ∈ t, (‖x a‖ ^ 6)⁻¹) ≤ 8 * (2/5 : ℝ)^3 := by
    rw [← sum_coe_sort t]
    exact doubled (fun a : t => x a) u hu (fun a => hr a (mem_filter.mp a.property).1)
      (hd t) (fun a => (mem_filter.mp a.property).2)
  have hterm (a) (ha : a ∈ s) := term (hr a ha)
    (show ⟪x a, u⟫ ≤ ‖x a‖ by simpa only [hu, mul_one] using real_inner_le_norm (x a) u)
  have h := sum_le_sum hterm
  rw [← mul_sum, sum_add_distrib, ← mul_sum, ← sum_filter] at h
  linarith only [h, hall, hhalf]

end LJTail

theorem OMA.solution : OMA.R_lennard_jones_cluster_minimal_pair_distance_R3_H2_R2.H1 := by
  intro N y sep i j hij
  simp only [dist_eq_norm] at hij ⊢
  refine le_trans (LJTail.bound _ (fun b => y i - y b) _ hij ?_ ?_) (by norm_num)
  · exact fun b hb => (mem_filter.mp hb).2
  · intro a b hne
    rw [dist_sub_left]
    exact sep a b hne
