import OMAReductions.R_arxiv_2011_07244_R1
import Mathlib

-- Credit: @bigdegenenergy

open Set Metric MeasureTheory OMA.S_arxiv_2011_07244
open scoped ContDiff

namespace OMA.R_arxiv_2011_07244_R1_H1_R1

def H1 : Prop :=
  ∀ K : Set Plane, IsUnitWidthBody K →
    ∃ c : Plane, ∃ u : Fin 3 → Plane,
      let r := inradius K
      ((∀ i, ‖u i‖ = 1) ∧ 0 ∈ convexHull ℝ (range u) ∧
        ∀ i j, (1 - r) * dist (u i) (u j) ≤ 1) ∧
      (⋃ i : Fin 3, {x : Plane | ∀ z : Plane,
        closedBall 0 r ⊆ closedBall z 1 →
        (1 - r) • u i ∈ closedBall z 1 → x ∈ closedBall z 1}) ⊆ (fun x => x + c) ⁻¹' K

-- Only the radius and three directions remain in the spectral comparison.
-- The angular gaps lie between twice the cap half-angle and its supplement.
def H2 : Prop :=
  ∀ (r : ℝ) (u w : Fin 3 → Plane),
    1 - 1 / Real.sqrt 3 ≤ r → r ≤ 1 / 2 →
    ((∀ i, ‖u i‖ = 1) ∧ 0 ∈ convexHull ℝ (range u) ∧
      ∀ i j, (1 - r) * dist (u i) (u j) ≤ 1) →
    (∀ i, ‖w i‖ = 1) →
    (∀ i j, i ≠ j → dist (w i) (w j) = Real.sqrt 3) →
    ∀ p : ℝ, 1 < p →
      let S (v : Fin 3 → Plane) := ⋃ i : Fin 3, {x : Plane | ∀ z : Plane,
        closedBall 0 r ⊆ closedBall z 1 →
        (1 - r) • v i ∈ closedBall z 1 → x ∈ closedBall z 1}
      firstEigenvalue (S u) p ≤ firstEigenvalue (S w) p

end OMA.R_arxiv_2011_07244_R1_H1_R1
namespace OMA.R_arxiv_2011_07244_R1_H1_R1

open OMA.R_arxiv_2011_07244_R1 (sharp_inradius_bounds trialValues_nonempty)

private theorem eigenvalue_le_of_translated_subset {A K : Set Plane} {c : Plane}
    (hsub : A ⊆ (fun x => x + c) ⁻¹' K) (hn : (interior A).Nonempty) (p : ℝ) :
    firstEigenvalue K p ≤ firstEigenvalue A p := by
  unfold firstEigenvalue
  apply le_csInf (trialValues_nonempty hn p)
  rintro q ⟨f, hf, hdiff, hs, rfl⟩
  let g (x : Plane) := f (x + -c)
  have hg : g ≠ 0 := by
    intro h
    apply hf
    funext x
    have hx := congrFun h (x + c)
    simpa [g, add_assoc] using hx
  have hgd : ContDiff ℝ ∞ g := hdiff.comp (by fun_prop)
  have hgs : tsupport g ⊆ interior K := by
    let e := Homeomorph.addRight (-c)
    have he : g = f ∘ e := rfl
    rw [he, tsupport_comp_eq_preimage]
    intro x hx
    have hx' := interior_mono hsub (hs hx)
    change e x ∈ interior ((Homeomorph.addRight c) ⁻¹' K) at hx'
    rw [← Homeomorph.preimage_interior] at hx'
    simpa [e, add_assoc] using hx'
  have heq : fderiv ℝ g = fun x => fderiv ℝ f (x + -c) := by
    funext x
    exact fderiv_comp_add_right (-c)
  have hval :
      (∫ x, ‖fderiv ℝ g x‖ ^ p) / (∫ x, |g x| ^ p) =
      (∫ x, ‖fderiv ℝ f x‖ ^ p) / (∫ x, |f x| ^ p) := by
    rw [heq]
    dsimp [g]
    rw [integral_add_right_eq_self (fun x => ‖fderiv ℝ f x‖ ^ p) (-c),
      integral_add_right_eq_self (fun x => |f x| ^ p) (-c)]
  exact csInf_le ⟨0, by
    rintro _ ⟨f, _, _, _, rfl⟩
    exact div_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)
      (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _)⟩ ⟨g, hg, hgd, hgs, hval.symm⟩

private theorem caps_interior {r : ℝ} (hr : 0 < r) (u : Fin 3 → Plane) :
    (interior (⋃ i : Fin 3, {x : Plane | ∀ z : Plane,
      closedBall 0 r ⊆ closedBall z 1 →
      (1 - r) • u i ∈ closedBall z 1 → x ∈ closedBall z 1})).Nonempty := by
  let S := ⋃ i : Fin 3, {x : Plane | ∀ z : Plane,
    closedBall 0 r ⊆ closedBall z 1 →
    (1 - r) • u i ∈ closedBall z 1 → x ∈ closedBall z 1}
  change (interior S).Nonempty
  have hsub : ball (0 : Plane) r ⊆ S := by
    unfold S
    intro x hx
    exact mem_iUnion.mpr ⟨0, fun c hc _ => hc (ball_subset_closedBall hx)⟩
  exact ⟨0, interior_mono hsub (by simpa [isOpen_ball.interior_eq] using hr)⟩

private theorem exists_equilateral :
    ∃ w : Fin 3 → Plane, (∀ i, ‖w i‖ = 1) ∧
      (∀ i j, i ≠ j → dist (w i) (w j) = Real.sqrt 3) := by
  let w : Fin 3 → Plane := ![WithLp.toLp 2 ![1, 0],
    WithLp.toLp 2 ![-(1/2), Real.sqrt 3/2], WithLp.toLp 2 ![-(1/2), -Real.sqrt 3/2]]
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsn : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg _
  refine ⟨w, ?_, ?_⟩
  · intro i
    fin_cases i <;>
      simp [w, EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] <;>
      try rw [← Real.sqrt_one] <;> congr 1 <;> nlinarith only [hs]
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      try simp at hij
    all_goals
      simp [w, dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      congr 1 <;> nlinarith only [hs]

theorem main : H1 → H2 → OMA.R_arxiv_2011_07244_R1.H1 := by
  intro h1 h2 K hK p hp
  obtain ⟨c, u, hu, hsub⟩ := h1 K hK
  obtain ⟨w, hw, hwside⟩ := exists_equilateral
  obtain ⟨hlo, hhi⟩ := sharp_inradius_bounds hK
  have hpos : 0 < inradius K := by
    have hs : 1 < Real.sqrt 3 := by
      nlinarith [Real.sqrt_nonneg 3, Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
    exact (sub_pos.mpr ((div_lt_one (by positivity)).2 hs)).trans_le hlo
  exact ⟨w, hw, hwside, (eigenvalue_le_of_translated_subset hsub (caps_interior hpos u) p).trans
    (h2 _ u w hlo hhi hu hw hwside p hp)⟩

end OMA.R_arxiv_2011_07244_R1_H1_R1
