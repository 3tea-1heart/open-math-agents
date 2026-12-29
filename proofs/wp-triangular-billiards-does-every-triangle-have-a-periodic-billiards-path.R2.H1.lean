import OMAReductions.R_wp_triangular_billiards_does_every_triangle_have_a_periodic_billiards_path_R2

-- Proof of wp-triangular-billiards-does-every-triangle-have-a-periodic-billiards-path.R2.H1
-- Credit: @bigdegenenergy

/-!
# Periodic Billiard Paths in Non-Obtuse Triangles

* **Acute case**: Fagnano's orthic triangle (the feet of the altitudes) is a period-3 path.
* **Right case**: after moving the right angle to the origin, an explicit period-6 path bounces
  perpendicularly off the hypotenuse and reflects across both legs.
-/

section

open OMA.S_wp_triangular_billiards_does_every_triangle_have_a_periodic_billiards_path
  OMA.R_wp_triangular_billiards_does_every_triangle_have_a_periodic_billiards_path_R2

/-- Foot of the altitude from `x` onto the line `y z`. -/
noncomputable def altFoot (x y z : Plane) : Plane :=
  let r := inner ℝ (z - y) (x - y)
  let s := inner ℝ (x - z) (y - z)
  (s / (s + r)) • y + (r / (s + r)) • z

open Fin.CommRing in
/-- A billiard path given by one period, indexed by `Fin n`. -/
lemma path_of_fin {v : Fin 3 → Plane} {n : ℕ} [NeZero n] (q : Fin n → Plane) (s : Fin n → Fin 3)
    (hq : ∀ k, q k ∈ openSegment ℝ (sideEnds v (s k)).1 (sideEnds v (s k)).2)
    (hs : ∀ k, s (k + 1) ≠ s k)
    (h : ∀ k, ∃ t : ℝ, 0 < t ∧ q (k + 2) - q (k + 1) =
      t • reflectDir ((sideEnds v (s (k + 1))).2 - (sideEnds v (s (k + 1))).1) (q (k + 1) - q k)) :
    HasPeriodicBilliardPath v :=
  ⟨n, fun i => q i, fun i => s i, NeZero.pos n, fun i => by simp, fun i => hq _,
    fun i => by simpa using hs _, fun i => by simpa using h i⟩

/-- One reflection of Fagnano's path. -/
lemma bounce {x y z : Plane} (h0 : 0 < inner ℝ (y - x) (z - x)) (h1 : 0 < inner ℝ (z - y) (x - y))
    (h2 : 0 < inner ℝ (x - z) (y - z)) : ∃ t : ℝ, 0 < t ∧ altFoot y z x - altFoot x y z =
      t • reflectDir (z - y) (altFoot x y z - altFoot z x y) := by
  rw [← sub_add_cancel y x, ← sub_add_cancel z x] at *
  generalize y - x = a, z - x = b at *
  simp only [altFoot, reflectDir, add_sub_cancel_right, add_sub_add_right_eq_sub,
    sub_add_cancel_right, inner_sub_left, inner_sub_right, inner_add_left, inner_neg_left,
    inner_neg_right, real_inner_smul_left, real_inner_self_eq_norm_sq,
    real_inner_comm a b] at h0 h1 h2 ⊢
  generalize inner ℝ a b = p, ‖a‖ ^ 2 = A, ‖b‖ ^ 2 = B at *
  obtain ⟨r, hr, rfl⟩ := exists_pos_add_of_lt' (show p < A by linarith)
  obtain ⟨s, hs, rfl⟩ := exists_pos_add_of_lt' (show p < B by linarith)
  refine ⟨(p + r) * s / ((p + s) * r), by positivity, ?_⟩
  match_scalars <;> ring_nf <;> field_simp <;> ring

/-- Right triangle with the right angle at `v 0 = 0`. -/
lemma path_right (v : Fin 3 → Plane) (hv : AffineIndependent ℝ v) (hv0 : v 0 = 0)
    (ho : inner ℝ (v 1) (v 2) = 0) : HasPeriodicBilliardPath v := by
  have hpos (j : Fin 3) (hj : j ≠ 0) := norm_pos_iff.2 (hv0 ▸ hv.injective.ne hj)
  have hA := hpos 1 (by decide)
  have hB := hpos 2 (by decide)
  have hAB : 0 < ‖v 1‖ ^ 2 + ‖v 2‖ ^ 2 := by positivity
  set α := ‖v 1‖ ^ 2 / (‖v 1‖ ^ 2 + ‖v 2‖ ^ 2) with hα
  set β := ‖v 2‖ ^ 2 / (‖v 1‖ ^ 2 + ‖v 2‖ ^ 2) with hβ
  have hα0 : 0 < α := div_pos (pow_pos hA 2) hAB
  have hβ0 : 0 < β := div_pos (pow_pos hB 2) hAB
  have hαβ : α + β = 1 := by rw [← add_div, div_self hAB.ne']
  refine path_of_fin ![(β * (1 + α)) • v 1 + α ^ 2 • v 2, β • v 1, α • v 2,
    β ^ 2 • v 1 + (α * (1 + β)) • v 2, α • v 2, β • v 1] ![0, 2, 1, 0, 1, 2]
    (fun k => ?_) (by decide) (fun k => ?_)
  · have h1 : β • v 1 ∈ openSegment ℝ (sideEnds v 2).1 (sideEnds v 2).2 :=
      ⟨α, β, hα0, hβ0, hαβ, by simp [sideEnds, hv0]⟩
    have h2 : α • v 2 ∈ openSegment ℝ (sideEnds v 1).1 (sideEnds v 1).2 :=
      ⟨α, β, hα0, hβ0, hαβ, by simp [sideEnds, hv0]⟩
    fin_cases k
    exacts [⟨_, _, by positivity, by positivity, by nlinarith, rfl⟩, h1, h2,
      ⟨_, _, by positivity, by positivity, by nlinarith, rfl⟩, h2, h1]
  · refine ⟨![α⁻¹, β, 1, β⁻¹, α, 1] k, by fin_cases k <;> simp [hα0, hβ0], ?_⟩
    fin_cases k <;> simp [sideEnds, reflectDir, hv0, inner_add_left, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_comm (v 1) (v 2), ho] <;>
      match_scalars <;> simp [hα, hβ] <;> field_simp <;> ring

theorem OMA.solution :
    OMA.R_wp_triangular_billiards_does_every_triangle_have_a_periodic_billiards_path_R2.H1 := by
  intro v hv h
  by_cases ha : ∀ j : Fin 3, 0 < inner ℝ (v (j + 1) - v j) (v (j + 2) - v j)
  · have key (j : Fin 3) := And.intro (ha (j + 1)) (ha (j + 2))
    simp only [add_assoc, Fin.reduceAdd, add_zero] at key
    refine path_of_fin (fun j => altFoot (v j) (v (j + 1)) (v (j + 2))) id
      (fun j => mem_openSegment_iff_div.2 ⟨_, _, (key j).2, (key j).1, rfl⟩) (by simp)
      (fun j => ?_)
    simpa only [id, sideEnds, add_assoc, Fin.reduceAdd, add_zero] using
      bounce (ha (j + 1)) (key (j + 1)).1 (key (j + 1)).2
  · obtain ⟨j, hj⟩ := not_forall.1 ha
    refine hasPeriodicBilliardPath_cycle j (hasPeriodicBilliardPath_of_sub_const (v j)
      (path_right _ (affineIndependent_sub_const (affineIndependent_cycle hv j) _) (by simp) ?_))
    simpa [add_comm] using (h j).antisymm' (not_lt.1 hj)

end
