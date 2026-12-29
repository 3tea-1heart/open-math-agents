import OMAStatements.S_mo_417050_c2

namespace OMA.P_mo_417050_c2
open OMA.S_mo_417050_c2

lemma red_eq (H : Plane → Plane → Set Plane) (V : Set Plane) (t : Affine.Triangle ℝ Plane)
    (i : Fin 3) : reducedCell H V t i =
      ⋂ s ∈ {s ∈ V | ∀ m, s ≠ t.points m}, H (t.points i) s := by
  have h : (V \ {s | ∃ m : Fin 3, m ≠ i ∧ s = t.points m}) \ {t.points i} =
      {s ∈ V | ∀ m, s ≠ t.points m} := by
    ext s
    simp only [Set.mem_diff, Set.mem_setOf_eq, Set.mem_singleton_iff, not_exists, not_and]
    constructor
    · rintro ⟨⟨hs, h1⟩, h2⟩
      refine ⟨hs, fun m => ?_⟩
      by_cases hm : m = i
      · subst hm; exact h2
      · exact h1 m hm
    · rintro ⟨hs, h⟩
      exact ⟨⟨hs, fun m _ => h m⟩, h i⟩
  unfold reducedCell cell
  rw [h]

lemma dist_c (t : Affine.Triangle ℝ Plane) (i : Fin 3) :
    dist t.circumcenter (t.points i) = t.circumradius :=
  t.dist_circumcenter_eq_circumradius' i

lemma mem_del (V : Set Plane) (t : Affine.Triangle ℝ Plane) (hV : ∀ i, t.points i ∈ V) :
    t ∈ delaunay V ↔ ∀ s ∈ V, t.circumradius ≤ dist t.circumcenter s := by
  simp [delaunay, hV, Metric.mem_ball, dist_comm]

lemma mem_red (V : Set Plane) (t : Affine.Triangle ℝ Plane) (hV : ∀ i, t.points i ∈ V)
    (i : Fin 3) : t.circumcenter ∈ reducedCell closedHalf V t i ↔ t ∈ delaunay V := by
  rw [red_eq, mem_del V t hV]
  simp only [Set.mem_iInter, closedHalf, Set.mem_setOf_eq, dist_c]
  constructor
  · intro h s hs
    by_cases hm : ∃ m, s = t.points m
    · obtain ⟨m, rfl⟩ := hm
      exact (dist_c t m).ge
    · exact h s ⟨hs, fun m hm' => hm ⟨m, hm'⟩⟩
  · intro h s hs
    exact h s hs.1

lemma mem_red_open (V : Set Plane) (t : Affine.Triangle ℝ Plane) (hV : ∀ i, t.points i ∈ V)
    (hg : ∀ s ∈ V, dist s t.circumcenter = t.circumradius → ∃ m, s = t.points m)
    (i : Fin 3) : t.circumcenter ∈ reducedCell openHalf V t i ↔ t ∈ delaunay V := by
  rw [← mem_red V t hV i, red_eq, red_eq]
  simp only [Set.mem_iInter, closedHalf, openHalf, Set.mem_setOf_eq, dist_c]
  constructor
  · intro h s hs
    exact (h s hs).le
  · intro h s hs
    refine lt_of_le_of_ne (h s hs) fun he => ?_
    obtain ⟨m, hm⟩ := hg s hs.1 (by rw [dist_comm]; exact he.symm)
    exact hs.2 m hm

end OMA.P_mo_417050_c2

open OMA.S_mo_417050_c2 OMA.P_mo_417050_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_417050_c2.main := by
  intro V t hV
  refine ⟨fun H i => red_eq H V t i, ?_, ?_, ?_, fun hg => ⟨?_, ?_⟩⟩
  · rw [mem_del V t hV]
    simp only [cell, Set.mem_iInter, closedHalf, Set.mem_setOf_eq, dist_c]
    constructor
    · intro h i s hs
      exact h s hs.1
    · intro h s hs
      by_cases h0 : s = t.points 0
      · subst h0
        exact (dist_c t 0).ge
      · exact h 0 s ⟨hs, h0⟩
  · simp [Set.mem_iInter, mem_red V t hV]
  · simp [Set.mem_iUnion, mem_red V t hV]
  · simp [Set.mem_iInter, mem_red_open V t hV hg]
  · simp [Set.mem_iUnion, mem_red_open V t hV hg]
