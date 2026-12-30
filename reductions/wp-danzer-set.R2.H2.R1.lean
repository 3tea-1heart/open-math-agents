import OMAReductions.R_wp_danzer_set_R2

/-! Compactness transfer from finite polytope tests to a single locally finite hitting set. -/
-- Credit: @qixingyiguan
namespace OMA.R_wp_danzer_set_R2_H2_R1

open MeasureTheory Filter Topology

/-- A finite subset of limits in an open set can be witnessed simultaneously,
without collisions, by a single approximating configuration. -/
private theorem realize {E I : Type} [TopologicalSpace E] [T2Space E]
    (L : Filter I) [L.NeBot] (P : I → Finset E) (B : Set E) (ho : IsOpen B)
    (T : Finset E) (hb : (T : Set E) ⊆ B)
    (h : ∀ x : T, ∃ f : I → E, Tendsto f L (𝓝 (x : E)) ∧ ∀ᶠ t in L, f t ∈ P t) :
    ∃ t, ∃ Q : Finset E, Q ⊆ P t ∧ (Q : Set E) ⊆ B ∧ Q.card = T.card := by
  classical
  choose f hf hp using h
  have mem : ∀ᶠ t in L, ∀ x : T, f x t ∈ P t ∧ f x t ∈ B :=
    eventually_all.mpr fun x => (hp x).and ((hf x).eventually (ho.mem_nhds (hb x.property)))
  have sep : ∀ᶠ t in L, ∀ x y : T, f x t = f y t → x = y := by
    refine eventually_all.mpr fun x => eventually_all.mpr fun y => ?_
    by_cases e : x = y
    · exact Eventually.of_forall fun _ _ => e
    have neq : ∀ᶠ t in L, f x t ≠ f y t := by
      by_contra bad
      apply e
      exact Subtype.ext (tendsto_nhds_unique_of_frequently_eq (hf x) (hf y) bad)
    exact neq.mono fun _ hn he => (hn he).elim
  obtain ⟨t,hm,hs⟩ := (mem.and sep).exists
  refine ⟨t,Finset.univ.image (fun x : T => f x t),?_,?_,?_⟩
  · intro z hz
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hz
    exact (hm x).1
  · intro z hz
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hz
    exact (hm x).2
  · rw [Finset.card_image_of_injective _ (fun x y => hs x y)]
    simp

/-- Inner approximation at one fixed volume threshold. -/
def H1 : Prop :=
  ∀ d : ℕ, d % 2 ≠ 0 → 2 ≤ d → ∀ K : Set (EuclideanSpace ℝ (Fin d)),
    Convex ℝ K → IsCompact K → volume K = 1 →
    ∃ F : Finset (EuclideanSpace ℝ (Fin d)),
      convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d))) ⊆ K ∧
      1 / 2 ≤ volume (convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d))))

/-- Only finitely many tests at a time, with a constant independent of the test family. -/
def H2 : Prop :=
  ∀ d : ℕ, d % 2 ≠ 0 → 2 ≤ d → ∃ C : ℝ,
    ∀ T : Finset (Finset (EuclideanSpace ℝ (Fin d))),
    ∃ P : Finset (EuclideanSpace ℝ (Fin d)),
      (∀ F ∈ T, 1 / 2 ≤ volume (convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d)))) →
        ∃ x ∈ P, x ∈ convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d)))) ∧
      ∀ r : ℝ, 1 ≤ r → ∀ Q : Finset (EuclideanSpace ℝ (Fin d)), Q ⊆ P →
        (Q : Set (EuclideanSpace ℝ (Fin d))) ⊆ Metric.ball 0 r → (Q.card : ℝ) ≤ C * r ^ d

theorem main : H1 → H2 → OMA.R_wp_danzer_set_R2.H2 := by
  classical
  intro h1 h2 d hd hdim
  let E := EuclideanSpace ℝ (Fin d)
  let I := Finset (Finset E)
  obtain ⟨C,ht⟩ := h2 d hd hdim
  choose P hit bound using ht
  let U : Ultrafilter I := Ultrafilter.of atTop
  let L : Filter I := U
  let S : Set E := {x | ∃ f : I → E, Tendsto f L (𝓝 x) ∧ ∀ᶠ t in L, f t ∈ P t}
  refine ⟨S,?_,C,?_⟩
  · intro K hc hk hv
    obtain ⟨F,sub,vol⟩ := h1 d hd hdim K hc hk hv
    have tail : ∀ᶠ t in L, F ∈ t :=
      ((eventually_ge_atTop ({F} : I)).mono fun t h => h (Finset.mem_singleton_self F)).filter_mono
        (Ultrafilter.of_le _)
    have pick (t : I) : ∃ x : E, F ∈ t → x ∈ P t ∧ x ∈ K := by
      by_cases hh : F ∈ t
      · obtain ⟨x,hx,hf⟩ := hit t F hh vol
        exact ⟨x,fun _ => ⟨hx,sub hf⟩⟩
      · exact ⟨0,fun h => (hh h).elim⟩
    choose f hf using pick
    have both := tail.mono fun t h => hf t h
    obtain ⟨x,hx,lim⟩ := hk.ultrafilter_le_nhds' (U.map f) (both.mono fun _ h => h.2)
    exact ⟨x,⟨f,lim,both.mono fun _ h => h.1⟩,hx⟩
  · intro r hr
    let W := S ∩ Metric.ball 0 r
    have small (T : Finset E) (hT : (T : Set E) ⊆ W) : (T.card : ℝ) ≤ C * r ^ d := by
      obtain ⟨t,Q,hq,hb,eq⟩ := realize L P (Metric.ball 0 r) Metric.isOpen_ball T
        (fun _ h => (hT h).2) (fun x => (hT x.property).1)
      rw [← eq]
      exact bound t r hr Q hq hb
    have fin : W.Finite := by
      by_contra h
      obtain ⟨n,hn⟩ := exists_nat_gt (C * r ^ d)
      obtain ⟨T,hT,he⟩ := Set.Infinite.exists_subset_card_eq h n
      exact hn.not_ge (he ▸ small T hT)
    refine ⟨fin,?_⟩
    rw [Set.ncard_eq_toFinset_card _ fin]
    exact small fin.toFinset (by simp)

end OMA.R_wp_danzer_set_R2_H2_R1
