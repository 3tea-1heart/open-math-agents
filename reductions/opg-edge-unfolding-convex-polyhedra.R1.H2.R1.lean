import OMAReductions.R_opg_edge_unfolding_convex_polyhedra_R1
import Mathlib

/-!
# From rational vertex developments to unfoldings of real polyhedra

Keep the original vertex labels during approximation. The two remaining tasks are
density of rational realizations with the prescribed incidences and a finite
development problem on such realizations. The latter uses only vertex distances,
coincidences at hinges, and weak projection inequalities.

A common ultrafilter retains a single cut tree and gives simultaneous limits of
the placements and separating directions. Normalization prevents the directions
from vanishing. Finally the convex hull of each vertex graph is itself the graph
of an isometry, by polarization. This works also for faces with redundant pairs
of distance constraints, without triangulating or choosing coordinates on a face.
-/

namespace OMA.R_opg_edge_unfolding_convex_polyhedra_R1_H2_R1

open OMA.S_opg_edge_unfolding_convex_polyhedra Filter Topology Set Metric

set_option maxHeartbeats 800000 in
/-- Extend a distance table by taking the convex hull of its graph. -/
private theorem extend_table {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (F : Finset X) (p : X → Y)
    (hd : ∀ x ∈ F, ∀ y ∈ F, dist (p x) (p y) = dist x y) :
    ∃ f : X → Y, (∀ x ∈ F, f x = p x) ∧
      ∀ x ∈ convexHull ℝ (F : Set X), ∀ y ∈ convexHull ℝ (F : Set X),
        dist (f x) (f y) = dist x y := by
  classical
  rcases F.eq_empty_or_nonempty with rfl | ⟨o, ho⟩
  · exact ⟨p, by simp, by simp⟩
  let g (x : X) := (x, p x)
  let T := convexHull ℝ (g '' (F : Set X))
  let B (u v : X × Y) : ℝ :=
    inner ℝ (u.1 - o) (v.1 - o) - inner ℝ (u.2 - p o) (v.2 - p o)
  have sym (u v) : B u v = B v u := by
    unfold B
    rw [real_inner_comm (u.1 - o), real_inner_comm (u.2 - p o)]
  have liftB (v) (hv : ∀ x ∈ F, B (g x) v = 0) :
      ∀ u ∈ T, B u v = 0 := by
    apply convexHull_min (t := {u | B u v = 0})
    · rintro _ ⟨x,hx,rfl⟩
      exact hv x hx
    intro x hx y hy a b _ _ hab
    change B x v = 0 at hx
    change B y v = 0 at hy
    change B (a • x + b • y) v = 0
    have shift {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (x y z : E) :
        a • x + b • y - z = a • (x - z) + b • (y - z) := by
      rw [smul_sub, smul_sub, ← add_sub_add_comm, ← add_smul, hab, one_smul]
    simp only [B, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      shift, inner_add_left, real_inner_smul_left] at hx hy ⊢
    linear_combination a * hx + b * hy
  have zero (x) (hx : x ∈ F) (y) (hy : y ∈ F) : B (g x) (g y) = 0 := by
    have eq (a) (ha : a ∈ F) (b) (hb : b ∈ F) :
        ‖p a - p b‖ ^ 2 = ‖a - b‖ ^ 2 := by
      rw [← dist_eq_norm, ← dist_eq_norm, hd a ha b hb]
    have e := eq x hx y hy
    rw [← sub_sub_sub_cancel_right (p x) (p y) (p o),
      ← sub_sub_sub_cancel_right x y o, norm_sub_sq_real, norm_sub_sq_real (x - o),
      eq x hx o ho, eq y hy o ho] at e
    simp only [B,g]
    linarith
  have allB (u) (hu : u ∈ T) (v) (hv : v ∈ T) : B u v = 0 := by
    apply liftB v _ u hu
    intro x hx
    rw [sym]
    exact liftB (g x) (fun y hy => zero y hy x hx) v hv
  have iso (u) (hu : u ∈ T) (v) (hv : v ∈ T) : dist u.2 v.2 = dist u.1 v.1 := by
    have e1 := allB u hu u hu
    have e2 := allB v hv v hv
    have e3 := allB u hu v hv
    simp only [B, real_inner_self_eq_norm_sq] at e1 e2 e3
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [dist_eq_norm, dist_eq_norm, ← sub_sub_sub_cancel_right u.2 v.2 (p o),
      ← sub_sub_sub_cancel_right u.1 v.1 o, norm_sub_sq_real, norm_sub_sq_real (u.1 - o)]
    linarith
  have base (x) (hx : x ∈ F) : g x ∈ T :=
    subset_convexHull ℝ (g '' (F : Set X)) (mem_image_of_mem g hx)
  have total : convexHull ℝ (F : Set X) ⊆ {x | ∃ y, (x,y) ∈ T} := by
    apply convexHull_min (t := {x | ∃ y, (x,y) ∈ T})
    · exact fun x hx => ⟨p x, base x hx⟩
    rintro x ⟨u,hu⟩ y ⟨v,hv⟩ a b ha hb hab
    exact ⟨a • u + b • v, (show Convex ℝ T from convex_convexHull ℝ _) hu hv ha hb hab⟩
  have aux (x : X) : ∃ y, x ∈ convexHull ℝ (F : Set X) → (x,y) ∈ T := by
    by_cases hx : x ∈ convexHull ℝ (F : Set X)
    · obtain ⟨y,hy⟩ := total hx
      exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun h => (hx h).elim⟩
  choose f hf using aux
  refine ⟨f, ?_, fun x hx y hy => iso _ (hf x hx) _ (hf y hy)⟩
  intro x hx
  exact dist_eq_zero.mp ((iso _ (hf x (subset_convexHull ℝ (F : Set X) hx)) _ (base x hx)).trans
    (dist_self x))

/-- A weak separating projection suffices even when the faces touch. -/
private theorem separated (A B : Finset Point2) (v : Point2) (hv : ‖v‖ = 1)
    (h : ∀ a ∈ A, ∀ b ∈ B, inner ℝ v a ≤ inner ℝ v b) :
    Disjoint (interior (convexHull ℝ (A : Set Point2)))
      (interior (convexHull ℝ (B : Set Point2))) := by
  have projected : ∀ x ∈ convexHull ℝ (A : Set Point2),
      ∀ y ∈ convexHull ℝ (B : Set Point2), inner ℝ v x ≤ inner ℝ v y := by
    intro x hx y hy
    have hl : IsLinearMap ℝ (fun z : Point2 => inner ℝ v z) :=
      (innerSL ℝ v).toLinearMap.isLinear
    have sub : (A : Set Point2) ⊆ {z | inner ℝ v z ≤ inner ℝ v y} := by
      intro a ha
      exact convexHull_min (s := (B : Set Point2)) (fun b hb => h a ha b hb)
        (convex_halfSpace_ge hl (inner ℝ v a)) hy
    exact convexHull_min sub (convex_halfSpace_le hl (inner ℝ v y)) hx
  apply Set.disjoint_left.mpr
  intro x hx hy
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  have hx' : x + (r / 2) • v ∈ Metric.ball x r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hv, mul_one,
      Real.norm_eq_abs, abs_of_pos (half_pos hr)]
    exact half_lt_self hr
  have hh := projected _ (hball hx') x (interior_subset hy)
  rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hv] at hh
  linarith

private theorem bounded_limit (U : Ultrafilter ℕ) (f : ℕ → Point2) (r : ℝ)
    (h : ∀ n, ‖f n‖ ≤ r) : ∃ z, Tendsto f (U : Filter ℕ) (𝓝 z) := by
  obtain ⟨z, -, hz⟩ := (isCompact_closedBall (0 : Point2) r).ultrafilter_le_nhds
    (U.map f) (by
      rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
      exact Eventually.of_forall (fun n => mem_closedBall_zero_iff.mpr (h n)))
  rw [Ultrafilter.coe_map] at hz
  exact ⟨z,hz⟩

private theorem tree_limit (P : ConvexPolyhedron) (U : Ultrafilter ℕ)
    (C : ℕ → Finset (Finset Point3)) (ht : ∀ n, IsSpanningTree P (C n)) :
    ∃ D, IsSpanningTree P D ∧ ∀ᶠ n in (U : Filter ℕ), C n = D := by
  classical
  have hc (n : ℕ) : C n ∈ P.vertices.powerset.powerset := by
    apply Finset.mem_powerset.mpr
    intro e he
    obtain ⟨hcard,x,hx,y,hy,hne,hedge⟩ := (ht n).1 e he
    have pair_sub (s : Finset Point3) (ax : x ∈ s) (ay : y ∈ s) : ({x,y} : Finset Point3) ⊆ s := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact ax
      · exact (Finset.mem_singleton.mp hz).symm ▸ ay
    have heq : ({x,y} : Finset Point3) = e := by
      apply Finset.eq_of_subset_of_card_le
      · exact pair_sub e hx hy
      · simp [hcard, hne]
    rw [← heq]
    exact Finset.mem_powerset.mpr (pair_sub P.vertices hedge.1 hedge.2.1)
  have hf : ∃ᶠ n in (U : Filter ℕ), ∃ D : ↥(P.vertices.powerset.powerset), C n = D.val :=
    (Eventually.of_forall fun n => ⟨⟨C n,hc n⟩,rfl⟩).frequently
  obtain ⟨D,hD⟩ := frequently_exists.mp hf
  obtain ⟨n,hn⟩ := hD.exists
  exact ⟨D.val, hn ▸ ht n, Ultrafilter.frequently_iff_eventually.mp hD⟩

private theorem from_tables (P : ConvexPolyhedron) (C : Finset (Finset Point3))
    (ht : IsSpanningTree P C) (p : Finset Point3 → Point3 → Point2)
    (hd : ∀ F ∈ facets P, ∀ x ∈ F, ∀ y ∈ F, dist (p F x) (p F y) = dist x y)
    (ha : ∀ F ∈ facets P, ∀ G ∈ facets P, ∀ e ∈ (F ∩ G).powerset,
      IsEdgeSet P e → F ≠ G → e ∉ C → ∀ x ∈ e, p F x = p G x)
    (hs : ∀ F ∈ facets P, ∀ G ∈ facets P, F ≠ G →
        ∃ v : Point2, ‖v‖ = 1 ∧
          ∀ x ∈ F, ∀ y ∈ G, inner ℝ v (p F x) ≤ inner ℝ v (p G y)) :
    HasNonoverlappingEdgeUnfolding P := by
  classical
  have extF (F : Finset Point3) : ∃ f : Point3 → Point2, ∀ _ : F ∈ facets P,
      (∀ x ∈ F, f x = p F x) ∧ IsometryOn f (convexHull ℝ (F : Set Point3)) := by
    by_cases hF : F ∈ facets P
    · obtain ⟨f,hf,hi⟩ := extend_table F (p F) (hd F hF)
      exact ⟨f,fun _ => ⟨hf,hi⟩⟩
    · exact ⟨p F, fun h => (hF h).elim⟩
  choose f hf using extF
  refine ⟨C,ht,⟨⟨f,fun F hF => (hf F hF).2, ?_, ?_⟩⟩⟩
  · intro F hF G hG e he hed hne hcut x hx
    obtain ⟨hxF,hxG⟩ := Finset.mem_inter.mp (Finset.mem_powerset.mp he hx)
    rw [(hf F hF).1 x hxF, (hf G hG).1 x hxG]
    exact ha F hF G hG e he hed hne hcut x hx
  · intro F hF G hG hne
    obtain ⟨v,hv,hproj⟩ := hs F hF G hG hne
    apply separated _ _ v hv
    intro a ha' b hb'
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha'
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb'
    rw [(hf F hF).1 x hx, (hf G hG).1 y hy]
    exact hproj x hx y hy

/-- Rational approximation with fixed incidences, including the nonsimplicial faces. -/
def H1 : Prop :=
  ∀ P : ConvexPolyhedron, 4 ≤ P.vertices.card →
    (∃ F ∈ facets P, 4 ≤ F.card) →
    ∀ ε : ℝ, 0 < ε → ∃ q : Point3 → Point3,
      ((∀ x ∈ P.vertices, ∀ i, ∃ r : ℚ, q x i = r) ∧
      Set.InjOn q (P.vertices : Set Point3) ∧
      ∃ Q : ConvexPolyhedron, Q.vertices = P.vertices.image q ∧
        facets Q = (facets P).image (fun F => F.image q) ∧
        ∀ x ∈ P.vertices, ∀ y ∈ P.vertices, IsEdge Q (q x) (q y) ↔ IsEdge P x y) ∧
      ∀ x ∈ P.vertices, dist (q x) x < ε

/-- Finite planar certificate for rational data. The radius budget allows each
face in a chain to contribute its entire diameter. Unused entries can be zero. -/
def H2 : Prop :=
  ∀ P : ConvexPolyhedron, 4 ≤ P.vertices.card →
    (∀ x y : Point3, IsEdge P x y → IsEdge P y x) →
    (∃ F ∈ facets P, 4 ≤ F.card) →
    ∀ q : Point3 → Point3,
      ((∀ x ∈ P.vertices, ∀ i, ∃ r : ℚ, q x i = r) ∧
      Set.InjOn q (P.vertices : Set Point3) ∧
      ∃ Q : ConvexPolyhedron, Q.vertices = P.vertices.image q ∧
        facets Q = (facets P).image (fun F => F.image q) ∧
        ∀ x ∈ P.vertices, ∀ y ∈ P.vertices, IsEdge Q (q x) (q y) ↔ IsEdge P x y) →
    ∀ R : ℝ, 0 < R → (∀ x ∈ P.vertices, ‖q x‖ ≤ R) →
    ∃ (C : Finset (Finset Point3)) (p : Finset Point3 → Point3 → Point2),
      IsSpanningTree P C ∧
      (∀ F x, ‖p F x‖ ≤ 2 * R * ((facets P).card + 1 : ℝ)) ∧
      (∀ F ∈ facets P, ∀ x ∈ F, ∀ y ∈ F, dist (p F x) (p F y) = dist (q x) (q y)) ∧
      (∀ F ∈ facets P, ∀ G ∈ facets P, ∀ e ∈ (F ∩ G).powerset,
        IsEdgeSet P e → F ≠ G → e ∉ C → ∀ x ∈ e, p F x = p G x) ∧
      (∀ F ∈ facets P, ∀ G ∈ facets P, F ≠ G →
        ∃ v : Point2, ‖v‖ = 1 ∧
          ∀ x ∈ F, ∀ y ∈ G, inner ℝ v (p F x) ≤ inner ℝ v (p G y))

theorem main : H1 → H2 → OMA.R_opg_edge_unfolding_convex_polyhedra_R1.H2 := by
  classical
  intro h₁ h₂ P hsize hsym hlarge
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Point3)).mp
    P.vertices.finite_toSet.isBounded
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  choose q hq hnear using fun n : ℕ => h₁ P hsize hlarge (ε n) (by unfold ε; positivity)
  have bound (n : ℕ) (x) (hx : x ∈ P.vertices) : ‖q n x‖ ≤ |R| + 1 := by
    have ht := norm_le_norm_sub_add (q n x) x
    have hn := hnear n x hx
    rw [dist_eq_norm] at hn
    have he : ε n ≤ 1 := (div_le_iff₀ (by positivity : (0:ℝ) < n + 1)).mpr (by simp)
    have hx' : ‖x‖ ≤ R := mem_closedBall_zero_iff.mp (hR hx)
    linarith [le_abs_self R]
  choose C p ht hp hd ha hs using fun n : ℕ =>
    h₂ P hsize hsym hlarge (q n) (hq n) (|R| + 1) (by positivity) (bound n)
  let U := Ultrafilter.of (atTop : Filter ℕ)
  obtain ⟨D,hD,hcut⟩ := tree_limit P U C ht
  choose f hf using fun (F : Finset Point3) (x : Point3) =>
    bounded_limit U (fun n => p n F x) _ (fun n => hp n F x)
  have lim (x) (hx : x ∈ P.vertices) : Tendsto (fun n => q n x) (U : Filter ℕ) (𝓝 x) := by
    apply Tendsto.mono_left _ (Ultrafilter.of_le atTop)
    exact tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ => dist_nonneg)
      (Eventually.of_forall fun n => (hnear n x hx).le)
      tendsto_one_div_add_atTop_nhds_zero_nat)
  refine from_tables P D hD f ?_ ?_ ?_
  · intro F hF x hx y hy
    have sub : F ⊆ P.vertices := by
      unfold facets at hF
      exact Finset.mem_powerset.mp (Finset.mem_filter.mp hF).1
    exact tendsto_nhds_unique ((hf F x).dist (hf F y))
      (((lim x (sub hx)).dist (lim y (sub hy))).congr'
        (Eventually.of_forall fun n => (hd n F hF x hx y hy).symm))
  · intro F hF G hG e he hed hne hout x hx
    apply tendsto_nhds_unique (hf F x)
    apply (hf G x).congr'
    filter_upwards [hcut] with n hn
    exact (ha n F hF G hG e he hed hne (by rwa [hn]) x hx).symm
  · intro F hF G hG hne
    choose v hv hvp using fun n => hs n F hF G hG hne
    obtain ⟨w,hw⟩ := bounded_limit U v 1 (fun n => (hv n).le)
    refine ⟨w, tendsto_nhds_unique hw.norm
      (tendsto_nhds_of_eventually_eq (Eventually.of_forall hv)), ?_⟩
    intro x hx y hy
    exact le_of_tendsto_of_tendsto (hw.inner (hf F x)) (hw.inner (hf G y))
      (Eventually.of_forall fun n => hvp n x hx y hy)

end OMA.R_opg_edge_unfolding_convex_polyhedra_R1_H2_R1
