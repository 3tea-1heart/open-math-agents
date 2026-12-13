import OMAReductions.R_wp_shephard_s_problem_a_k_a_durer_s_conjecture_R1

/-!
# Shephard's problem (Dürer's conjecture): five vertices split by their Radon partition

Step `H2` of `wp-shephard-s-problem-a-k-a-durer-s-conjecture.R1` asks for a
non-overlapping edge unfolding of every convexly irreducible 3-polytope with at
least five vertices and the origin in its interior.

This reduction proves that five convexly independent points spanning a solid
have exactly two combinatorial shapes, read off from their Radon partition:

* partition 2 + 2: after relabelling, the segment `q 0 q 2` crosses the segment
  `q 1 q 3`, so the hull is a pyramid over the quadrilateral `q 0 q 1 q 2 q 3`
  with apex `q 4`;
* partition 3 + 2: after relabelling, the segment `q 3 q 4` crosses the triangle
  `q 0 q 1 q 2`, so the hull is a bipyramid over that triangle.

A 4 + 1 partition is impossible because the points are convexly independent.
The file also develops the planar and spatial tools that the explicit nets of
both shapes use: orthonormal frames and rigid-motion invariance of edge
unfoldings, tetrahedron faces, planar determinant estimates for hinged
triangles, and the exposed faces of the hull of five points.

What remains:

* `H1`: the quadrilateral pyramid (2 + 2 partition) has a net;
* `H2`: the triangular bipyramid (3 + 2 partition) has a net;
* `H3`: polytopes with six or seven vertices;
* `H4`: polytopes with at least eight vertices.

`H3` and `H4` are worded exactly as the vertex-count split of the sibling tree
`opg-d-urers-conjecture.R1.H2`, so progress transfers between the two trees.
-/
section Proof

open Set
open scoped RealInnerProductSpace
open OMA.S_wp_shephard_s_problem_a_k_a_durer_s_conjecture

/-! ### Part 1: Orthonormal frames and rigid-motion invariance of edge unfoldings -/

private structure OrthoFrame where
  p₀ : E3
  e₁ : E3
  e₂ : E3
  e₃ : E3
  he₁ : ‖e₁‖ = 1
  he₂ : ‖e₂‖ = 1
  he₃ : ‖e₃‖ = 1
  h12 : ⟪e₁, e₂⟫ = 0
  h13 : ⟪e₁, e₃⟫ = 0
  h23 : ⟪e₂, e₃⟫ = 0

private noncomputable def OrthoFrame.linFwd (F : OrthoFrame) : E3 →ₗ[ℝ] E3 where
  toFun x := !₂[⟪x, F.e₁⟫, ⟪x, F.e₂⟫, ⟪x, F.e₃⟫]
  map_add' x y := by
    ext i
    fin_cases i <;> simp [inner_add_left]
  map_smul' r x := by
    ext i
    fin_cases i <;> simp [inner_smul_left]

private noncomputable def OrthoFrame.linInv (F : OrthoFrame) : E3 →ₗ[ℝ] E3 where
  toFun y := y 0 • F.e₁ + y 1 • F.e₂ + y 2 • F.e₃
  map_add' y z := by
    simp only [PiLp.add_apply, add_smul]
    abel
  map_smul' r y := by
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, smul_add]

private lemma OrthoFrame.linFwd_linInv (F : OrthoFrame) (y : E3) :
    F.linFwd (F.linInv y) = y := by
  have h21 : ⟪F.e₂, F.e₁⟫ = 0 := by rw [real_inner_comm, F.h12]
  have h31 : ⟪F.e₃, F.e₁⟫ = 0 := by rw [real_inner_comm, F.h13]
  have h32 : ⟪F.e₃, F.e₂⟫ = 0 := by rw [real_inner_comm, F.h23]
  ext i
  fin_cases i
  · simp [OrthoFrame.linFwd, OrthoFrame.linInv, inner_add_left, inner_smul_left, F.he₁, h21, h31]
  · simp [OrthoFrame.linFwd, OrthoFrame.linInv, inner_add_left, inner_smul_left, F.h12, F.he₂, h32]
  · simp [OrthoFrame.linFwd, OrthoFrame.linInv, inner_add_left, inner_smul_left, F.h13, F.h23, F.he₃]

private lemma OrthoFrame.norm_linInv (F : OrthoFrame) (y : E3) :
    ‖F.linInv y‖ = ‖y‖ := by
  have h11 : ⟪F.e₁, F.e₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, F.he₁, one_pow]
  have h22 : ⟪F.e₂, F.e₂⟫ = 1 := by rw [real_inner_self_eq_norm_sq, F.he₂, one_pow]
  have h33 : ⟪F.e₃, F.e₃⟫ = 1 := by rw [real_inner_self_eq_norm_sq, F.he₃, one_pow]
  have h21 : ⟪F.e₂, F.e₁⟫ = 0 := by rw [real_inner_comm, F.h12]
  have h31 : ⟪F.e₃, F.e₁⟫ = 0 := by rw [real_inner_comm, F.h13]
  have h32 : ⟪F.e₃, F.e₂⟫ = 0 := by rw [real_inner_comm, F.h23]
  have hsq : ‖F.linInv y‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    change ⟪y 0 • F.e₁ + y 1 • F.e₂ + y 2 • F.e₃, y 0 • F.e₁ + y 1 • F.e₂ + y 2 • F.e₃⟫ =
      (y 0) ^ 2 + (y 1) ^ 2 + (y 2) ^ 2
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      conj_trivial, h11, h22, h33, F.h12, F.h13, F.h23, h21, h31, h32]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma OrthoFrame.linInv_linFwd (F : OrthoFrame) (x : E3) :
    F.linInv (F.linFwd x) = x := by
  have hinj : Function.Injective F.linInv :=
    Function.LeftInverse.injective F.linFwd_linInv
  have hsurj : Function.Surjective F.linInv :=
    LinearMap.injective_iff_surjective.mp hinj
  obtain ⟨y, rfl⟩ := hsurj x
  rw [F.linFwd_linInv]

private lemma OrthoFrame.norm_linFwd (F : OrthoFrame) (x : E3) :
    ‖F.linFwd x‖ = ‖x‖ := by
  rw [← F.norm_linInv (F.linFwd x), F.linInv_linFwd]

private noncomputable def OrthoFrame.linEquiv (F : OrthoFrame) : E3 ≃ₗ[ℝ] E3 :=
  LinearEquiv.ofLinearMap F.linFwd F.linInv
    (LinearMap.ext F.linFwd_linInv) (LinearMap.ext F.linInv_linFwd)

private noncomputable def OrthoFrame.fwd (F : OrthoFrame) (x : E3) : E3 :=
  F.linFwd (x - F.p₀)

private noncomputable def OrthoFrame.bwd (F : OrthoFrame) (y : E3) : E3 :=
  F.p₀ + F.linInv y

private lemma OrthoFrame.bwd_fwd (F : OrthoFrame) (x : E3) : F.bwd (F.fwd x) = x := by
  dsimp only [OrthoFrame.bwd, OrthoFrame.fwd]
  rw [F.linInv_linFwd]
  abel

private lemma OrthoFrame.fwd_bwd (F : OrthoFrame) (y : E3) : F.fwd (F.bwd y) = y := by
  dsimp only [OrthoFrame.bwd, OrthoFrame.fwd]
  have h : F.p₀ + F.linInv y - F.p₀ = F.linInv y := by abel
  rw [h, F.linFwd_linInv]

private lemma OrthoFrame.fwd_injective (F : OrthoFrame) : Function.Injective F.fwd :=
  Function.LeftInverse.injective F.bwd_fwd

private lemma OrthoFrame.fwd_sub (F : OrthoFrame) (x y : E3) :
    F.fwd x - F.fwd y = F.linFwd (x - y) := by
  dsimp only [OrthoFrame.fwd]
  rw [← map_sub]
  congr 1
  abel

private lemma OrthoFrame.bwd_sub (F : OrthoFrame) (x y : E3) :
    F.bwd x - F.bwd y = F.linInv (x - y) := by
  dsimp only [OrthoFrame.bwd]
  rw [map_sub]
  abel

private lemma OrthoFrame.dist_fwd (F : OrthoFrame) (x y : E3) :
    dist (F.fwd x) (F.fwd y) = dist x y := by
  rw [dist_eq_norm, dist_eq_norm, F.fwd_sub, F.norm_linFwd]

private lemma OrthoFrame.dist_bwd (F : OrthoFrame) (x y : E3) :
    dist (F.bwd x) (F.bwd y) = dist x y := by
  rw [dist_eq_norm, dist_eq_norm, F.bwd_sub, F.norm_linInv]

private noncomputable def OrthoFrame.fwdAffine (F : OrthoFrame) : E3 →ᵃ[ℝ] E3 where
  toFun := F.fwd
  linear := F.linFwd
  map_vadd' p v := by
    change F.linFwd ((v + p) - F.p₀) = F.linFwd v + F.linFwd (p - F.p₀)
    rw [← map_add]
    congr 1
    abel

private lemma OrthoFrame.bwd_image_fwd_image (F : OrthoFrame) (A : Set E3) :
    F.bwd '' (F.fwd '' A) = A := by
  rw [Set.image_image]
  simp [F.bwd_fwd]

private lemma OrthoFrame.fwd_image_bwd_image (F : OrthoFrame) (A : Set E3) :
    F.fwd '' (F.bwd '' A) = A := by
  rw [Set.image_image]
  simp [F.fwd_bwd]

private lemma OrthoFrame.image_convexHull (F : OrthoFrame) (A : Set E3) :
    F.fwd '' convexHull ℝ A = convexHull ℝ (F.fwd '' A) :=
  AffineMap.image_convexHull F.fwdAffine A

private lemma OrthoFrame.isExposed_image_iff (F : OrthoFrame) (P A : Set E3) :
    IsExposed ℝ (F.fwd '' P) (F.fwd '' A) ↔ IsExposed ℝ P A := by
  constructor
  · intro hexp hA
    obtain ⟨l', hl'⟩ := hexp (hA.image F.fwd)
    let l : StrongDual ℝ E3 := l'.comp F.linFwd.toContinuousLinearMap
    refine ⟨l, ?_⟩
    have hl_diff : ∀ x y : E3, l x - l y = l' (F.fwd x) - l' (F.fwd y) := by
      intro x y
      change l' (F.linFwd x) - l' (F.linFwd y) = l' (F.fwd x) - l' (F.fwd y)
      rw [← l'.map_sub, ← F.linFwd.map_sub, ← F.fwd_sub, l'.map_sub]
    ext x
    constructor
    · intro hxA
      have hfx : F.fwd x ∈ F.fwd '' A := ⟨x, hxA, rfl⟩
      rw [hl'] at hfx
      refine ⟨(F.fwd_injective.mem_set_image).mp hfx.1, fun y hyP => ?_⟩
      have hle := hfx.2 (F.fwd y) ⟨y, hyP, rfl⟩
      have hd := hl_diff x y
      linarith
    · rintro ⟨hxP, hmax⟩
      have hmem : F.fwd x ∈ {z | z ∈ F.fwd '' P ∧ ∀ w ∈ F.fwd '' P, l' w ≤ l' z} := by
        refine ⟨⟨x, hxP, rfl⟩, ?_⟩
        rintro _ ⟨y, hyP, rfl⟩
        have hle := hmax y hyP
        have hd := hl_diff x y
        linarith
      rw [← hl'] at hmem
      exact (F.fwd_injective.mem_set_image).mp hmem
  · intro hexp hA'
    have hA : A.Nonempty := by
      obtain ⟨_, x, hx, rfl⟩ := hA'
      exact ⟨x, hx⟩
    obtain ⟨l, hl⟩ := hexp hA
    let l' : StrongDual ℝ E3 := l.comp F.linInv.toContinuousLinearMap
    refine ⟨l', ?_⟩
    have hl'_diff : ∀ x y : E3, l' (F.fwd x) - l' (F.fwd y) = l x - l y := by
      intro x y
      change l (F.linInv (F.fwd x)) - l (F.linInv (F.fwd y)) = l x - l y
      rw [← l.map_sub, ← F.linInv.map_sub, F.fwd_sub, F.linInv_linFwd, l.map_sub]
    ext z
    constructor
    · rintro ⟨x, hxA, rfl⟩
      rw [hl] at hxA
      refine ⟨⟨x, hxA.1, rfl⟩, ?_⟩
      rintro _ ⟨y, hyP, rfl⟩
      have hle := hxA.2 y hyP
      have hd := hl'_diff x y
      linarith
    · rintro ⟨⟨x, hxP, rfl⟩, hmax⟩
      refine ⟨x, ?_, rfl⟩
      rw [hl]
      refine ⟨hxP, fun y hyP => ?_⟩
      have hle := hmax (F.fwd y) ⟨y, hyP, rfl⟩
      have hd := hl'_diff x y
      linarith

private lemma OrthoFrame.vectorSpan_image (F : OrthoFrame) (A : Set E3) :
    vectorSpan ℝ (F.fwd '' A) = Submodule.map F.linFwd (vectorSpan ℝ A) := by
  rw [vectorSpan_def, vectorSpan_def, Submodule.map_span]
  congr 1
  ext w
  simp only [Set.mem_image, Set.mem_vsub, vsub_eq_sub]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨x - y, ⟨x, hx, y, hy, rfl⟩, (F.fwd_sub x y).symm⟩
  · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    exact ⟨F.fwd x, ⟨x, hx, rfl⟩, F.fwd y, ⟨y, hy, rfl⟩, F.fwd_sub x y⟩

private lemma OrthoFrame.finrank_vectorSpan_image (F : OrthoFrame) (A : Set E3) :
    Module.finrank ℝ (vectorSpan ℝ (F.fwd '' A)) = Module.finrank ℝ (vectorSpan ℝ A) := by
  rw [F.vectorSpan_image]
  exact F.linEquiv.finrank_map_eq (vectorSpan ℝ A)

private lemma OrthoFrame.mem_faces_image_iff (F : OrthoFrame) (P A : Set E3) (k : ℕ) :
    F.fwd '' A ∈ faces (F.fwd '' P) k ↔ A ∈ faces P k := by
  dsimp only [faces]
  change (IsExposed ℝ (F.fwd '' P) (F.fwd '' A) ∧ (F.fwd '' A).Nonempty ∧
    Module.finrank ℝ (vectorSpan ℝ (F.fwd '' A)) = k) ↔
    (IsExposed ℝ P A ∧ A.Nonempty ∧ Module.finrank ℝ (vectorSpan ℝ A) = k)
  rw [F.isExposed_image_iff, F.finrank_vectorSpan_image, Set.image_nonempty]

private lemma OrthoFrame.affineSpan_mem_iff (F : OrthoFrame) (A : Set E3) (x : E3) :
    F.fwd x ∈ affineSpan ℝ (F.fwd '' A) ↔ x ∈ affineSpan ℝ A := by
  have h1 : (F.fwd '' (affineSpan ℝ A : Set E3)) = (affineSpan ℝ (F.fwd '' A) : Set E3) := by
    simpa [OrthoFrame.fwdAffine] using
      congrArg (fun S : AffineSubspace ℝ E3 => (S : Set E3)) (AffineSubspace.map_span F.fwdAffine A)
  change F.fwd x ∈ (affineSpan ℝ (F.fwd '' A) : Set E3) ↔ x ∈ (affineSpan ℝ A : Set E3)
  rw [← h1]
  exact F.fwd_injective.mem_set_image

private lemma OrthoFrame.image_intrinsicInterior (F : OrthoFrame) (A : Set E3) :
    F.fwd '' intrinsicInterior ℝ A = intrinsicInterior ℝ (F.fwd '' A) := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨y, hy_int, rfl⟩ := mem_intrinsicInterior.mp hx
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy_int)
    have hfy_span : F.fwd (y : E3) ∈ affineSpan ℝ (F.fwd '' A) :=
      (F.affineSpan_mem_iff A (y : E3)).mpr y.2
    refine mem_intrinsicInterior.mpr ⟨⟨F.fwd (y : E3), hfy_span⟩, ?_, rfl⟩
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
    refine ⟨r, hr, fun w hw => ?_⟩
    have hbw_span : F.bwd (w : E3) ∈ affineSpan ℝ A := by
      rw [← F.affineSpan_mem_iff A (F.bwd (w : E3)), F.fwd_bwd]
      exact w.2
    have hdist : dist (⟨F.bwd (w : E3), hbw_span⟩ : affineSpan ℝ A) y < r := by
      change dist (F.bwd (w : E3)) (y : E3) < r
      rw [← F.dist_fwd, F.fwd_bwd]
      exact Metric.mem_ball.mp hw
    have hmemA : F.bwd (w : E3) ∈ A := hball (Metric.mem_ball.mpr hdist)
    change (w : E3) ∈ F.fwd '' A
    exact ⟨F.bwd (w : E3), hmemA, F.fwd_bwd (w : E3)⟩
  · intro hz
    obtain ⟨y', hy'_int, rfl⟩ := mem_intrinsicInterior.mp hz
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy'_int)
    have hby_span : F.bwd (y' : E3) ∈ affineSpan ℝ A := by
      rw [← F.affineSpan_mem_iff A (F.bwd (y' : E3)), F.fwd_bwd]
      exact y'.2
    refine ⟨F.bwd (y' : E3), ?_, F.fwd_bwd (y' : E3)⟩
    refine mem_intrinsicInterior.mpr ⟨⟨F.bwd (y' : E3), hby_span⟩, ?_, rfl⟩
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
    refine ⟨r, hr, fun w hw => ?_⟩
    have hfw_span : F.fwd (w : E3) ∈ affineSpan ℝ (F.fwd '' A) :=
      (F.affineSpan_mem_iff A (w : E3)).mpr w.2
    have hdist : dist (⟨F.fwd (w : E3), hfw_span⟩ : affineSpan ℝ (F.fwd '' A)) y' < r := by
      change dist (F.fwd (w : E3)) (y' : E3) < r
      rw [← F.dist_bwd, F.bwd_fwd]
      exact Metric.mem_ball.mp hw
    have hmemFA : F.fwd (w : E3) ∈ F.fwd '' A := hball (Metric.mem_ball.mpr hdist)
    exact (F.fwd_injective.mem_set_image).mp hmemFA

private lemma OrthoFrame.hasUnfolding_of_image (F : OrthoFrame) (P : Set E3)
    (hP' : HasNonOverlappingEdgeUnfolding (F.fwd '' P)) :
    HasNonOverlappingEdgeUnfolding P := by
  obtain ⟨U', φ', hU'_sub, htree', hisom', hglue', hdisj'⟩ := hP'
  let U : Set (Set E3) := (fun E' => F.bwd '' E') '' U'
  let φ : Set E3 → E3 → E2 := fun G x => φ' (F.fwd '' G) (F.fwd x)
  have hmemU : ∀ E : Set E3, E ∈ U ↔ F.fwd '' E ∈ U' := by
    intro E
    constructor
    · rintro ⟨E', hE', rfl⟩
      rwa [F.fwd_image_bwd_image]
    · intro hFE
      exact ⟨F.fwd '' E, hFE, F.bwd_image_fwd_image E⟩
  refine ⟨U, φ, ?_, ?_, ?_, ?_, ?_⟩
  · intro E hE
    rw [← F.mem_faces_image_iff P E 1]
    exact hU'_sub ((hmemU E).mp hE)
  · let eFacets : faces P 2 ≃ faces (F.fwd '' P) 2 :=
      { toFun := fun G => ⟨F.fwd '' G.1, (F.mem_faces_image_iff P G.1 2).mpr G.2⟩
        invFun := fun G' =>
          ⟨F.bwd '' G'.1, by
            rw [← F.mem_faces_image_iff P (F.bwd '' G'.1) 2, F.fwd_image_bwd_image]
            exact G'.2⟩
        left_inv := fun G => Subtype.ext (F.bwd_image_fwd_image G.1)
        right_inv := fun G' => Subtype.ext (F.fwd_image_bwd_image G'.1) }
    let iso :
        SimpleGraph.fromRel (fun G₁ G₂ : faces P 2 => (G₁ : Set E3) ∩ G₂ ∈ U) ≃g
        SimpleGraph.fromRel (fun G₁' G₂' : faces (F.fwd '' P) 2 => (G₁' : Set E3) ∩ G₂' ∈ U') :=
      { toEquiv := eFacets
        map_rel_iff' := by
          intro G₁ G₂
          rw [SimpleGraph.fromRel_adj, SimpleGraph.fromRel_adj, eFacets.injective.ne_iff]
          have hinter1 : ((eFacets G₁ : Set E3) ∩ (eFacets G₂ : Set E3)) = F.fwd '' (G₁.1 ∩ G₂.1) :=
            (Set.image_inter F.fwd_injective).symm
          have hinter2 : ((eFacets G₂ : Set E3) ∩ (eFacets G₁ : Set E3)) = F.fwd '' (G₂.1 ∩ G₁.1) :=
            (Set.image_inter F.fwd_injective).symm
          rw [hinter1, hinter2, ← hmemU, ← hmemU] }
    exact iso.isTree_iff.mpr htree'
  · intro G hG x hx y hy
    dsimp only [φ]
    rw [hisom' (F.fwd '' G) ((F.mem_faces_image_iff P G 2).mpr hG)
      (F.fwd x) ⟨x, hx, rfl⟩ (F.fwd y) ⟨y, hy, rfl⟩, F.dist_fwd]
  · intro G₁ hG₁ G₂ hG₂ hU12 x hx
    dsimp only [φ]
    have hFG_inter : (F.fwd '' G₁) ∩ (F.fwd '' G₂) = F.fwd '' (G₁ ∩ G₂) :=
      (Set.image_inter F.fwd_injective).symm
    refine hglue' (F.fwd '' G₁) ((F.mem_faces_image_iff P G₁ 2).mpr hG₁)
      (F.fwd '' G₂) ((F.mem_faces_image_iff P G₂ 2).mpr hG₂) ?_ (F.fwd x) ?_
    · rw [hFG_inter]
      exact (hmemU (G₁ ∩ G₂)).mp hU12
    · rw [hFG_inter]
      exact ⟨x, hx, rfl⟩
  · intro G₁ hG₁ G₂ hG₂ hne
    have hne' : F.fwd '' G₁ ≠ F.fwd '' G₂ := by
      intro heq
      apply hne
      rw [← F.bwd_image_fwd_image G₁, heq, F.bwd_image_fwd_image G₂]
    have himg : ∀ G : Set E3, φ G '' intrinsicInterior ℝ G =
        φ' (F.fwd '' G) '' intrinsicInterior ℝ (F.fwd '' G) := by
      intro G
      dsimp only [φ]
      rw [← Set.image_image, F.image_intrinsicInterior]
    rw [himg G₁, himg G₂]
    exact hdisj' (F.fwd '' G₁) ((F.mem_faces_image_iff P G₁ 2).mpr hG₁)
      (F.fwd '' G₂) ((F.mem_faces_image_iff P G₂ 2).mpr hG₂) hne'

private lemma gram_schmidt_three (p₀ : E3) {u v w : E3}
    (hlin : LinearIndependent ℝ ![u, v, w]) :
    ∃ (F : OrthoFrame) (L x₂ y₂ x₃ y₃ z₃ : ℝ),
      F.p₀ = p₀ ∧ 0 < L ∧ 0 < y₂ ∧ 0 < z₃ ∧
      F.fwd p₀ = !₂[0, 0, 0] ∧
      F.fwd (p₀ + u) = !₂[L, 0, 0] ∧
      F.fwd (p₀ + v) = !₂[x₂, y₂, 0] ∧
      F.fwd (p₀ + w) = !₂[x₃, y₃, z₃] := by
  have hu_ne : u ≠ 0 := fun h => hlin.ne_zero (0 : Fin 3) (by simpa using h)
  let L : ℝ := ‖u‖
  have hL_pos : 0 < L := norm_pos_iff.mpr hu_ne
  let e₁ : E3 := L⁻¹ • u
  have he₁_norm : ‖e₁‖ = 1 := by
    dsimp only [e₁]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hL_pos)),
        inv_mul_cancel₀ (ne_of_gt hL_pos)]
  have he₁_self : ⟪e₁, e₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he₁_norm, one_pow]
  let x₂ : ℝ := ⟪v, e₁⟫
  let v' : E3 := v - x₂ • e₁
  have hv'_ne : v' ≠ 0 := by
    intro h0
    have hcomb : ∑ i : Fin 3, (![-x₂ * L⁻¹, (1 : ℝ), 0] i) • (![u, v, w] i) = 0 := by
      rw [Fin.sum_univ_three]
      change (-x₂ * L⁻¹) • u + (1 : ℝ) • v + (0 : ℝ) • w = 0
      rw [one_smul, zero_smul, add_zero, mul_smul, neg_smul]
      change -(x₂ • e₁) + v = 0
      have : -(x₂ • e₁) + v = v' := by dsimp only [v']; abel
      rw [this, h0]
    have h10 : (1 : ℝ) = 0 := by
      simpa using (Fintype.linearIndependent_iff.mp hlin) ![-x₂ * L⁻¹, 1, 0] hcomb 1
    norm_num at h10
  let y₂ : ℝ := ‖v'‖
  have hy₂_pos : 0 < y₂ := norm_pos_iff.mpr hv'_ne
  let e₂ : E3 := y₂⁻¹ • v'
  have he₂_norm : ‖e₂‖ = 1 := by
    dsimp only [e₂]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hy₂_pos)),
        inv_mul_cancel₀ (ne_of_gt hy₂_pos)]
  have he₂_self : ⟪e₂, e₂⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he₂_norm, one_pow]
  have h12 : ⟪e₁, e₂⟫ = 0 := by
    rw [real_inner_comm]
    dsimp only [e₂, v']
    rw [inner_smul_left, inner_sub_left, inner_smul_left, he₁_self]
    simp only [conj_trivial, mul_one, x₂, sub_self, mul_zero]
  let x₃ : ℝ := ⟪w, e₁⟫
  let y₃ : ℝ := ⟪w, e₂⟫
  let w' : E3 := w - x₃ • e₁ - y₃ • e₂
  have hw'_ne : w' ≠ 0 := by
    intro h0
    let c₀ : ℝ := (-x₃ + y₃ * y₂⁻¹ * x₂) * L⁻¹
    let c₁ : ℝ := -y₃ * y₂⁻¹
    have hcomb : ∑ i : Fin 3, (![c₀, c₁, (1 : ℝ)] i) • (![u, v, w] i) = 0 := by
      rw [Fin.sum_univ_three]
      change c₀ • u + c₁ • v + (1 : ℝ) • w = 0
      have hu_eq : c₀ • u = (-x₃ + y₃ * y₂⁻¹ * x₂) • e₁ := by
        dsimp only [c₀, e₁]
        rw [mul_smul]
      have hv_eq : v = v' + x₂ • e₁ := by dsimp only [v']; abel
      have hv'_eq : v' = y₂ • e₂ := by
        dsimp only [e₂]
        rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hy₂_pos), one_smul]
      rw [hu_eq, hv_eq, hv'_eq, one_smul]
      dsimp only [c₁]
      simp only [smul_add, smul_smul, add_smul, neg_smul]
      have hy_cancel : -y₃ * y₂⁻¹ * y₂ = -y₃ := by
        rw [mul_assoc, inv_mul_cancel₀ (ne_of_gt hy₂_pos), mul_one]
      have hx_cancel : -y₃ * y₂⁻¹ * x₂ = -(y₃ * y₂⁻¹ * x₂) := by ring
      rw [hy_cancel, hx_cancel, neg_smul, neg_smul]
      have hweq : (-(x₃ • e₁) + (y₃ * y₂⁻¹ * x₂) • e₁) + (-(y₃ • e₂) + -((y₃ * y₂⁻¹ * x₂) • e₁)) + w = w' := by
        dsimp only [w']
        abel
      rw [hweq, h0]
    have h20 : (1 : ℝ) = 0 := by
      simpa using (Fintype.linearIndependent_iff.mp hlin) ![c₀, c₁, 1] hcomb 2
    norm_num at h20
  let z₃ : ℝ := ‖w'‖
  have hz₃_pos : 0 < z₃ := norm_pos_iff.mpr hw'_ne
  let e₃ : E3 := z₃⁻¹ • w'
  have he₃_norm : ‖e₃‖ = 1 := by
    dsimp only [e₃]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hz₃_pos)),
        inv_mul_cancel₀ (ne_of_gt hz₃_pos)]
  have hw'_1 : ⟪w', e₁⟫ = 0 := by
    dsimp only [w']
    rw [inner_sub_left, inner_sub_left, inner_smul_left e₁ e₁ x₃, inner_smul_left e₂ e₁ y₃,
        he₁_self, real_inner_comm e₁ e₂, h12]
    dsimp only [x₃]; simp
  have h13 : ⟪e₁, e₃⟫ = 0 := by
    rw [real_inner_comm]; dsimp only [e₃]; rw [inner_smul_left, hw'_1, mul_zero]
  have hw'_2 : ⟪w', e₂⟫ = 0 := by
    dsimp only [w']
    rw [inner_sub_left, inner_sub_left, inner_smul_left e₁ e₂ x₃, inner_smul_left e₂ e₂ y₃,
        h12, he₂_self]
    dsimp only [y₃]; simp
  have h23 : ⟪e₂, e₃⟫ = 0 := by
    rw [real_inner_comm]; dsimp only [e₃]; rw [inner_smul_left, hw'_2, mul_zero]
  let F : OrthoFrame := ⟨p₀, e₁, e₂, e₃, he₁_norm, he₂_norm, he₃_norm, h12, h13, h23⟩
  have hu_decomp : u = L • e₁ := by
    change u = L • (L⁻¹ • u)
    rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hL_pos), one_smul]
  have hv_decomp : v = x₂ • e₁ + y₂ • e₂ := by
    have h1 : y₂ • e₂ = v' := by
      change y₂ • (y₂⁻¹ • v') = v'
      rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hy₂_pos), one_smul]
    rw [h1]
    dsimp only [v']
    abel
  have hw_decomp : w = x₃ • e₁ + y₃ • e₂ + z₃ • e₃ := by
    have h1 : z₃ • e₃ = w' := by
      change z₃ • (z₃⁻¹ • w') = w'
      rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hz₃_pos), one_smul]
    rw [h1]
    dsimp only [w']
    abel
  refine ⟨F, L, x₂, y₂, x₃, y₃, z₃, rfl, hL_pos, hy₂_pos, hz₃_pos, ?_, ?_, ?_, ?_⟩
  · dsimp only [OrthoFrame.fwd, F]
    rw [sub_self]
    ext i
    fin_cases i <;> simp [OrthoFrame.linFwd]
  · dsimp only [OrthoFrame.fwd, F]
    rw [add_sub_cancel_left, hu_decomp]
    have : L • e₁ = F.linInv !₂[L, 0, 0] := by
      dsimp only [OrthoFrame.linInv, F]
      simp
    rw [this, F.linFwd_linInv]
  · dsimp only [OrthoFrame.fwd, F]
    rw [add_sub_cancel_left, hv_decomp]
    have : x₂ • e₁ + y₂ • e₂ = F.linInv !₂[x₂, y₂, 0] := by
      dsimp only [OrthoFrame.linInv, F]
      simp
    rw [this, F.linFwd_linInv]
  · dsimp only [OrthoFrame.fwd, F]
    rw [add_sub_cancel_left, hw_decomp]
    have : x₃ • e₁ + y₃ • e₂ + z₃ • e₃ = F.linInv !₂[x₃, y₃, z₃] := by
      dsimp only [OrthoFrame.linInv, F]
      simp
    rw [this, F.linFwd_linInv]

/-! ### Part 2: 3-simplex barycentric structure, 2D placement, and tetrahedron unfolding -/

private lemma affineMap_apply_sub (f : E3 →ᵃ[ℝ] ℝ) (x y : E3) :
    f.linear (x - y) = f x - f y := by
  have h : (x -ᵥ y) +ᵥ y = x := vsub_vadd x y
  have hf := f.map_vadd y (x -ᵥ y)
  rw [h] at hf
  have hv : x -ᵥ y = x - y := rfl
  have hva : ∀ a b : ℝ, a +ᵥ b = a + b := fun _ _ => rfl
  rw [hv, hva] at hf
  linarith

private lemma affineMap_convex_comb (f : E3 →ᵃ[ℝ] ℝ) (x y : E3) (a d : ℝ) (had : a + d = 1) :
    f (a • x + d • y) = a * f x + d * f y := by
  have heq : a • x + d • y = (a • (x - y)) +ᵥ y := by
    change a • x + d • y = a • (x - y) + y
    have hd : d = 1 - a := by linarith
    rw [hd, smul_sub, sub_smul, one_smul]
    abel
  rw [heq, f.map_vadd, LinearMap.map_smul, affineMap_apply_sub]
  change a * (f x - f y) + f y = a * f x + d * f y
  have hd : d = 1 - a := by linarith
  rw [hd]
  ring

private lemma mk_tetraBasis {v₀ v₁ v₂ v₃ : E3}
    (hlin : LinearIndependent ℝ ![v₁ - v₀, v₂ - v₀, v₃ - v₀]) :
    ∃ b : AffineBasis (Fin 4) ℝ E3, b 0 = v₀ ∧ b 1 = v₁ ∧ b 2 = v₂ ∧ b 3 = v₃ := by
  let p : Fin 4 → E3 := ![v₀, v₁, v₂, v₃]
  let fam : {j : Fin 4 // j ≠ 0} → E3 := fun j => p j.1 - p 0
  let eIdx : {j : Fin 4 // j ≠ 0} ≃ Fin 3 :=
    { toFun := fun j =>
        if j.1 = 1 then 0 else if j.1 = 2 then 1 else 2
      invFun := fun k =>
        if k = 0 then ⟨1, by decide⟩ else if k = 1 then ⟨2, by decide⟩ else ⟨3, by decide⟩
      left_inv := fun ⟨j, hj⟩ => by
        fin_cases j
        · exact False.elim (hj rfl)
        · rfl
        · rfl
        · rfl
      right_inv := fun k => by fin_cases k <;> rfl }
  have hfam_eq : fam = ![v₁ - v₀, v₂ - v₀, v₃ - v₀] ∘ eIdx := by
    funext ⟨j, hj⟩
    fin_cases j
    · exact False.elim (hj rfl)
    · rfl
    · rfl
    · rfl
  have hlin_fam : LinearIndependent ℝ fam := by
    rw [hfam_eq]
    exact hlin.comp eIdx eIdx.injective
  have hind : AffineIndependent ℝ p :=
    (affineIndependent_iff_linearIndependent_vsub ℝ p 0).mpr hlin_fam
  have hW_top : Submodule.span ℝ (Set.range fam) = ⊤ := by
    have : Nonempty {j : Fin 4 // j ≠ 0} := ⟨⟨1, by decide⟩⟩
    refine LinearIndependent.span_eq_top_of_card_eq_finrank hlin_fam ?_
    have h1 : Fintype.card {j : Fin 4 // j ≠ 0} = 3 := by decide
    have h2 : Module.finrank ℝ E3 = 3 := by simp [E3]
    omega
  have htot : affineSpan ℝ (Set.range p) = ⊤ := by
    ext x
    simp only [AffineSubspace.mem_top, iff_true]
    have hW_le : Submodule.span ℝ (Set.range fam) ≤ (affineSpan ℝ (Set.range p)).direction := by
      rw [direction_affineSpan]
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨j, rfl⟩
      exact vsub_mem_vectorSpan ℝ (Set.mem_range_self j.1) (Set.mem_range_self 0)
    have hdir : x -ᵥ p 0 ∈ (affineSpan ℝ (Set.range p)).direction :=
      hW_le (by rw [hW_top]; trivial)
    have hp0 : p 0 ∈ affineSpan ℝ (Set.range p) :=
      subset_affineSpan ℝ _ (Set.mem_range_self 0)
    rw [← vsub_vadd x (p 0)]
    exact AffineSubspace.vadd_mem_of_mem_direction hdir hp0
  exact ⟨⟨p, hind, htot⟩, rfl, rfl, rfl, rfl⟩

private def faceSet (b : AffineBasis (Fin 4) ℝ E3) (I : Finset (Fin 4)) : Set E3 :=
  convexHull ℝ (⇑b '' (I : Set (Fin 4)))

private lemma mem_faceSet_iff (b : AffineBasis (Fin 4) ℝ E3) (I : Finset (Fin 4)) (x : E3) :
    x ∈ faceSet b I ↔ (∀ i : Fin 4, 0 ≤ b.coord i x) ∧ (∀ i : Fin 4, i ∉ I → b.coord i x = 0) := by
  constructor
  · intro hx
    have hsub : ⇑b '' (I : Set (Fin 4)) ⊆
        {y : E3 | (∀ i : Fin 4, 0 ≤ b.coord i y) ∧ (∀ i : Fin 4, i ∉ I → b.coord i y = 0)} := by
      rintro _ ⟨j, hjI, rfl⟩
      refine ⟨fun i => ?_, fun i hi => ?_⟩
      · classical
        rw [b.coord_apply]
        split_ifs <;> norm_num
      · exact b.coord_apply_ne (fun h => hi (h ▸ Finset.mem_coe.mp hjI))
    have hconv : Convex ℝ
        {y : E3 | (∀ i : Fin 4, 0 ≤ b.coord i y) ∧ (∀ i : Fin 4, i ∉ I → b.coord i y = 0)} := by
      intro y hy z hz a d ha hd had
      refine ⟨fun i => ?_, fun i hi => ?_⟩
      · rw [affineMap_convex_comb (b.coord i) y z a d had]
        nlinarith [hy.1 i, hz.1 i]
      · rw [affineMap_convex_comb (b.coord i) y z a d had, hy.2 i hi, hz.2 i hi]
        ring
    exact convexHull_min hsub hconv hx
  · rintro ⟨hnonneg, hzero⟩
    have hsum1 : ∑ i ∈ I, b.coord i x = 1 := by
      rw [Finset.sum_subset (Finset.subset_univ I) (fun i _ hi => hzero i hi),
          b.sum_coord_apply_eq_one]
    have hcomb : ∑ i ∈ I, b.coord i x • b i = x := by
      rw [Finset.sum_subset (Finset.subset_univ I) (fun i _ hi => by rw [hzero i hi, zero_smul]),
          b.linear_combination_coord_eq_self]
    rw [← hcomb]
    exact (convex_convexHull ℝ (⇑b '' (I : Set (Fin 4)))).sum_mem
      (fun i _ => hnonneg i) hsum1
      (fun i hi => subset_convexHull ℝ _ ⟨i, Finset.mem_coe.mpr hi, rfl⟩)

private lemma vertex_mem_faceSet_iff (b : AffineBasis (Fin 4) ℝ E3) (I : Finset (Fin 4))
    (j : Fin 4) : b j ∈ faceSet b I ↔ j ∈ I := by
  rw [mem_faceSet_iff]
  constructor
  · rintro ⟨_, hzero⟩
    by_contra hj
    have h0 := hzero j hj
    rw [b.coord_apply_eq] at h0
    norm_num at h0
  · intro hj
    refine ⟨fun i => ?_, fun i hi => ?_⟩
    · classical
      rw [b.coord_apply]
      split_ifs <;> norm_num
    · exact b.coord_apply_ne (fun h => hi (h ▸ hj))

private lemma finrank_vectorSpan_faceSet (b : AffineBasis (Fin 4) ℝ E3) {I : Finset (Fin 4)}
    (hI : I.Nonempty) : Module.finrank ℝ (vectorSpan ℝ (faceSet b I)) = I.card - 1 := by
  have hvspan : vectorSpan ℝ (faceSet b I) = vectorSpan ℝ (⇑b '' (I : Set (Fin 4))) := by
    dsimp only [faceSet]
    rw [← direction_affineSpan, affineSpan_convexHull, direction_affineSpan]
  rw [hvspan]
  obtain ⟨i₀, hi₀⟩ := hI
  rw [vectorSpan_image_eq_span_vsub_set_right_ne ℝ b (Finset.mem_coe.mpr hi₀)]
  let emb : {j : Fin 4 // j ∈ I ∧ j ≠ i₀} ↪ {j : Fin 4 // j ≠ i₀} :=
    ⟨fun j => ⟨j.1, j.2.2⟩,
     fun j₁ j₂ h => Subtype.ext (congrArg (fun z : {j : Fin 4 // j ≠ i₀} => z.1) h)⟩
  let fam : {j : Fin 4 // j ∈ I ∧ j ≠ i₀} → E3 := fun j => b j.1 -ᵥ b i₀
  have hrange_eq : (fun x => x -ᵥ b i₀) '' (⇑b '' ((I : Set (Fin 4)) \ {i₀})) =
      Set.range fam := by
    ext v
    simp only [Set.mem_image, Set.mem_sdiff, Set.mem_singleton_iff, Finset.mem_coe,
      Set.mem_range, fam]
    constructor
    · rintro ⟨_, ⟨j, ⟨hjI, hjne⟩, rfl⟩, rfl⟩
      exact ⟨⟨j, hjI, hjne⟩, rfl⟩
    · rintro ⟨⟨j, hjI, hjne⟩, rfl⟩
      exact ⟨b j, ⟨j, ⟨hjI, hjne⟩, rfl⟩, rfl⟩
  rw [hrange_eq]
  have hfam_eq : fam = (b.basisOf i₀) ∘ emb := by
    funext j
    change b j.1 -ᵥ b i₀ = (b.basisOf i₀) ⟨j.1, j.2.2⟩
    rw [b.basisOf_apply]
  have hlin : LinearIndependent ℝ fam := by
    rw [hfam_eq]
    exact (b.basisOf i₀).linearIndependent.comp emb emb.injective
  rw [finrank_span_eq_card hlin]
  have hcard_sub : Fintype.card {j : Fin 4 // j ∈ I ∧ j ≠ i₀} = (I.erase i₀).card := by
    rw [← Fintype.card_coe (I.erase i₀)]
    refine Fintype.card_congr
      { toFun := fun j => ⟨j.1, Finset.mem_erase.mpr ⟨j.2.2, j.2.1⟩⟩
        invFun := fun j => ⟨j.1, (Finset.mem_erase.mp j.2).2, (Finset.mem_erase.mp j.2).1⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [hcard_sub, Finset.card_erase_of_mem hi₀]

private def facet (b : AffineBasis (Fin 4) ℝ E3) (i : Fin 4) : Set E3 :=
  faceSet b (Finset.univ.erase i)

private lemma intrinsicInterior_facet_subset (b : AffineBasis (Fin 4) ℝ E3) (i : Fin 4) :
    intrinsicInterior ℝ (facet b i) ⊆
      {x : E3 | b.coord i x = 0 ∧ ∀ j : Fin 4, j ≠ i → 0 < b.coord j x} := by
  intro x hx
  have hx_mem : x ∈ facet b i := intrinsicInterior_subset hx
  have hx_bary := (mem_faceSet_iff b (Finset.univ.erase i) x).mp hx_mem
  have hci : b.coord i x = 0 := hx_bary.2 i (Finset.notMem_erase i Finset.univ)
  refine ⟨hci, fun j hji => ?_⟩
  apply lt_of_le_of_ne (hx_bary.1 j)
  intro hcj0
  have hcj : b.coord j x = 0 := hcj0.symm
  obtain ⟨y, hy_int, rfl⟩ := mem_intrinsicInterior.mp hx
  have hex_k : ∃ k : Fin 4, k ≠ i ∧ k ≠ j := by
    fin_cases i <;> fin_cases j <;>
      first | exact ⟨0, by decide, by decide⟩
            | exact ⟨1, by decide, by decide⟩
            | exact ⟨2, by decide, by decide⟩
  obtain ⟨k, hki, hkj⟩ := hex_k
  have hbk_mem : b k ∈ facet b i :=
    (vertex_mem_faceSet_iff b (Finset.univ.erase i) k).mpr
      (Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩)
  have hbj_mem : b j ∈ facet b i :=
    (vertex_mem_faceSet_iff b (Finset.univ.erase i) j).mpr
      (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
  let v : E3 := b k -ᵥ b j
  have hv_dir : v ∈ (affineSpan ℝ (facet b i)).direction := by
    rw [direction_affineSpan]
    exact vsub_mem_vectorSpan ℝ hbk_mem hbj_mem
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy_int)
  let t : ℝ := r / (2 * (‖v‖ + 1))
  have hden : 0 < 2 * (‖v‖ + 1) := by positivity
  have ht_pos : 0 < t := div_pos hr hden
  let y' : affineSpan ℝ (facet b i) :=
    ⟨(t • v) +ᵥ (y : E3),
      AffineSubspace.vadd_mem_of_mem_direction
        ((affineSpan ℝ (facet b i)).direction.smul_mem t hv_dir) y.2⟩
  have hdist : dist y' y < r := by
    change dist ((t • v) + (y : E3)) (y : E3) < r
    rw [dist_eq_norm, add_sub_cancel_right, norm_smul, Real.norm_of_nonneg (le_of_lt ht_pos)]
    dsimp only [t]
    rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
    have hv0 : 0 ≤ ‖v‖ := norm_nonneg v
    nlinarith
  have hy'_mem : (y' : E3) ∈ facet b i := hball (Metric.mem_ball.mpr hdist)
  have hnonneg := ((mem_faceSet_iff b (Finset.univ.erase i) (y' : E3)).mp hy'_mem).1 j
  have hval : b.coord j (y' : E3) = -t := by
    change b.coord j ((t • (b k -ᵥ b j)) +ᵥ (y : E3)) = -t
    rw [(b.coord j).map_vadd, LinearMap.map_smul]
    change t * (b.coord j).linear (b k - b j) + b.coord j (y : E3) = -t
    rw [affineMap_apply_sub, b.coord_apply_ne hkj.symm, b.coord_apply_eq, hcj]
    ring
  linarith

/-! ### Part 3: 2D geometry, Gram determinant, hinge expansion, degree-4 unfolding, Voronoi -/

private def det2 (a b : E2) : ℝ := a 0 * b 1 - a 1 * b 0

private lemma det2_cyclic_one (A₀ A₁ A₂ : E2) :
    det2 (A₂ - A₁) (A₀ - A₁) = det2 (A₁ - A₀) (A₂ - A₀) := by
  simp only [det2, PiLp.sub_apply]; ring

private lemma det2_antisymm (a b : E2) : det2 b a = -det2 a b := by
  simp only [det2]; ring

private lemma det2_lin_right (e : E2) (α β : ℝ) (a b : E2) :
    det2 e (α • a + β • b) = α * det2 e a + β * det2 e b := by
  simp only [det2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

private lemma e2_norm_sq (z : E2) : ‖z‖ ^ 2 = (z 0) ^ 2 + (z 1) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private lemma e2_inner (a b : E2) : ⟪a, b⟫ = a 0 * b 0 + a 1 * b 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

private noncomputable def placePt (q₁ q₂ q₃ : E3) (P₁ P₂ : E2) (σ : ℝ) : E2 :=
  let L : ℝ := ‖q₂ - q₁‖
  let e₁ : E2 := L⁻¹ • (P₂ - P₁)
  let n : E2 := !₂[-(e₁ 1), e₁ 0]
  let a : ℝ := L⁻¹ * ⟪q₃ - q₁, q₂ - q₁⟫
  let h : ℝ := √(‖q₃ - q₁‖ ^ 2 - a ^ 2)
  P₁ + a • e₁ + (σ * h) • n

private lemma cauchy_strict_of_linIndep {u v : E3}
    (hlin : LinearIndependent ℝ ![u, v]) :
    0 < ‖u‖ ∧ 0 < ‖v‖ ∧ ⟪v, u⟫ ^ 2 < ‖v‖ ^ 2 * ‖u‖ ^ 2 := by
  have hu_ne : u ≠ 0 := fun h0 => hlin.ne_zero (0 : Fin 2) (by simpa using h0)
  have hv_ne : v ≠ 0 := fun h0 => hlin.ne_zero (1 : Fin 2) (by simpa using h0)
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  let z : E3 := (‖u‖ ^ 2) • v - ⟪v, u⟫ • u
  have hz_ne : z ≠ 0 := by
    intro hz0
    have hcomb : (-⟪v, u⟫) • (![u, v] 0) + (‖u‖ ^ 2) • (![u, v] 1) = 0 := by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      dsimp only [z] at hz0
      rw [neg_smul, add_comm, ← sub_eq_add_neg]
      exact hz0
    have hf := (Fintype.linearIndependent_iff.mp hlin) ![-⟪v, u⟫, ‖u‖ ^ 2]
      (by simpa [Fin.sum_univ_two] using hcomb) 1
    simp at hf
    exact hu_ne hf
  have hz_pos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz_ne)
  have hz_expand : ‖z‖ ^ 2 = ‖u‖ ^ 2 * (‖v‖ ^ 2 * ‖u‖ ^ 2 - ⟪v, u⟫ ^ 2) := by
    rw [← real_inner_self_eq_norm_sq z]
    dsimp only [z]
    rw [inner_sub_left, inner_sub_right, inner_sub_right]
    simp only [inner_smul_left, inner_smul_right, conj_trivial, real_inner_comm u v,
      real_inner_self_eq_norm_sq]
    ring
  rw [hz_expand] at hz_pos
  exact ⟨hu_pos, hv_pos, by nlinarith⟩

private lemma placePt_props {q₁ q₂ q₃ : E3} {P₁ P₂ : E2} (σ : ℝ)
    (hlin : LinearIndependent ℝ ![q₂ - q₁, q₃ - q₁])
    (hdist : dist P₂ P₁ = dist q₂ q₁)
    (hσ : σ ^ 2 = 1) :
    let B := placePt q₁ q₂ q₃ P₁ P₂ σ
    dist B P₁ = dist q₃ q₁ ∧
    dist B P₂ = dist q₃ q₂ ∧
    (0 < σ → 0 < det2 (P₂ - P₁) (B - P₁)) ∧
    (σ < 0 → det2 (P₂ - P₁) (B - P₁) < 0) := by
  obtain ⟨hL_pos, _, hcs⟩ := cauchy_strict_of_linIndep hlin
  set L : ℝ := ‖q₂ - q₁‖
  have hL_ne : L ≠ 0 := ne_of_gt hL_pos
  have hP_norm : ‖P₂ - P₁‖ = L := by simpa only [dist_eq_norm, L] using hdist
  set e₁ : E2 := L⁻¹ • (P₂ - P₁)
  set n : E2 := !₂[-(e₁ 1), e₁ 0]
  set a : ℝ := L⁻¹ * ⟪q₃ - q₁, q₂ - q₁⟫
  set hsq : ℝ := ‖q₃ - q₁‖ ^ 2 - a ^ 2
  have hhsq_pos : 0 < hsq := by
    have h1 : L ^ 2 * hsq = ‖q₃ - q₁‖ ^ 2 * L ^ 2 - ⟪q₃ - q₁, q₂ - q₁⟫ ^ 2 := by
      dsimp only [hsq, a]; field_simp [hL_ne]
    nlinarith [hcs, h1]
  set h : ℝ := √hsq
  have hh_pos : 0 < h := Real.sqrt_pos.mpr hhsq_pos
  have hh_sq : h ^ 2 = hsq := Real.sq_sqrt (le_of_lt hhsq_pos)
  have he₁_norm : (e₁ 0) ^ 2 + (e₁ 1) ^ 2 = 1 := by
    rw [← e2_norm_sq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hL_pos)),
        hP_norm, inv_mul_cancel₀ hL_ne, one_pow]
  set B : E2 := placePt q₁ q₂ q₃ P₁ P₂ σ
  have hB_sub₁ : B - P₁ = a • e₁ + (σ * h) • n := by
    dsimp only [B, placePt, L, e₁, n, a, h, hsq]; abel
  have hnorm₁_sq : ‖B - P₁‖ ^ 2 = ‖q₃ - q₁‖ ^ 2 := by
    rw [hB_sub₁, e2_norm_sq]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, n,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    calc (a * e₁ 0 + σ * h * -e₁ 1) ^ 2 + (a * e₁ 1 + σ * h * e₁ 0) ^ 2
        = (a ^ 2 + σ ^ 2 * h ^ 2) * ((e₁ 0) ^ 2 + (e₁ 1) ^ 2) := by ring
      _ = a ^ 2 + hsq := by rw [he₁_norm, mul_one, hσ, one_mul, hh_sq]
      _ = ‖q₃ - q₁‖ ^ 2 := by dsimp only [hsq]; ring
  have hd₁ : dist B P₁ = dist q₃ q₁ := by
    rw [dist_eq_norm, dist_eq_norm]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hnorm₁_sq
  have hP₂_sub : P₂ - P₁ = L • e₁ := by
    dsimp only [e₁]; rw [smul_smul, mul_inv_cancel₀ hL_ne, one_smul]
  have hB_sub₂ : B - P₂ = (a - L) • e₁ + (σ * h) • n := by
    have h1 : B - P₂ = (B - P₁) - (P₂ - P₁) := by abel
    rw [h1, hB_sub₁, hP₂_sub, sub_smul]; abel
  have hnorm₂_sq : ‖B - P₂‖ ^ 2 = ‖q₃ - q₂‖ ^ 2 := by
    rw [hB_sub₂, e2_norm_sq]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, n,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have h3d : ‖q₃ - q₂‖ ^ 2 = ‖q₃ - q₁‖ ^ 2 - 2 * ⟪q₃ - q₁, q₂ - q₁⟫ + L ^ 2 := by
      have hsub : q₃ - q₂ = (q₃ - q₁) - (q₂ - q₁) := by abel
      rw [hsub, norm_sub_sq_real]
    have haL : a * L = ⟪q₃ - q₁, q₂ - q₁⟫ := by
      dsimp only [a]; field_simp [hL_ne]
    calc ((a - L) * e₁ 0 + σ * h * -e₁ 1) ^ 2 + ((a - L) * e₁ 1 + σ * h * e₁ 0) ^ 2
        = ((a - L) ^ 2 + σ ^ 2 * h ^ 2) * ((e₁ 0) ^ 2 + (e₁ 1) ^ 2) := by ring
      _ = (a - L) ^ 2 + hsq := by rw [he₁_norm, mul_one, hσ, one_mul, hh_sq]
      _ = ‖q₃ - q₁‖ ^ 2 - 2 * (a * L) + L ^ 2 := by dsimp only [hsq]; ring
      _ = ‖q₃ - q₂‖ ^ 2 := by rw [haL, h3d]
  have hd₂ : dist B P₂ = dist q₃ q₂ := by
    rw [dist_eq_norm, dist_eq_norm]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hnorm₂_sq
  have hdet : det2 (P₂ - P₁) (B - P₁) = L * (σ * h) := by
    rw [hP₂_sub, hB_sub₁]
    simp only [det2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, n,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    calc L * e₁ 0 * (a * e₁ 1 + σ * h * e₁ 0) - L * e₁ 1 * (a * e₁ 0 + σ * h * -e₁ 1)
        = L * (σ * h) * ((e₁ 0) ^ 2 + (e₁ 1) ^ 2) := by ring
      _ = L * (σ * h) := by rw [he₁_norm, mul_one]
  refine ⟨hd₁, hd₂, fun hpos => ?_, fun hneg => ?_⟩
  · rw [hdet]; exact mul_pos hL_pos (mul_pos hpos hh_pos)
  · rw [hdet]; exact mul_neg_of_pos_of_neg hL_pos (mul_neg_of_neg_of_pos hneg hh_pos)

private lemma gram_three_pos {u v w : E3} (hlin : LinearIndependent ℝ ![u, v, w]) :
    let uh : E3 := ‖u‖⁻¹ • u
    let vh : E3 := ‖v‖⁻¹ • v
    let wh : E3 := ‖w‖⁻¹ • w
    let c₁₂ : ℝ := ⟪uh, vh⟫
    let c₁₃ : ℝ := ⟪uh, wh⟫
    let c₂₃ : ℝ := ⟪vh, wh⟫
    0 < ‖u‖ ∧ 0 < ‖v‖ ∧ 0 < ‖w‖ ∧
    c₁₂ ^ 2 < 1 ∧ c₁₃ ^ 2 < 1 ∧ c₂₃ ^ 2 < 1 ∧
    0 < 1 - c₁₂ ^ 2 - c₁₃ ^ 2 - c₂₃ ^ 2 + 2 * c₁₂ * c₁₃ * c₂₃ := by
  have hu_ne : u ≠ 0 := fun h => hlin.ne_zero (0 : Fin 3) (by simpa using h)
  have hv_ne : v ≠ 0 := fun h => hlin.ne_zero (1 : Fin 3) (by simpa using h)
  have hw_ne : w ≠ 0 := fun h => hlin.ne_zero (2 : Fin 3) (by simpa using h)
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  set uh : E3 := ‖u‖⁻¹ • u
  set vh : E3 := ‖v‖⁻¹ • v
  set wh : E3 := ‖w‖⁻¹ • w
  have huh1 : ⟪uh, uh⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hu_pos)),
        inv_mul_cancel₀ (ne_of_gt hu_pos), one_pow]
  have hvh1 : ⟪vh, vh⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hv_pos)),
        inv_mul_cancel₀ (ne_of_gt hv_pos), one_pow]
  have hwh1 : ⟪wh, wh⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hw_pos)),
        inv_mul_cancel₀ (ne_of_gt hw_pos), one_pow]
  set c₁₂ : ℝ := ⟪uh, vh⟫
  set c₁₃ : ℝ := ⟪uh, wh⟫
  set c₂₃ : ℝ := ⟪vh, wh⟫
  have hlin12 : LinearIndependent ℝ ![u, v] := by
    let emb : Fin 2 ↪ Fin 3 := ⟨![0, 1], by
      intro a b h; fin_cases a <;> fin_cases b <;> first | rfl | (simp at h)⟩
    have heq : ![u, v] = ![u, v, w] ∘ emb := by funext i; fin_cases i <;> rfl
    rw [heq]; exact hlin.comp emb emb.injective
  have hlin13 : LinearIndependent ℝ ![u, w] := by
    let emb : Fin 2 ↪ Fin 3 := ⟨![0, 2], by
      intro a b h; fin_cases a <;> fin_cases b <;> first | rfl | (simp at h)⟩
    have heq : ![u, w] = ![u, v, w] ∘ emb := by funext i; fin_cases i <;> rfl
    rw [heq]; exact hlin.comp emb emb.injective
  have hlin23 : LinearIndependent ℝ ![v, w] := by
    let emb : Fin 2 ↪ Fin 3 := ⟨![1, 2], by
      intro a b h; fin_cases a <;> fin_cases b <;> first | rfl | (simp at h)⟩
    have heq : ![v, w] = ![u, v, w] ∘ emb := by funext i; fin_cases i <;> rfl
    rw [heq]; exact hlin.comp emb emb.injective
  have hc12_lt : c₁₂ ^ 2 < 1 := by
    obtain ⟨_, _, hcs⟩ := cauchy_strict_of_linIndep hlin12
    have h1 : c₁₂ ^ 2 * (‖u‖ ^ 2 * ‖v‖ ^ 2) = ⟪v, u⟫ ^ 2 := by
      dsimp only [c₁₂, uh, vh]
      rw [inner_smul_left, inner_smul_right, real_inner_comm u v]
      simp only [conj_trivial]
      field_simp [ne_of_gt hu_pos, ne_of_gt hv_pos]
    have huv_pos : 0 < ‖u‖ ^ 2 * ‖v‖ ^ 2 := by positivity
    nlinarith
  have hc13_lt : c₁₃ ^ 2 < 1 := by
    obtain ⟨_, _, hcs⟩ := cauchy_strict_of_linIndep hlin13
    have h1 : c₁₃ ^ 2 * (‖u‖ ^ 2 * ‖w‖ ^ 2) = ⟪w, u⟫ ^ 2 := by
      dsimp only [c₁₃, uh, wh]
      rw [inner_smul_left, inner_smul_right, real_inner_comm u w]
      simp only [conj_trivial]
      field_simp [ne_of_gt hu_pos, ne_of_gt hw_pos]
    have huw_pos : 0 < ‖u‖ ^ 2 * ‖w‖ ^ 2 := by positivity
    nlinarith
  have hc23_lt : c₂₃ ^ 2 < 1 := by
    obtain ⟨_, _, hcs⟩ := cauchy_strict_of_linIndep hlin23
    have h1 : c₂₃ ^ 2 * (‖v‖ ^ 2 * ‖w‖ ^ 2) = ⟪w, v⟫ ^ 2 := by
      dsimp only [c₂₃, vh, wh]
      rw [inner_smul_left, inner_smul_right, real_inner_comm v w]
      simp only [conj_trivial]
      field_simp [ne_of_gt hv_pos, ne_of_gt hw_pos]
    have hvw_pos : 0 < ‖v‖ ^ 2 * ‖w‖ ^ 2 := by positivity
    nlinarith
  let r : E3 := (1 - c₁₂ ^ 2) • wh - (c₁₃ - c₁₂ * c₂₃) • uh - (c₂₃ - c₁₂ * c₁₃) • vh
  have hr_ne : r ≠ 0 := by
    intro hr0
    let a₀ : ℝ := -(c₁₃ - c₁₂ * c₂₃) * ‖u‖⁻¹
    let a₁ : ℝ := -(c₂₃ - c₁₂ * c₁₃) * ‖v‖⁻¹
    let a₂ : ℝ := (1 - c₁₂ ^ 2) * ‖w‖⁻¹
    have hcomb : ∑ i : Fin 3, (![a₀, a₁, a₂] i) • (![u, v, w] i) = 0 := by
      rw [Fin.sum_univ_three]
      change a₀ • u + a₁ • v + a₂ • w = 0
      dsimp only [a₀, a₁, a₂]
      rw [mul_smul, mul_smul, mul_smul, neg_smul, neg_smul]
      have : -((c₁₃ - c₁₂ * c₂₃) • uh) + -((c₂₃ - c₁₂ * c₁₃) • vh) + (1 - c₁₂ ^ 2) • wh = r := by
        dsimp only [r, uh, vh, wh]; abel
      rw [this, hr0]
    have ha₂0 : a₂ = 0 := by
      simpa using (Fintype.linearIndependent_iff.mp hlin) ![a₀, a₁, a₂] hcomb 2
    have ha₂_pos : 0 < a₂ := mul_pos (by linarith) (inv_pos.mpr hw_pos)
    linarith
  have hr_pos : 0 < ⟪r, r⟫ := by
    rw [real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hr_ne)
  have hr_expand : ⟪r, r⟫ =
      (1 - c₁₂ ^ 2) * (1 - c₁₂ ^ 2 - c₁₃ ^ 2 - c₂₃ ^ 2 + 2 * c₁₂ * c₁₃ * c₂₃) := by
    dsimp only [r]
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      conj_trivial, huh1, hvh1, hwh1]
    have h21 : ⟪vh, uh⟫ = c₁₂ := real_inner_comm uh vh
    have h31 : ⟪wh, uh⟫ = c₁₃ := real_inner_comm uh wh
    have h32 : ⟪wh, vh⟫ = c₂₃ := real_inner_comm vh wh
    rw [h21, h31, h32]
    dsimp only [c₁₂, c₁₃, c₂₃]
    ring
  rw [hr_expand] at hr_pos
  exact ⟨hu_pos, hv_pos, hw_pos, hc12_lt, hc13_lt, hc23_lt, by nlinarith⟩

private lemma pair_inner_from_dists {a b : E2} {u v : E3}
    (ha : ‖a‖ = ‖u‖) (hb : ‖b‖ = ‖v‖) (hab : ‖b - a‖ = ‖v - u‖) :
    ⟪a, b⟫ = ⟪u, v⟫ := by
  have h1 : ‖b - a‖ ^ 2 = ‖b‖ ^ 2 - 2 * ⟪b, a⟫ + ‖a‖ ^ 2 := norm_sub_sq_real b a
  have h2 : ‖v - u‖ ^ 2 = ‖v‖ ^ 2 - 2 * ⟪v, u⟫ + ‖u‖ ^ 2 := norm_sub_sq_real v u
  have h3 : ‖b - a‖ ^ 2 = ‖v - u‖ ^ 2 := by rw [hab]
  rw [ha, hb, real_inner_comm a b] at h1
  rw [real_inner_comm u v] at h2
  linarith

private lemma base_lateral_disjoint
    {A_j A_k A_r B_r : E2}
    (hopp : det2 (A_k - A_j) (A_r - A_j) * det2 (A_k - A_j) (B_r - A_j) < 0)
    {c_k1 c_r1 c_k2 c_32 : ℝ} (hr1 : 0 < c_r1) (h32 : 0 < c_32) :
    A_j + c_k1 • (A_k - A_j) + c_r1 • (A_r - A_j) ≠
      A_j + c_k2 • (A_k - A_j) + c_32 • (B_r - A_j) := by
  intro heq
  have hsub : c_k1 • (A_k - A_j) + c_r1 • (A_r - A_j) =
      c_k2 • (A_k - A_j) + c_32 • (B_r - A_j) := by
    have h1 : (A_j + c_k1 • (A_k - A_j) + c_r1 • (A_r - A_j)) - A_j =
        c_k1 • (A_k - A_j) + c_r1 • (A_r - A_j) := by abel
    have h2 : (A_j + c_k2 • (A_k - A_j) + c_32 • (B_r - A_j)) - A_j =
        c_k2 • (A_k - A_j) + c_32 • (B_r - A_j) := by abel
    rw [← h1, heq, h2]
  have hself : det2 (A_k - A_j) (A_k - A_j) = 0 := by simp only [det2]; ring
  have hd := congrArg (det2 (A_k - A_j)) hsub
  simp only [det2_lin_right, hself, mul_zero, zero_add] at hd
  have hprod : (c_r1 * det2 (A_k - A_j) (A_r - A_j)) * (c_32 * det2 (A_k - A_j) (B_r - A_j)) =
      (c_r1 * c_32) * (det2 (A_k - A_j) (A_r - A_j) * det2 (A_k - A_j) (B_r - A_j)) := by ring
  have hneg : (c_r1 * det2 (A_k - A_j) (A_r - A_j)) * (c_32 * det2 (A_k - A_j) (B_r - A_j)) < 0 := by
    rw [hprod]; exact mul_neg_of_pos_of_neg (mul_pos hr1 h32) hopp
  rw [hd] at hneg
  nlinarith

private lemma hinge_dist_strict
    {q₀ q₁ q₂ q₃ : E3} {Q₀ Q₁ Q₂ Q₃ : E2}
    (hlin : LinearIndependent ℝ ![q₁ - q₀, q₂ - q₀, q₃ - q₀])
    (hd10 : dist Q₁ Q₀ = dist q₁ q₀)
    (hd20 : dist Q₂ Q₀ = dist q₂ q₀)
    (hd21 : dist Q₂ Q₁ = dist q₂ q₁)
    (hd30 : dist Q₃ Q₀ = dist q₃ q₀)
    (hd31 : dist Q₃ Q₁ = dist q₃ q₁)
    (hopp : det2 (Q₁ - Q₀) (Q₂ - Q₀) * det2 (Q₁ - Q₀) (Q₃ - Q₀) < 0) :
    dist q₃ q₂ < dist Q₃ Q₂ := by
  set u : E3 := q₁ - q₀
  set v : E3 := q₂ - q₀
  set w : E3 := q₃ - q₀
  obtain ⟨hu_pos, hv_pos, hw_pos, hc12_lt, hc13_lt, _, hgram⟩ := gram_three_pos hlin
  set uh : E3 := ‖u‖⁻¹ • u
  set vh : E3 := ‖v‖⁻¹ • v
  set wh : E3 := ‖w‖⁻¹ • w
  set c₁₂ : ℝ := ⟪uh, vh⟫
  set c₁₃ : ℝ := ⟪uh, wh⟫
  set c₂₃ : ℝ := ⟪vh, wh⟫
  set s₁₂ : ℝ := √(1 - c₁₂ ^ 2)
  set s₁₃ : ℝ := √(1 - c₁₃ ^ 2)
  have hs12_pos : 0 < s₁₂ := Real.sqrt_pos.mpr (by linarith)
  have hs13_pos : 0 < s₁₃ := Real.sqrt_pos.mpr (by linarith)
  have hs12_sq : s₁₂ ^ 2 = 1 - c₁₂ ^ 2 := Real.sq_sqrt (by linarith)
  have hs13_sq : s₁₃ ^ 2 = 1 - c₁₃ ^ 2 := Real.sq_sqrt (by linarith)
  set A₁ : E2 := Q₁ - Q₀
  set A₂ : E2 := Q₂ - Q₀
  set A₃ : E2 := Q₃ - Q₀
  have hA₁_norm : ‖A₁‖ = ‖u‖ := by simpa only [dist_eq_norm, A₁, u] using hd10
  have hA₂_norm : ‖A₂‖ = ‖v‖ := by simpa only [dist_eq_norm, A₂, v] using hd20
  have hA₃_norm : ‖A₃‖ = ‖w‖ := by simpa only [dist_eq_norm, A₃, w] using hd30
  have hA₂₁_norm : ‖A₂ - A₁‖ = ‖v - u‖ := by
    have h1 : A₂ - A₁ = Q₂ - Q₁ := by dsimp only [A₁, A₂]; abel
    have h2 : v - u = q₂ - q₁ := by dsimp only [u, v]; abel
    rw [h1, h2]; simpa only [dist_eq_norm] using hd21
  have hA₃₁_norm : ‖A₃ - A₁‖ = ‖w - u‖ := by
    have h1 : A₃ - A₁ = Q₃ - Q₁ := by dsimp only [A₁, A₃]; abel
    have h2 : w - u = q₃ - q₁ := by dsimp only [u, w]; abel
    rw [h1, h2]; simpa only [dist_eq_norm] using hd31
  have hinn12 : ⟪A₁, A₂⟫ = ⟪u, v⟫ := pair_inner_from_dists hA₁_norm hA₂_norm hA₂₁_norm
  have hinn13 : ⟪A₁, A₃⟫ = ⟪u, w⟫ := pair_inner_from_dists hA₁_norm hA₃_norm hA₃₁_norm
  let U₁ : E2 := ‖u‖⁻¹ • A₁
  let U₂ : E2 := ‖v‖⁻¹ • A₂
  let U₃ : E2 := ‖w‖⁻¹ • A₃
  have hU₁_unit : (U₁ 0) ^ 2 + (U₁ 1) ^ 2 = 1 := by
    rw [← e2_norm_sq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hu_pos)),
        hA₁_norm, inv_mul_cancel₀ (ne_of_gt hu_pos), one_pow]
  have hU₂_unit : (U₂ 0) ^ 2 + (U₂ 1) ^ 2 = 1 := by
    rw [← e2_norm_sq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hv_pos)),
        hA₂_norm, inv_mul_cancel₀ (ne_of_gt hv_pos), one_pow]
  have hU₃_unit : (U₃ 0) ^ 2 + (U₃ 1) ^ 2 = 1 := by
    rw [← e2_norm_sq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hw_pos)),
        hA₃_norm, inv_mul_cancel₀ (ne_of_gt hw_pos), one_pow]
  have hU12_dot : ⟪U₁, U₂⟫ = c₁₂ := by
    dsimp only [U₁, U₂, c₁₂, uh, vh]
    rw [inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, hinn12]
  have hU13_dot : ⟪U₁, U₃⟫ = c₁₃ := by
    dsimp only [U₁, U₃, c₁₃, uh, wh]
    rw [inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, hinn13]
  have hid_lagrange : ∀ z : E2, (⟪U₁, z⟫) ^ 2 + (det2 U₁ z) ^ 2 = (z 0) ^ 2 + (z 1) ^ 2 := by
    intro z
    rw [e2_inner]
    dsimp only [det2]
    calc (U₁ 0 * z 0 + U₁ 1 * z 1) ^ 2 + (U₁ 0 * z 1 - U₁ 1 * z 0) ^ 2
        = ((U₁ 0) ^ 2 + (U₁ 1) ^ 2) * ((z 0) ^ 2 + (z 1) ^ 2) := by ring
      _ = (z 0) ^ 2 + (z 1) ^ 2 := by rw [hU₁_unit, one_mul]
  have hid_prod : ⟪U₂, U₃⟫ = ⟪U₁, U₂⟫ * ⟪U₁, U₃⟫ + det2 U₁ U₂ * det2 U₁ U₃ := by
    rw [e2_inner, e2_inner, e2_inner]
    dsimp only [det2]
    calc U₂ 0 * U₃ 0 + U₂ 1 * U₃ 1
        = ((U₁ 0) ^ 2 + (U₁ 1) ^ 2) * (U₂ 0 * U₃ 0 + U₂ 1 * U₃ 1) := by rw [hU₁_unit, one_mul]
      _ = (U₁ 0 * U₂ 0 + U₁ 1 * U₂ 1) * (U₁ 0 * U₃ 0 + U₁ 1 * U₃ 1) +
          (U₁ 0 * U₂ 1 - U₁ 1 * U₂ 0) * (U₁ 0 * U₃ 1 - U₁ 1 * U₃ 0) := by ring
  have hdet2_sq : (det2 U₁ U₂) ^ 2 = s₁₂ ^ 2 := by
    have h := hid_lagrange U₂
    rw [hU₂_unit, hU12_dot] at h
    linarith [hs12_sq]
  have hdet3_sq : (det2 U₁ U₃) ^ 2 = s₁₃ ^ 2 := by
    have h := hid_lagrange U₃
    rw [hU₃_unit, hU13_dot] at h
    linarith [hs13_sq]
  have hprod_neg : det2 U₁ U₂ * det2 U₁ U₃ < 0 := by
    have hscale : det2 A₁ A₂ * det2 A₁ A₃ =
        (‖u‖ ^ 2 * ‖v‖ * ‖w‖) * (det2 U₁ U₂ * det2 U₁ U₃) := by
      dsimp only [U₁, U₂, U₃, det2]
      simp only [PiLp.smul_apply, smul_eq_mul]
      field_simp [ne_of_gt hu_pos, ne_of_gt hv_pos, ne_of_gt hw_pos]
    have hpos : 0 < ‖u‖ ^ 2 * ‖v‖ * ‖w‖ := by positivity
    rw [hscale] at hopp
    exact neg_of_mul_neg_right hopp (le_of_lt hpos)
  have hprod_eq : det2 U₁ U₂ * det2 U₁ U₃ = -(s₁₂ * s₁₃) := by
    have hsq : (-(det2 U₁ U₂ * det2 U₁ U₃)) ^ 2 = (s₁₂ * s₁₃) ^ 2 := by
      calc (-(det2 U₁ U₂ * det2 U₁ U₃)) ^ 2
          = (det2 U₁ U₂) ^ 2 * (det2 U₁ U₃) ^ 2 := by ring
        _ = (s₁₂ * s₁₃) ^ 2 := by rw [hdet2_sq, hdet3_sq]; ring
    have h1 := (sq_eq_sq₀ (by linarith) (le_of_lt (mul_pos hs12_pos hs13_pos))).mp hsq
    linarith
  have hU23_dot : ⟪U₂, U₃⟫ = c₁₂ * c₁₃ - s₁₂ * s₁₃ := by
    rw [hid_prod, hU12_dot, hU13_dot, hprod_eq]; ring
  have hdot_lt : ⟪U₂, U₃⟫ < c₂₃ := by
    have hsq_ineq : (c₂₃ - c₁₂ * c₁₃) ^ 2 < (s₁₂ * s₁₃) ^ 2 := by
      have hid : (s₁₂ * s₁₃) ^ 2 - (c₂₃ - c₁₂ * c₁₃) ^ 2 =
          1 - c₁₂ ^ 2 - c₁₃ ^ 2 - c₂₃ ^ 2 + 2 * c₁₂ * c₁₃ * c₂₃ := by
        calc (s₁₂ * s₁₃) ^ 2 - (c₂₃ - c₁₂ * c₁₃) ^ 2
            = s₁₂ ^ 2 * s₁₃ ^ 2 - (c₂₃ - c₁₂ * c₁₃) ^ 2 := by ring
          _ = (1 - c₁₂ ^ 2) * (1 - c₁₃ ^ 2) - (c₂₃ - c₁₂ * c₁₃) ^ 2 := by rw [hs12_sq, hs13_sq]
          _ = 1 - c₁₂ ^ 2 - c₁₃ ^ 2 - c₂₃ ^ 2 + 2 * c₁₂ * c₁₃ * c₂₃ := by ring
      linarith
    have habs := abs_lt_of_sq_lt_sq' hsq_ineq (le_of_lt (mul_pos hs12_pos hs13_pos))
    linarith [hU23_dot, habs.1]
  have hinn_2d_lt : ⟪A₂, A₃⟫ < ⟪v, w⟫ := by
    have h1 : ⟪A₂, A₃⟫ = ‖v‖ * ‖w‖ * ⟪U₂, U₃⟫ := by
      dsimp only [U₂, U₃]
      rw [inner_smul_left, inner_smul_right]
      simp only [conj_trivial]
      field_simp [ne_of_gt hv_pos, ne_of_gt hw_pos]
    have h2 : ⟪v, w⟫ = ‖v‖ * ‖w‖ * c₂₃ := by
      dsimp only [c₂₃, vh, wh]
      rw [inner_smul_left, inner_smul_right]
      simp only [conj_trivial]
      field_simp [ne_of_gt hv_pos, ne_of_gt hw_pos]
    rw [h1, h2]
    exact mul_lt_mul_of_pos_left hdot_lt (mul_pos hv_pos hw_pos)
  have hsq_lt : ‖w - v‖ ^ 2 < ‖A₃ - A₂‖ ^ 2 := by
    have hwv := norm_sub_sq_real w v
    have hA32 := norm_sub_sq_real A₃ A₂
    rw [hwv, hA32, hA₃_norm, hA₂_norm, real_inner_comm v w, real_inner_comm A₂ A₃]
    linarith only [hinn_2d_lt]
  have hsub2d : Q₃ - Q₂ = A₃ - A₂ := by dsimp only [A₃, A₂]; abel
  have hsub3d : q₃ - q₂ = w - v := by dsimp only [w, v]; abel
  rw [dist_eq_norm, dist_eq_norm, hsub2d, hsub3d]
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg (A₃ - A₂)) hsq_lt

private noncomputable def uAngle (x y : E3) : ℝ :=
  Real.arccos ⟪‖x‖⁻¹ • x, ‖y‖⁻¹ • y⟫

private lemma uAngle_symm (x y : E3) : uAngle x y = uAngle y x := by
  dsimp only [uAngle]; rw [real_inner_comm]

private lemma abs_lt_one_of_sq_lt_one {c : ℝ} (h : c ^ 2 < 1) : -1 < c ∧ c < 1 :=
  abs_lt_of_sq_lt_sq' (show c ^ 2 < 1 ^ 2 by linarith) zero_le_one

private lemma uAngle_bounds {x y : E3} (hlin : LinearIndependent ℝ ![x, y]) :
    0 < uAngle x y ∧ uAngle x y < Real.pi ∧
    (⟪‖x‖⁻¹ • x, ‖y‖⁻¹ • y⟫) ^ 2 < 1 := by
  obtain ⟨hx_pos, hy_pos, hcs⟩ := cauchy_strict_of_linIndep hlin
  set c : ℝ := ⟪‖x‖⁻¹ • x, ‖y‖⁻¹ • y⟫
  have hc_sq : c ^ 2 < 1 := by
    have h1 : c ^ 2 * (‖x‖ ^ 2 * ‖y‖ ^ 2) = ⟪y, x⟫ ^ 2 := by
      dsimp only [c]
      rw [inner_smul_left, inner_smul_right, real_inner_comm x y]
      simp only [conj_trivial]
      field_simp [ne_of_gt hx_pos, ne_of_gt hy_pos]
    have hxy_pos : 0 < ‖x‖ ^ 2 * ‖y‖ ^ 2 := by positivity
    nlinarith
  have habs : -1 < c ∧ c < 1 := abs_lt_one_of_sq_lt_one hc_sq
  have hc_gt : -1 < c := habs.1
  have hc_lt : c < 1 := habs.2
  refine ⟨?_, ?_, hc_sq⟩
  · exact Real.arccos_pos.mpr hc_lt
  · exact Real.arccos_lt_pi.mpr hc_gt

private lemma arccos_triangle_strict {a b c : E3}
    (hlin : LinearIndependent ℝ ![a, b, c]) :
    uAngle a c < uAngle a b + uAngle b c := by
  have hlin_bac : LinearIndependent ℝ ![b, a, c] := by
    let e : Fin 3 ≃ Fin 3 := Equiv.swap 0 1
    have heq : ![b, a, c] = ![a, b, c] ∘ e := by funext i; fin_cases i <;> rfl
    rw [heq]; exact hlin.comp e e.injective
  obtain ⟨_, _, _, hc12_lt, hc13_lt, hc23_lt, hgram⟩ := gram_three_pos hlin_bac
  set ah : E3 := ‖a‖⁻¹ • a
  set bh : E3 := ‖b‖⁻¹ • b
  set ch : E3 := ‖c‖⁻¹ • c
  have hlin_ab : LinearIndependent ℝ ![a, b] := by
    let emb : Fin 2 ↪ Fin 3 := ⟨![0, 1], by
      intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | (simp at h)⟩
    have heq : ![a, b] = ![a, b, c] ∘ emb := by funext i; fin_cases i <;> rfl
    rw [heq]; exact hlin.comp emb emb.injective
  have hlin_bc : LinearIndependent ℝ ![b, c] := by
    let emb : Fin 2 ↪ Fin 3 := ⟨![1, 2], by
      intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | (simp at h)⟩
    have heq : ![b, c] = ![a, b, c] ∘ emb := by funext i; fin_cases i <;> rfl
    rw [heq]; exact hlin.comp emb emb.injective
  have hlin_ac : LinearIndependent ℝ ![a, c] := by
    let emb : Fin 2 ↪ Fin 3 := ⟨![0, 2], by
      intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | (simp at h)⟩
    have heq : ![a, c] = ![a, b, c] ∘ emb := by funext i; fin_cases i <;> rfl
    rw [heq]; exact hlin.comp emb emb.injective
  have hb_ab := uAngle_bounds hlin_ab
  have hb_bc := uAngle_bounds hlin_bc
  have hb_ac := uAngle_bounds hlin_ac
  by_cases hsum_pi : Real.pi ≤ uAngle a b + uAngle b c
  · linarith [hb_ac.2.1]
  · push Not at hsum_pi
    set c₁₂ : ℝ := ⟪bh, ah⟫
    set c₁₃ : ℝ := ⟪bh, ch⟫
    set c₂₃ : ℝ := ⟪ah, ch⟫
    have hc12_abs := abs_lt_one_of_sq_lt_one hc12_lt
    have hc13_abs := abs_lt_one_of_sq_lt_one hc13_lt
    have hc23_abs := abs_lt_one_of_sq_lt_one hc23_lt
    have hcos_sum : Real.cos (uAngle a b + uAngle b c) =
        c₁₂ * c₁₃ - √(1 - c₁₂ ^ 2) * √(1 - c₁₃ ^ 2) := by
      rw [uAngle_symm a b, Real.cos_add]
      dsimp only [uAngle]
      rw [Real.cos_arccos (le_of_lt hc12_abs.1) (le_of_lt hc12_abs.2),
          Real.cos_arccos (le_of_lt hc13_abs.1) (le_of_lt hc13_abs.2),
          Real.sin_arccos, Real.sin_arccos]
    have hs_pos : 0 < √(1 - c₁₂ ^ 2) * √(1 - c₁₃ ^ 2) :=
      mul_pos (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_pos.mpr (by linarith))
    have hsq_ineq : (c₂₃ - c₁₂ * c₁₃) ^ 2 < (√(1 - c₁₂ ^ 2) * √(1 - c₁₃ ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
      linarith
    have habs := abs_lt_of_sq_lt_sq' hsq_ineq (le_of_lt hs_pos)
    have hcos_ac : Real.cos (uAngle a c) = c₂₃ := by
      dsimp only [uAngle, c₂₃, ah, ch]
      exact Real.cos_arccos (le_of_lt hc23_abs.1) (le_of_lt hc23_abs.2)
    have hcos_lt : Real.cos (uAngle a b + uAngle b c) < Real.cos (uAngle a c) := by
      rw [hcos_sum, hcos_ac]
      linarith [habs.1]
    by_contra hle
    push Not at hle
    have hmem1 : uAngle a b + uAngle b c ∈ Set.Icc 0 Real.pi :=
      ⟨by linarith [hb_ab.1, hb_bc.1], le_of_lt hsum_pi⟩
    have hmem2 : uAngle a c ∈ Set.Icc 0 Real.pi :=
      ⟨le_of_lt hb_ac.1, le_of_lt hb_ac.2.1⟩
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq] at hcos_lt; exact lt_irrefl _ hcos_lt
    · exact not_le_of_gt hcos_lt (le_of_lt (Real.strictAntiOn_cos hmem1 hmem2 hlt))

private lemma arccos_pos_comb {a b : E3}
    (hlin : LinearIndependent ℝ ![a, b]) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    uAngle a (s • a + t • b) + uAngle (s • a + t • b) b = uAngle a b := by
  obtain ⟨ha_pos, hb_pos, _⟩ := cauchy_strict_of_linIndep hlin
  obtain ⟨_, _, hc_sq⟩ := uAngle_bounds hlin
  set ah : E3 := ‖a‖⁻¹ • a
  set bh : E3 := ‖b‖⁻¹ • b
  set c : ℝ := ⟪ah, bh⟫
  have hah1 : ⟪ah, ah⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt ha_pos)),
        inv_mul_cancel₀ (ne_of_gt ha_pos), one_pow]
  have hbh1 : ⟪bh, bh⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hb_pos)),
        inv_mul_cancel₀ (ne_of_gt hb_pos), one_pow]
  set r : E3 := s • a + t • b
  let s' : ℝ := s * ‖a‖
  let t' : ℝ := t * ‖b‖
  have hs'_pos : 0 < s' := mul_pos hs ha_pos
  have ht'_pos : 0 < t' := mul_pos ht hb_pos
  have hr_eq : r = s' • ah + t' • bh := by
    dsimp only [r, s', t', ah, bh]
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ (ne_of_gt ha_pos), mul_one,
        smul_smul, mul_assoc, mul_inv_cancel₀ (ne_of_gt hb_pos), mul_one]
  have hlin_ar : LinearIndependent ℝ ![a, r] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    rw [Fin.sum_univ_two] at hg
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, r] at hg
    have hcomb : ∑ k : Fin 2, (![g 0 + g 1 * s, g 1 * t] k) • (![a, b] k) = 0 := by
      rw [Fin.sum_univ_two]
      change (g 0 + g 1 * s) • a + (g 1 * t) • b = 0
      rw [add_smul, mul_smul, mul_smul, add_assoc]
      simpa [smul_add] using hg
    have h1 := (Fintype.linearIndependent_iff.mp hlin) ![g 0 + g 1 * s, g 1 * t] hcomb 1
    have h0 := (Fintype.linearIndependent_iff.mp hlin) ![g 0 + g 1 * s, g 1 * t] hcomb 0
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    have hg1 : g 1 = 0 := (mul_eq_zero.mp h1).resolve_right (ne_of_gt ht)
    have hg0 : g 0 = 0 := by rw [hg1, zero_mul, add_zero] at h0; exact h0
    fin_cases i <;> assumption
  have hlin_rb : LinearIndependent ℝ ![r, b] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    rw [Fin.sum_univ_two] at hg
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, r] at hg
    have hcomb : ∑ k : Fin 2, (![g 0 * s, g 0 * t + g 1] k) • (![a, b] k) = 0 := by
      rw [Fin.sum_univ_two]
      change (g 0 * s) • a + (g 0 * t + g 1) • b = 0
      rw [add_smul, mul_smul, mul_smul, ← add_assoc]
      simpa [smul_add] using hg
    have h0 := (Fintype.linearIndependent_iff.mp hlin) ![g 0 * s, g 0 * t + g 1] hcomb 0
    have h1 := (Fintype.linearIndependent_iff.mp hlin) ![g 0 * s, g 0 * t + g 1] hcomb 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    have hg0 : g 0 = 0 := (mul_eq_zero.mp h0).resolve_right (ne_of_gt hs)
    have hg1 : g 1 = 0 := by rw [hg0, zero_mul, zero_add] at h1; exact h1
    fin_cases i <;> assumption
  obtain ⟨hθ₁_pos, hθ₁_lt, hc₁_sq⟩ := uAngle_bounds hlin_ar
  obtain ⟨hθ₂_pos, hθ₂_lt, hc₂_sq⟩ := uAngle_bounds hlin_rb
  set R : ℝ := ‖r‖
  have hR_pos : 0 < R := norm_pos_iff.mpr (fun h0 => hlin_ar.ne_zero (1 : Fin 2) (by simpa [r] using h0))
  have hR_sq : R ^ 2 = s' ^ 2 + 2 * s' * t' * c + t' ^ 2 := by
    dsimp only [R]
    rw [← real_inner_self_eq_norm_sq, hr_eq]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      conj_trivial, hah1, hbh1, real_inner_comm ah bh]
    dsimp only [c]
    ring
  set rh : E3 := R⁻¹ • r
  set c₁ : ℝ := ⟪ah, rh⟫
  set c₂ : ℝ := ⟪rh, bh⟫
  have hc₁_eq : c₁ = R⁻¹ * (s' + t' * c) := by
    calc c₁ = ⟪ah, R⁻¹ • (s' • ah + t' • bh)⟫ := by dsimp only [c₁, rh]; rw [hr_eq]
      _ = R⁻¹ * (s' * ⟪ah, ah⟫ + t' * ⟪ah, bh⟫) := by
            rw [inner_smul_right, inner_add_right, inner_smul_right ah ah s',
                inner_smul_right ah bh t']
      _ = R⁻¹ * (s' + t' * c) := by rw [hah1]; dsimp only [c]; ring
  have hc₂_eq : c₂ = R⁻¹ * (s' * c + t') := by
    calc c₂ = ⟪R⁻¹ • (s' • ah + t' • bh), bh⟫ := by dsimp only [c₂, rh]; rw [hr_eq]
      _ = R⁻¹ * (s' * ⟪ah, bh⟫ + t' * ⟪bh, bh⟫) := by
            rw [inner_smul_left, inner_add_left, inner_smul_left ah bh s',
                inner_smul_left bh bh t']
            simp only [conj_trivial]
      _ = R⁻¹ * (s' * c + t') := by rw [hbh1]; dsimp only [c]; ring
  set sc : ℝ := √(1 - c ^ 2)
  have hsc_pos : 0 < sc := Real.sqrt_pos.mpr (by linarith)
  have hsc_sq : sc ^ 2 = 1 - c ^ 2 := Real.sq_sqrt (by linarith)
  have hs₁_eq : √(1 - c₁ ^ 2) = R⁻¹ * t' * sc := by
    have hsq : 1 - c₁ ^ 2 = (R⁻¹ * t' * sc) ^ 2 := by
      rw [hc₁_eq]
      calc 1 - (R⁻¹ * (s' + t' * c)) ^ 2
          = R⁻¹ ^ 2 * (R ^ 2 - (s' + t' * c) ^ 2) := by
              field_simp [ne_of_gt hR_pos]
        _ = R⁻¹ ^ 2 * (t' ^ 2 * (1 - c ^ 2)) := by rw [hR_sq]; ring
        _ = (R⁻¹ * t' * sc) ^ 2 := by rw [← hsc_sq]; ring
    rw [hsq, Real.sqrt_sq (by positivity)]
  have hs₂_eq : √(1 - c₂ ^ 2) = R⁻¹ * s' * sc := by
    have hsq : 1 - c₂ ^ 2 = (R⁻¹ * s' * sc) ^ 2 := by
      rw [hc₂_eq]
      calc 1 - (R⁻¹ * (s' * c + t')) ^ 2
          = R⁻¹ ^ 2 * (R ^ 2 - (s' * c + t') ^ 2) := by
              field_simp [ne_of_gt hR_pos]
        _ = R⁻¹ ^ 2 * (s' ^ 2 * (1 - c ^ 2)) := by rw [hR_sq]; ring
        _ = (R⁻¹ * s' * sc) ^ 2 := by rw [← hsc_sq]; ring
    rw [hsq, Real.sqrt_sq (by positivity)]
  have hc₁_abs := abs_lt_one_of_sq_lt_one hc₁_sq
  have hc₂_abs := abs_lt_one_of_sq_lt_one hc₂_sq
  have hcos_sum : Real.cos (uAngle a r + uAngle r b) = c := by
    rw [Real.cos_add]
    dsimp only [uAngle]
    change Real.cos (Real.arccos c₁) * Real.cos (Real.arccos c₂) -
      Real.sin (Real.arccos c₁) * Real.sin (Real.arccos c₂) = c
    rw [Real.cos_arccos (le_of_lt hc₁_abs.1) (le_of_lt hc₁_abs.2),
        Real.cos_arccos (le_of_lt hc₂_abs.1) (le_of_lt hc₂_abs.2),
        Real.sin_arccos, Real.sin_arccos, hs₁_eq, hs₂_eq, hc₁_eq, hc₂_eq]
    have hnum : (s' + t' * c) * (s' * c + t') - t' * s' * sc ^ 2 = c * R ^ 2 := by
      rw [hsc_sq, hR_sq]; ring
    calc R⁻¹ * (s' + t' * c) * (R⁻¹ * (s' * c + t')) - R⁻¹ * t' * sc * (R⁻¹ * s' * sc)
        = R⁻¹ ^ 2 * ((s' + t' * c) * (s' * c + t') - t' * s' * sc ^ 2) := by ring
      _ = R⁻¹ ^ 2 * (c * R ^ 2) := by rw [hnum]
      _ = c := by field_simp [ne_of_gt hR_pos]
  have hsin_sum_pos : 0 < Real.sin (uAngle a r + uAngle r b) := by
    rw [Real.sin_add]
    dsimp only [uAngle]
    change 0 < Real.sin (Real.arccos c₁) * Real.cos (Real.arccos c₂) +
      Real.cos (Real.arccos c₁) * Real.sin (Real.arccos c₂)
    rw [Real.cos_arccos (le_of_lt hc₁_abs.1) (le_of_lt hc₁_abs.2),
        Real.cos_arccos (le_of_lt hc₂_abs.1) (le_of_lt hc₂_abs.2),
        Real.sin_arccos, Real.sin_arccos, hs₁_eq, hs₂_eq, hc₁_eq, hc₂_eq]
    have hval : R⁻¹ * t' * sc * (R⁻¹ * (s' * c + t')) +
        R⁻¹ * (s' + t' * c) * (R⁻¹ * s' * sc) = sc := by
      have hnum : t' * (s' * c + t') + (s' + t' * c) * s' = R ^ 2 := by
        rw [hR_sq]; ring
      calc R⁻¹ * t' * sc * (R⁻¹ * (s' * c + t')) + R⁻¹ * (s' + t' * c) * (R⁻¹ * s' * sc)
          = sc * (R⁻¹ ^ 2 * (t' * (s' * c + t') + (s' + t' * c) * s')) := by ring
        _ = sc * (R⁻¹ ^ 2 * R ^ 2) := by rw [hnum]
        _ = sc := by field_simp [ne_of_gt hR_pos]
    rw [hval]
    exact hsc_pos
  have hsum_le_pi : uAngle a r + uAngle r b ≤ Real.pi := by
    by_contra hgt
    push Not at hgt
    have hnonneg : 0 ≤ Real.sin ((uAngle a r + uAngle r b) - Real.pi) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hθ₁_lt, hθ₂_lt])
    rw [Real.sin_sub_pi] at hnonneg
    linarith
  calc uAngle a r + uAngle r b
      = Real.arccos (Real.cos (uAngle a r + uAngle r b)) :=
          (Real.arccos_cos (by linarith [hθ₁_pos, hθ₂_pos]) hsum_le_pi).symm
    _ = uAngle a b := by rw [hcos_sum]; rfl

private lemma deg4_convex_unfold_props
    {u₁ u₂ u₃ u₄ : E3} {V₁ V₃ V₄ W : E2}
    (hlin : LinearIndependent ℝ ![u₁, u₂, u₃])
    {α₁ α₂ β₃ β₄ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hβ₃ : 0 < β₃) (hβ₄ : 0 < β₄)
    (hrad : β₃ • u₃ + β₄ • u₄ = α₁ • u₁ + α₂ • u₂)
    (hV₁_norm : ‖V₁‖ = ‖u₁‖)
    (hV₃_norm : ‖V₃‖ = ‖u₃‖)
    (hV₄_norm : ‖V₄‖ = ‖u₄‖)
    (hW_norm : ‖W‖ = ‖u₂‖)
    (hdot13 : ⟪V₁, V₃⟫ = ⟪u₁, u₃⟫)
    (hdot14 : ⟪V₁, V₄⟫ = ⟪u₁, u₄⟫)
    (hdot32 : ⟪V₃, W⟫ = ⟪u₃, u₂⟫)
    (hdet13 : 0 < det2 V₁ V₃)
    (hdet14 : det2 V₁ V₄ < 0)
    (hdet32 : 0 < det2 V₃ W) :
    ‖u₄ - u₂‖ < ‖V₄ - W‖ ∧ (0 ≤ det2 V₁ W ∨ 0 < det2 W V₄) := by
  have hu₁_pos : 0 < ‖u₁‖ := norm_pos_iff.mpr (fun h => hlin.ne_zero (0 : Fin 3) (by simpa using h))
  have hu₂_pos : 0 < ‖u₂‖ := norm_pos_iff.mpr (fun h => hlin.ne_zero (1 : Fin 3) (by simpa using h))
  have hu₃_pos : 0 < ‖u₃‖ := norm_pos_iff.mpr (fun h => hlin.ne_zero (2 : Fin 3) (by simpa using h))
  have hu₄_eq : u₄ = β₄⁻¹ • (α₁ • u₁ + α₂ • u₂ - β₃ • u₃) := by
    have h1 : β₄ • u₄ = α₁ • u₁ + α₂ • u₂ - β₃ • u₃ := by
      calc β₄ • u₄ = (β₃ • u₃ + β₄ • u₄) - β₃ • u₃ := by abel
        _ = α₁ • u₁ + α₂ • u₂ - β₃ • u₃ := by rw [hrad]
    rw [← h1, inv_smul_smul₀ (ne_of_gt hβ₄)]
  have hlin124 : LinearIndependent ℝ ![u₁, u₂, u₄] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    rw [Fin.sum_univ_three] at hg
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hg
    change g 0 • u₁ + g 1 • u₂ + g 2 • u₄ = 0 at hg
    rw [hu₄_eq, smul_smul] at hg
    set c : ℝ := g 2 * β₄⁻¹
    have hcomb : ∑ k : Fin 3, (![g 0 + c * α₁, g 1 + c * α₂, -(c * β₃)] k) • (![u₁, u₂, u₃] k) = 0 := by
      rw [Fin.sum_univ_three]
      change (g 0 + c * α₁) • u₁ + (g 1 + c * α₂) • u₂ + -(c * β₃) • u₃ = 0
      simp only [add_smul, mul_smul, neg_smul, smul_sub, smul_add] at hg ⊢
      rw [← hg]; abel
    have h2 := (Fintype.linearIndependent_iff.mp hlin) _ hcomb 2
    have h0 := (Fintype.linearIndependent_iff.mp hlin) _ hcomb 0
    have h1 := (Fintype.linearIndependent_iff.mp hlin) _ hcomb 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    change -(c * β₃) = 0 at h2
    have hc0 : c = 0 := (mul_eq_zero.mp (neg_eq_zero.mp h2)).resolve_right (ne_of_gt hβ₃)
    have hg2 : g 2 = 0 := (mul_eq_zero.mp hc0).resolve_right (inv_ne_zero (ne_of_gt hβ₄))
    have hg0 : g 0 = 0 := by rw [hc0, zero_mul, add_zero] at h0; exact h0
    have hg1 : g 1 = 0 := by rw [hc0, zero_mul, add_zero] at h1; exact h1
    fin_cases i <;> assumption
  have hu₄_pos : 0 < ‖u₄‖ := norm_pos_iff.mpr (fun h => hlin124.ne_zero (2 : Fin 3) (by simpa using h))
  -- Lower bound: δ < α + β + γ
  set α : ℝ := uAngle u₃ u₂
  set β : ℝ := uAngle u₁ u₃
  set γ : ℝ := uAngle u₁ u₄
  set δ : ℝ := uAngle u₂ u₄
  have hlin132 : LinearIndependent ℝ ![u₁, u₃, u₂] := by
    let e : Fin 3 ≃ Fin 3 := Equiv.swap 1 2
    have heq : ![u₁, u₃, u₂] = ![u₁, u₂, u₃] ∘ e := by funext i; fin_cases i <;> rfl
    rw [heq]; exact hlin.comp e e.injective
  have hlin214 : LinearIndependent ℝ ![u₂, u₁, u₄] := by
    let e : Fin 3 ≃ Fin 3 := Equiv.swap 0 1
    have heq : ![u₂, u₁, u₄] = ![u₁, u₂, u₄] ∘ e := by funext i; fin_cases i <;> rfl
    rw [heq]; exact hlin124.comp e e.injective
  have hlow1 : uAngle u₁ u₂ < β + α := arccos_triangle_strict hlin132
  have hlow2 : δ < uAngle u₁ u₂ + γ := by
    have := arccos_triangle_strict hlin214
    rwa [uAngle_symm u₂ u₁] at this
  have hδ_lt_sum : δ < α + β + γ := by linarith
  -- Upper bound: α + β + γ + δ < 2 * π via r = α₁ • u₁ + β₄ • (-u₄) = β₃ • u₃ - α₂ • u₂
  let r : E3 := α₁ • u₁ + β₄ • (-u₄)
  have hr_alt : r + α₂ • u₂ = β₃ • u₃ := by
    dsimp only [r]
    rw [smul_neg]
    calc α₁ • u₁ + -(β₄ • u₄) + α₂ • u₂
        = (α₁ • u₁ + α₂ • u₂) - β₄ • u₄ := by abel
      _ = (β₃ • u₃ + β₄ • u₄) - β₄ • u₄ := by rw [← hrad]
      _ = β₃ • u₃ := by abel
  have hr_eq2 : r = β₃ • u₃ - α₂ • u₂ := by
    calc r = (r + α₂ • u₂) - α₂ • u₂ := by abel
      _ = β₃ • u₃ - α₂ • u₂ := by rw [hr_alt]
  have hlin_u1_nu4 : LinearIndependent ℝ ![u₁, -u₄] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    rw [Fin.sum_univ_two] at hg
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hg
    have hcomb : ∑ k : Fin 3, (![g 0, (0 : ℝ), -g 1] k) • (![u₁, u₂, u₄] k) = 0 := by
      rw [Fin.sum_univ_three]
      change g 0 • u₁ + (0 : ℝ) • u₂ + (-g 1) • u₄ = 0
      rw [zero_smul, add_zero, neg_smul, ← smul_neg]
      exact hg
    have h0 := (Fintype.linearIndependent_iff.mp hlin124) _ hcomb 0
    have h2 := (Fintype.linearIndependent_iff.mp hlin124) _ hcomb 2
    simp only [Matrix.cons_val_zero] at h0
    change -g 1 = 0 at h2
    have hg1 : g 1 = 0 := neg_eq_zero.mp h2
    fin_cases i <;> assumption
  have hlin_r_u2 : LinearIndependent ℝ ![r, u₂] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    rw [Fin.sum_univ_two] at hg
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hg
    rw [hr_eq2] at hg
    have hcomb : ∑ k : Fin 3, (![(0 : ℝ), g 1 - g 0 * α₂, g 0 * β₃] k) • (![u₁, u₂, u₃] k) = 0 := by
      rw [Fin.sum_univ_three]
      change (0 : ℝ) • u₁ + (g 1 - g 0 * α₂) • u₂ + (g 0 * β₃) • u₃ = 0
      rw [zero_smul, zero_add, sub_smul, mul_smul, mul_smul]
      rw [← hg, smul_sub, smul_smul, smul_smul]; abel
    have h2 := (Fintype.linearIndependent_iff.mp hlin) _ hcomb 2
    have h1 := (Fintype.linearIndependent_iff.mp hlin) _ hcomb 1
    change g 0 * β₃ = 0 at h2
    simp only [Matrix.cons_val_one] at h1
    have hg0 : g 0 = 0 := (mul_eq_zero.mp h2).resolve_right (ne_of_gt hβ₃)
    have hg1 : g 1 = 0 := by rw [hg0, zero_mul, sub_zero] at h1; exact h1
    fin_cases i <;> assumption
  have hlin_u1_r_u3 : LinearIndependent ℝ ![u₁, r, u₃] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    rw [Fin.sum_univ_three] at hg
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hg
    change g 0 • u₁ + g 1 • r + g 2 • u₃ = 0 at hg
    rw [hr_eq2] at hg
    have hcomb : ∑ k : Fin 3, (![g 0, -(g 1 * α₂), g 1 * β₃ + g 2] k) • (![u₁, u₂, u₃] k) = 0 := by
      rw [Fin.sum_univ_three]
      change g 0 • u₁ + -(g 1 * α₂) • u₂ + (g 1 * β₃ + g 2) • u₃ = 0
      simp only [add_smul, neg_smul, smul_sub, smul_smul] at hg ⊢
      rw [← hg]; abel
    have h0 := (Fintype.linearIndependent_iff.mp hlin) _ hcomb 0
    have h1 := (Fintype.linearIndependent_iff.mp hlin) _ hcomb 1
    have h2 := (Fintype.linearIndependent_iff.mp hlin) _ hcomb 2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    change g 1 * β₃ + g 2 = 0 at h2
    have hg1 : g 1 = 0 := (mul_eq_zero.mp (neg_eq_zero.mp h1)).resolve_right (ne_of_gt hα₂)
    have hg2 : g 2 = 0 := by rw [hg1, zero_mul, zero_add] at h2; exact h2
    fin_cases i <;> assumption
  have hlin_r_nu4_u2 : LinearIndependent ℝ ![r, -u₄, u₂] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    rw [Fin.sum_univ_three] at hg
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hg
    change g 0 • r + g 1 • (-u₄) + g 2 • u₂ = 0 at hg
    have hnu4 : -u₄ = β₄⁻¹ • (r - α₁ • u₁) := by
      have h1 : β₄ • (-u₄) = r - α₁ • u₁ := by dsimp only [r]; abel
      rw [← h1, inv_smul_smul₀ (ne_of_gt hβ₄)]
    rw [hnu4, smul_smul] at hg
    set c : ℝ := g 1 * β₄⁻¹
    rw [hr_eq2] at hg
    have hcomb : ∑ k : Fin 3,
        ![-(c * α₁), g 2 - (g 0 + c) * α₂, (g 0 + c) * β₃] k • (![u₁, u₂, u₃] k) = 0 := by
      rw [Fin.sum_univ_three]
      change -(c * α₁) • u₁ + (g 2 - (g 0 + c) * α₂) • u₂ + ((g 0 + c) * β₃) • u₃ = 0
      simp only [sub_smul, add_smul, mul_smul, neg_smul, smul_sub] at hg ⊢
      rw [← hg]; abel
    have h0 := (Fintype.linearIndependent_iff.mp hlin) _ hcomb 0
    have h2 := (Fintype.linearIndependent_iff.mp hlin) _ hcomb 2
    have h1 := (Fintype.linearIndependent_iff.mp hlin) _ hcomb 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    change (g 0 + c) * β₃ = 0 at h2
    have hc0 : c = 0 := (mul_eq_zero.mp (neg_eq_zero.mp h0)).resolve_right (ne_of_gt hα₁)
    have hg1 : g 1 = 0 := (mul_eq_zero.mp hc0).resolve_right (inv_ne_zero (ne_of_gt hβ₄))
    have hg0 : g 0 = 0 := by
      have := (mul_eq_zero.mp h2).resolve_right (ne_of_gt hβ₃)
      linarith
    have hg2 : g 2 = 0 := by rw [hg0, hc0] at h1; linarith
    fin_cases i <;> assumption
  have hneg_angle : ∀ x : E3, uAngle x (-u₄) = Real.pi - uAngle x u₄ := by
    intro x
    dsimp only [uAngle]
    rw [norm_neg, smul_neg, inner_neg_right, Real.arccos_neg]
  have hcomb1 : uAngle u₁ r + uAngle r (-u₄) = Real.pi - γ := by
    have h := arccos_pos_comb hlin_u1_nu4 hα₁ hβ₄
    change uAngle u₁ r + uAngle r (-u₄) = uAngle u₁ (-u₄) at h
    rw [h, hneg_angle u₁]
  have hcomb2 : uAngle r u₃ + α = uAngle r u₂ := by
    have hu₃_pos_comb : u₃ = (β₃⁻¹ * 1) • r + (β₃⁻¹ * α₂) • u₂ := by
      have : u₃ = β₃⁻¹ • (β₃ • u₃) := (inv_smul_smul₀ (ne_of_gt hβ₃) u₃).symm
      rw [this, ← hr_alt, smul_add, smul_smul, mul_one]
    have h := arccos_pos_comb hlin_r_u2
      (mul_pos (inv_pos.mpr hβ₃) zero_lt_one) (mul_pos (inv_pos.mpr hβ₃) hα₂)
    rw [← hu₃_pos_comb] at h
    exact h
  have htri1 : β < uAngle u₁ r + uAngle r u₃ := arccos_triangle_strict hlin_u1_r_u3
  have htri2 : uAngle r u₂ < uAngle r (-u₄) + (Real.pi - δ) := by
    have h := arccos_triangle_strict hlin_r_nu4_u2
    rwa [uAngle_symm (-u₄) u₂, hneg_angle u₂] at h
  have hsum_lt_2pi : α + β + γ + δ < 2 * Real.pi := by linarith
  -- Bounds on α, β, γ, δ
  have hlin_u32 : LinearIndependent ℝ ![u₃, u₂] := by
    let emb : Fin 2 ↪ Fin 3 := ⟨![2, 1], by
      intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | (simp at h)⟩
    have heq : ![u₃, u₂] = ![u₁, u₂, u₃] ∘ emb := by funext i; fin_cases i <;> rfl
    rw [heq]; exact hlin.comp emb emb.injective
  have hlin_u13 : LinearIndependent ℝ ![u₁, u₃] := by
    let emb : Fin 2 ↪ Fin 3 := ⟨![0, 2], by
      intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | (simp at h)⟩
    have heq : ![u₁, u₃] = ![u₁, u₂, u₃] ∘ emb := by funext i; fin_cases i <;> rfl
    rw [heq]; exact hlin.comp emb emb.injective
  have hlin_u14 : LinearIndependent ℝ ![u₁, u₄] := by
    let emb : Fin 2 ↪ Fin 3 := ⟨![0, 2], by
      intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | (simp at h)⟩
    have heq : ![u₁, u₄] = ![u₁, u₂, u₄] ∘ emb := by funext i; fin_cases i <;> rfl
    rw [heq]; exact hlin124.comp emb emb.injective
  have hlin_u24 : LinearIndependent ℝ ![u₂, u₄] := by
    let emb : Fin 2 ↪ Fin 3 := ⟨![1, 2], by
      intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | (simp at h)⟩
    have heq : ![u₂, u₄] = ![u₁, u₂, u₄] ∘ emb := by funext i; fin_cases i <;> rfl
    rw [heq]; exact hlin124.comp emb emb.injective
  obtain ⟨hα_pos, hα_lt, hcα_sq⟩ := uAngle_bounds hlin_u32
  obtain ⟨hβ_pos, hβ_lt, hcβ_sq⟩ := uAngle_bounds hlin_u13
  obtain ⟨hγ_pos, hγ_lt, hcγ_sq⟩ := uAngle_bounds hlin_u14
  obtain ⟨hδ_pos, hδ_lt, hcδ_sq⟩ := uAngle_bounds hlin_u24
  -- 2D unit vectors in orthonormal frame (e₁, e₂) along V₁
  let e₁ : E2 := ‖u₁‖⁻¹ • V₁
  let e₂ : E2 := !₂[-(e₁ 1), e₁ 0]
  let Vh₃ : E2 := ‖u₃‖⁻¹ • V₃
  let Vh₄ : E2 := ‖u₄‖⁻¹ • V₄
  let Wh : E2 := ‖u₂‖⁻¹ • W
  have he₁_unit : (e₁ 0) ^ 2 + (e₁ 1) ^ 2 = 1 := by
    rw [← e2_norm_sq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hu₁_pos)),
        hV₁_norm, inv_mul_cancel₀ (ne_of_gt hu₁_pos), one_pow]
  have hVh₃_unit : (Vh₃ 0) ^ 2 + (Vh₃ 1) ^ 2 = 1 := by
    rw [← e2_norm_sq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hu₃_pos)),
        hV₃_norm, inv_mul_cancel₀ (ne_of_gt hu₃_pos), one_pow]
  have hVh₄_unit : (Vh₄ 0) ^ 2 + (Vh₄ 1) ^ 2 = 1 := by
    rw [← e2_norm_sq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hu₄_pos)),
        hV₄_norm, inv_mul_cancel₀ (ne_of_gt hu₄_pos), one_pow]
  have hWh_unit : (Wh 0) ^ 2 + (Wh 1) ^ 2 = 1 := by
    rw [← e2_norm_sq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hu₂_pos)),
        hW_norm, inv_mul_cancel₀ (ne_of_gt hu₂_pos), one_pow]
  let tx : E2 → ℝ := fun z => ⟪z, e₁⟫
  let ty : E2 → ℝ := fun z => ⟪z, e₂⟫
  have hty_det : ∀ z : E2, ty z = det2 e₁ z := by
    intro z; dsimp only [ty, e₂, det2]; rw [e2_inner]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hnorm_t : ∀ z : E2, (tx z) ^ 2 + (ty z) ^ 2 = (z 0) ^ 2 + (z 1) ^ 2 := by
    intro z
    dsimp only [tx, ty, e₂]
    rw [e2_inner z e₁, e2_inner z !₂[-(e₁ 1), e₁ 0]]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    calc (z 0 * e₁ 0 + z 1 * e₁ 1) ^ 2 + (z 0 * -e₁ 1 + z 1 * e₁ 0) ^ 2
        = ((e₁ 0) ^ 2 + (e₁ 1) ^ 2) * ((z 0) ^ 2 + (z 1) ^ 2) := by ring
      _ = (z 0) ^ 2 + (z 1) ^ 2 := by rw [he₁_unit, one_mul]
  have hinner_t : ∀ a b : E2, tx a * tx b + ty a * ty b = ⟪a, b⟫ := by
    intro a b
    dsimp only [tx, ty, e₂]
    rw [e2_inner a e₁, e2_inner b e₁, e2_inner a !₂[-(e₁ 1), e₁ 0],
        e2_inner b !₂[-(e₁ 1), e₁ 0], e2_inner a b]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    calc (a 0 * e₁ 0 + a 1 * e₁ 1) * (b 0 * e₁ 0 + b 1 * e₁ 1) +
         (a 0 * -e₁ 1 + a 1 * e₁ 0) * (b 0 * -e₁ 1 + b 1 * e₁ 0)
        = ((e₁ 0) ^ 2 + (e₁ 1) ^ 2) * (a 0 * b 0 + a 1 * b 1) := by ring
      _ = a 0 * b 0 + a 1 * b 1 := by rw [he₁_unit, one_mul]
  have hdet_t : ∀ a b : E2, tx a * ty b - ty a * tx b = det2 a b := by
    intro a b
    dsimp only [tx, ty, e₂, det2]
    rw [e2_inner a e₁, e2_inner b !₂[-(e₁ 1), e₁ 0],
        e2_inner a !₂[-(e₁ 1), e₁ 0], e2_inner b e₁]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    calc (a 0 * e₁ 0 + a 1 * e₁ 1) * (b 0 * -e₁ 1 + b 1 * e₁ 0) -
         (a 0 * -e₁ 1 + a 1 * e₁ 0) * (b 0 * e₁ 0 + b 1 * e₁ 1)
        = ((e₁ 0) ^ 2 + (e₁ 1) ^ 2) * (a 0 * b 1 - a 1 * b 0) := by ring
      _ = a 0 * b 1 - a 1 * b 0 := by rw [he₁_unit, one_mul]
  have hcα_abs := abs_lt_one_of_sq_lt_one hcα_sq
  have hcβ_abs := abs_lt_one_of_sq_lt_one hcβ_sq
  have hcγ_abs := abs_lt_one_of_sq_lt_one hcγ_sq
  have hcδ_abs := abs_lt_one_of_sq_lt_one hcδ_sq
  -- Coordinates of Vh₃: (cos β, sin β)
  have htx_V₃ : tx Vh₃ = Real.cos β := by
    dsimp only [tx, e₁, Vh₃, β, uAngle]
    rw [Real.cos_arccos (le_of_lt hcβ_abs.1) (le_of_lt hcβ_abs.2), real_inner_comm]
    rw [inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, hdot13]
  have hty_V₃_pos : 0 < ty Vh₃ := by
    rw [hty_det]
    have : det2 e₁ Vh₃ = (‖u₁‖⁻¹ * ‖u₃‖⁻¹) * det2 V₁ V₃ := by
      dsimp only [e₁, Vh₃, det2]; simp only [PiLp.smul_apply, smul_eq_mul]; ring
    rw [this]; exact mul_pos (by positivity) hdet13
  have hty_V₃ : ty Vh₃ = Real.sin β := by
    have hn := hnorm_t Vh₃; rw [hVh₃_unit, htx_V₃] at hn
    have hsin_pos : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi hβ_pos hβ_lt
    have hsq : (ty Vh₃) ^ 2 = (Real.sin β) ^ 2 := by linarith [Real.sin_sq_add_cos_sq β]
    exact (sq_eq_sq₀ (le_of_lt hty_V₃_pos) (le_of_lt hsin_pos)).mp hsq
  -- Coordinates of Vh₄: (cos γ, -sin γ)
  have htx_V₄ : tx Vh₄ = Real.cos γ := by
    dsimp only [tx, e₁, Vh₄, γ, uAngle]
    rw [Real.cos_arccos (le_of_lt hcγ_abs.1) (le_of_lt hcγ_abs.2), real_inner_comm]
    rw [inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, hdot14]
  have hty_V₄_neg : ty Vh₄ < 0 := by
    rw [hty_det]
    have : det2 e₁ Vh₄ = (‖u₁‖⁻¹ * ‖u₄‖⁻¹) * det2 V₁ V₄ := by
      dsimp only [e₁, Vh₄, det2]; simp only [PiLp.smul_apply, smul_eq_mul]; ring
    rw [this]; exact mul_neg_of_pos_of_neg (by positivity) hdet14
  have hty_V₄ : ty Vh₄ = -Real.sin γ := by
    have hn := hnorm_t Vh₄; rw [hVh₄_unit, htx_V₄] at hn
    have hsin_pos : 0 < Real.sin γ := Real.sin_pos_of_pos_of_lt_pi hγ_pos hγ_lt
    have hsq : (-ty Vh₄) ^ 2 = (Real.sin γ) ^ 2 := by linarith [Real.sin_sq_add_cos_sq γ]
    linarith [(sq_eq_sq₀ (by linarith) (le_of_lt hsin_pos)).mp hsq]
  -- Coordinates of Wh: (cos(α + β), sin(α + β))
  have hdot_V3W : Real.cos β * tx Wh + Real.sin β * ty Wh = Real.cos α := by
    have hi := hinner_t Vh₃ Wh
    rw [htx_V₃, hty_V₃] at hi
    rw [hi]
    dsimp only [Vh₃, Wh, α, uAngle]
    rw [Real.cos_arccos (le_of_lt hcα_abs.1) (le_of_lt hcα_abs.2)]
    rw [inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, hdot32]
  have hdet_V3W_pos : 0 < Real.cos β * ty Wh - Real.sin β * tx Wh := by
    have hd := hdet_t Vh₃ Wh
    rw [htx_V₃, hty_V₃] at hd
    rw [hd]
    have : det2 Vh₃ Wh = (‖u₃‖⁻¹ * ‖u₂‖⁻¹) * det2 V₃ W := by
      dsimp only [Vh₃, Wh, det2]; simp only [PiLp.smul_apply, smul_eq_mul]; ring
    rw [this]; exact mul_pos (by positivity) hdet32
  have hdet_V3W : Real.cos β * ty Wh - Real.sin β * tx Wh = Real.sin α := by
    have hn := hnorm_t Wh; rw [hWh_unit] at hn
    have hid : (Real.cos β * tx Wh + Real.sin β * ty Wh) ^ 2 +
        (Real.cos β * ty Wh - Real.sin β * tx Wh) ^ 2 =
        ((Real.cos β) ^ 2 + (Real.sin β) ^ 2) * ((tx Wh) ^ 2 + (ty Wh) ^ 2) := by ring
    have hcsβ : (Real.cos β) ^ 2 + (Real.sin β) ^ 2 = 1 := by linarith [Real.sin_sq_add_cos_sq β]
    rw [hdot_V3W, hn, hcsβ, one_mul] at hid
    have hsin_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα_pos hα_lt
    have hsq : (Real.cos β * ty Wh - Real.sin β * tx Wh) ^ 2 = (Real.sin α) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq α]
    exact (sq_eq_sq₀ (le_of_lt hdet_V3W_pos) (le_of_lt hsin_pos)).mp hsq
  have htx_W : tx Wh = Real.cos (α + β) := by
    have hcsβ : (Real.cos β) ^ 2 + (Real.sin β) ^ 2 = 1 := by linarith [Real.sin_sq_add_cos_sq β]
    rw [Real.cos_add]
    calc tx Wh = ((Real.cos β) ^ 2 + (Real.sin β) ^ 2) * tx Wh := by rw [hcsβ, one_mul]
      _ = Real.cos β * (Real.cos β * tx Wh + Real.sin β * ty Wh) -
          Real.sin β * (Real.cos β * ty Wh - Real.sin β * tx Wh) := by ring
      _ = Real.cos α * Real.cos β - Real.sin α * Real.sin β := by
          rw [hdot_V3W, hdet_V3W]; ring
  have hty_W : ty Wh = Real.sin (α + β) := by
    have hcsβ : (Real.cos β) ^ 2 + (Real.sin β) ^ 2 = 1 := by linarith [Real.sin_sq_add_cos_sq β]
    rw [Real.sin_add]
    calc ty Wh = ((Real.cos β) ^ 2 + (Real.sin β) ^ 2) * ty Wh := by rw [hcsβ, one_mul]
      _ = Real.sin β * (Real.cos β * tx Wh + Real.sin β * ty Wh) +
          Real.cos β * (Real.cos β * ty Wh - Real.sin β * tx Wh) := by ring
      _ = Real.sin α * Real.cos β + Real.cos α * Real.sin β := by
          rw [hdot_V3W, hdet_V3W]; ring
  -- Claim 1: ‖u₄ - u₂‖ < ‖V₄ - W‖
  have hWV4_dot : ⟪Wh, Vh₄⟫ = Real.cos (α + β + γ) := by
    rw [← hinner_t Wh Vh₄, htx_W, hty_W, htx_V₄, hty_V₄, Real.cos_add (α + β) γ]
    ring
  have hcos_lt_δ : Real.cos (α + β + γ) < Real.cos δ := by
    have hmem_δ : δ ∈ Set.Icc 0 Real.pi := ⟨le_of_lt hδ_pos, le_of_lt hδ_lt⟩
    by_cases hle_pi : α + β + γ ≤ Real.pi
    · exact Real.strictAntiOn_cos hmem_δ ⟨by linarith, hle_pi⟩ hδ_lt_sum
    · push Not at hle_pi
      have hmem2 : 2 * Real.pi - (α + β + γ) ∈ Set.Icc 0 Real.pi :=
        ⟨by linarith, by linarith⟩
      have hlt2 : δ < 2 * Real.pi - (α + β + γ) := by linarith
      rw [← Real.cos_two_pi_sub (α + β + γ)]
      exact Real.strictAntiOn_cos hmem_δ hmem2 hlt2
  have hdot_WV4_lt : ⟪W, V₄⟫ < ⟪u₂, u₄⟫ := by
    have h1 : ⟪W, V₄⟫ = ‖u₂‖ * ‖u₄‖ * ⟪Wh, Vh₄⟫ := by
      dsimp only [Wh, Vh₄]
      rw [inner_smul_left, inner_smul_right]
      simp only [conj_trivial]
      field_simp [ne_of_gt hu₂_pos, ne_of_gt hu₄_pos]
    have h2 : ⟪u₂, u₄⟫ = ‖u₂‖ * ‖u₄‖ * Real.cos δ := by
      dsimp only [δ, uAngle]
      rw [Real.cos_arccos (le_of_lt hcδ_abs.1) (le_of_lt hcδ_abs.2)]
      rw [inner_smul_left, inner_smul_right]
      simp only [conj_trivial]
      field_simp [ne_of_gt hu₂_pos, ne_of_gt hu₄_pos]
    rw [h1, h2, hWV4_dot]
    exact mul_lt_mul_of_pos_left hcos_lt_δ (mul_pos hu₂_pos hu₄_pos)
  have hdist_claim : ‖u₄ - u₂‖ < ‖V₄ - W‖ := by
    have hsq : ‖u₄ - u₂‖ ^ 2 < ‖V₄ - W‖ ^ 2 := by
      rw [norm_sub_sq_real u₄ u₂, norm_sub_sq_real V₄ W, hV₄_norm, hW_norm,
          real_inner_comm u₂ u₄, real_inner_comm W V₄]
      linarith only [hdot_WV4_lt]
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg (V₄ - W)) hsq
  -- Claim 2: 0 ≤ det2 V₁ W ∨ 0 < det2 W V₄
  refine ⟨hdist_claim, ?_⟩
  by_cases hab_pi : α + β ≤ Real.pi
  · left
    have hsin_nn : 0 ≤ Real.sin (α + β) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) hab_pi
    have hscale : det2 V₁ W = ‖u₁‖ * ‖u₂‖ * ty Wh := by
      rw [hty_det]
      dsimp only [e₁, Wh, det2]
      simp only [PiLp.smul_apply, smul_eq_mul]
      field_simp [ne_of_gt hu₁_pos, ne_of_gt hu₂_pos]
    rw [hscale, hty_W]
    exact mul_nonneg (by positivity) hsin_nn
  · right
    push Not at hab_pi
    have hdet_WV4 : det2 Wh Vh₄ = Real.sin (2 * Real.pi - (α + β + γ)) := by
      rw [← hdet_t Wh Vh₄, htx_W, hty_W, htx_V₄, hty_V₄]
      have h1 : Real.sin (2 * Real.pi - (α + β + γ)) = -Real.sin (α + β + γ) := by
        have : 2 * Real.pi - (α + β + γ) = -(α + β + γ) + 2 * Real.pi := by ring
        rw [this, Real.sin_add_two_pi, Real.sin_neg]
      rw [h1, Real.sin_add (α + β) γ]
      ring
    have hsin_pos : 0 < Real.sin (2 * Real.pi - (α + β + γ)) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hscale : det2 W V₄ = ‖u₂‖ * ‖u₄‖ * det2 Wh Vh₄ := by
      dsimp only [Wh, Vh₄, det2]
      simp only [PiLp.smul_apply, smul_eq_mul]
      field_simp [ne_of_gt hu₂_pos, ne_of_gt hu₄_pos]
    rw [hscale, hdet_WV4]
    exact mul_pos (mul_pos hu₂_pos hu₄_pos) hsin_pos

private lemma voronoi_triangles_disjoint
    {U₀ U₁ C₁ V₀ V₁ C₂ : E2} (hne : C₁ ≠ C₂)
    (hU₀ : ‖U₀ - C₁‖ ≤ ‖U₀ - C₂‖) (hU₁ : ‖U₁ - C₁‖ ≤ ‖U₁ - C₂‖)
    (hV₀ : ‖V₀ - C₂‖ ≤ ‖V₀ - C₁‖) (hV₁ : ‖V₁ - C₂‖ ≤ ‖V₁ - C₁‖)
    {a₀ a₁ a₂ b₀ b₁ b₂ : ℝ}
    (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha : a₀ + a₁ + a₂ = 1)
    (hb₀ : 0 < b₀) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hb : b₀ + b₁ + b₂ = 1) :
    a₀ • U₀ + a₁ • U₁ + a₂ • C₁ ≠ b₀ • V₀ + b₁ • V₁ + b₂ • C₂ := by
  let Φ : E2 → ℝ := fun X => 2 * ⟪X, C₂ - C₁⟫ + (‖C₁‖ ^ 2 - ‖C₂‖ ^ 2)
  have hΦ_eq : ∀ X : E2, Φ X = ‖X - C₁‖ ^ 2 - ‖X - C₂‖ ^ 2 := by
    intro X
    dsimp only [Φ]
    rw [norm_sub_sq_real X C₁, norm_sub_sq_real X C₂, inner_sub_right]
    ring
  have hΦ_aff : ∀ (c₀ c₁ c₂ : ℝ) (hc : c₀ + c₁ + c₂ = 1) (X₀ X₁ X₂ : E2),
      Φ (c₀ • X₀ + c₁ • X₁ + c₂ • X₂) = c₀ * Φ X₀ + c₁ * Φ X₁ + c₂ * Φ X₂ := by
    intro c₀ c₁ c₂ hc X₀ X₁ X₂
    dsimp only [Φ]
    simp only [inner_add_left, inner_smul_left, conj_trivial]
    calc 2 * (c₀ * ⟪X₀, C₂ - C₁⟫ + c₁ * ⟪X₁, C₂ - C₁⟫ + c₂ * ⟪X₂, C₂ - C₁⟫) +
         (‖C₁‖ ^ 2 - ‖C₂‖ ^ 2)
        = 2 * (c₀ * ⟪X₀, C₂ - C₁⟫ + c₁ * ⟪X₁, C₂ - C₁⟫ + c₂ * ⟪X₂, C₂ - C₁⟫) +
          (c₀ + c₁ + c₂) * (‖C₁‖ ^ 2 - ‖C₂‖ ^ 2) := by rw [hc, one_mul]
      _ = c₀ * (2 * ⟪X₀, C₂ - C₁⟫ + (‖C₁‖ ^ 2 - ‖C₂‖ ^ 2)) +
          c₁ * (2 * ⟪X₁, C₂ - C₁⟫ + (‖C₁‖ ^ 2 - ‖C₂‖ ^ 2)) +
          c₂ * (2 * ⟪X₂, C₂ - C₁⟫ + (‖C₁‖ ^ 2 - ‖C₂‖ ^ 2)) := by ring
  have hΦ_U₀ : Φ U₀ ≤ 0 := by
    rw [hΦ_eq]; nlinarith [norm_nonneg (U₀ - C₁), norm_nonneg (U₀ - C₂)]
  have hΦ_U₁ : Φ U₁ ≤ 0 := by
    rw [hΦ_eq]; nlinarith [norm_nonneg (U₁ - C₁), norm_nonneg (U₁ - C₂)]
  have hΦ_V₀ : 0 ≤ Φ V₀ := by
    rw [hΦ_eq]; nlinarith [norm_nonneg (V₀ - C₁), norm_nonneg (V₀ - C₂)]
  have hΦ_V₁ : 0 ≤ Φ V₁ := by
    rw [hΦ_eq]; nlinarith [norm_nonneg (V₁ - C₁), norm_nonneg (V₁ - C₂)]
  have hC_pos : 0 < ‖C₁ - C₂‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  have hΦ_C₁ : Φ C₁ < 0 := by rw [hΦ_eq, sub_self, norm_zero]; nlinarith
  have hΦ_C₂ : 0 < Φ C₂ := by rw [hΦ_eq, sub_self, norm_zero, norm_sub_rev C₂ C₁]; nlinarith
  intro heq
  have hlhs : Φ (a₀ • U₀ + a₁ • U₁ + a₂ • C₁) < 0 := by
    rw [hΦ_aff a₀ a₁ a₂ ha]; nlinarith
  have hrhs : 0 < Φ (b₀ • V₀ + b₁ • V₁ + b₂ • C₂) := by
    rw [hΦ_aff b₀ b₁ b₂ hb]; nlinarith
  rw [heq] at hlhs
  linarith

/-! ### Part 4: Tetrahedron unfolding (general interior point) & 5-vertex Radon partition -/

private lemma barycentric_triangle_isometry (b : AffineBasis (Fin 4) ℝ E3)
    (i₀ i₁ i₂ i₃ : Fin 4)
    (huniv : ∀ i : Fin 4, i = i₀ ∨ i = i₁ ∨ i = i₂ ∨ i = i₃)
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h03 : i₀ ≠ i₃)
    (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃)
    (Q : Fin 4 → E2)
    (hd10 : dist (Q i₁) (Q i₀) = dist (b i₁) (b i₀))
    (hd20 : dist (Q i₂) (Q i₀) = dist (b i₂) (b i₀))
    (hd21 : dist (Q i₂) (Q i₁) = dist (b i₂) (b i₁))
    {x y : E3} (hx : b.coord i₃ x = 0) (hy : b.coord i₃ y = 0) :
    dist (∑ i : Fin 4, b.coord i x • Q i) (∑ i : Fin 4, b.coord i y • Q i) = dist x y := by
  have huniv_set : (Finset.univ : Finset (Fin 4)) = {i₀, i₁, i₂, i₃} := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact huniv i
  have hsum_R : ∀ (f : Fin 4 → ℝ), ∑ i : Fin 4, f i = f i₀ + f i₁ + f i₂ + f i₃ := by
    intro f; rw [huniv_set]
    rw [Finset.sum_insert (by simp [h01, h02, h03]),
        Finset.sum_insert (by simp [h12, h13]),
        Finset.sum_insert (by simp [h23]), Finset.sum_singleton]
    abel
  have hsum_E3 : ∀ (f : Fin 4 → E3), ∑ i : Fin 4, f i = f i₀ + f i₁ + f i₂ + f i₃ := by
    intro f; rw [huniv_set]
    rw [Finset.sum_insert (by simp [h01, h02, h03]),
        Finset.sum_insert (by simp [h12, h13]),
        Finset.sum_insert (by simp [h23]), Finset.sum_singleton]
    abel
  have hsum_E2 : ∀ (f : Fin 4 → E2), ∑ i : Fin 4, f i = f i₀ + f i₁ + f i₂ + f i₃ := by
    intro f; rw [huniv_set]
    rw [Finset.sum_insert (by simp [h01, h02, h03]),
        Finset.sum_insert (by simp [h12, h13]),
        Finset.sum_insert (by simp [h23]), Finset.sum_singleton]
    abel
  have hcx : b.coord i₀ x + b.coord i₁ x + b.coord i₂ x = 1 := by
    have h := b.sum_coord_apply_eq_one x; rw [hsum_R (fun i => b.coord i x), hx, add_zero] at h; exact h
  have hcy : b.coord i₀ y + b.coord i₁ y + b.coord i₂ y = 1 := by
    have h := b.sum_coord_apply_eq_one y; rw [hsum_R (fun i => b.coord i y), hy, add_zero] at h; exact h
  let α : ℝ := b.coord i₁ x - b.coord i₁ y
  let β : ℝ := b.coord i₂ x - b.coord i₂ y
  have hc0 : b.coord i₀ x - b.coord i₀ y = -α - β := by dsimp only [α, β]; linarith
  have hxy_3d : x - y = α • (b i₁ - b i₀) + β • (b i₂ - b i₀) := by
    conv_lhs => rw [← b.linear_combination_coord_eq_self x, ← b.linear_combination_coord_eq_self y]
    rw [hsum_E3 (fun i => b.coord i x • b i), hsum_E3 (fun i => b.coord i y • b i)]
    simp only [hx, hy, zero_smul, add_zero]
    calc (b.coord i₀ x • b i₀ + b.coord i₁ x • b i₁ + b.coord i₂ x • b i₂) -
         (b.coord i₀ y • b i₀ + b.coord i₁ y • b i₁ + b.coord i₂ y • b i₂)
        = (b.coord i₀ x - b.coord i₀ y) • b i₀ + α • b i₁ + β • b i₂ := by
            dsimp only [α, β]; simp only [sub_smul]; abel
      _ = (-α - β) • b i₀ + α • b i₁ + β • b i₂ := by rw [hc0]
      _ = α • (b i₁ - b i₀) + β • (b i₂ - b i₀) := by simp only [sub_smul, smul_sub, neg_smul]; abel
  have hxy_2d :
      (∑ i : Fin 4, b.coord i x • Q i) - (∑ i : Fin 4, b.coord i y • Q i) =
        α • (Q i₁ - Q i₀) + β • (Q i₂ - Q i₀) := by
    rw [hsum_E2 (fun i => b.coord i x • Q i), hsum_E2 (fun i => b.coord i y • Q i)]
    simp only [hx, hy, zero_smul, add_zero]
    calc (b.coord i₀ x • Q i₀ + b.coord i₁ x • Q i₁ + b.coord i₂ x • Q i₂) -
         (b.coord i₀ y • Q i₀ + b.coord i₁ y • Q i₁ + b.coord i₂ y • Q i₂)
        = (b.coord i₀ x - b.coord i₀ y) • Q i₀ + α • Q i₁ + β • Q i₂ := by
            dsimp only [α, β]; simp only [sub_smul]; abel
      _ = (-α - β) • Q i₀ + α • Q i₁ + β • Q i₂ := by rw [hc0]
      _ = α • (Q i₁ - Q i₀) + β • (Q i₂ - Q i₀) := by simp only [sub_smul, smul_sub, neg_smul]; abel
  have hn10 : ‖Q i₁ - Q i₀‖ = ‖b i₁ - b i₀‖ := by simpa only [dist_eq_norm] using hd10
  have hn20 : ‖Q i₂ - Q i₀‖ = ‖b i₂ - b i₀‖ := by simpa only [dist_eq_norm] using hd20
  have hn21 : ‖(Q i₂ - Q i₀) - (Q i₁ - Q i₀)‖ = ‖(b i₂ - b i₀) - (b i₁ - b i₀)‖ := by
    have h1 : (Q i₂ - Q i₀) - (Q i₁ - Q i₀) = Q i₂ - Q i₁ := by abel
    have h2 : (b i₂ - b i₀) - (b i₁ - b i₀) = b i₂ - b i₁ := by abel
    rw [h1, h2]; simpa only [dist_eq_norm] using hd21
  have hinn : ⟪Q i₁ - Q i₀, Q i₂ - Q i₀⟫ = ⟪b i₁ - b i₀, b i₂ - b i₀⟫ :=
    pair_inner_from_dists hn10 hn20 hn21
  have hsq_eq :
      ‖α • (Q i₁ - Q i₀) + β • (Q i₂ - Q i₀)‖ ^ 2 =
        ‖α • (b i₁ - b i₀) + β • (b i₂ - b i₀)‖ ^ 2 := by
    rw [norm_add_sq_real, norm_add_sq_real]
    simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inner_smul_left, inner_smul_right,
      conj_trivial, hn10, hn20, hinn]
  rw [dist_eq_norm, dist_eq_norm, hxy_2d, hxy_3d]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq_eq

private lemma linIndep_three_of_basis (b : AffineBasis (Fin 4) ℝ E3)
    (i₀ i₁ i₂ i₃ : Fin 4)
    (h10 : i₁ ≠ i₀) (h20 : i₂ ≠ i₀) (h30 : i₃ ≠ i₀)
    (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃) :
    LinearIndependent ℝ ![b i₁ - b i₀, b i₂ - b i₀, b i₃ - b i₀] := by
  let idx : Fin 3 → {j : Fin 4 // j ≠ i₀} := ![⟨i₁, h10⟩, ⟨i₂, h20⟩, ⟨i₃, h30⟩]
  have hinj : Function.Injective idx := by
    intro a c h
    have hv : (idx a).1 = (idx c).1 := congrArg (fun z : {j : Fin 4 // j ≠ i₀} => z.1) h
    fin_cases a <;> fin_cases c <;>
      first | rfl
            | exact False.elim (h12 hv) | exact False.elim (h12 hv.symm)
            | exact False.elim (h13 hv) | exact False.elim (h13 hv.symm)
            | exact False.elim (h23 hv) | exact False.elim (h23 hv.symm)
  have heq : ![b i₁ - b i₀, b i₂ - b i₀, b i₃ - b i₀] = (b.basisOf i₀) ∘ idx := by
    funext k; fin_cases k <;> simp [idx, vsub_eq_sub]
  rw [heq]
  exact (b.basisOf i₀).linearIndependent.comp idx hinj

private lemma linIndep_two_of_basis (b : AffineBasis (Fin 4) ℝ E3)
    (i₀ i₁ i₂ : Fin 4) (h10 : i₁ ≠ i₀) (h20 : i₂ ≠ i₀) (h12 : i₁ ≠ i₂) :
    LinearIndependent ℝ ![b i₁ - b i₀, b i₂ - b i₀] := by
  let idx : Fin 2 → {j : Fin 4 // j ≠ i₀} := ![⟨i₁, h10⟩, ⟨i₂, h20⟩]
  have hinj : Function.Injective idx := by
    intro a c h
    have hv : (idx a).1 = (idx c).1 := congrArg (fun z : {j : Fin 4 // j ≠ i₀} => z.1) h
    fin_cases a <;> fin_cases c <;>
      first | rfl | exact False.elim (h12 hv) | exact False.elim (h12 hv.symm)
  have heq : ![b i₁ - b i₀, b i₂ - b i₀] = (b.basisOf i₀) ∘ idx := by
    funext k; fin_cases k <;> simp [idx, vsub_eq_sub]
  rw [heq]
  exact (b.basisOf i₀).linearIndependent.comp idx hinj

private lemma isTree_of_connected_and_sum_deg {m : ℕ} (G : SimpleGraph (Fin m))
    [DecidableRel G.Adj] (hconn : G.Connected)
    (hdeg : (∑ v : Fin m, G.degree v) + 2 = 2 * m) : G.IsTree := by
  rw [G.isTree_iff_connected_and_card]
  refine ⟨hconn, ?_⟩
  rw [Nat.card_eq_fintype_card, ← G.edgeFinset_card, Nat.card_eq_fintype_card, Fintype.card_fin]
  have h2 := G.sum_degrees_eq_twice_card_edges
  omega

private def face5 (p : Fin 5 → E3) (I : Finset (Fin 5)) : Set E3 :=
  convexHull ℝ (p '' (I : Set (Fin 5)))

private lemma face5_univ (p : Fin 5 → E3) :
    face5 p Finset.univ = convexHull ℝ (Set.range p) := by
  dsimp only [face5]
  rw [Finset.coe_univ, Set.image_univ]

private lemma mem_face5_iff (p : Fin 5 → E3) (I : Finset (Fin 5)) (x : E3) :
    x ∈ face5 p I ↔
      ∃ c : Fin 5 → ℝ, (∀ i, 0 ≤ c i) ∧ (∀ i, i ∉ I → c i = 0) ∧
        (∑ i : Fin 5, c i = 1) ∧ ∑ i : Fin 5, c i • p i = x := by
  classical
  let C : Set E3 :=
    {y | ∃ c : Fin 5 → ℝ, (∀ i, 0 ≤ c i) ∧ (∀ i, i ∉ I → c i = 0) ∧
      (∑ i : Fin 5, c i = 1) ∧ ∑ i : Fin 5, c i • p i = y}
  constructor
  · intro hx
    have hsub : p '' (I : Set (Fin 5)) ⊆ C := by
      rintro _ ⟨j, hjI, rfl⟩
      refine ⟨fun i => if i = j then 1 else 0,
        fun i => by dsimp only; split_ifs <;> norm_num,
        fun i hi => by dsimp only; exact if_neg (fun (h : i = j) => hi (h ▸ Finset.mem_coe.mp hjI)),
        by simp,
        by simp⟩
    have hconv : Convex ℝ C := by
      rintro _ ⟨c₁, hc₁_nn, hc₁_z, hc₁_s, rfl⟩ _ ⟨c₂, hc₂_nn, hc₂_z, hc₂_s, rfl⟩ a b ha hb hab
      refine ⟨fun i => a * c₁ i + b * c₂ i,
        fun i => add_nonneg (mul_nonneg ha (hc₁_nn i)) (mul_nonneg hb (hc₂_nn i)),
        fun i hi => by dsimp only; rw [hc₁_z i hi, hc₂_z i hi]; ring,
        ?_, ?_⟩
      · dsimp only; simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hc₁_s, hc₂_s, mul_one, hab]
      · dsimp only; simp_rw [add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum]
    exact convexHull_min hsub hconv hx
  · rintro ⟨c, hc_nn, hc_z, hc_s, rfl⟩
    have hs_I : ∑ i ∈ I, c i = 1 := by
      rw [Finset.sum_subset (Finset.subset_univ I) (fun i _ hi => hc_z i hi), hc_s]
    have hcomb_I : ∑ i ∈ I, c i • p i = ∑ i : Fin 5, c i • p i :=
      Finset.sum_subset (Finset.subset_univ I) (fun i _ hi => by rw [hc_z i hi, zero_smul])
    rw [← hcomb_I]
    exact (convex_convexHull ℝ (p '' (I : Set (Fin 5)))).sum_mem
      (fun i _ => hc_nn i) hs_I
      (fun i hi => subset_convexHull ℝ _ ⟨i, Finset.mem_coe.mpr hi, rfl⟩)

private lemma vertex_mem_face5_iff {p : Fin 5 → E3}
    (hirr : ∀ i : Fin 5, p i ∉ convexHull ℝ (p '' {j : Fin 5 | j ≠ i}))
    (I : Finset (Fin 5)) (i : Fin 5) :
    p i ∈ face5 p I ↔ i ∈ I := by
  constructor
  · intro hmem
    by_contra hi
    have hsub : p '' (I : Set (Fin 5)) ⊆ p '' {j : Fin 5 | j ≠ i} := by
      rintro _ ⟨j, hjI, rfl⟩
      exact ⟨j, fun h => hi (h ▸ Finset.mem_coe.mp hjI), rfl⟩
    exact hirr i (convexHull_mono hsub hmem)
  · intro hi
    exact subset_convexHull ℝ _ ⟨i, Finset.mem_coe.mpr hi, rfl⟩

private lemma face5_eq_iff {p : Fin 5 → E3}
    (hirr : ∀ i : Fin 5, p i ∉ convexHull ℝ (p '' {j : Fin 5 | j ≠ i}))
    (I J : Finset (Fin 5)) :
    face5 p I = face5 p J ↔ I = J := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  ext i
  rw [← vertex_mem_face5_iff hirr I i, ← vertex_mem_face5_iff hirr J i, h]

private lemma exposed_fin5_characterize (p : Fin 5 → E3) {F : Set E3}
    (hexp : IsExposed ℝ (convexHull ℝ (Set.range p)) F) (hF : F.Nonempty) :
    ∃ (l : StrongDual ℝ E3) (M : ℝ),
      (∀ i : Fin 5, l (p i) ≤ M) ∧
      (Finset.univ.filter (fun i : Fin 5 => l (p i) = M)).Nonempty ∧
      F = face5 p (Finset.univ.filter (fun i : Fin 5 => l (p i) = M)) := by
  obtain ⟨l, rfl⟩ := hexp hF
  let P := convexHull ℝ (Set.range p)
  have hP_eq : P = face5 p Finset.univ := (face5_univ p).symm
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 5 => l (p i))
  let I : Finset (Fin 5) := Finset.univ.filter (fun i : Fin 5 => l (p i) = M)
  have hM_ge : ∀ i : Fin 5, l (p i) ≤ M :=
    fun i => Finset.le_sup' (fun j : Fin 5 => l (p j)) (Finset.mem_univ i)
  obtain ⟨i_max, _, hi_max⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i : Fin 5 => l (p i))
  have hI_ne : I.Nonempty := ⟨i_max, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_max.symm⟩⟩
  have hl_le : ∀ y ∈ P, l y ≤ M := by
    intro y hy
    rw [hP_eq] at hy
    obtain ⟨c, hc_nn, _, hc_s, rfl⟩ := (mem_face5_iff p Finset.univ y).mp hy
    rw [map_sum]
    calc ∑ i : Fin 5, l (c i • p i)
        = ∑ i : Fin 5, c i * l (p i) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [l.map_smul, smul_eq_mul]
      _ ≤ ∑ i : Fin 5, c i * M :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hM_ge i) (hc_nn i)
      _ = (∑ i : Fin 5, c i) * M := (Finset.sum_mul _ _ _).symm
      _ = M := by rw [hc_s, one_mul]
  refine ⟨l, M, hM_ge, hI_ne, ?_⟩
  ext x
  change (x ∈ P ∧ ∀ y ∈ P, l y ≤ l x) ↔ x ∈ face5 p I
  constructor
  · rintro ⟨hxP, hmax⟩
    have hp_max_P : p i_max ∈ P := subset_convexHull ℝ _ ⟨i_max, rfl⟩
    have hlx_eq : l x = M := le_antisymm (hl_le x hxP) (by have := hmax (p i_max) hp_max_P; linarith [hi_max])
    rw [hP_eq] at hxP
    obtain ⟨c, hc_nn, _, hc_s, rfl⟩ := (mem_face5_iff p Finset.univ x).mp hxP
    rw [mem_face5_iff]
    refine ⟨c, hc_nn, fun i hiI => ?_, hc_s, rfl⟩
    have hdiff0 : ∑ j : Fin 5, c j * (M - l (p j)) = 0 := by
      have h1 : ∑ j : Fin 5, c j * (M - l (p j)) =
          (∑ j : Fin 5, c j) * M - ∑ j : Fin 5, l (c j • p j) := by
        simp_rw [mul_sub, l.map_smul, smul_eq_mul]
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
      rw [h1, hc_s, one_mul, ← map_sum, hlx_eq, sub_self]
    have hterm_nn : ∀ j ∈ (Finset.univ : Finset (Fin 5)), 0 ≤ c j * (M - l (p j)) :=
      fun j _ => mul_nonneg (hc_nn j) (sub_nonneg.mpr (hM_ge j))
    have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hdiff0 i (Finset.mem_univ i)
    have hneM : M - l (p i) ≠ 0 := fun h0 =>
      hiI (Finset.mem_filter.mpr ⟨Finset.mem_univ i, (sub_eq_zero.mp h0).symm⟩)
    exact (mul_eq_zero.mp hterm0).resolve_right hneM
  · intro hxI
    obtain ⟨c, hc_nn, hc_z, hc_s, rfl⟩ := (mem_face5_iff p I x).mp hxI
    have hxP : (∑ i : Fin 5, c i • p i) ∈ P := by
      rw [hP_eq, mem_face5_iff]
      exact ⟨c, hc_nn, fun _ h => False.elim (h (Finset.mem_univ _)), hc_s, rfl⟩
    refine ⟨hxP, fun y hyP => ?_⟩
    have hlx : l (∑ i : Fin 5, c i • p i) = M := by
      rw [map_sum]
      have hpt : ∀ j : Fin 5, l (c j • p j) = c j * M := by
        intro j
        rw [l.map_smul, smul_eq_mul]
        by_cases hj : j ∈ I
        · rw [(Finset.mem_filter.mp hj).2]
        · rw [hc_z j hj, zero_mul, zero_mul]
      simp_rw [hpt]
      rw [← Finset.sum_mul, hc_s, one_mul]
    rw [hlx]
    exact hl_le y hyP

private noncomputable def mkDual3 (a b c : ℝ) : StrongDual ℝ E3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x : E3 => a * x 0 + b * x 1 + c * x 2
      map_add' := fun x y => by simp only [PiLp.add_apply]; ring
      map_smul' := fun r x => by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }

private lemma mkDual3_apply (a b c : ℝ) (x : E3) :
    mkDual3 a b c x = a * x 0 + b * x 1 + c * x 2 := rfl

private lemma isExposed_face5_of_dual (p : Fin 5 → E3) (I : Finset (Fin 5))
    (hI : I.Nonempty) (l : StrongDual ℝ E3) (M : ℝ)
    (heqM : ∀ i ∈ I, l (p i) = M)
    (hltM : ∀ i, i ∉ I → l (p i) < M) :
    IsExposed ℝ (convexHull ℝ (Set.range p)) (face5 p I) := by
  intro _
  let P := convexHull ℝ (Set.range p)
  have hP_eq : P = face5 p Finset.univ := (face5_univ p).symm
  obtain ⟨i₀, hi₀⟩ := hI
  have hpi₀_P : p i₀ ∈ P := subset_convexHull ℝ _ ⟨i₀, rfl⟩
  have hl_leM : ∀ y ∈ P, l y ≤ M := by
    intro y hy
    rw [hP_eq] at hy
    obtain ⟨c, hc_nn, _, hc_s, rfl⟩ := (mem_face5_iff p Finset.univ y).mp hy
    rw [map_sum]
    calc ∑ i : Fin 5, l (c i • p i)
        = ∑ i : Fin 5, c i * l (p i) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [l.map_smul, smul_eq_mul]
      _ ≤ ∑ i : Fin 5, c i * M := by
            refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hc_nn i)
            by_cases hi : i ∈ I
            · exact le_of_eq (heqM i hi)
            · exact le_of_lt (hltM i hi)
      _ = (∑ i : Fin 5, c i) * M := (Finset.sum_mul _ _ _).symm
      _ = M := by rw [hc_s, one_mul]
  refine ⟨l, ?_⟩
  ext x
  change x ∈ face5 p I ↔ (x ∈ P ∧ ∀ y ∈ P, l y ≤ l x)
  constructor
  · intro hxI
    obtain ⟨c, hc_nn, hc_z, hc_s, rfl⟩ := (mem_face5_iff p I x).mp hxI
    have hxP : (∑ i : Fin 5, c i • p i) ∈ P := by
      rw [hP_eq, mem_face5_iff]
      exact ⟨c, hc_nn, fun _ h => False.elim (h (Finset.mem_univ _)), hc_s, rfl⟩
    have hlxM : l (∑ i : Fin 5, c i • p i) = M := by
      rw [map_sum]
      have hpt : ∀ i : Fin 5, l (c i • p i) = c i * M := by
        intro i
        rw [l.map_smul, smul_eq_mul]
        by_cases hi : i ∈ I
        · rw [heqM i hi]
        · rw [hc_z i hi, zero_mul, zero_mul]
      simp_rw [hpt]
      rw [← Finset.sum_mul, hc_s, one_mul]
    refine ⟨hxP, fun y hyP => ?_⟩
    rw [hlxM]
    exact hl_leM y hyP
  · rintro ⟨hxP, hmax⟩
    have hlxM : l x = M := le_antisymm (hl_leM x hxP) (by have := hmax (p i₀) hpi₀_P; rwa [heqM i₀ hi₀] at this)
    rw [hP_eq] at hxP
    obtain ⟨c, hc_nn, _, hc_s, rfl⟩ := (mem_face5_iff p Finset.univ x).mp hxP
    rw [mem_face5_iff]
    refine ⟨c, hc_nn, fun i hi => ?_, hc_s, rfl⟩
    have hsum0 : ∑ j : Fin 5, c j * (M - l (p j)) = 0 := by
      have : ∑ j : Fin 5, c j * (M - l (p j)) = (∑ j : Fin 5, c j) * M - l (∑ j : Fin 5, c j • p j) := by
        rw [map_sum]
        simp_rw [mul_sub, l.map_smul, smul_eq_mul]
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
      rw [this, hc_s, one_mul, hlxM, sub_self]
    have hterm_nn : ∀ j ∈ (Finset.univ : Finset (Fin 5)), 0 ≤ c j * (M - l (p j)) := by
      intro j _
      refine mul_nonneg (hc_nn j) ?_
      by_cases hj : j ∈ I
      · rw [heqM j hj, sub_self]
      · exact le_of_lt (sub_pos.mpr (hltM j hj))
    have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum0 i (Finset.mem_univ i)
    exact (mul_eq_zero.mp hterm0).resolve_right (ne_of_gt (sub_pos.mpr (hltM i hi)))

private lemma face5_inter_of_duals (p : Fin 5 → E3) (I₁ I₂ : Finset (Fin 5))
    (l₁ l₂ : StrongDual ℝ E3) (M₁ M₂ : ℝ)
    (_h1z : ∀ i ∈ I₁, l₁ (p i) = M₁) (_h1n : ∀ i, i ∉ I₁ → l₁ (p i) < M₁)
    (h2z : ∀ i ∈ I₂, l₂ (p i) = M₂) (h2n : ∀ i, i ∉ I₂ → l₂ (p i) < M₂) :
    face5 p I₁ ∩ face5 p I₂ = face5 p (I₁ ∩ I₂) := by
  refine Set.Subset.antisymm ?_
    (Set.subset_inter
      (convexHull_mono (Set.image_mono (Finset.coe_subset.mpr Finset.inter_subset_left)))
      (convexHull_mono (Set.image_mono (Finset.coe_subset.mpr Finset.inter_subset_right))))
  rintro x ⟨hx1, hx2⟩
  obtain ⟨c₁, hc₁_nn, hc₁_z, hc₁_s, hcomb1⟩ := (mem_face5_iff p I₁ x).mp hx1
  obtain ⟨c₂, _, hc₂_z, hc₂_s, hcomb2⟩ := (mem_face5_iff p I₂ x).mp hx2
  have hl₂x : l₂ x = M₂ := by
    rw [← hcomb2, map_sum]
    have hpt : ∀ i : Fin 5, l₂ (c₂ i • p i) = c₂ i * M₂ := by
      intro i
      rw [l₂.map_smul, smul_eq_mul]
      by_cases hi : i ∈ I₂
      · rw [h2z i hi]
      · rw [hc₂_z i hi, zero_mul, zero_mul]
    simp_rw [hpt]
    rw [← Finset.sum_mul, hc₂_s, one_mul]
  rw [mem_face5_iff]
  refine ⟨c₁, hc₁_nn, fun i hi12 => ?_, hc₁_s, hcomb1⟩
  by_cases hi1 : i ∈ I₁
  · have hi2 : i ∉ I₂ := fun h => hi12 (Finset.mem_inter.mpr ⟨hi1, h⟩)
    have hsum0 : ∑ j : Fin 5, c₁ j * (M₂ - l₂ (p j)) = 0 := by
      have : ∑ j : Fin 5, c₁ j * (M₂ - l₂ (p j)) = (∑ j : Fin 5, c₁ j) * M₂ - l₂ x := by
        rw [← hcomb1, map_sum]
        simp_rw [mul_sub, l₂.map_smul, smul_eq_mul]
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
      rw [this, hc₁_s, one_mul, hl₂x, sub_self]
    have hterm_nn : ∀ j ∈ (Finset.univ : Finset (Fin 5)), 0 ≤ c₁ j * (M₂ - l₂ (p j)) := by
      intro j _
      refine mul_nonneg (hc₁_nn j) ?_
      by_cases hj : j ∈ I₂
      · rw [h2z j hj, sub_self]
      · exact le_of_lt (sub_pos.mpr (h2n j hj))
    have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum0 i (Finset.mem_univ i)
    exact (mul_eq_zero.mp hterm0).resolve_right (ne_of_gt (sub_pos.mpr (h2n i hi2)))
  · exact hc₁_z i hi1

private lemma finrank_face5_pair (p : Fin 5 → E3) {a b : Fin 5}
    (hp : p a ≠ p b) :
    Module.finrank ℝ (vectorSpan ℝ (face5 p {a, b})) = 1 := by
  have hv : vectorSpan ℝ (face5 p {a, b}) = vectorSpan ℝ ({p a, p b} : Set E3) := by
    dsimp only [face5]
    rw [← direction_affineSpan, affineSpan_convexHull, direction_affineSpan]
    congr 1
    ext x; simp; tauto
  rw [hv, vectorSpan_pair]
  exact finrank_span_singleton (by simp [vsub_eq_sub, sub_eq_zero, hp])

private lemma finrank_face5_triple (p : Fin 5 → E3) {a b c : Fin 5}
    (hlin : LinearIndependent ℝ ![p b - p a, p c - p a]) :
    Module.finrank ℝ (vectorSpan ℝ (face5 p {a, b, c})) = 2 := by
  have hv : vectorSpan ℝ (face5 p {a, b, c}) =
      Submodule.span ℝ (Set.range ![p b - p a, p c - p a]) := by
    dsimp only [face5]
    rw [← direction_affineSpan, affineSpan_convexHull, direction_affineSpan]
    have himg : p '' (({a, b, c} : Finset (Fin 5)) : Set (Fin 5)) = {p a, p b, p c} := by
      ext x; simp; tauto
    have hpa_ne_pb : p b ≠ p a := fun h =>
      hlin.ne_zero (0 : Fin 2) (by simpa [sub_eq_zero] using h)
    have hpa_ne_pc : p c ≠ p a := fun h =>
      hlin.ne_zero (1 : Fin 2) (by simpa [sub_eq_zero] using h)
    rw [himg, vectorSpan_eq_span_vsub_set_right_ne ℝ (Set.mem_insert (p a) {p b, p c})]
    have hsdiff : ({p a, p b, p c} : Set E3) \ {p a} = {p b, p c} := by
      ext x
      simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨rfl | rfl | rfl, hne⟩
        · exact False.elim (hne rfl)
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨Or.inr (Or.inl rfl), hpa_ne_pb⟩
        · exact ⟨Or.inr (Or.inr rfl), hpa_ne_pc⟩
    rw [hsdiff]
    congr 1
    ext v
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff, vsub_eq_sub,
      Set.mem_range]
    constructor
    · rintro ⟨_, rfl | rfl, rfl⟩
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact ⟨p b, Or.inl rfl, rfl⟩
      · exact ⟨p c, Or.inr rfl, rfl⟩
  rw [hv, finrank_span_eq_card hlin, Fintype.card_fin]

private lemma finrank_face5_planar_ge_triple (p : Fin 5 → E3) (I : Finset (Fin 5))
    {a b c : Fin 5} (ha : a ∈ I) (hb : b ∈ I) (hc : c ∈ I)
    (hlin : LinearIndependent ℝ ![p b - p a, p c - p a])
    (hz : ∀ i ∈ I, (p i) 2 = 0) :
    Module.finrank ℝ (vectorSpan ℝ (face5 p I)) = 2 := by
  have hsub_set : ({a, b, c} : Finset (Fin 5)) ⊆ I := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hle_low : 2 ≤ Module.finrank ℝ (vectorSpan ℝ (face5 p I)) := by
    rw [← finrank_face5_triple p hlin]
    exact Submodule.finrank_mono
      (vectorSpan_mono ℝ (convexHull_mono (Set.image_mono (Finset.coe_subset.mpr hsub_set))))
  let zMap : E3 →ₗ[ℝ] ℝ :=
    { toFun := fun x : E3 => x 2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hsub_ker : vectorSpan ℝ (face5 p I) ≤ LinearMap.ker zMap := by
    dsimp only [face5]
    rw [← direction_affineSpan, affineSpan_convexHull, direction_affineSpan, vectorSpan_def,
        Submodule.span_le]
    rintro _ ⟨_, ⟨i, hi, rfl⟩, _, ⟨j, hj, rfl⟩, rfl⟩
    change (p i - p j) 2 = 0
    simp [hz i (Finset.mem_coe.mp hi), hz j (Finset.mem_coe.mp hj)]
  have hker_lt : Module.finrank ℝ (LinearMap.ker zMap) ≤ 2 := by
    have hne : LinearMap.ker zMap ≠ ⊤ := by
      intro htop
      have hmem : (!₂[0, 0, 1] : E3) ∈ LinearMap.ker zMap := by rw [htop]; trivial
      change (!₂[0, 0, 1] : E3) 2 = 0 at hmem
      simp at hmem
    have hfin := Submodule.finrank_lt hne
    have h3 : Module.finrank ℝ E3 = 3 := by simp [E3]
    omega
  exact le_antisymm ((Submodule.finrank_mono hsub_ker).trans hker_lt) hle_low

private lemma radon_split_five (S : Finset E3) (hcard : S.card = 5)
    (hirr : ∀ x ∈ S, x ∉ convexHull ℝ ((S : Set E3) \ {x})) :
    ∃ q : Fin 5 → E3,
      Function.Injective q ∧
      Set.range q = (S : Set E3) ∧
      (∀ i : Fin 5, q i ∉ convexHull ℝ (q '' {j : Fin 5 | j ≠ i})) ∧
      ((∃ α₀ α₂ β₁ β₃ : ℝ,
          0 < α₀ ∧ 0 < α₂ ∧ α₀ + α₂ = 1 ∧
          0 < β₁ ∧ 0 < β₃ ∧ β₁ + β₃ = 1 ∧
          α₀ • q 0 + α₂ • q 2 = β₁ • q 1 + β₃ • q 3) ∨
       (∃ α₀ α₁ α₂ β₃ β₄ : ℝ,
          0 < α₀ ∧ 0 < α₁ ∧ 0 < α₂ ∧ α₀ + α₁ + α₂ = 1 ∧
          0 < β₃ ∧ 0 < β₄ ∧ β₃ + β₄ = 1 ∧
          α₀ • q 0 + α₁ • q 1 + α₂ • q 2 = β₃ • q 3 + β₄ • q 4)) := by
  classical
  have hcard_coe : Fintype.card S = 5 := by simpa using hcard
  let eS : Fin 5 ≃ S := (Fintype.equivFinOfCardEq hcard_coe).symm
  let p₀ : Fin 5 → E3 := fun i => (eS i).1
  have hp₀_inj : Function.Injective p₀ := fun i j h => eS.injective (Subtype.ext h)
  have hp₀_range : Set.range p₀ = (S : Set E3) := by
    ext x
    exact ⟨fun ⟨i, hi⟩ => hi ▸ (eS i).2, fun hx => ⟨eS.symm ⟨x, hx⟩, by simp [p₀]⟩⟩
  have hp₀_irr : ∀ i : Fin 5, p₀ i ∉ convexHull ℝ (p₀ '' {j : Fin 5 | j ≠ i}) := by
    intro i hmem
    have hsub : p₀ '' {j : Fin 5 | j ≠ i} ⊆ (S : Set E3) \ {p₀ i} := by
      rintro _ ⟨j, hji, rfl⟩
      exact ⟨(eS j).2, fun h => hji (hp₀_inj h)⟩
    exact hirr (p₀ i) (eS i).2 (convexHull_mono hsub hmem)
  have hnot_aff : ¬ AffineIndependent ℝ p₀ := by
    intro haff
    have h1 := haff.card_le_finrank_succ
    have h2 : Module.finrank ℝ (vectorSpan ℝ (Set.range p₀)) ≤ Module.finrank ℝ E3 :=
      Submodule.finrank_le _
    have h3 : Module.finrank ℝ E3 = 3 := by simp [E3]
    have h5 : Fintype.card (Fin 5) = 5 := Fintype.card_fin 5
    omega
  have hnot_lin : ¬ LinearIndependent ℝ (fun k : Fin 4 => p₀ k.succ - p₀ 0) := by
    intro hlin
    let eIdx : {j : Fin 5 // j ≠ 0} ≃ Fin 4 :=
      { toFun := fun ⟨j, hj⟩ => j.pred hj
        invFun := fun k => ⟨k.succ, Fin.succ_ne_zero k⟩
        left_inv := fun ⟨j, hj⟩ => Subtype.ext (Fin.succ_pred j hj)
        right_inv := fun k => Fin.pred_succ k }
    have hcomp : (fun j : {j : Fin 5 // j ≠ 0} => p₀ j.1 - p₀ 0) =
        (fun k : Fin 4 => p₀ k.succ - p₀ 0) ∘ eIdx := by
      funext ⟨j, hj⟩
      change p₀ j - p₀ 0 = p₀ (j.pred hj).succ - p₀ 0
      rw [Fin.succ_pred]
    have hlin' : LinearIndependent ℝ (fun j : {j : Fin 5 // j ≠ 0} => p₀ j.1 - p₀ 0) := by
      rw [hcomp]
      exact hlin.comp eIdx eIdx.injective
    exact hnot_aff ((affineIndependent_iff_linearIndependent_vsub ℝ p₀ 0).mpr hlin')
  rw [Fintype.linearIndependent_iff] at hnot_lin
  push Not at hnot_lin
  obtain ⟨g, hg_sum, k₀, hgk₀⟩ := hnot_lin
  let w₀ : Fin 5 → ℝ := Fin.cons (-∑ k : Fin 4, g k) g
  have hw₀_sum : ∑ i : Fin 5, w₀ i = 0 := by
    dsimp only [w₀]
    rw [Fin.sum_univ_succ, Fin.cons_zero]
    simp only [Fin.cons_succ]
    ring
  have hw₀_vec : ∑ i : Fin 5, w₀ i • p₀ i = 0 := by
    dsimp only [w₀]
    rw [Fin.sum_univ_succ, Fin.cons_zero]
    simp only [Fin.cons_succ]
    rw [neg_smul, Finset.sum_smul, neg_add_eq_sub, ← Finset.sum_sub_distrib]
    simpa only [smul_sub] using hg_sum
  have hw₀_ne : w₀ k₀.succ ≠ 0 := by
    dsimp only [w₀]; rw [Fin.cons_succ]; exact hgk₀
  -- Neither Pos(u) nor Neg(u) can have card ≤ 1 for any nonzero Radon relation u on p₀
  have htwo_le_pos : ∀ u : Fin 5 → ℝ,
      (∑ i : Fin 5, u i = 0) → (∑ i : Fin 5, u i • p₀ i = 0) → (∃ i, u i ≠ 0) →
      2 ≤ (Finset.univ.filter (fun i : Fin 5 => 0 < u i)).card := by
    intro u hu_s hu_v ⟨i_nz, hi_nz⟩
    let Pset := Finset.univ.filter (fun i : Fin 5 => 0 < u i)
    have hP_ne : Pset.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hle0 : ∀ i ∈ (Finset.univ : Finset (Fin 5)), 0 ≤ -u i := by
        intro i _
        have : i ∉ Pset := by simp [hemp]
        have : ¬ 0 < u i := fun h => this (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        linarith
      have hsum_neg : ∑ i : Fin 5, (-u i) = 0 := by rw [Finset.sum_neg_distrib, hu_s, neg_zero]
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg hle0).mp hsum_neg i_nz (Finset.mem_univ _)
      exact hi_nz (neg_eq_zero.mp h0)
    by_contra hlt2
    change ¬ 2 ≤ Pset.card at hlt2
    have hcard1 : Pset.card = 1 := by
      have := Finset.Nonempty.card_pos hP_ne
      omega
    obtain ⟨k, hk_eq⟩ := Finset.card_eq_one.mp hcard1
    have hk_in : k ∈ Pset := by rw [hk_eq]; simp
    have huk_pos : 0 < u k := (Finset.mem_filter.mp hk_in).2
    have hother_le : ∀ i : Fin 5, i ≠ k → u i ≤ 0 := by
      intro i hik
      by_contra hgt
      push Not at hgt
      have hiP : i ∈ Pset := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩
      rw [hk_eq, Finset.mem_singleton] at hiP
      exact hik hiP
    let c : Fin 5 → ℝ := fun i => if i = k then 0 else (-u i) / u k
    have hc_nn : ∀ i : Fin 5, 0 ≤ c i := by
      intro i; dsimp only [c]
      split_ifs with hik
      · norm_num
      · exact div_nonneg (by linarith [hother_le i hik]) (le_of_lt huk_pos)
    have hc_s : ∑ i : Fin 5, c i = 1 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
      have hck : c k = 0 := if_pos rfl
      have hrest : ∑ i ∈ Finset.univ.erase k, c i =
          (∑ i ∈ Finset.univ.erase k, (-u i)) / u k := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun i hi => if_neg (Finset.mem_erase.mp hi).1
      have hsum_u : u k + ∑ i ∈ Finset.univ.erase k, u i = 0 := by
        rw [Finset.add_sum_erase Finset.univ u (Finset.mem_univ k)]; exact hu_s
      have hneg_u : ∑ i ∈ Finset.univ.erase k, (-u i) = u k := by
        rw [Finset.sum_neg_distrib]; linarith
      rw [hck, zero_add, hrest, hneg_u, div_self (ne_of_gt huk_pos)]
    have hc_comb : ∑ i : Fin 5, c i • p₀ i = p₀ k := by
      have hsum_v : u k • p₀ k + ∑ i ∈ Finset.univ.erase k, u i • p₀ i = 0 := by
        rw [Finset.add_sum_erase Finset.univ (fun i => u i • p₀ i) (Finset.mem_univ k)]
        exact hu_v
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
      have hck : c k • p₀ k = 0 := by dsimp only [c]; rw [if_pos rfl, zero_smul]
      rw [hck, zero_add]
      have hrest : ∑ i ∈ Finset.univ.erase k, c i • p₀ i =
          (u k)⁻¹ • ∑ i ∈ Finset.univ.erase k, (-u i) • p₀ i := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        dsimp only [c]
        rw [if_neg (Finset.mem_erase.mp hi).1, div_eq_inv_mul, mul_smul]
      have hneg_v : ∑ i ∈ Finset.univ.erase k, (-u i) • p₀ i = u k • p₀ k := by
        simp_rw [neg_smul]
        rw [Finset.sum_neg_distrib]
        calc -∑ i ∈ Finset.univ.erase k, u i • p₀ i
            = u k • p₀ k - (u k • p₀ k + ∑ i ∈ Finset.univ.erase k, u i • p₀ i) := by abel
          _ = u k • p₀ k := by rw [hsum_v, sub_zero]
      rw [hrest, hneg_v, inv_smul_smul₀ (ne_of_gt huk_pos)]
    have hmem : p₀ k ∈ face5 p₀ (Finset.univ.erase k) := by
      rw [mem_face5_iff]
      refine ⟨c, hc_nn, fun i hi => ?_, hc_s, hc_comb⟩
      have hik : i = k := by
        by_contra hne
        exact hi (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)
      dsimp only [c]; exact if_pos hik
    exact absurd ((vertex_mem_face5_iff hp₀_irr (Finset.univ.erase k) k).mp hmem)
      (Finset.notMem_erase k _)
  -- Replace w₀ by -w₀ if Pos has 2 and Neg has 3 so Pos has ≥ Neg
  let Pos0 := Finset.univ.filter (fun i : Fin 5 => 0 < w₀ i)
  let Neg0 := Finset.univ.filter (fun i : Fin 5 => 0 < -w₀ i)
  have hPos0_ge2 : 2 ≤ Pos0.card := htwo_le_pos w₀ hw₀_sum hw₀_vec ⟨k₀.succ, hw₀_ne⟩
  have hNeg0_ge2 : 2 ≤ Neg0.card := htwo_le_pos (fun i => -w₀ i)
    (by simp [Finset.sum_neg_distrib, hw₀_sum])
    (by simp [neg_smul, Finset.sum_neg_distrib, hw₀_vec])
    ⟨k₀.succ, neg_ne_zero.mpr hw₀_ne⟩
  let w : Fin 5 → ℝ := if Pos0.card = 2 ∧ Neg0.card = 3 then (fun i => -w₀ i) else w₀
  have hw_sum : ∑ i : Fin 5, w i = 0 := by
    dsimp only [w]; split_ifs <;> simp [Finset.sum_neg_distrib, hw₀_sum]
  have hw_vec : ∑ i : Fin 5, w i • p₀ i = 0 := by
    dsimp only [w]; split_ifs <;> simp [neg_smul, Finset.sum_neg_distrib, hw₀_vec]
  let Pos := Finset.univ.filter (fun i : Fin 5 => 0 < w i)
  let Neg := Finset.univ.filter (fun i : Fin 5 => w i < 0)
  have hdisj_PN : Disjoint Pos Neg := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
  have hcard_le5 : Pos.card + Neg.card ≤ 5 := by
    rw [← Finset.card_union_of_disjoint hdisj_PN]
    exact (Finset.card_le_univ _).trans (by simp)
  have hPN_cases : (Pos.card = 2 ∧ Neg.card = 2) ∨ (Pos.card = 3 ∧ Neg.card = 2) := by
    have hdisj0 : Disjoint Pos0 Neg0 := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
    have hle0 : Pos0.card + Neg0.card ≤ 5 := by
      rw [← Finset.card_union_of_disjoint hdisj0]
      exact (Finset.card_le_univ _).trans (by simp)
    by_cases h23 : Pos0.card = 2 ∧ Neg0.card = 3
    · right
      have hPos_eq : Pos = Neg0 := by
        ext i; simp only [Pos, Neg0, Finset.mem_filter, Finset.mem_univ, true_and]
        dsimp only [w]; rw [if_pos h23]
      have hNeg_eq : Neg = Pos0 := by
        ext i; simp only [Neg, Pos0, Finset.mem_filter, Finset.mem_univ, true_and]
        dsimp only [w]; rw [if_pos h23]; exact neg_lt_zero
      rw [hPos_eq, hNeg_eq]; exact ⟨h23.2, h23.1⟩
    · have hPos_eq : Pos = Pos0 := by
        ext i; simp only [Pos, Pos0, Finset.mem_filter, Finset.mem_univ, true_and]
        dsimp only [w]; rw [if_neg h23]
      have hNeg_eq : Neg = Neg0 := by
        ext i; simp only [Neg, Neg0, Finset.mem_filter, Finset.mem_univ, true_and]
        dsimp only [w]; rw [if_neg h23]; exact neg_pos.symm
      rw [hPos_eq, hNeg_eq]
      omega
  have hperm_lift : ∀ σ : Fin 5 ≃ Fin 5,
      Function.Injective (p₀ ∘ σ) ∧
      Set.range (p₀ ∘ σ) = (S : Set E3) ∧
      (∀ i : Fin 5, (p₀ ∘ σ) i ∉ convexHull ℝ ((p₀ ∘ σ) '' {j : Fin 5 | j ≠ i})) := by
    intro σ
    refine ⟨hp₀_inj.comp σ.injective, ?_, fun i => ?_⟩
    · rw [Set.range_comp, σ.surjective.range_eq, Set.image_univ, hp₀_range]
    · have himg : (p₀ ∘ σ) '' {j : Fin 5 | j ≠ i} = p₀ '' {k : Fin 5 | k ≠ σ i} := by
        ext x
        simp only [Set.mem_image, Function.comp_apply]
        exact ⟨fun ⟨j, hj, hx⟩ => ⟨σ j, σ.injective.ne hj, hx⟩,
               fun ⟨k, hk, hx⟩ => ⟨σ.symm k, fun h => hk (by rw [← h, σ.apply_symm_apply]),
                 by simpa using hx⟩⟩
      rw [Function.comp_apply, himg]
      exact hp₀_irr (σ i)
  rcases hPN_cases with ⟨hP2, hN2⟩ | ⟨hP3, hN2⟩
  · -- Case (2, 2): Quadrilateral Pyramid
    obtain ⟨i₀, i₂, hi02, hPos_pair⟩ := Finset.card_eq_two.mp hP2
    obtain ⟨i₁, i₃, hi13, hNeg_pair⟩ := Finset.card_eq_two.mp hN2
    have hcompl1 : (Pos ∪ Neg)ᶜ.card = 1 := by
      have htot := Finset.card_add_card_compl (Pos ∪ Neg)
      rw [Finset.card_union_of_disjoint hdisj_PN, hP2, hN2, Fintype.card_fin] at htot
      omega
    obtain ⟨i₄, hCompl_sing⟩ := Finset.card_eq_one.mp hcompl1
    have hi₀P : i₀ ∈ Pos := by rw [hPos_pair]; simp
    have hi₂P : i₂ ∈ Pos := by rw [hPos_pair]; simp
    have hi₁N : i₁ ∈ Neg := by rw [hNeg_pair]; simp
    have hi₃N : i₃ ∈ Neg := by rw [hNeg_pair]; simp
    have hi₄C : i₄ ∈ (Pos ∪ Neg)ᶜ := by rw [hCompl_sing]; simp
    have hi₄_notP : i₄ ∉ Pos := fun h => (Finset.mem_compl.mp hi₄C) (Finset.mem_union_left _ h)
    have hi₄_notN : i₄ ∉ Neg := fun h => (Finset.mem_compl.mp hi₄C) (Finset.mem_union_right _ h)
    have hwi₀ : 0 < w i₀ := (Finset.mem_filter.mp hi₀P).2
    have hwi₂ : 0 < w i₂ := (Finset.mem_filter.mp hi₂P).2
    have hwi₁ : w i₁ < 0 := (Finset.mem_filter.mp hi₁N).2
    have hwi₃ : w i₃ < 0 := (Finset.mem_filter.mp hi₃N).2
    have hwi₄ : w i₄ = 0 := by
      have h1 : ¬ 0 < w i₄ := fun h => hi₄_notP (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have h2 : ¬ w i₄ < 0 := fun h => hi₄_notN (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      linarith
    let f : Fin 5 → Fin 5
      | 0 => i₀ | 1 => i₁ | 2 => i₂ | 3 => i₃ | 4 => i₄
    have hf_inj : Function.Injective f := by
      have hPN : ∀ a ∈ Pos, ∀ b ∈ Neg, a ≠ b :=
        fun a ha b hb h => Finset.disjoint_left.mp hdisj_PN ha (h ▸ hb)
      intro a b hab
      fin_cases a <;> fin_cases b
      all_goals dsimp only [f] at hab
      all_goals first
        | rfl
        | exact False.elim (hi02 hab)
        | exact False.elim (hi02 hab.symm)
        | exact False.elim (hi13 hab)
        | exact False.elim (hi13 hab.symm)
        | exact False.elim (hPN _ hi₀P _ hi₁N hab)
        | exact False.elim (hPN _ hi₀P _ hi₁N hab.symm)
        | exact False.elim (hPN _ hi₀P _ hi₃N hab)
        | exact False.elim (hPN _ hi₀P _ hi₃N hab.symm)
        | exact False.elim (hPN _ hi₂P _ hi₁N hab)
        | exact False.elim (hPN _ hi₂P _ hi₁N hab.symm)
        | exact False.elim (hPN _ hi₂P _ hi₃N hab)
        | exact False.elim (hPN _ hi₂P _ hi₃N hab.symm)
        | exact False.elim (hi₄_notP (hab ▸ hi₀P))
        | exact False.elim (hi₄_notP (hab ▸ hi₂P))
        | exact False.elim (hi₄_notN (hab ▸ hi₁N))
        | exact False.elim (hi₄_notN (hab ▸ hi₃N))
    let σ : Fin 5 ≃ Fin 5 := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
    have hpl := hperm_lift σ
    refine ⟨p₀ ∘ σ, hpl.1, hpl.2.1, hpl.2.2, Or.inl ?_⟩
    have hsum_σ : ∑ k : Fin 5, w (σ k) = 0 := by
      rw [Equiv.sum_comp σ]; exact hw_sum
    have hvec_σ : ∑ k : Fin 5, w (σ k) • p₀ (σ k) = 0 := by
      rw [Equiv.sum_comp σ (fun x => w x • p₀ x)]; exact hw_vec
    rw [Fin.sum_univ_five] at hsum_σ hvec_σ
    change w i₀ + w i₁ + w i₂ + w i₃ + w i₄ = 0 at hsum_σ
    change w i₀ • p₀ i₀ + w i₁ • p₀ i₁ + w i₂ • p₀ i₂ + w i₃ • p₀ i₃ + w i₄ • p₀ i₄ = 0 at hvec_σ
    rw [hwi₄, add_zero] at hsum_σ
    rw [hwi₄, zero_smul, add_zero] at hvec_σ
    let S_val : ℝ := w i₀ + w i₂
    have hS_pos : 0 < S_val := by dsimp only [S_val]; linarith
    refine ⟨w i₀ / S_val, w i₂ / S_val, (-w i₁) / S_val, (-w i₃) / S_val,
      div_pos hwi₀ hS_pos, div_pos hwi₂ hS_pos, ?_,
      div_pos (by linarith) hS_pos, div_pos (by linarith) hS_pos, ?_, ?_⟩
    · rw [← add_div, div_self (ne_of_gt hS_pos)]
    · have : -w i₁ + -w i₃ = S_val := by dsimp only [S_val]; linarith
      rw [← add_div, this, div_self (ne_of_gt hS_pos)]
    · change (w i₀ / S_val) • p₀ i₀ + (w i₂ / S_val) • p₀ i₂ =
        ((-w i₁) / S_val) • p₀ i₁ + ((-w i₃) / S_val) • p₀ i₃
      have hbal : w i₀ • p₀ i₀ + w i₂ • p₀ i₂ = (-w i₁) • p₀ i₁ + (-w i₃) • p₀ i₃ := by
        simp only [neg_smul]
        exact eq_of_sub_eq_zero (by
          calc (w i₀ • p₀ i₀ + w i₂ • p₀ i₂) - (-(w i₁ • p₀ i₁) + -(w i₃ • p₀ i₃))
              = w i₀ • p₀ i₀ + w i₁ • p₀ i₁ + w i₂ • p₀ i₂ + w i₃ • p₀ i₃ := by abel
            _ = 0 := hvec_σ)
      simp_rw [div_eq_inv_mul, mul_smul, ← smul_add, hbal]
  · -- Case (3, 2): Triangular Bipyramid
    obtain ⟨i₀, i₁, i₂, hi01, hi02, hi12, hPos_tri⟩ := Finset.card_eq_three.mp hP3
    obtain ⟨i₃, i₄, hi34, hNeg_pair⟩ := Finset.card_eq_two.mp hN2
    have hi₀P : i₀ ∈ Pos := by rw [hPos_tri]; simp
    have hi₁P : i₁ ∈ Pos := by rw [hPos_tri]; simp
    have hi₂P : i₂ ∈ Pos := by rw [hPos_tri]; simp
    have hi₃N : i₃ ∈ Neg := by rw [hNeg_pair]; simp
    have hi₄N : i₄ ∈ Neg := by rw [hNeg_pair]; simp
    have hwi₀ : 0 < w i₀ := (Finset.mem_filter.mp hi₀P).2
    have hwi₁ : 0 < w i₁ := (Finset.mem_filter.mp hi₁P).2
    have hwi₂ : 0 < w i₂ := (Finset.mem_filter.mp hi₂P).2
    have hwi₃ : w i₃ < 0 := (Finset.mem_filter.mp hi₃N).2
    have hwi₄ : w i₄ < 0 := (Finset.mem_filter.mp hi₄N).2
    let f : Fin 5 → Fin 5
      | 0 => i₀ | 1 => i₁ | 2 => i₂ | 3 => i₃ | 4 => i₄
    have hf_inj : Function.Injective f := by
      have hPN : ∀ a ∈ Pos, ∀ b ∈ Neg, a ≠ b :=
        fun a ha b hb h => Finset.disjoint_left.mp hdisj_PN ha (h ▸ hb)
      intro a b hab
      fin_cases a <;> fin_cases b
      all_goals dsimp only [f] at hab
      all_goals first
        | rfl
        | exact False.elim (hi01 hab) | exact False.elim (hi01 hab.symm)
        | exact False.elim (hi02 hab) | exact False.elim (hi02 hab.symm)
        | exact False.elim (hi12 hab) | exact False.elim (hi12 hab.symm)
        | exact False.elim (hi34 hab) | exact False.elim (hi34 hab.symm)
        | exact False.elim (hPN _ hi₀P _ hi₃N hab) | exact False.elim (hPN _ hi₀P _ hi₃N hab.symm)
        | exact False.elim (hPN _ hi₀P _ hi₄N hab) | exact False.elim (hPN _ hi₀P _ hi₄N hab.symm)
        | exact False.elim (hPN _ hi₁P _ hi₃N hab) | exact False.elim (hPN _ hi₁P _ hi₃N hab.symm)
        | exact False.elim (hPN _ hi₁P _ hi₄N hab) | exact False.elim (hPN _ hi₁P _ hi₄N hab.symm)
        | exact False.elim (hPN _ hi₂P _ hi₃N hab) | exact False.elim (hPN _ hi₂P _ hi₃N hab.symm)
        | exact False.elim (hPN _ hi₂P _ hi₄N hab) | exact False.elim (hPN _ hi₂P _ hi₄N hab.symm)
    let σ : Fin 5 ≃ Fin 5 := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
    have hpl := hperm_lift σ
    refine ⟨p₀ ∘ σ, hpl.1, hpl.2.1, hpl.2.2, Or.inr ?_⟩
    have hsum_σ : ∑ k : Fin 5, w (σ k) = 0 := by rw [Equiv.sum_comp σ]; exact hw_sum
    have hvec_σ : ∑ k : Fin 5, w (σ k) • p₀ (σ k) = 0 := by
      rw [Equiv.sum_comp σ (fun x => w x • p₀ x)]; exact hw_vec
    rw [Fin.sum_univ_five] at hsum_σ hvec_σ
    change w i₀ + w i₁ + w i₂ + w i₃ + w i₄ = 0 at hsum_σ
    change w i₀ • p₀ i₀ + w i₁ • p₀ i₁ + w i₂ • p₀ i₂ + w i₃ • p₀ i₃ + w i₄ • p₀ i₄ = 0 at hvec_σ
    let S_val : ℝ := w i₀ + w i₁ + w i₂
    have hS_pos : 0 < S_val := by dsimp only [S_val]; linarith
    refine ⟨w i₀ / S_val, w i₁ / S_val, w i₂ / S_val, (-w i₃) / S_val, (-w i₄) / S_val,
      div_pos hwi₀ hS_pos, div_pos hwi₁ hS_pos, div_pos hwi₂ hS_pos, ?_,
      div_pos (by linarith) hS_pos, div_pos (by linarith) hS_pos, ?_, ?_⟩
    · rw [← add_div, ← add_div, div_self (ne_of_gt hS_pos)]
    · have : -w i₃ + -w i₄ = S_val := by dsimp only [S_val]; linarith
      rw [← add_div, this, div_self (ne_of_gt hS_pos)]
    · change (w i₀ / S_val) • p₀ i₀ + (w i₁ / S_val) • p₀ i₁ + (w i₂ / S_val) • p₀ i₂ =
        ((-w i₃) / S_val) • p₀ i₃ + ((-w i₄) / S_val) • p₀ i₄
      have hbal : w i₀ • p₀ i₀ + w i₁ • p₀ i₁ + w i₂ • p₀ i₂ =
          (-w i₃) • p₀ i₃ + (-w i₄) • p₀ i₄ := by
        simp only [neg_smul]
        exact eq_of_sub_eq_zero (by
          calc (w i₀ • p₀ i₀ + w i₁ • p₀ i₁ + w i₂ • p₀ i₂) - (-(w i₃ • p₀ i₃) + -(w i₄ • p₀ i₄))
              = w i₀ • p₀ i₀ + w i₁ • p₀ i₁ + w i₂ • p₀ i₂ + w i₃ • p₀ i₃ + w i₄ • p₀ i₄ := by abel
            _ = 0 := hvec_σ)
      simp_rw [div_eq_inv_mul, mul_smul, ← smul_add, hbal]

end Proof

namespace OMA.R_wp_shephard_s_problem_a_k_a_durer_s_conjecture_R1_H2_R1

open OMA.S_wp_shephard_s_problem_a_k_a_durer_s_conjecture

/-- Quadrilateral pyramids: five convexly independent points spanning a solid, where the
segment `q 0 q 2` crosses the segment `q 1 q 3` (Radon partition 2 + 2). -/
def H1 : Prop :=
  ∀ q : Fin 5 → E3, Function.Injective q →
    (∀ i : Fin 5, q i ∉ convexHull ℝ (q '' {j : Fin 5 | j ≠ i})) →
    (interior (convexHull ℝ (Set.range q))).Nonempty →
    ∀ α₀ α₂ β₁ β₃ : ℝ, 0 < α₀ → 0 < α₂ → α₀ + α₂ = 1 →
      0 < β₁ → 0 < β₃ → β₁ + β₃ = 1 →
      α₀ • q 0 + α₂ • q 2 = β₁ • q 1 + β₃ • q 3 →
      HasNonOverlappingEdgeUnfolding (convexHull ℝ (Set.range q))

/-- Triangular bipyramids: five convexly independent points spanning a solid, where the
segment `q 3 q 4` crosses the triangle `q 0 q 1 q 2` (Radon partition 3 + 2). -/
def H2 : Prop :=
  ∀ q : Fin 5 → E3, Function.Injective q →
    (∀ i : Fin 5, q i ∉ convexHull ℝ (q '' {j : Fin 5 | j ≠ i})) →
    (interior (convexHull ℝ (Set.range q))).Nonempty →
    ∀ α₀ α₁ α₂ β₃ β₄ : ℝ, 0 < α₀ → 0 < α₁ → 0 < α₂ → α₀ + α₁ + α₂ = 1 →
      0 < β₃ → 0 < β₄ → β₃ + β₄ = 1 →
      α₀ • q 0 + α₁ • q 1 + α₂ • q 2 = β₃ • q 3 + β₄ • q 4 →
      HasNonOverlappingEdgeUnfolding (convexHull ℝ (Set.range q))

/-- Convexly irreducible 3-polytopes with six or seven vertices, origin in the interior. -/
def H3 : Prop :=
  ∀ S : Finset E3, 6 ≤ S.card → S.card ≤ 7 →
    (0 : E3) ∈ interior (convexHull ℝ (S : Set E3)) →
    (∀ x ∈ S, x ∉ convexHull ℝ ((S : Set E3) \ {x})) →
    HasNonOverlappingEdgeUnfolding (convexHull ℝ (S : Set E3))

/-- Convexly irreducible 3-polytopes with at least eight vertices, origin in the interior. -/
def H4 : Prop :=
  ∀ S : Finset E3, 8 ≤ S.card →
    (0 : E3) ∈ interior (convexHull ℝ (S : Set E3)) →
    (∀ x ∈ S, x ∉ convexHull ℝ ((S : Set E3) \ {x})) →
    HasNonOverlappingEdgeUnfolding (convexHull ℝ (S : Set E3))

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_wp_shephard_s_problem_a_k_a_durer_s_conjecture_R1.H2 := by
  intro h1 h2 h3 h4 S h5 h0 hirr
  have hirr' : ∀ x ∈ S, x ∉ convexHull ℝ ((S : Set E3) \ {x}) := by
    intro x hx hmem
    exact hirr x hx (by rwa [Finset.coe_erase])
  rcases (by omega : S.card = 5 ∨ (6 ≤ S.card ∧ S.card ≤ 7) ∨ 8 ≤ S.card) with
    hc | ⟨hc6, hc7⟩ | hc8
  · obtain ⟨q, hq_inj, hq_range, hq_irr, hsplit⟩ := radon_split_five S hc hirr'
    have hint : (interior (convexHull ℝ (Set.range q))).Nonempty := by
      rw [hq_range]; exact ⟨0, h0⟩
    rw [← hq_range]
    rcases hsplit with
      ⟨α₀, α₂, β₁, β₃, hα₀, hα₂, hαs, hβ₁, hβ₃, hβs, hrad⟩ |
      ⟨α₀, α₁, α₂, β₃, β₄, hα₀, hα₁, hα₂, hαs, hβ₃, hβ₄, hβs, hrad⟩
    · exact h1 q hq_inj hq_irr hint α₀ α₂ β₁ β₃ hα₀ hα₂ hαs hβ₁ hβ₃ hβs hrad
    · exact h2 q hq_inj hq_irr hint α₀ α₁ α₂ β₃ β₄ hα₀ hα₁ hα₂ hαs hβ₃ hβ₄ hβs hrad
  · exact h3 S hc6 hc7 h0 hirr'
  · exact h4 S hc8 h0 hirr'

end OMA.R_wp_shephard_s_problem_a_k_a_durer_s_conjecture_R1_H2_R1
