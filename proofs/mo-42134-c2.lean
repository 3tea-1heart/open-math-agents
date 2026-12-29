import OMAStatements.S_mo_42134_c2

namespace OMA.P_mo_42134_c2
open OMA.S_mo_42134_c2
open scoped Matrix.Norms.L2Operator NNReal

/-! ### The structure of `V n` -/

lemma gram_eq {n : ℕ} (hn : 1 ≤ n) {M : Matrix (Fin n) (Fin n) ℝ} (hM : M ∈ V n) :
    ∃ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 ∧ ∃ s : ℝ, (2 ≤ n → s ≤ 1) ∧
      ∀ x, LinearMap.adjoint (Matrix.toEuclideanLin M) (Matrix.toEuclideanLin M x)
        = x - ((1 - s) * inner ℝ v x) • v := by
  set T := Matrix.toEuclideanLin M with hT
  have hf : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp
  have hs := T.isSymmetric_adjoint_comp_self
  let b := hs.eigenvectorBasis hf
  have hb : ∀ i, (LinearMap.adjoint T ∘ₗ T) (b i) = (T.singularValues i ^ 2) • b i := by
    intro i
    rw [T.sq_singularValues_fin hf]
    exact hs.apply_eigenvectorBasis hf i
  let l : Fin n := ⟨n - 1, by omega⟩
  refine ⟨b l, b.orthonormal.1 l, T.singularValues l ^ 2, ?_, ?_⟩
  · intro h2
    have h1 : T.singularValues 0 = 1 := hM 0 (by omega)
    have h3 : T.singularValues l ≤ T.singularValues 0 := T.singularValues_antitone (Nat.zero_le _)
    have h4 := T.singularValues_nonneg l
    rw [h1] at h3
    nlinarith
  · intro x
    let R : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
      LinearMap.id - ((1 - T.singularValues l ^ 2) • (innerₛₗ ℝ (b l))).smulRight (b l)
    have key : LinearMap.adjoint T ∘ₗ T = R := by
      refine b.toBasis.ext fun i => ?_
      rw [b.coe_toBasis, hb i]
      by_cases hi : i = l
      · subst hi
        have : inner ℝ (b l) (b l) = (1 : ℝ) := by simp
        simp only [R, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smulRight_apply,
          LinearMap.smul_apply, innerₛₗ_apply_apply, this, smul_eq_mul, mul_one, sub_smul, one_smul]
        abel
      · have h0 : inner ℝ (b l) (b i) = (0 : ℝ) := b.orthonormal.2 (Ne.symm hi)
        have h1 : T.singularValues i = 1 := hM i (by
          have : (i : ℕ) ≠ n - 1 := fun h => hi (Fin.ext h)
          omega)
        simp [R, h0, h1]
    have := congrArg (fun f => f x) key
    simpa [R] using this

lemma structure_V {n : ℕ} (hn : 2 ≤ n) {M : Matrix (Fin n) (Fin n) ℝ} (hM : M ∈ V n) :
    ∃ Q : Matrix (Fin n) (Fin n) ℝ, Q.transpose * Q = 1 ∧ ∃ w : Fin n → ℝ,
      M = Q * (1 - Matrix.vecMulVec w w) := by
  obtain ⟨v, hv, s, hs1, hg⟩ := gram_eq (by omega) hM
  replace hs1 := hs1 hn
  set T := Matrix.toEuclideanLin M with hT
  have hvv : inner ℝ v v = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hv]; norm_num
  have hTT : ∀ x y, inner ℝ (T x) (T y) = inner ℝ x y - (1 - s) * inner ℝ v x * inner ℝ v y := by
    intro x y
    rw [← LinearMap.adjoint_inner_left, hg, inner_sub_left, real_inner_smul_left]
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := (Submodule.span ℝ {v})ᗮ
  have hW : ∀ x ∈ W, inner ℝ v x = (0 : ℝ) := fun x hx =>
    Submodule.mem_orthogonal_singleton_iff_inner_right.1 hx
  let L : W →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) := ⟨T.domRestrict W, fun x => by
    have h := hTT x x
    rw [hW x x.2, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
    have h' : ‖T x‖ ^ 2 = ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2 := by rw [h]; ring
    simpa using (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h'⟩
  let Qe := L.extend
  have hQL : ∀ x ∈ W, Qe x = T x := fun x hx => L.extend_apply ⟨x, hx⟩
  obtain ⟨z, hz⟩ : ∃ z, Qe z = T v :=
    (LinearMap.injective_iff_surjective.1 Qe.injective : Function.Surjective Qe.toLinearMap) (T v)
  have hz' : z ∈ Submodule.span ℝ {v} := by
    rw [← Submodule.orthogonal_orthogonal (Submodule.span ℝ {v})]
    intro x hx
    rw [← Qe.inner_map_map, hz, hQL x hx, hTT, hW x hx, real_inner_comm, hW x hx]
    ring
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz'
  have hc : c ≤ 1 := by
    have h1 : inner ℝ (T v) (T v) = c * c := by
      rw [← hz, Qe.inner_map_map, real_inner_smul_left, real_inner_smul_right, hvv]; ring
    rw [hTT, hvv] at h1
    nlinarith
  have hTx : ∀ x, T x = Qe (x - ((1 - c) * inner ℝ v x) • v) := by
    intro x
    have hx : x - inner ℝ v x • v ∈ W := by
      refine Submodule.mem_orthogonal_singleton_iff_inner_right.2 ?_
      rw [inner_sub_right, real_inner_smul_right, hvv]; ring
    calc T x = T (x - inner ℝ v x • v) + inner ℝ v x • T v := by rw [map_sub, map_smul]; abel
      _ = Qe (x - inner ℝ v x • v) + inner ℝ v x • Qe (c • v) := by rw [hQL _ hx, hz]
      _ = Qe ((x - inner ℝ v x • v) + inner ℝ v x • (c • v)) := by simp only [map_add, map_smul]
      _ = _ := by congr 1; module
  let Q := Matrix.toEuclideanLin.symm Qe.toLinearMap
  have hQ : Matrix.toEuclideanLin Q = Qe.toLinearMap := by simp [Q]
  refine ⟨Q, ?_, √(1 - c) • v.ofLp, ?_⟩
  · apply Matrix.toEuclideanLin.injective
    have hQT : Matrix.toEuclideanLin Q.transpose = LinearMap.adjoint Qe.toLinearMap := by
      rw [← hQ, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext1 x
    have : Matrix.toEuclideanLin (Q.transpose * Q) x
        = Matrix.toEuclideanLin Q.transpose (Matrix.toEuclideanLin Q x) := by
      simp [Matrix.toEuclideanLin_apply, Matrix.mulVec_mulVec]
    rw [this, hQT, hQ]
    refine ext_inner_right ℝ fun y => ?_
    rw [LinearMap.adjoint_inner_left]
    simp [Matrix.toEuclideanLin_apply]
  · apply Matrix.toEuclideanLin.injective
    ext1 x
    have : Matrix.toEuclideanLin (Q * (1 - Matrix.vecMulVec (√(1 - c) • v.ofLp) (√(1 - c) • v.ofLp))) x
        = Matrix.toEuclideanLin Q (Matrix.toEuclideanLin
          (1 - Matrix.vecMulVec (√(1 - c) • v.ofLp) (√(1 - c) • v.ofLp)) x) := by
      simp [Matrix.toEuclideanLin_apply, Matrix.mulVec_mulVec]
    rw [this, hQ, ← hT, hTx]
    change _ = Qe _
    congr 1
    have hsq : √(1 - c) * √(1 - c) = 1 - c := Real.mul_self_sqrt (by linarith)
    ext i
    have hin : inner ℝ v x = v.ofLp ⬝ᵥ x.ofLp := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct_comm]
    simp only [Matrix.toEuclideanLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec, hin,
      Matrix.vecMulVec_mulVec, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.smul_apply,
      smul_dotProduct, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
    linear_combination (v.ofLp i * (v.ofLp ⬝ᵥ x.ofLp)) * hsq

/-! ### Dimension obstruction -/

lemma not_lip_of_dimH {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {S : Set E} {d D : ℕ} (hS : dimH S ≤ D) (hd : D < d) (x : E) (hx : x ∈ S) :
    ¬ IsLipschitzSubmanifoldAt S d x := by
  borelize E
  rintro ⟨L, φ, K, hL, hxs, hφ, -, himg⟩
  have h1 : dimH ((L : Set E) ∩ φ.target) ≤ D := by
    rw [← himg]
    exact ((hφ.mono Set.inter_subset_right).dimH_image_le).trans ((dimH_mono Set.inter_subset_left).trans hS)
  have h2 : (L : Set E) ∩ φ.target = L.subtype '' (L.subtype ⁻¹' φ.target) := by
    ext y; simp [and_comm]
  have hiso : Isometry (L.subtype) := L.subtypeₗᵢ.isometry
  have hop : IsOpen (L.subtype ⁻¹' φ.target) := φ.open_target.preimage hiso.continuous
  have hne : (L.subtype ⁻¹' φ.target).Nonempty := by
    have : φ x ∈ (L : Set E) ∩ φ.target := by
      rw [← himg]; exact ⟨x, ⟨hx, hxs⟩, rfl⟩
    exact ⟨⟨φ x, this.1⟩, this.2⟩
  rw [h2, hiso.dimH_image, Real.dimH_of_nonempty_interior (by rwa [hop.interior_eq]), hL] at h1
  exact absurd (by exact_mod_cast h1) (not_le.2 hd)

/-- `x ↦` skew matrix. -/
noncomputable def skewOf {n : ℕ} (x : Sym2 (Fin n) → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if i < j then x s(i, j) else if j < i then - x s(i, j) else 0

lemma skewOf_transpose {n : ℕ} (x : Sym2 (Fin n) → ℝ) : (skewOf x).transpose = - skewOf x := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, skewOf, Sym2.eq_swap (a := j)]
  rcases lt_trichotomy i j with h | h | h
  · simp [h, h.not_gt]
  · simp [h]
  · simp [h, h.not_gt]

lemma isUnit_one_add_skew {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.transpose = -A) :
    IsUnit (1 + A) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro h
  obtain ⟨v, hv, h0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  have h1 : v ⬝ᵥ (A.mulVec v) = 0 := by
    have : v ⬝ᵥ (A.mulVec v) = - (v ⬝ᵥ (A.mulVec v)) := by
      conv_lhs => rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA, Matrix.neg_mulVec,
        neg_dotProduct, dotProduct_comm]
    linarith
  have h2 : v ⬝ᵥ ((1 + A).mulVec v) = 0 := by rw [h0]; simp
  rw [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add, h1, add_zero] at h2
  exact hv (dotProduct_self_eq_zero.1 h2)

lemma exists_skew {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.transpose * R = 1)
    (hu : IsUnit (1 + R)) : ∃ A : Matrix (Fin n) (Fin n) ℝ, A.transpose = -A ∧
      R = (1 - A) * (1 + A)⁻¹ := by
  have hd : IsUnit (1 + R).det := (Matrix.isUnit_iff_isUnit_det _).1 hu
  set B := (1 + R)⁻¹ with hB
  have hB1 : (1 + R) * B = 1 := Matrix.mul_nonsing_inv _ hd
  have hB2 : B * (1 + R) = 1 := Matrix.nonsing_inv_mul _ hd
  have hdT : IsUnit (1 + R.transpose).det := by
    have : (1 + R.transpose) = (1 + R).transpose := by simp
    rw [this, Matrix.det_transpose]; exact hd
  have hBT : B.transpose * (1 + R.transpose) = 1 := by
    have := congrArg Matrix.transpose hB1
    simpa using this
  have hA : ((1 - R) * B).transpose = - ((1 - R) * B) := by
    have e : (1 - R.transpose) * (1 + R) = - ((1 + R.transpose) * (1 - R)) := by
      have : (1 - R.transpose) * (1 + R) + (1 + R.transpose) * (1 - R)
        = (2:ℤ) • 1 - (2:ℤ) • (R.transpose * R) := by noncomm_ring
      rw [hR] at this
      exact eq_neg_of_add_eq_zero_left (by rw [this]; simp)
    have hc : (1 - R) * B = B * (1 - R) := by
      calc (1 - R) * B = B * (1 + R) * ((1 - R) * B) := by rw [hB2, one_mul]
        _ = B * (1 - R) * ((1 + R) * B) := by noncomm_ring
        _ = _ := by rw [hB1, mul_one]
    calc ((1 - R) * B).transpose = B.transpose * (1 - R.transpose) := by simp
      _ = B.transpose * ((1 - R.transpose) * (1 + R)) * B := by
          rw [mul_assoc, mul_assoc, hB1, mul_one]
      _ = - ((B.transpose * (1 + R.transpose)) * ((1 - R) * B)) := by rw [e]; noncomm_ring
      _ = _ := by rw [hBT, one_mul]
  refine ⟨(1 - R) * B, hA, ?_⟩
  have h1 : (1 + (1 - R) * B) = (2 : ℝ) • B := by
    calc (1 + (1 - R) * B) = (1 + R) * B + (1 - R) * B := by rw [hB1]
      _ = _ := by rw [← add_mul, two_smul, ← two_mul]; noncomm_ring
  have h2 : (1 - (1 - R) * B) = R * ((2 : ℝ) • B) := by
    calc (1 - (1 - R) * B) = (1 + R) * B - (1 - R) * B := by rw [hB1]
      _ = _ := by rw [← sub_mul, two_smul]; noncomm_ring
  have hu2 := isUnit_one_add_skew hA
  rw [h2, ← h1, mul_assoc, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hu2), mul_one]

lemma contDiff_matrix {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : F → Matrix (Fin n) (Fin n) ℝ} (h : ∀ i j, ContDiff ℝ 1 (fun x => f x i j)) :
    ContDiff ℝ 1 f := by
  have : f = fun x => ∑ i, ∑ j, f x i j • Matrix.single i j (1 : ℝ) := by
    funext x
    conv_lhs => rw [Matrix.matrix_eq_sum_single (f x)]
    simp [Matrix.smul_single]
  rw [this]
  exact ContDiff.sum fun i _ => ContDiff.sum fun j _ => (h i j).smul contDiff_const

/-- Local parametrization of `V n` near the elements with orthogonal factor near `Q`. -/
noncomputable def par {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (x : Sym2 (Fin n) → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Q * ((1 - skewOf x) * (1 + skewOf x)⁻¹) *
    (1 - Matrix.vecMulVec (fun i => x s(i, i)) (fun i => x s(i, i)))

lemma contDiff_par {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) : ContDiff ℝ 1 (par Q) := by
  have hs : ContDiff ℝ 1 (skewOf (n := n)) := by
    refine contDiff_matrix fun i j => ?_
    unfold skewOf
    split_ifs <;> fun_prop
  have hi : ContDiff ℝ 1 (fun x : Sym2 (Fin n) → ℝ => (1 + skewOf x)⁻¹) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    obtain ⟨u, hu⟩ := isUnit_one_add_skew (skewOf_transpose x)
    have h1 := contDiffAt_ringInverse (n := 1) ℝ u
    rw [hu] at h1
    have h2 : (fun x : Sym2 (Fin n) → ℝ => (1 + skewOf x)⁻¹)
        = Ring.inverse ∘ (fun x => 1 + skewOf x) := by
      funext y; simp [Matrix.nonsing_inv_eq_ringInverse]
    rw [h2]
    exact h1.comp x (contDiff_const.add hs).contDiffAt
  have hw : ContDiff ℝ 1 (fun x : Sym2 (Fin n) → ℝ =>
      Matrix.vecMulVec (fun i => x s(i, i)) (fun i => x s(i, i))) := by
    refine contDiff_matrix fun i j => ?_
    simp only [Matrix.vecMulVec_apply]
    fun_prop
  exact (contDiff_const.mul ((contDiff_const.sub hs).mul hi)).mul (contDiff_const.sub hw)

lemma exists_par {n : ℕ} {Q₀ Q : Matrix (Fin n) (Fin n) ℝ} (h0 : Q₀.transpose * Q₀ = 1)
    (h : Q.transpose * Q = 1) (hu : IsUnit (1 + Q₀.transpose * Q)) (w : Fin n → ℝ) :
    ∃ x, par Q₀ x = Q * (1 - Matrix.vecMulVec w w) := by
  have h0' : Q₀ * Q₀.transpose = 1 := mul_eq_one_comm.1 h0
  obtain ⟨A, hA, hR⟩ := exists_skew (R := Q₀.transpose * Q) (by
    calc (Q₀.transpose * Q).transpose * (Q₀.transpose * Q)
        = Q.transpose * (Q₀ * Q₀.transpose) * Q := by simp [mul_assoc]
      _ = 1 := by rw [h0', mul_one, h]) hu
  have hA' : ∀ i j, A j i = - A i j := fun i j => by
    have := congrFun (congrFun hA i) j
    simpa using this
  let x : Sym2 (Fin n) → ℝ := fun z => if z.inf = z.sup then w z.inf else A z.inf z.sup
  have hx1 : skewOf x = A := by
    ext i j
    rcases lt_trichotomy i j with hl | hl | hl
    · simp [skewOf, x, hl, hl.le, hl.ne]
    · subst hl
      have := hA' i i
      simp [skewOf]; linarith
    · simp [skewOf, x, hl, hl.le, hl.ne, hl.not_gt, hA' j i]
  have hx2 : (fun i => x s(i, i)) = w := by funext i; simp [x]
  refine ⟨x, ?_⟩
  rw [par, hx1, hx2, ← hR, ← mul_assoc, h0', one_mul]

lemma dimH_V_bound {n : ℕ} 
    (hst : ∀ M ∈ V n, ∃ Q : Matrix (Fin n) (Fin n) ℝ, Q.transpose * Q = 1 ∧ ∃ w : Fin n → ℝ,
      M = Q * (1 - Matrix.vecMulVec w w)) :
    dimH (V n) ≤ ((n + 1).choose 2 : ℕ) := by
  let O : Set (Matrix (Fin n) (Fin n) ℝ) := {Q | Q.transpose * Q = 1}
  let U : Matrix (Fin n) (Fin n) ℝ → Set (Matrix (Fin n) (Fin n) ℝ) :=
    fun Q₀ => {Q | IsUnit (1 + Q₀.transpose * Q)}
  have hU : ∀ Q₀ ∈ O, U Q₀ ∈ nhdsWithin Q₀ O := by
    intro Q₀ h0
    apply mem_nhdsWithin_of_mem_nhds
    have hop : IsOpen (U Q₀) := by
      have : Continuous fun Q : Matrix (Fin n) (Fin n) ℝ => 1 + Q₀.transpose * Q := by fun_prop
      exact Units.isOpen.preimage this
    refine hop.mem_nhds ?_
    change IsUnit (1 + Q₀.transpose * Q₀)
    rw [show Q₀.transpose * Q₀ = 1 from h0]
    have : (1 + 1 : Matrix (Fin n) (Fin n) ℝ) = algebraMap ℝ _ 2 := by
      rw [map_ofNat]; norm_num
    rw [this]
    exact (isUnit_iff_ne_zero.2 (by norm_num : (2 : ℝ) ≠ 0)).map _
  have : SecondCountableTopology (Matrix (Fin n) (Fin n) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℝ))
  obtain ⟨t, htO, htc, ht⟩ := TopologicalSpace.countable_cover_nhdsWithin hU
  have hsub : V n ⊆ ⋃ Q₀ ∈ t, Set.range (par Q₀) := by
    intro M hM
    obtain ⟨Q, hQ, w, rfl⟩ := hst M hM
    obtain ⟨Q₀, hQ₀, hQU⟩ := Set.mem_iUnion₂.1 (ht (show Q ∈ O from hQ))
    obtain ⟨x, hx⟩ := exists_par (htO hQ₀) hQ hQU w
    exact Set.mem_iUnion₂.2 ⟨Q₀, hQ₀, x, hx⟩
  refine (dimH_mono hsub).trans ?_
  rw [dimH_bUnion htc]
  refine iSup₂_le fun Q₀ _ => (contDiff_par Q₀).dimH_range_le.trans ?_
  rw [Module.finrank_fintype_fun_eq_card, Sym2.card, Fintype.card_fin]

/-! ### Unit spheres are Lipschitz submanifolds of codimension one -/

section sphere

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- the affine projection used in the chart -/
noncomputable def uu (f : E →L[ℝ] ℝ) (x z : E) : E := x + z - f z • x

noncomputable def gg (f : E →L[ℝ] ℝ) (x z : E) : E := ((1 + f z) / ‖uu f x z‖) • uu f x z

noncomputable def ff (f : E →L[ℝ] ℝ) (x y : E) : E := (f y)⁻¹ • y - x + (‖y‖ - 1) • x

variable {f : E →L[ℝ] ℝ} {x : E}

lemma f_uu (hx : f x = 1) (z : E) : f (uu f x z) = 1 := by simp [uu, hx]

lemma f_le (hf : ‖f‖ = 1) (y : E) : |f y| ≤ ‖y‖ := by
  have := f.le_opNorm y
  rwa [hf, one_mul] at this

lemma one_le_uu (hf : ‖f‖ = 1) (hx : f x = 1) (z : E) : 1 ≤ ‖uu f x z‖ := by
  have := f_le hf (uu f x z)
  rwa [f_uu hx, abs_one] at this

lemma norm_gg (hf : ‖f‖ = 1) (hx : f x = 1) {z : E} (hz : -1 < f z) : ‖gg f x z‖ = 1 + f z := by
  have h := one_le_uu hf hx z
  rw [gg, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (by linarith) (by linarith))]
  field_simp

lemma f_gg (hx : f x = 1) (z : E) : f (gg f x z) = (1 + f z) / ‖uu f x z‖ := by
  rw [gg, map_smul, f_uu hx, smul_eq_mul, mul_one]

lemma f_ff (hx : f x = 1) {y : E} (hy : 0 < f y) : f (ff f x y) = ‖y‖ - 1 := by
  simp [ff, hx, hy.ne']

lemma gg_ff (hx : f x = 1) {y : E} (hy : 0 < f y) : gg f x (ff f x y) = y := by
  have h1 : uu f x (ff f x y) = (f y)⁻¹ • y := by
    rw [uu, f_ff hx hy, ff]; abel
  have hy0 : 0 < ‖y‖ := norm_pos_iff.2 (by rintro rfl; simp at hy)
  rw [gg, h1, f_ff hx hy, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hy, smul_smul]
  have : (1 + (‖y‖ - 1)) / ((f y)⁻¹ * ‖y‖) * (f y)⁻¹ = 1 := by field_simp; ring
  rw [this, one_smul]

lemma ff_gg (hf : ‖f‖ = 1) (hx : f x = 1) {z : E} (hz : -1 < f z) : ff f x (gg f x z) = z := by
  have h := one_le_uu hf hx z
  rw [ff, norm_gg hf hx hz, f_gg hx, gg, smul_smul, inv_mul_cancel₀ (by
    have : 0 < (1 + f z) / ‖uu f x z‖ := div_pos (by linarith) (by linarith)
    exact this.ne'), one_smul, uu]
  module

lemma continuous_gg (hf : ‖f‖ = 1) (hx : f x = 1) : Continuous (gg f x) := by
  have h : Continuous (uu f x) := by unfold uu; fun_prop
  unfold gg
  refine Continuous.smul (Continuous.div (by fun_prop) h.norm fun z => ?_) h
  have := one_le_uu hf hx z
  linarith

/-- the chart domain -/
def dom (f : E →L[ℝ] ℝ) : Set E := {y | 1 / 2 < f y ∧ ‖y‖ < 2}

lemma isOpen_dom : IsOpen (dom f) :=
  (isOpen_lt continuous_const f.continuous).inter (isOpen_lt continuous_norm continuous_const)

noncomputable def chart (hf : ‖f‖ = 1) (hx : f x = 1) : OpenPartialHomeomorph E E where
  toFun := ff f x
  invFun := gg f x
  source := dom f
  target := {z | -1 < f z} ∩ gg f x ⁻¹' dom f
  map_source' y hy := by
    have h : 0 < f y := by have := hy.1; linarith
    refine ⟨?_, ?_⟩
    · change -1 < f (ff f x y)
      rw [f_ff hx h]
      have : 0 < ‖y‖ := norm_pos_iff.2 (by rintro rfl; simp at h)
      linarith
    · change gg f x (ff f x y) ∈ dom f
      rwa [gg_ff hx h]
  map_target' z hz := hz.2
  left_inv' y hy := gg_ff hx (by have := hy.1; linarith)
  right_inv' z hz := ff_gg hf hx hz.1
  open_source := isOpen_dom
  open_target := (isOpen_lt continuous_const f.continuous).inter
    (isOpen_dom.preimage (continuous_gg hf hx))
  continuousOn_toFun := by
    intro y hy
    have h : f y ≠ 0 := by have := hy.1; linarith
    apply ContinuousAt.continuousWithinAt
    unfold ff
    exact (((f.continuous.continuousAt.inv₀ h).smul continuousAt_id).sub continuousAt_const).add
      ((continuous_norm.continuousAt.sub continuousAt_const).smul continuousAt_const)
  continuousOn_invFun := (continuous_gg hf hx).continuousOn

lemma lip_ff (hf : ‖f‖ = 1) (hn : ‖x‖ = 1) : LipschitzOnWith 11 (ff f x) (dom f) := by
  refine LipschitzOnWith.of_dist_le_mul fun y hy z hz => ?_
  rw [dist_eq_norm, dist_eq_norm]
  obtain ⟨hy1, hy2⟩ := hy
  obtain ⟨hz1, hz2⟩ := hz
  have hy0 : 0 < f y := by linarith
  have hz0 : 0 < f z := by linarith
  set δ := ‖y - z‖
  have hfd : |f z - f y| ≤ δ := by
    rw [← map_sub]; refine (f_le hf _).trans (by rw [norm_sub_rev])
  have e : ff f x y - ff f x z
      = (f y)⁻¹ • (y - z) + ((f y)⁻¹ - (f z)⁻¹) • z + (‖y‖ - ‖z‖) • x := by
    simp only [ff]; module
  have i1 : (f y)⁻¹ ≤ 2 := by rw [inv_le_comm₀ hy0 (by norm_num)]; linarith
  have i2 : (f z)⁻¹ ≤ 2 := by rw [inv_le_comm₀ hz0 (by norm_num)]; linarith
  have i1' : 0 < (f y)⁻¹ := inv_pos.2 hy0
  have i2' : 0 < (f z)⁻¹ := inv_pos.2 hz0
  have t2 : |(f y)⁻¹ - (f z)⁻¹| ≤ 4 * δ := by
    have : (f y)⁻¹ - (f z)⁻¹ = ((f y)⁻¹ * (f z)⁻¹) * (f z - f y) := by field_simp
    rw [this, abs_mul, abs_of_pos (mul_pos i1' i2')]
    gcongr
    nlinarith
  have t3 : |‖y‖ - ‖z‖| ≤ δ := abs_norm_sub_norm_le y z
  have hδ : 0 ≤ δ := norm_nonneg _
  rw [e]
  calc _ ≤ ‖(f y)⁻¹ • (y - z)‖ + ‖((f y)⁻¹ - (f z)⁻¹) • z‖ + ‖(‖y‖ - ‖z‖) • x‖ := norm_add₃_le
    _ = (f y)⁻¹ * δ + |(f y)⁻¹ - (f z)⁻¹| * ‖z‖ + |‖y‖ - ‖z‖| := by
        rw [norm_smul, norm_smul, norm_smul, hn, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos i1', mul_one]
    _ ≤ 2 * δ + (4 * δ) * 2 + δ := by gcongr
    _ = _ := by push_cast; ring

lemma lip_gg (hf : ‖f‖ = 1) (hx : f x = 1) (hn : ‖x‖ = 1) :
    LipschitzOnWith 24 (gg f x) ({z | -1 < f z} ∩ gg f x ⁻¹' dom f) := by
  refine LipschitzOnWith.of_dist_le_mul fun y hy z hz => ?_
  have bd : ∀ z ∈ ({z | -1 < f z} ∩ gg f x ⁻¹' dom f), 0 < 1 + f z ∧ 1 + f z < 2 ∧
      ‖uu f x z‖ < 4 := by
    rintro z ⟨h1, h2, h3⟩
    change -1 < f z at h1
    have hN := one_le_uu hf hx z
    rw [norm_gg hf hx h1] at h3
    rw [f_gg hx, lt_div_iff₀ (by linarith)] at h2
    exact ⟨by linarith, h3, by linarith⟩
  obtain ⟨y1, y2, y3⟩ := bd y hy
  obtain ⟨z1, z2, z3⟩ := bd z hz
  have hy := one_le_uu hf hx y
  have hz := one_le_uu hf hx z
  rw [dist_eq_norm, dist_eq_norm]
  set δ := ‖y - z‖
  have hδ : 0 ≤ δ := norm_nonneg _
  have hfd : |f y - f z| ≤ δ := by rw [← map_sub]; exact f_le hf _
  have hu : ‖uu f x y - uu f x z‖ ≤ 2 * δ := by
    have : uu f x y - uu f x z = (y - z) - (f y - f z) • x := by simp only [uu]; module
    rw [this]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, hn, Real.norm_eq_abs]; linarith
  have hN : |‖uu f x z‖ - ‖uu f x y‖| ≤ 2 * δ := by
    rw [abs_sub_comm]; exact (abs_norm_sub_norm_le _ _).trans hu
  unfold gg
  set u := uu f x y
  set v := uu f x z
  set N := ‖u‖
  set N' := ‖v‖
  have hN0 : 0 < N := by linarith
  have hN0' : 0 < N' := by linarith
  have iN : N⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hy
  have iN' : N'⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hz
  have a1 : (1 + f y) / N ≤ 2 := by rw [div_le_iff₀ hN0]; nlinarith
  have a2 : |(1 + f y) / N - (1 + f z) / N'| ≤ 5 * δ := by
    have : (1 + f y) / N - (1 + f z) / N'
        = N⁻¹ * (f y - f z) + (1 + f z) * (N⁻¹ * N'⁻¹) * (N' - N) := by field_simp; ring
    rw [this]
    refine (abs_add_le _ _).trans ?_
    have c1 : N⁻¹ * N'⁻¹ ≤ 1 := mul_le_one₀ iN (by positivity) iN'
    rw [abs_mul, abs_mul, abs_of_pos (inv_pos.2 hN0),
      abs_of_pos (mul_pos z1 (mul_pos (inv_pos.2 hN0) (inv_pos.2 hN0')))]
    calc _ ≤ 1 * δ + (2 * 1) * (2 * δ) := by gcongr
      _ = _ := by ring
  have e : ((1 + f y) / N) • u - ((1 + f z) / N') • v
      = ((1 + f y) / N) • (u - v) + ((1 + f y) / N - (1 + f z) / N') • v := by module
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (div_pos y1 hN0)]
  calc _ ≤ 2 * (2 * δ) + (5 * δ) * 4 := by gcongr
    _ = _ := by push_cast; ring

lemma sphere_lip [FiniteDimensional ℝ E] (hn : ‖x‖ = 1) :
    IsLipschitzSubmanifoldAt (Metric.sphere (0 : E) 1) (Module.finrank ℝ E - 1) x := by
  obtain ⟨f, hf, hx⟩ := exists_dual_vector ℝ x (by rw [hn]; norm_num)
  replace hx : f x = 1 := by simpa [hn] using hx
  refine ⟨LinearMap.ker f.toLinearMap, chart hf hx, 24, ?_, ?_, ?_, lip_gg hf hx hn, ?_⟩
  · have h1 := LinearMap.finrank_range_add_finrank_ker f.toLinearMap
    have h2 : LinearMap.range f.toLinearMap = ⊤ := by
      rw [LinearMap.range_eq_top]
      intro r; exact ⟨r • x, by simp [hx]⟩
    rw [h2, finrank_top, Module.finrank_self] at h1
    omega
  · exact ⟨by rw [hx]; norm_num, by rw [hn]; norm_num⟩
  · exact (lip_ff hf hn).weaken (by norm_num)
  · ext z
    constructor
    · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
      refine ⟨?_, (chart hf hx).map_source hy2⟩
      have h : 0 < f y := by have := hy2.1; linarith
      change f (ff f x y) = 0
      rw [f_ff hx h, mem_sphere_zero_iff_norm.1 hy1]; norm_num
    · rintro ⟨h1, h2⟩
      have h1' : f z = 0 := h1
      refine ⟨gg f x z, ⟨?_, h2.2⟩, ff_gg hf hx h2.1⟩
      rw [mem_sphere_zero_iff_norm, norm_gg hf hx h2.1, h1', add_zero]

end sphere

/-! ### Small cases -/

lemma norm_eq_singularValue {n : ℕ} (hn : 1 ≤ n) (M : Matrix (Fin n) (Fin n) ℝ) :
    ‖M‖ = singularValue M 0 := by
  unfold singularValue
  set T := Matrix.toEuclideanLin M with hT
  have hf : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp
  have hs := T.isSymmetric_adjoint_comp_self
  let b := hs.eigenvectorBasis hf
  have hb : ∀ i, (LinearMap.adjoint T ∘ₗ T) (b i) = (T.singularValues i ^ 2) • b i := by
    intro i
    rw [T.sq_singularValues_fin hf]
    exact hs.apply_eigenvectorBasis hf i
  have h0 := T.singularValues_nonneg 0
  rw [Matrix.l2_opNorm_def]
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ h0 fun x => ?_
    change ‖T x‖ ≤ _
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
    have h1 : ‖T x‖ ^ 2 = ∑ i : Fin n, T.singularValues i ^ 2 * ‖inner ℝ (b i) x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_left, ← LinearMap.comp_apply,
        ← b.sum_inner_mul_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hs x (b i), hb i, real_inner_smul_right, real_inner_comm, Real.norm_eq_abs, sq_abs]
      ring
    rw [h1, mul_pow, ← b.sum_sq_norm_inner_right x, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have := T.singularValues_antitone (Nat.zero_le i)
    have := T.singularValues_nonneg i
    gcongr
  · let i : Fin n := ⟨0, hn⟩
    have h1 : ‖T (b i)‖ = T.singularValues 0 := by
      refine (sq_eq_sq₀ (norm_nonneg _) h0).1 ?_
      rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_left, ← LinearMap.comp_apply,
        hb i, real_inner_smul_left]
      simp [i]
    have h2 := ContinuousLinearMap.le_opNorm (LinearMap.toContinuousLinearMap T) (b i)
    rw [b.orthonormal.1 i, mul_one] at h2
    rw [← h1]
    exact h2

lemma V_two : V 2 = Metric.sphere 0 1 := by
  ext M
  rw [mem_sphere_zero_iff_norm, norm_eq_singularValue (by norm_num)]
  constructor
  · intro h; exact h 0 (by norm_num)
  · intro h i hi
    obtain rfl : i = 0 := by omega
    exact h

lemma V_one : V 1 = Set.univ := by
  ext M; simp [V]

lemma one_mem_V (n : ℕ) : (1 : Matrix (Fin n) (Fin n) ℝ) ∈ V n := by
  intro i hi
  unfold singularValue
  set T := Matrix.toEuclideanLin (1 : Matrix (Fin n) (Fin n) ℝ) with hT
  have hT1 : T = LinearMap.id := by ext x; simp [hT, Matrix.toEuclideanLin_apply]
  have h := T.hasEigenvalue_adjoint_comp_self_sq_singularValues (n := i) (by simp; omega)
  obtain ⟨v, hv⟩ := h.exists_hasEigenvector
  have h1 := hv.apply_eq_smul
  have h2 : LinearMap.adjoint T = LinearMap.id := by rw [hT1]; exact LinearMap.adjoint_id
  rw [LinearMap.comp_apply, h2, hT1] at h1
  simp only [LinearMap.id_apply] at h1
  rw [← hT1] at h1
  have h3 : (1 - T.singularValues i ^ 2) • v = 0 := by
    rw [sub_smul, one_smul]; exact sub_eq_zero.2 h1
  have h4 := (smul_eq_zero.1 h3).resolve_right hv.2
  have := T.singularValues_nonneg i
  nlinarith

/-! ### The case `n = 2` is not `C¹` -/

lemma tangent_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {S : Set E} {L : Submodule ℝ E} {φ : OpenPartialHomeomorph E E} {x : E} (hxs : x ∈ φ.source)
    (himg : φ '' (S ∩ φ.source) = (L : Set E) ∩ φ.target) {φ' : E →L[ℝ] E}
    (hφ : HasFDerivAt φ φ' x) {γ : ℝ → E} {D : E} (h0 : γ 0 = x) (hγ : HasDerivAt γ D 0)
    (hS : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ S) : φ' D ∈ L := by
  have hd : HasDerivAt (φ ∘ γ) (φ' D) 0 := by
    subst h0; exact hφ.comp_hasDerivAt 0 hγ
  have ht := (hasDerivAt_iff_tendsto_slope_zero.1 hd).mono_left (nhdsGT_le_nhdsNE 0)
  have hcl : IsClosed (L : Set E) := L.closed_of_finiteDimensional
  refine hcl.mem_of_tendsto ht ?_
  have hmem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ φ.source → φ (γ t) ∈ L := fun t h1 h2 => by
    have : φ (γ t) ∈ (L : Set E) ∩ φ.target := by rw [← himg]; exact ⟨_, ⟨hS t h1, h2⟩, rfl⟩
    exact this.1
  have e1 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), γ t ∈ φ.source :=
    mem_nhdsWithin_of_mem_nhds (hγ.continuousAt.preimage_mem_nhds
      (φ.open_source.mem_nhds (by rwa [h0])))
  have e2 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), t ∈ Set.Icc (0 : ℝ) 1 :=
    Icc_mem_nhdsGT (by norm_num)
  filter_upwards [e1, e2] with t h1 h2
  refine L.smul_mem _ (L.sub_mem ?_ ?_)
  · simpa using hmem t h2 h1
  · simpa using hmem 0 (by simp) (by rwa [h0])

lemma norm_two {M : Matrix (Fin 2) (Fin 2) ℝ}
    (h : ∀ x y, (M 0 0 * x + M 0 1 * y) ^ 2 + (M 1 0 * x + M 1 1 * y) ^ 2 ≤ x ^ 2 + y ^ 2)
    {a b : ℝ} (hab : 0 < a ^ 2 + b ^ 2)
    (he : (M 0 0 * a + M 0 1 * b) ^ 2 + (M 1 0 * a + M 1 1 * b) ^ 2 = a ^ 2 + b ^ 2) :
    M ∈ V 2 := by
  rw [V_two, mem_sphere_zero_iff_norm, Matrix.l2_opNorm_def]
  have hsq : ∀ x : EuclideanSpace ℝ (Fin 2), ‖Matrix.toEuclideanLin M x‖ ^ 2
      = (M 0 0 * x 0 + M 0 1 * x 1) ^ 2 + (M 1 0 * x 0 + M 1 1 * x 1) ^ 2 := by
    intro x
    simp [EuclideanSpace.norm_sq_eq, Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]
  have hx : ∀ x : EuclideanSpace ℝ (Fin 2), ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    intro x; simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    change ‖Matrix.toEuclideanLin M x‖ ≤ _
    rw [one_mul]
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [hsq, hx]; exact h _ _
  · let x : EuclideanSpace ℝ (Fin 2) := !₂[a, b]
    have h1 : ‖Matrix.toEuclideanLin M x‖ = ‖x‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
      rw [hsq, hx]; simpa [x] using he
    have h2 : 0 < ‖x‖ := by
      have : 0 < ‖x‖ ^ 2 := by rw [hx]; simpa [x] using hab
      exact lt_of_le_of_ne (norm_nonneg _) fun h => by rw [← h] at this; norm_num at this
    have h3 := ContinuousLinearMap.le_opNorm
      (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)) x
    change ‖Matrix.toEuclideanLin M x‖ ≤ _ at h3
    rw [h1] at h3
    exact le_of_mul_le_mul_right (by rwa [one_mul]) h2

lemma not_C1_two : ¬ IsC1SubmanifoldAt (V 2) 3 (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rintro ⟨L, φ, hL, hxs, h1, h2, himg⟩
  have : FiniteDimensional ℝ (Matrix (Fin 2) (Fin 2) ℝ) := inferInstance
  have d1 := ((h1.contDiffAt (φ.open_source.mem_nhds hxs)).differentiableAt (by norm_num)).hasFDerivAt
  have hxt := φ.map_source hxs
  have d2 := ((h2.contDiffAt (φ.open_target.mem_nhds hxt)).differentiableAt (by norm_num)).hasFDerivAt
  set φ' := fderiv ℝ φ 1
  set g' := fderiv ℝ φ.symm (φ 1)
  have hinv : ∀ y, g' (φ' y) = y := by
    have hc := d2.comp _ d1
    have hid : HasFDerivAt (φ.symm ∘ φ) (ContinuousLinearMap.id ℝ (Matrix (Fin 2) (Fin 2) ℝ)) 1 := by
      refine (hasFDerivAt_id _).congr_of_eventuallyEq ?_
      filter_upwards [φ.open_source.mem_nhds hxs] with y hy
      exact φ.left_inv hy
    intro y
    exact congrArg (fun f => f y) (hc.unique hid)
  have lin : ∀ D : Matrix (Fin 2) (Fin 2) ℝ, (∀ t ∈ Set.Icc (0 : ℝ) 1, 1 + t • D ∈ V 2) → φ' D ∈ L := by
    intro D hD
    refine tangent_mem (γ := fun t : ℝ => 1 + t • D) hxs himg d1 (by simp) ?_ hD
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const D).const_add 1
  have m1 : φ' !![-1, 0; 0, 0] ∈ L := lin _ fun t ht => by
    refine norm_two (a := 0) (b := 1) (fun x y => ?_) (by norm_num) (by simp)
    obtain ⟨h0, h1⟩ := ht
    simp
    have : (1 + -t) ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg x]
  have m2 : φ' !![0, 0; 0, -1] ∈ L := lin _ fun t ht => by
    refine norm_two (a := 1) (b := 0) (fun x y => ?_) (by norm_num) (by simp)
    obtain ⟨h0, h1⟩ := ht
    simp
    have : (1 + -t) ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg y]
  have m3 : φ' !![-1/2, -1/2; -1/2, -1/2] ∈ L := lin _ fun t ht => by
    refine norm_two (a := 1) (b := -1) (fun x y => ?_) (by norm_num) (by simp)
    obtain ⟨h0, h1⟩ := ht
    simp
    nlinarith [mul_nonneg (mul_nonneg h0 (by linarith : (0:ℝ) ≤ 2 - t)) (sq_nonneg (x + y))]
  have m4 : φ' !![0, -1; 1, 0] ∈ L := by
    refine tangent_mem (γ := fun t : ℝ => Real.cos t • (1 : Matrix (Fin 2) (Fin 2) ℝ)
      + Real.sin t • !![0, -1; 1, 0]) hxs himg d1 (by simp) ?_ ?_
    · have h := ((Real.hasDerivAt_cos 0).smul_const (1 : Matrix (Fin 2) (Fin 2) ℝ)).add
        ((Real.hasDerivAt_sin 0).smul_const (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ))
      have e : (-Real.sin 0) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
          + Real.cos 0 • (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) = !![0, -1; 1, 0] := by
        rw [Real.sin_zero, Real.cos_zero, neg_zero, zero_smul, zero_add, one_smul]
      rw [e] at h
      exact h
    · intro t _
      have hcs := Real.sin_sq_add_cos_sq t
      have key : ∀ x y : ℝ, (Real.cos t * x + -(Real.sin t * y)) ^ 2
          + (Real.sin t * x + Real.cos t * y) ^ 2 = x ^ 2 + y ^ 2 := fun x y => by
        linear_combination (x ^ 2 + y ^ 2) * hcs
      refine norm_two (a := 1) (b := 0) (fun x y => ?_) (by norm_num) ?_
      · simpa using (key x y).le
      · simpa using key 1 0
  have all : ∀ X, φ' X ∈ L := by
    intro X
    have : X = (-(X 0 0) + (X 0 1 + X 1 0) / 2) • !![-1, 0; 0, 0]
        + (-(X 1 1) + (X 0 1 + X 1 0) / 2) • !![0, 0; 0, -1]
        + (-(X 0 1 + X 1 0)) • !![-1/2, -1/2; -1/2, -1/2]
        + ((X 1 0 - X 0 1) / 2) • !![0, -1; 1, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> ring
    rw [this]
    simp only [map_add, map_smul]
    exact L.add_mem (L.add_mem (L.add_mem (L.smul_mem _ m1) (L.smul_mem _ m2)) (L.smul_mem _ m3))
      (L.smul_mem _ m4)
  let ψ : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] L := φ'.toLinearMap.codRestrict L all
  have hψ : Function.Injective ψ := by
    intro a b hab
    have : φ' a = φ' b := congrArg Subtype.val hab
    rw [← hinv a, this, hinv]
  have := LinearMap.finrank_le_finrank_of_injective hψ
  rw [hL, Module.finrank_matrix] at this
  simp at this

lemma one_C1 (M : Matrix (Fin 1) (Fin 1) ℝ) : IsC1SubmanifoldAt (V 1) 1 M := by
  refine ⟨⊤, OpenPartialHomeomorph.refl _, ?_, by simp, contDiffOn_id, contDiffOn_id, ?_⟩
  · rw [finrank_top, Module.finrank_matrix]; simp
  · simp [V_one]

lemma one_lip (M : Matrix (Fin 1) (Fin 1) ℝ) : IsLipschitzSubmanifoldAt (V 1) 1 M := by
  refine ⟨⊤, OpenPartialHomeomorph.refl _, 1, ?_, by simp, LipschitzWith.id.lipschitzOnWith,
    LipschitzWith.id.lipschitzOnWith, ?_⟩
  · rw [finrank_top, Module.finrank_matrix]; simp
  · simp [V_one]

lemma two_lip {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M ∈ V 2) : IsLipschitzSubmanifoldAt (V 2) 3 M := by
  rw [V_two] at hM ⊢
  have h := sphere_lip (mem_sphere_zero_iff_norm.1 hM)
  have h4 : Module.finrank ℝ (Matrix (Fin 2) (Fin 2) ℝ) - 1 = 3 := by
    rw [Module.finrank_matrix]; simp
  rwa [h4] at h

lemma dim_lt {n : ℕ} (hn : 3 ≤ n) : (n + 1).choose 2 < n ^ 2 - n + 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h1 : (3 + k + 1).choose 2 * 2 = (3 + k + 1) * (3 + k) := by
    rw [Nat.choose_two_right]
    exact Nat.div_mul_cancel (by
      have := Nat.even_mul_pred_self (3 + k + 1)
      exact this.two_dvd)
  have h2 : (3 + k) ^ 2 - (3 + k) = (3 + k) * (2 + k) := by
    apply Nat.sub_eq_of_eq_add; ring
  rw [h2]
  nlinarith

lemma three_not {n : ℕ} (hn : 3 ≤ n) {M : Matrix (Fin n) (Fin n) ℝ} (hM : M ∈ V n) :
    ¬ IsLipschitzSubmanifoldAt (V n) (n ^ 2 - n + 1) M :=
  not_lip_of_dimH (dimH_V_bound fun _ h => structure_V (by omega) h) (dim_lt hn) M hM

/-- `C¹` charts are bi-Lipschitz after shrinking. -/
lemma C1_lip {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {d : ℕ} {x : E} (h : IsC1SubmanifoldAt S d x) : IsLipschitzSubmanifoldAt S d x := by
  obtain ⟨L, φ, hL, hxs, h1, h2, himg⟩ := h
  have hxt := φ.map_source hxs
  obtain ⟨K₁, s, hs, hs'⟩ := (h1.contDiffAt (φ.open_source.mem_nhds hxs)).exists_lipschitzOnWith
  obtain ⟨K₂, t, ht, ht'⟩ := (h2.contDiffAt (φ.open_target.mem_nhds hxt)).exists_lipschitzOnWith
  obtain ⟨A, hAs, hAo, hxA⟩ := mem_nhds_iff.1 (Filter.inter_mem hs
    ((φ.continuousAt hxs).preimage_mem_nhds ht))
  refine ⟨L, φ.restrOpen A hAo, max K₁ K₂, hL, ⟨hxs, hxA⟩, ?_, ?_, ?_⟩
  · exact (hs'.mono fun y hy => (hAs hy.2).1).weaken (le_max_left _ _)
  · refine (ht'.mono fun z hz => ?_).weaken (le_max_right _ _)
    have hz1 : z ∈ φ.target := hz.1
    have hz2 : φ.symm z ∈ A := hz.2
    have := (hAs hz2).2
    simpa [φ.right_inv hz1] using this
  · ext z
    constructor
    · rintro ⟨y, ⟨hy, hy1, hy2⟩, rfl⟩
      have : φ y ∈ (L : Set E) ∩ φ.target := by rw [← himg]; exact ⟨y, ⟨hy, hy1⟩, rfl⟩
      exact ⟨this.1, (φ.restrOpen A hAo).map_source ⟨hy1, hy2⟩⟩
    · rintro ⟨hz, hz1, hz2⟩
      have : z ∈ φ '' (S ∩ φ.source) := by rw [himg]; exact ⟨hz, hz1⟩
      obtain ⟨y, ⟨hy, hy1⟩, rfl⟩ := this
      have hyA : φ.symm (φ y) ∈ A := hz2
      rw [φ.left_inv hy1] at hyA
      exact ⟨y, ⟨hy, hy1, hyA⟩, rfl⟩

end OMA.P_mo_42134_c2

open OMA.S_mo_42134_c2 OMA.P_mo_42134_c2
open scoped Matrix.Norms.L2Operator

theorem OMA.solution : type_of% @OMA.S_mo_42134_c2.main := by
  intro n hn
  refine ⟨⟨fun h => ?_, ?_⟩, ⟨fun h => ?_, fun h => ?_⟩, fun h M hM => three_not h hM⟩
  · by_contra h1
    rcases Nat.lt_or_ge n 3 with h3 | h3
    · obtain rfl : n = 2 := by omega
      exact not_C1_two (h 1 (one_mem_V 2))
    · exact three_not h3 (one_mem_V n) (C1_lip (h 1 (one_mem_V n)))
  · rintro rfl M _
    exact one_C1 M
  · by_contra h3
    exact three_not (by omega) (one_mem_V n) (h 1 (one_mem_V n))
  · intro M hM
    obtain rfl | rfl : n = 1 ∨ n = 2 := by omega
    · exact one_lip M
    · exact two_lip hM
