import OMAStatements.S_mo_445970_c2

namespace OMA.P_mo_445970_c2

open Matrix

lemma polar {n d : ℕ} (A B : Fin n → Matrix (Fin d) (Fin d) ℂ)
    (h : ∀ x : Fin n → ℂ, (∑ i, x i • A i) * (∑ i, x i • A i)ᴴ =
      (∑ i, x i • B i) * (∑ i, x i • B i)ᴴ) (i j : Fin n) :
    A i * (A j)ᴴ = B i * (B j)ᴴ := by
  have s1 : ∀ (C : Fin n → Matrix (Fin d) (Fin d) ℂ) (k : Fin n),
      ∑ l, (Pi.single k (1 : ℂ) : Fin n → ℂ) l • C l = C k := by
    intro C k
    simp [Pi.single_apply, ite_smul]
  have s2 : ∀ (C : Fin n → Matrix (Fin d) (Fin d) ℂ) (c : ℂ),
      ∑ l, ((Pi.single i (1 : ℂ) : Fin n → ℂ) + c • (Pi.single j (1 : ℂ) : Fin n → ℂ)) l • C l
        = C i + c • C j := by
    intro C c
    simp only [Pi.add_apply, Pi.smul_apply, add_smul, Finset.sum_add_distrib, smul_assoc,
      ← Finset.smul_sum, s1]
  have hi := h (Pi.single i 1)
  have hj := h (Pi.single j 1)
  have h1 := h (Pi.single i 1 + (1 : ℂ) • Pi.single j 1)
  have h2 := h (Pi.single i 1 + Complex.I • Pi.single j 1)
  rw [s1, s1] at hi hj
  rw [s2, s2] at h1 h2
  ext a b
  have e1 := congrFun (congrFun h1 a) b
  have e2 := congrFun (congrFun h2 a) b
  have e3 := congrFun (congrFun hi a) b
  have e4 := congrFun (congrFun hj a) b
  simp only [conjTranspose_add, conjTranspose_smul, add_mul, mul_add, smul_mul_assoc,
    mul_smul_comm, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.star_def,
    Complex.conj_I, map_one, one_mul] at e1 e2
  linear_combination (1 / 2 : ℂ) * e1 + (Complex.I / 2) * e2
    - (1 / 2 + Complex.I / 2) * e3 - (1 / 2 + Complex.I / 2) * e4
    + (1 / 2 : ℂ) * ((A i * (A j)ᴴ) a b - (B i * (B j)ᴴ) a b
      - (A j * (A i)ᴴ) a b + (B j * (B i)ᴴ) a b
      + Complex.I * ((A j * (A j)ᴴ) a b - (B j * (B j)ᴴ) a b)) * Complex.I_sq

lemma gram {m d : Type} [Fintype m] [Fintype d] [DecidableEq m] [DecidableEq d]
    (M N : Matrix m d ℂ) (h : M * Mᴴ = N * Nᴴ) :
    ∃ U ∈ Matrix.unitaryGroup d ℂ, M = N * U := by
  let S := Matrix.toEuclideanLin (𝕜 := ℂ) Mᴴ
  let T := Matrix.toEuclideanLin (𝕜 := ℂ) Nᴴ
  have key : ∀ (K : Matrix m d ℂ) (y : EuclideanSpace ℂ m),
      inner ℂ (Matrix.toEuclideanLin (𝕜 := ℂ) Kᴴ y) (Matrix.toEuclideanLin (𝕜 := ℂ) Kᴴ y)
        = inner ℂ y (Matrix.toEuclideanLin (𝕜 := ℂ) (K * Kᴴ) y) := by
    intro K y
    rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      conjTranspose_conjTranspose]
    congr 1
    ext i
    simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  have hn : ∀ y, ‖S y‖ = ‖T y‖ := by
    intro y
    have : (inner ℂ (S y) (S y) : ℂ) = inner ℂ (T y) (T y) := by
      rw [key M y, key N y, h]
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at this
    have h2 : ‖S y‖ ^ 2 = ‖T y‖ ^ 2 := by exact_mod_cast this
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2
  have hker : LinearMap.ker T ≤ LinearMap.ker S := by
    intro y hy
    rw [LinearMap.mem_ker] at hy ⊢
    rw [← norm_eq_zero, hn, hy, norm_zero]
  let L0 : LinearMap.range T →ₗ[ℂ] EuclideanSpace ℂ d :=
    ((LinearMap.ker T).liftQ S hker) ∘ₗ T.quotKerEquivRange.symm.toLinearMap
  have hL0 : ∀ y, L0 ⟨T y, LinearMap.mem_range_self T y⟩ = S y := by
    intro y
    have : T.quotKerEquivRange.symm ⟨T y, LinearMap.mem_range_self T y⟩
        = (LinearMap.ker T).mkQ y := by
      rw [LinearEquiv.symm_apply_eq]
      rfl
    change (LinearMap.ker T).liftQ S hker (T.quotKerEquivRange.symm _) = _
    rw [this]
    rfl
  let L : LinearMap.range T →ₗᵢ[ℂ] EuclideanSpace ℂ d :=
    { L0 with
      norm_map' := by
        rintro ⟨_, y, rfl⟩
        exact (congrArg norm (hL0 y)).trans (hn y) }
  let W := L.extend
  have hW : ∀ y, W (T y) = S y := by
    intro y
    have := L.extend_apply ⟨T y, LinearMap.mem_range_self T y⟩
    exact this.trans (hL0 y)
  let Q : Matrix d d ℂ := (Matrix.toEuclideanLin (𝕜 := ℂ)).symm W.toLinearMap
  have hQ : Matrix.toEuclideanLin (𝕜 := ℂ) Q = W.toLinearMap := LinearEquiv.apply_symm_apply _ _
  have hQN : Q * Nᴴ = Mᴴ := by
    apply (Matrix.toEuclideanLin (𝕜 := ℂ)).injective
    ext y i
    have h1 := hW y
    have h2 : W (T y) = Matrix.toEuclideanLin (𝕜 := ℂ) Q (T y) := by rw [hQ]; rfl
    rw [h2] at h1
    have h3 := congrArg (fun v => v i) h1
    simpa [S, T, Matrix.toLpLin_apply, Matrix.mulVec_mulVec] using h3
  have hQQ : Qᴴ * Q = 1 := by
    apply (Matrix.toEuclideanLin (𝕜 := ℂ)).injective
    apply LinearMap.ext
    intro y
    apply ext_inner_left ℂ
    intro z
    have h1 : (inner ℂ (W z) (W y) : ℂ) = inner ℂ z y := W.inner_map_map z y
    have h2 : ∀ v, W v = Matrix.toEuclideanLin (𝕜 := ℂ) Q v := by intro v; rw [hQ]; rfl
    rw [h2, h2, ← LinearMap.adjoint_inner_right,
      ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint] at h1
    have h3 : Matrix.toEuclideanLin (𝕜 := ℂ) (Qᴴ * Q) y
        = Matrix.toEuclideanLin (𝕜 := ℂ) Qᴴ (Matrix.toEuclideanLin (𝕜 := ℂ) Q y) := by
      ext i
      simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
    have h4 : Matrix.toEuclideanLin (𝕜 := ℂ) (1 : Matrix d d ℂ) y = y := by
      ext i
      simp [Matrix.toLpLin_apply]
    rw [h3, h4]
    exact h1
  refine ⟨Qᴴ, ?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_conjTranspose]
    exact hQQ
  · have := congrArg conjTranspose hQN
    simpa using this.symm

end OMA.P_mo_445970_c2

open Matrix OMA.P_mo_445970_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_445970_c2.main := by
  intro n d A B h
  have hp := polar A B h
  let M : (Fin n → Matrix (Fin d) (Fin d) ℂ) → Matrix (Fin n × Fin d) (Fin d) ℂ :=
    fun C => Matrix.of fun p l => C p.1 p.2 l
  obtain ⟨U, hU, hM⟩ := gram (M A) (M B) (by
    ext p q
    have := congrFun (congrFun (hp p.1 q.1) p.2) q.2
    simpa [M, Matrix.mul_apply] using this)
  refine ⟨U, hU, fun i => ?_⟩
  ext k l
  have := congrFun (congrFun hM (i, k)) l
  simpa [M, Matrix.mul_apply] using this
