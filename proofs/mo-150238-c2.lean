import OMAStatements.S_mo_150238_c2

namespace OMA.P_mo_150238_c2

open Matrix Filter Topology OMA.S_mo_150238_c2

variable {𝕜 : Type} [RCLike 𝕜] {n k : ℕ}

lemma exists_basis (B : Matrix (Fin n) (Fin n) 𝕜)
    (h : Module.finrank 𝕜 (LinearMap.ker B.mulVecLin) = k) :
    ∃ V : Matrix (Fin n) (Fin k) 𝕜, IsKernelBasis B V := by
  let b := Module.finBasisOfFinrankEq 𝕜 (LinearMap.ker B.mulVecLin) h
  refine ⟨Matrix.of fun i j => (b j : Fin n → 𝕜) i, ?_, ?_⟩
  · exact b.linearIndependent.map' (LinearMap.ker B.mulVecLin).subtype (Submodule.ker_subtype _)
  · have h1 : Set.range (Matrix.of fun i j => (b j : Fin n → 𝕜) i).col
        = (LinearMap.ker B.mulVecLin).subtype '' Set.range b := by
      rw [← Set.range_comp]; rfl
    rw [h1, Submodule.span_image, b.span_eq, Submodule.map_top, Submodule.range_subtype]

lemma exists_bases (B : Matrix (Fin n) (Fin n) 𝕜) :
    ∃ (k : ℕ) (U V : Matrix (Fin n) (Fin k) 𝕜), IsKernelBasis Bᵀ U ∧ IsKernelBasis B V := by
  have h1 := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
  have h2 := LinearMap.finrank_range_add_finrank_ker Bᵀ.mulVecLin
  have h3 : Module.finrank 𝕜 (LinearMap.range Bᵀ.mulVecLin)
      = Module.finrank 𝕜 (LinearMap.range B.mulVecLin) := Matrix.rank_transpose B
  obtain ⟨V, hV⟩ := exists_basis B rfl
  obtain ⟨U, hU⟩ := exists_basis (k := Module.finrank 𝕜 (LinearMap.ker B.mulVecLin)) Bᵀ (by omega)
  exact ⟨_, U, V, hU, hV⟩

lemma mul_basis {B : Matrix (Fin n) (Fin n) 𝕜} {V : Matrix (Fin n) (Fin k) 𝕜}
    (h : IsKernelBasis B V) : B * V = 0 := by
  ext i j
  have : V.col j ∈ LinearMap.ker B.mulVecLin := h.2 ▸ Submodule.subset_span ⟨j, rfl⟩
  exact congrFun (LinearMap.mem_ker.1 this) i

/-- A vector killed by the left kernel lies in the range. -/
lemma mem_range {B : Matrix (Fin n) (Fin n) 𝕜} {U : Matrix (Fin n) (Fin k) 𝕜}
    (h : IsKernelBasis Bᵀ U) (y : Fin n → 𝕜) (hy : Uᵀ *ᵥ y = 0) : ∃ w, B *ᵥ w = y := by
  by_contra hne
  have hy' : y ∉ LinearMap.range B.mulVecLin := fun ⟨w, hw⟩ => hne ⟨w, hw⟩
  obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_notMem hy'
  obtain ⟨u, rfl⟩ := (dotProductEquiv 𝕜 (Fin n)).surjective f
  have hu : u ∈ LinearMap.ker Bᵀ.mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_transpose]
    refine dotProduct_eq_zero _ fun w => ?_
    rw [← Matrix.dotProduct_mulVec]
    exact hle ⟨w, rfl⟩
  rw [← h.2] at hu
  apply hf
  change u ⬝ᵥ y = 0
  clear hf hle
  induction hu using Submodule.span_induction with
  | mem x hx => obtain ⟨j, rfl⟩ := hx; exact congrFun hy j
  | zero => simp
  | add a b _ _ ha hb => rw [add_dotProduct, ha, hb, add_zero]
  | smul c a _ ha => rw [smul_dotProduct, ha, smul_zero]

lemma tendsto_inv_cast : Tendsto (fun x : ℝ => ((x : 𝕜))⁻¹) atTop (𝓝 0) := by
  have := (RCLike.continuous_ofReal (K := 𝕜)).continuousAt.tendsto.comp tendsto_inv_atTop_zero
  simpa [Function.comp_def] using this

lemma shift (C : Matrix (Fin n) (Fin n) 𝕜) :
    ∃ N : ℝ → Matrix (Fin n) (Fin n) 𝕜, Tendsto N atTop (𝓝 0) ∧
      ∀ᶠ x : ℝ in atTop, (C + (x : 𝕜) • (1 : Matrix (Fin n) (Fin n) 𝕜)) * N x = 1 := by
  let G : ℝ → Matrix (Fin n) (Fin n) 𝕜 := fun x => 1 + ((x : 𝕜))⁻¹ • C
  have hG : Tendsto G atTop (𝓝 1) := by
    have := (tendsto_const_nhds (x := (1 : Matrix (Fin n) (Fin n) 𝕜))).add
      ((tendsto_inv_cast (𝕜 := 𝕜)).smul_const C)
    simpa using this
  have hd : Tendsto (fun x => (G x).det) atTop (𝓝 1) := by
    have := ((continuous_id.matrix_det).tendsto (1 : Matrix (Fin n) (Fin n) 𝕜)).comp hG
    simpa [Function.comp_def] using this
  have ha : Tendsto (fun x => (G x).adjugate) atTop (𝓝 1) := by
    have := ((continuous_id.matrix_adjugate).tendsto (1 : Matrix (Fin n) (Fin n) 𝕜)).comp hG
    simpa [Function.comp_def] using this
  refine ⟨fun x => ((x : 𝕜))⁻¹ • ((G x).det⁻¹ • (G x).adjugate), ?_, ?_⟩
  · have := (tendsto_inv_cast (𝕜 := 𝕜)).smul ((hd.inv₀ one_ne_zero).smul ha)
    simpa using this
  · filter_upwards [hd.eventually_ne one_ne_zero, eventually_gt_atTop 0] with x hx h0
    have hx0 : (x : 𝕜) ≠ 0 := by exact_mod_cast h0.ne'
    have h1 : C + (x : 𝕜) • (1 : Matrix (Fin n) (Fin n) 𝕜) = (x : 𝕜) • G x := by
      simp only [G, smul_add, smul_smul, mul_inv_cancel₀ hx0, one_smul]; abel
    rw [h1, smul_mul_smul_comm, mul_inv_cancel₀ hx0, one_smul, mul_smul_comm, mul_adjugate,
      smul_smul, inv_mul_cancel₀ hx, one_smul]

lemma suff {A B : Matrix (Fin n) (Fin n) 𝕜} {U V : Matrix (Fin n) (Fin k) 𝕜}
    (hU : IsKernelBasis Bᵀ U) (hV : IsKernelBasis B V) (hS : IsUnit (Uᵀ * A * V)) :
    HasInverseLimit A B (V * (Uᵀ * A * V)⁻¹ * Uᵀ) := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).1 hS
  set T := (Uᵀ * A * V)⁻¹ with hT
  have hST : Uᵀ * A * V * T = 1 := Matrix.mul_nonsing_inv _ hdet
  set L := V * T * Uᵀ with hL
  have hBL : B * L = 0 := by rw [hL, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_basis hV]; simp
  have hUP : Uᵀ * (1 - A * L) = 0 := by
    have : Uᵀ * (A * L) = Uᵀ * A * V * T * Uᵀ := by simp only [hL, Matrix.mul_assoc]
    rw [Matrix.mul_sub, this, hST]; simp
  have hW : ∃ W : Matrix (Fin n) (Fin n) 𝕜, B * W = 1 - A * L := by
    have : ∀ j, ∃ w, B *ᵥ w = (1 - A * L).col j := fun j =>
      mem_range hU _ (by ext i; exact congrFun (congrFun hUP i) j)
    choose w hw using this
    exact ⟨Matrix.of fun i j => w j i, by ext i j; exact congrFun (hw j) i⟩
  obtain ⟨W, hW⟩ := hW
  obtain ⟨N, hN, hN1⟩ := shift (A * W)
  have key : ∀ᶠ x : ℝ in atTop, (A + (x : 𝕜) • B) * (L + (1 - L * A) * W * N x) = 1 := by
    filter_upwards [hN1] with x hx
    have e1 : (A + (x : 𝕜) • B) * L = A * L := by
      rw [Matrix.add_mul, Matrix.smul_mul, hBL]; simp
    have e2 : (A + (x : 𝕜) • B) * ((1 - L * A) * W)
        = B * W * (A * W + (x : 𝕜) • (1 : Matrix (Fin n) (Fin n) 𝕜)) := by
      have e3 : B * ((1 - L * A) * W) = B * W := by
        rw [← Matrix.mul_assoc, Matrix.mul_sub, ← Matrix.mul_assoc B L, hBL]; simp
      rw [Matrix.add_mul, Matrix.smul_mul, e3, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, hW]
      congr 1
      noncomm_ring
    rw [Matrix.mul_add, e1, ← Matrix.mul_assoc _ ((1 - L * A) * W) (N x), e2, Matrix.mul_assoc, hx, hW]; simp
  refine ⟨key.mono fun x hx => ?_, ?_⟩
  · exact (Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_det_of_right_inverse hx)
  · have h1 : Tendsto (fun x => L + (1 - L * A) * W * N x) atTop (𝓝 L) := by
      have := (tendsto_const_nhds (x := L)).add
        ((tendsto_const_nhds (x := (1 - L * A) * W)).mul hN)
      simpa using this
    exact h1.congr' (key.mono fun x hx => (Matrix.inv_eq_right_inv hx).symm)

lemma nec {A B L : Matrix (Fin n) (Fin n) 𝕜} {U V : Matrix (Fin n) (Fin k) 𝕜}
    (hU : IsKernelBasis Bᵀ U) (hV : IsKernelBasis B V) (h : HasInverseLimit A B L) :
    IsUnit (Uᵀ * A * V) := by
  obtain ⟨hu, hl⟩ := h
  have hinv : ∀ᶠ x : ℝ in atTop, (A + (x : 𝕜) • B)⁻¹ * (A + (x : 𝕜) • B) = 1 :=
    hu.mono fun x hx => Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hx)
  have hLB : L * B = 0 := by
    have t1 : Tendsto (fun x : ℝ => ((x : 𝕜))⁻¹ • (1 - (A + (x : 𝕜) • B)⁻¹ * A)) atTop (𝓝 0) := by
      have := (tendsto_inv_cast (𝕜 := 𝕜)).smul
        ((tendsto_const_nhds (x := (1 : Matrix (Fin n) (Fin n) 𝕜))).sub (hl.mul_const A))
      simpa using this
    refine tendsto_nhds_unique (hl.mul_const B) (t1.congr' ?_)
    filter_upwards [hinv, eventually_gt_atTop 0] with x hx h0
    have hx0 : (x : 𝕜) ≠ 0 := by exact_mod_cast h0.ne'
    rw [Matrix.mul_add, Matrix.mul_smul] at hx
    rw [← hx, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hx0, one_smul]
  have hLAV : L * (A * V) = V := by
    have hl' : Tendsto (fun x : ℝ => (A + (x : 𝕜) • B)⁻¹ * (A * V)) atTop (𝓝 (L * (A * V))) :=
      ((continuous_id.matrix_mul continuous_const).tendsto L).comp hl
    refine tendsto_nhds_unique hl' (tendsto_const_nhds.congr' ?_)
    filter_upwards [hinv] with x hx
    have : (A + (x : 𝕜) • B) * V = A * V := by
      rw [Matrix.add_mul, Matrix.smul_mul, mul_basis hV]; simp
    rw [← this, ← Matrix.mul_assoc, hx, Matrix.one_mul]
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hd
  obtain ⟨c, hc, hc0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hd
  obtain ⟨w, hw⟩ := mem_range hU ((A * V) *ᵥ c)
    (by rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc]; exact hc0)
  have hVc : V *ᵥ c = 0 := by
    rw [← hLAV, ← Matrix.mulVec_mulVec, ← hw, Matrix.mulVec_mulVec, hLB, Matrix.zero_mulVec]
  exact hc (Matrix.mulVec_injective_iff.2 hV.1 (by rw [hVc, Matrix.mulVec_zero]))

end OMA.P_mo_150238_c2

open OMA.P_mo_150238_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_150238_c2.main := by
  intro 𝕜 _ n A B
  exact ⟨exists_bases B, fun k U V hU hV =>
    ⟨⟨fun ⟨L, hL⟩ => nec hU hV hL, fun h => ⟨_, suff hU hV h⟩⟩, suff hU hV⟩⟩
