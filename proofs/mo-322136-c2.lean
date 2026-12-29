import OMAStatements.S_mo_322136_c2

open MeasureTheory Manifold ContDiff Quaternion Metric

namespace OMA.P_mo_322136_c2

abbrev S3 : Type := sphere (0 : ℍ[ℝ]) 1

instance factFinrank : Fact (Module.finrank ℝ ℍ[ℝ] = 3 + 1) := ⟨Quaternion.finrank_eq_four⟩

instance connS3 : ConnectedSpace S3 := by
  apply Subtype.connectedSpace
  apply isConnected_sphere _ _ zero_le_one
  rw [← Module.finrank_eq_rank, Quaternion.finrank_eq_four]
  norm_num

lemma contDiff_star : ContDiff ℝ ω (fun q : ℍ[ℝ] => star q) := by
  let L : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] :=
    { toFun := fun q => star q
      map_add' := fun a b => star_add a b
      map_smul' := fun r a => by ext <;> simp }
  exact (LinearMap.toContinuousLinearMap L).contDiff

lemma coe_inv_S3 (x : S3) : ((x⁻¹ : S3) : ℍ[ℝ]) = star (x : ℍ[ℝ]) := by
  have h : ‖(x : ℍ[ℝ])‖ = 1 := by simp
  have h2 : Quaternion.normSq (x : ℍ[ℝ]) = 1 := by
    rw [Quaternion.normSq_eq_norm_mul_self, h]; norm_num
  change ((x : ℍ[ℝ]))⁻¹ = _
  apply inv_eq_of_mul_eq_one_right
  rw [Quaternion.self_mul_star, h2]; rfl

instance lieS3 : LieGroup (𝓡 3) ω S3 where
  contMDiff_mul := by
    apply ContMDiff.codRestrict_sphere (n := 3)
    let c : S3 → ℍ[ℝ] := (↑)
    have h₂ : ContMDiff (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])) 𝓘(ℝ, ℍ[ℝ]) ω
        fun z : ℍ[ℝ] × ℍ[ℝ] => z.fst * z.snd := by
      rw [contMDiff_iff]
      exact ⟨continuous_mul, fun x y => contDiff_mul.contDiffOn⟩
    suffices h₁ : ContMDiff ((𝓡 3).prod (𝓡 3)) (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])) ω (Prod.map c c) from
      h₂.comp h₁
    apply ContMDiff.prodMap <;> exact contMDiff_coe_sphere (n := 3)
  contMDiff_inv := by
    apply ContMDiff.codRestrict_sphere (n := 3)
    exact (contDiff_star.contMDiff.comp (contMDiff_coe_sphere (n := 3))).congr coe_inv_S3

/-- The standard representation of the unit quaternions. -/
noncomputable def q2 : ℍ[ℝ] →* Matrix (Fin 2) (Fin 2) ℂ where
  toFun q := !![⟨q.re, q.imI⟩, ⟨q.imJ, q.imK⟩; ⟨-q.imJ, q.imK⟩, ⟨q.re, -q.imI⟩]
  map_one' := by
    ext i j <;> fin_cases i <;> fin_cases j <;> simp [Complex.ext_iff]
  map_mul' a b := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff] <;> constructor <;> ring

lemma q2_cont : Continuous q2 := by
  have h : ∀ f g : ℍ[ℝ] → ℝ, Continuous f → Continuous g →
      Continuous (fun q => (⟨f q, g q⟩ : ℂ)) := fun f g hf hg =>
    Complex.equivRealProdCLM.symm.continuous.comp (hf.prodMk hg)
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j
  · exact h _ _ Quaternion.continuous_re Quaternion.continuous_imI
  · exact h _ _ Quaternion.continuous_imJ Quaternion.continuous_imK
  · exact h _ _ Quaternion.continuous_imJ.neg Quaternion.continuous_imK
  · exact h _ _ Quaternion.continuous_re Quaternion.continuous_imI.neg

lemma q2_inj : Function.Injective q2 := by
  intro a b h
  have h0 := congrFun (congrFun h 0) 0
  have h1 := congrFun (congrFun h 0) 1
  simp [q2] at h0 h1
  ext <;> tauto

lemma q2_trace (a : ℍ[ℝ]) : (q2 a).trace = ((2 * a.re : ℝ) : ℂ) := by
  simp [q2, Matrix.trace_fin_two, Complex.ext_iff]; ring

/-- The representation `(g, h) ↦ diag (g, g, h)`. -/
noncomputable def rep : S3 × S3 →* Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ where
  toFun p := Matrix.blockDiagonal ![q2 p.1, q2 p.1, q2 p.2]
  map_one' := by
    rw [← Matrix.blockDiagonal_one]
    congr 1
    funext i
    fin_cases i <;> simp
  map_mul' a b := by
    rw [← Matrix.blockDiagonal_mul]
    congr 1
    funext i
    fin_cases i <;> simp

lemma rep_cont : Continuous rep := by
  apply Continuous.matrix_blockDiagonal
  apply continuous_pi
  intro i
  fin_cases i
  · exact q2_cont.comp (continuous_subtype_val.comp continuous_fst)
  · exact q2_cont.comp (continuous_subtype_val.comp continuous_fst)
  · exact q2_cont.comp (continuous_subtype_val.comp continuous_snd)

lemma rep_inj : Function.Injective rep := by
  intro a b h
  have h := Matrix.blockDiagonal_injective h
  have h0 := q2_inj (congrFun h 0)
  have h2 := q2_inj (congrFun h 2)
  exact Prod.ext (Subtype.ext h0) (Subtype.ext h2)

lemma rep_trace (p : S3 × S3) :
    (rep p).trace = ((4 * (p.1 : ℍ[ℝ]).re + 2 * (p.2 : ℍ[ℝ]).re : ℝ) : ℂ) := by
  change (Matrix.blockDiagonal _).trace = _
  rw [Matrix.trace_blockDiagonal, Fin.sum_univ_three]
  change (q2 p.1).trace + (q2 p.1).trace + (q2 p.2).trace = _
  simp only [q2_trace]
  push_cast; ring

/-- The exchange of the two factors. -/
noncomputable def sw : S3 × S3 →* S3 × S3 := (MulEquiv.prodComm (M := S3) (N := S3)).toMonoidHom

def qI : ℍ[ℝ] := ⟨0, 1, 0, 0⟩

def qJ : ℍ[ℝ] := ⟨0, 0, 1, 0⟩

lemma norm_one_of (q : ℍ[ℝ]) (h : q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 = 1) :
    q ∈ sphere (0 : ℍ[ℝ]) 1 := by
  rw [mem_sphere_zero_iff_norm]
  have : ‖q‖ * ‖q‖ = 1 := by
    rw [← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def', h]
  nlinarith [norm_nonneg q]

def uI : S3 := ⟨qI, norm_one_of _ (by norm_num [qI])⟩

def uJ : S3 := ⟨qJ, norm_one_of _ (by norm_num [qJ])⟩

lemma central (x : S3) (hI : uI * x = x * uI) (hJ : uJ * x = x * uJ) : x = 1 ∨ x = -1 := by
  have h1 : ‖(x : ℍ[ℝ])‖ = 1 := by simp
  have h2 : Quaternion.normSq (x : ℍ[ℝ]) = 1 := by
    rw [Quaternion.normSq_eq_norm_mul_self, h1]; norm_num
  rw [Quaternion.normSq_def'] at h2
  have hI : qI * (x : ℍ[ℝ]) = x * qI := congrArg Subtype.val hI
  have hJ : qJ * (x : ℍ[ℝ]) = x * qJ := congrArg Subtype.val hJ
  have a1 := congrArg (fun q : ℍ[ℝ] => q.imJ) hI
  have a2 := congrArg (fun q : ℍ[ℝ] => q.imK) hI
  have a3 := congrArg (fun q : ℍ[ℝ] => q.imK) hJ
  simp only [Quaternion.imJ_mul, Quaternion.imK_mul] at a1 a2 a3
  norm_num [qI, qJ] at a1 a2 a3
  have b1 : (x : ℍ[ℝ]).imI = 0 := by linarith
  have b2 : (x : ℍ[ℝ]).imJ = 0 := by linarith
  have b3 : (x : ℍ[ℝ]).imK = 0 := by linarith
  rw [b1, b2, b3] at h2
  have h3 : ((x : ℍ[ℝ]).re - 1) * ((x : ℍ[ℝ]).re + 1) = 0 := by linarith
  rcases mul_eq_zero.1 h3 with h | h
  · left; apply Subtype.ext
    change (x : ℍ[ℝ]) = 1
    ext <;> simp [b1, b2, b3]; linarith
  · right; apply Subtype.ext
    change (x : ℍ[ℝ]) = -1
    ext <;> simp [b1, b2, b3]; linarith

lemma finite_center : Finite (Subgroup.center (S3 × S3)) := by
  have hs : ((({1, -1} : Set S3)) ×ˢ ({1, -1} : Set S3)).Finite :=
    (Set.toFinite _).prod (Set.toFinite _)
  refine (hs.subset ?_).to_subtype
  rintro ⟨a, b⟩ h
  have h := Subgroup.mem_center_iff.1 h
  have hI := h (uI, uI)
  have hJ := h (uJ, uJ)
  exact ⟨central a (congrArg Prod.fst hI) (congrArg Prod.fst hJ),
    central b (congrArg Prod.snd hI) (congrArg Prod.snd hJ)⟩

lemma push [MeasurableSpace S3] [BorelSpace S3] (μ : Measure S3) [IsProbabilityMeasure μ] :
    Measure.map (fun g => (rep g).trace) (μ.prod μ) =
      Measure.map (fun g => ((rep.comp sw) g).trace) (μ.prod μ) := by
  have hm : Measurable (fun g => (rep g).trace) := (rep_cont.matrix_trace).measurable
  conv_lhs => rw [← Measure.prod_swap (μ := μ) (ν := μ)]
  rw [Measure.map_map hm measurable_swap]
  rfl

end OMA.P_mo_322136_c2

open OMA.P_mo_322136_c2 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_322136_c2.main) := by
  intro H
  let _ : MeasurableSpace S3 := borel S3
  have : BorelSpace S3 := ⟨rfl⟩
  let μ : Measure S3 := Measure.haarMeasure ⊤
  have : IsProbabilityMeasure μ := ⟨by
    have := Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts S3))
    simpa using this⟩
  have : LieGroup ((𝓡 3).prod (𝓡 3)) ∞ (S3 × S3) := LieGroup.of_le (n := ω) le_top
  have hc : Continuous (rep.comp sw) := rep_cont.comp continuous_swap
  have hi : Function.Injective (rep.comp sw) := rep_inj.comp Prod.swap_injective
  have h := H _ _ ((𝓡 3).prod (𝓡 3)) (S3 × S3) (μ.prod μ) finite_center _ _ rep (rep.comp sw)
    rep_cont hc rep_inj hi (push μ) (1, -1)
  have e : (rep.comp sw) ((1, -1) : S3 × S3) = rep (-1, 1) := rfl
  rw [e, rep_trace, rep_trace] at h
  have h := Complex.ofReal_injective h
  have e1 : ((1 : S3) : ℍ[ℝ]).re = 1 := rfl
  have e2 : ((-1 : S3) : ℍ[ℝ]).re = -1 := rfl
  simp only [e1, e2] at h
  norm_num at h
