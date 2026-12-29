import OMAStatements.S_mo_314038_c2

open OMA.S_mo_314038_c2

namespace OMA.P_mo_314038_c2

/-- `SU(2)`. -/
abbrev S := Matrix.specialUnitaryGroup (Fin 2) ℂ

/-- The matrix with first column `(x₀ + i x₁, x₂ + i x₃)`. -/
noncomputable def mat (x : EuclideanSpace ℝ (Fin 4)) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(⟨x 0, x 1⟩ : ℂ), ⟨-x 2, x 3⟩; ⟨x 2, x 3⟩, ⟨x 0, -x 1⟩]

lemma sphere_iff (x : EuclideanSpace ℝ (Fin 4)) :
    x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↔
      x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 = 1 := by
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one]
  simp [Fin.sum_univ_four]

lemma mat_mem (x : EuclideanSpace ℝ (Fin 4)) (h : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 = 1) :
    mat x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [mat, Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff, Matrix.star_apply] <;>
      constructor <;> nlinarith [h]
  · rw [Matrix.det_fin_two]
    simp [mat, Complex.ext_iff]
    constructor <;> nlinarith [h]

lemma S_form (A : S) : A.1 1 1 = star (A.1 0 0) ∧ A.1 0 1 = - star (A.1 1 0) := by
  have h := A.2
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff] at h
  have h2 : star A.1 = Matrix.adjugate A.1 := by
    calc star A.1 = (Matrix.adjugate A.1 * A.1) * star A.1 := by
          rw [Matrix.adjugate_mul, h.2]; simp
      _ = _ := by rw [mul_assoc, h.1, mul_one]
  rw [Matrix.adjugate_fin_two] at h2
  have h3 := congrFun (congrFun h2 0) 0
  have h4 := congrFun (congrFun h2 0) 1
  simp [Matrix.star_apply] at h3 h4
  constructor
  · simpa using h3.symm
  · simp [h4]

lemma continuous_mat : Continuous mat := by
  unfold mat
  refine continuous_matrix fun i j => ?_
  have h : ∀ i j : Fin 4, Continuous fun x : EuclideanSpace ℝ (Fin 4) => (⟨x i, x j⟩ : ℂ) := by
    intro i j
    have : (fun x : EuclideanSpace ℝ (Fin 4) => (⟨x i, x j⟩ : ℂ)) =
        fun x => (x i : ℂ) + (x j : ℂ) * Complex.I := by
      ext x; exact (Complex.mk_eq_add_mul_I _ _)
    rw [this]; fun_prop
  have h1 : Continuous fun x : EuclideanSpace ℝ (Fin 4) => (⟨-x 2, x 3⟩ : ℂ) := by
    have : (fun x : EuclideanSpace ℝ (Fin 4) => (⟨-x 2, x 3⟩ : ℂ)) =
        fun x => (-x 2 : ℂ) + (x 3 : ℂ) * Complex.I := by
      ext x; simp [Complex.ext_iff]
    rw [this]; fun_prop
  have h2 : Continuous fun x : EuclideanSpace ℝ (Fin 4) => (⟨x 0, -x 1⟩ : ℂ) := by
    have : (fun x : EuclideanSpace ℝ (Fin 4) => (⟨x 0, -x 1⟩ : ℂ)) =
        fun x => (x 0 : ℂ) - (x 1 : ℂ) * Complex.I := by
      ext x; simp [Complex.ext_iff]
    rw [this]; fun_prop
  fin_cases i <;> fin_cases j
  · exact h 0 1
  · exact h1
  · exact h 2 3
  · exact h2

/-- The parametrization of `SU(2)` by the 3-sphere. -/
noncomputable def par (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : S :=
  ⟨mat x.1, mat_mem x.1 ((sphere_iff _).1 x.2)⟩

lemma continuous_par : Continuous par :=
  (continuous_mat.comp continuous_subtype_val).subtype_mk _

lemma par_surj : Function.Surjective par := by
  intro A
  obtain ⟨h1, h2⟩ := S_form A
  have hd := (Matrix.mem_specialUnitaryGroup_iff.1 A.2).2
  rw [Matrix.det_fin_two, h1, h2] at hd
  have hd' := congrArg Complex.re hd
  simp at hd'
  refine ⟨⟨!₂[(A.1 0 0).re, (A.1 0 0).im, (A.1 1 0).re, (A.1 1 0).im], ?_⟩, ?_⟩
  · rw [sphere_iff]; simp; nlinarith [hd']
  · apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [par, mat, h1, h2, Complex.ext_iff]

instance : CompactSpace S := par_surj.compactSpace continuous_par

instance : ConnectedSpace S := by
  have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
    apply Subtype.connectedSpace
    apply isConnected_sphere _ _ zero_le_one
    rw [← Module.finrank_eq_rank]
    simp
  exact par_surj.connectedSpace continuous_par

instance : IsTopologicalGroup S where
  continuous_inv := by
    have : (fun A : S => A⁻¹) = fun A => (⟨star A.1, (star A).2⟩ : S) := rfl
    rw [this]
    exact (continuous_subtype_val.star).subtype_mk _

open scoped Kronecker

abbrev P := S × S × S

/-- Reindexing `2 × 2 × 2 = 8`. -/
def e8 : Fin 2 × Fin 2 × Fin 2 ≃ Fin 8 :=
  ((Equiv.refl _).prodCongr finProdFinEquiv).trans finProdFinEquiv

/-- The tensor product representation, as matrices. -/
noncomputable def rho0 : P →* Matrix (Fin 8) (Fin 8) ℂ where
  toFun p := Matrix.reindexAlgEquiv ℂ ℂ e8 (p.1.1 ⊗ₖ (p.2.1.1 ⊗ₖ p.2.2.1))
  map_one' := by simp
  map_mul' p q := by
    rw [← map_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]; rfl

lemma continuous_rho0 : Continuous rho0 := by
  refine continuous_matrix fun i j => ?_
  simp only [rho0, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.coe_reindexAlgEquiv,
    Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
  have h : ∀ i j : Fin 2, Continuous fun A : S => A.1 i j := fun i j =>
    (continuous_id.matrix_elem i j).comp continuous_subtype_val
  exact ((h _ _).comp continuous_fst).mul
    (((h _ _).comp (continuous_fst.comp continuous_snd)).mul
      ((h _ _).comp (continuous_snd.comp continuous_snd)))

noncomputable def rho : P →* GL (Fin 8) ℂ := rho0.toHomUnits

lemma rho_val (p : P) : (rho p).1 = rho0 p := rfl

lemma continuous_rho : Continuous rho := by
  rw [Units.continuous_iff]
  refine ⟨continuous_rho0, ?_⟩
  have : (fun p : P => ((rho p)⁻¹).1) = fun p => rho0 p⁻¹ := by
    ext1 p; rw [← map_inv]; rfl
  exact this ▸ continuous_rho0.comp continuous_inv

lemma ext_S {A B : S} (h : ∀ i j, A.1 i j = B.1 i j) : A = B :=
  Subtype.ext (Matrix.ext h)

/-- The kernel: only what is needed. -/
lemma ker_rho (p : P) (h : rho p = 1) :
    p.1 = p.2.1 * p.2.2 ∧ (∀ X, p.2.1 * X = X * p.2.1) ∧ (∀ X, p.2.2 * X = X * p.2.2) := by
  obtain ⟨A, B, C⟩ := p
  have h0 : A.1 ⊗ₖ (B.1 ⊗ₖ C.1) = 1 := by
    have h1 : rho0 (A, B, C) = 1 := by rw [← rho_val, h]; rfl
    apply (Matrix.reindexAlgEquiv ℂ ℂ e8).injective
    rw [map_one]; exact h1
  have hE : ∀ i i' j j' k k' : Fin 2, A.1 i i' * (B.1 j j' * C.1 k k') =
      if i = i' ∧ j = j' ∧ k = k' then 1 else 0 := by
    intro i i' j j' k k'
    have := congrFun (congrFun h0 (i, j, k)) (i', j', k')
    simpa [Matrix.kroneckerMap_apply, Matrix.one_apply] using this
  have e0 := hE 0 0 0 0 0 0
  simp only [and_self, if_true] at e0
  have ha : A.1 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one e0
  have hbc : B.1 0 0 * C.1 0 0 ≠ 0 := right_ne_zero_of_mul_eq_one e0
  have hb := left_ne_zero_of_mul hbc
  have hc := right_ne_zero_of_mul hbc
  have a1 : A.1 0 1 = 0 := by simpa [hb, hc] using hE 0 1 0 0 0 0
  have a2 : A.1 1 0 = 0 := by simpa [hb, hc] using hE 1 0 0 0 0 0
  have a3 : A.1 1 1 = A.1 0 0 := by
    have := hE 1 1 0 0 0 0
    simp only [and_self, if_true] at this
    exact mul_right_cancel₀ hbc (this.trans e0.symm)
  have b1 : B.1 0 1 = 0 := by simpa [ha, hc] using hE 0 0 0 1 0 0
  have b2 : B.1 1 0 = 0 := by simpa [ha, hc] using hE 0 0 1 0 0 0
  have b3 : B.1 1 1 = B.1 0 0 := by
    have := hE 0 0 1 1 0 0
    simp only [and_self, if_true] at this
    exact mul_right_cancel₀ hc (mul_left_cancel₀ ha (this.trans e0.symm))
  have c1 : C.1 0 1 = 0 := by simpa [ha, hb] using hE 0 0 0 0 0 1
  have c2 : C.1 1 0 = 0 := by simpa [ha, hb] using hE 0 0 0 0 1 0
  have c3 : C.1 1 1 = C.1 0 0 := by
    have := hE 0 0 0 0 1 1
    simp only [and_self, if_true] at this
    exact mul_left_cancel₀ hb (mul_left_cancel₀ ha (this.trans e0.symm))
  have da := (Matrix.mem_specialUnitaryGroup_iff.1 A.2).2
  rw [Matrix.det_fin_two, a1, a3] at da
  refine ⟨?_, fun X => ?_, fun X => ?_⟩
  · have key : A.1 0 0 = B.1 0 0 * C.1 0 0 := by
      apply mul_left_cancel₀ ha
      rw [e0]; linear_combination da
    apply ext_S
    intro i j
    have : (B * C : S).1 = B.1 * C.1 := rfl
    simp only [this, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [a1, a2, a3, b1, b2, b3, c1, c2, c3, key]
  · apply ext_S
    intro i j
    have h1 : (B * X : S).1 = B.1 * X.1 := rfl
    have h2 : (X * B : S).1 = X.1 * B.1 := rfl
    simp only [h1, h2, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [b1, b2, b3, mul_comm]
  · apply ext_S
    intro i j
    have h1 : (C * X : S).1 = C.1 * X.1 := rfl
    have h2 : (X * C : S).1 = X.1 * C.1 := rfl
    simp only [h1, h2, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [c1, c2, c3, mul_comm]

/-- `-1` in `SU(2)`. -/
noncomputable def m1 : S := ⟨-1, by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  simp [Matrix.det_fin_two]⟩

noncomputable def qi : S := ⟨!![Complex.I, 0; 0, -Complex.I], by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]
  · simp [Matrix.det_fin_two]⟩

noncomputable def qj : S := ⟨!![0, 1; -1, 0], by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]
  · simp [Matrix.det_fin_two]⟩

lemma qi_sq : qi * qi = m1 := by
  apply Subtype.ext
  change qi.1 * qi.1 = -1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [qi, Matrix.mul_apply, Fin.sum_univ_two]

lemma qj_sq : qj * qj = m1 := by
  apply Subtype.ext
  change qj.1 * qj.1 = -1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [qj, Matrix.mul_apply, Fin.sum_univ_two]

lemma qij : qi * qj = m1 * (qj * qi) := by
  apply Subtype.ext
  change qi.1 * qj.1 = -1 * (qj.1 * qi.1)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [qi, qj, Matrix.mul_apply, Fin.sum_univ_two]

lemma m1_sq : m1 * m1 = 1 := by
  apply Subtype.ext
  change (-1 : Matrix (Fin 2) (Fin 2) ℂ) * -1 = 1
  simp

lemma rho_signs1 : rho (m1, m1, 1) = 1 := by
  apply Units.ext
  rw [rho_val]
  change Matrix.reindexAlgEquiv ℂ ℂ e8 ((-1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
    ((-1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))) = 1
  rw [← map_one (Matrix.reindexAlgEquiv ℂ ℂ e8)]
  congr 1
  ext ⟨i, j, k⟩ ⟨i', j', k'⟩
  fin_cases i <;> fin_cases i' <;> fin_cases j <;> fin_cases j' <;> simp [Matrix.one_apply]

lemma rho_signs2 : rho (m1, 1, m1) = 1 := by
  apply Units.ext
  rw [rho_val]
  change Matrix.reindexAlgEquiv ℂ ℂ e8 ((-1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
    ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (-1 : Matrix (Fin 2) (Fin 2) ℂ))) = 1
  rw [← map_one (Matrix.reindexAlgEquiv ℂ ℂ e8)]
  congr 1
  ext ⟨i, j, k⟩ ⟨i', j', k'⟩
  fin_cases i <;> fin_cases i' <;> fin_cases k <;> fin_cases k' <;> simp [Matrix.one_apply] <;>
    split_ifs <;> simp

/-- No three elements of `SU(2)` behave like this. -/
lemma no_triple (I J T : S) (hI : I * I = m1) (hJ : J * J = m1) (hT : T * T = m1)
    (hIJ : I * J = m1 * (J * I)) (hTI : T * I = I * T) (hTJ : T * J = J * T) : False := by
  have tr : ∀ X : S, X * X = m1 → X.1 1 1 = - X.1 0 0 := by
    intro X hX
    have h1 : X.1 * X.1 = -1 := congrArg Subtype.val hX
    have hd := (Matrix.mem_specialUnitaryGroup_iff.1 X.2).2
    rw [Matrix.det_fin_two] at hd
    have h00 := congrFun (congrFun h1 0) 0
    have h01 := congrFun (congrFun h1 0) 1
    have h10 := congrFun (congrFun h1 1) 0
    have h11 := congrFun (congrFun h1 1) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h10 h11
    have k0 : X.1 0 0 * (X.1 0 0 + X.1 1 1) = 0 := by linear_combination h00 + hd
    have k1 : X.1 1 1 * (X.1 0 0 + X.1 1 1) = 0 := by linear_combination h11 + hd
    have k2 : (X.1 0 0 + X.1 1 1) ^ 2 = 0 := by linear_combination k0 + k1
    have := pow_eq_zero_iff (two_ne_zero) |>.1 k2
    linear_combination this
  have tI := tr I hI
  have tJ := tr J hJ
  have tT := tr T hT
  have dT := (Matrix.mem_specialUnitaryGroup_iff.1 T.2).2
  have dI := (Matrix.mem_specialUnitaryGroup_iff.1 I.2).2
  have dJ := (Matrix.mem_specialUnitaryGroup_iff.1 J.2).2
  rw [Matrix.det_fin_two, tT] at dT
  rw [Matrix.det_fin_two, tI] at dI
  rw [Matrix.det_fin_two, tJ] at dJ
  have g1 : I.1 * J.1 = -1 * (J.1 * I.1) := congrArg Subtype.val hIJ
  have g2 : T.1 * I.1 = I.1 * T.1 := congrArg Subtype.val hTI
  have g3 : T.1 * J.1 = J.1 * T.1 := congrArg Subtype.val hTJ
  have u := congrFun (congrFun g1 0) 0
  have p0 := congrFun (congrFun g2 0) 0
  have p1 := congrFun (congrFun g2 0) 1
  have p2 := congrFun (congrFun g2 1) 0
  have q0 := congrFun (congrFun g3 0) 0
  have q1 := congrFun (congrFun g3 0) 1
  have q2 := congrFun (congrFun g3 1) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two, tI, tJ, tT] at u p0 p1 p2 q0 q1 q2
  generalize I.1 0 0 = a at *
  generalize I.1 0 1 = b at *
  generalize I.1 1 0 = c at *
  generalize J.1 0 0 = a' at *
  generalize J.1 0 1 = b' at *
  generalize J.1 1 0 = c' at *
  generalize T.1 0 0 = x at *
  generalize T.1 0 1 = y at *
  generalize T.1 1 0 = z at *
  have P1 : x * b = y * a := by linear_combination p1 / 2
  have P2 : x * c = z * a := by linear_combination -p2 / 2
  have Q1 : x * b' = y * a' := by linear_combination q1 / 2
  have Q2 : x * c' = z * a' := by linear_combination -q2 / 2
  have P0 : y * c = b * z := by linear_combination p0
  have Q0 : y * c' = b' * z := by linear_combination q0
  have U : 2 * (a * a') + b * c' + b' * c = 0 := by linear_combination u
  have la : a = -(x * a + y * c) * x := by linear_combination -a * dT + y * P2
  have lb : b = -(x * a + y * c) * y := by linear_combination -b * dT - x * P1 + y * P0
  have lc : c = -(x * a + y * c) * z := by linear_combination -c * dT - x * P2
  have la' : a' = -(x * a' + y * c') * x := by linear_combination -a' * dT + y * Q2
  have lb' : b' = -(x * a' + y * c') * y := by linear_combination -b' * dT - x * Q1 + y * Q0
  have lc' : c' = -(x * a' + y * c') * z := by linear_combination -c' * dT - x * Q2
  generalize -(x * a + y * c) = l at la lb lc
  generalize -(x * a' + y * c') = m at la' lb' lc'
  subst la lb lc la' lb' lc'
  have hlm : l * m = 0 := by linear_combination -l * m * dT - U / 2
  rcases mul_eq_zero.1 hlm with h | h
  · subst h; simp at dI
  · subst h; simp at dJ

end OMA.P_mo_314038_c2

namespace OMA.P_mo_314038_c2

open Topology

noncomputable abbrev GG : Subgroup (GL (Fin 8) ℂ) := rho.range

noncomputable def pr : P →* GG := rho.rangeRestrict

lemma pr_surj : Function.Surjective pr := rho.rangeRestrict_surjective

lemma continuous_pr : Continuous pr := continuous_rho.subtype_mk _

lemma pr_eq_one (p : P) : pr p = 1 ↔ rho p = 1 := by
  exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

/-- The first factor. -/
noncomputable def io : S →* GG := pr.comp (MonoidHom.inl S (S × S))

lemma io_apply (A : S) : io A = pr (A, 1, 1) := rfl

lemma continuous_io : Continuous io := by
  have : Continuous fun A : S => pr (A, 1, 1) := continuous_pr.comp (by fun_prop)
  exact this

lemma io_inj : Function.Injective io := by
  rw [injective_iff_map_eq_one]
  intro A h
  have := (ker_rho (A, 1, 1) ((pr_eq_one _).1 h)).1
  simpa using this

noncomputable abbrev HH : Subgroup GG := io.range

lemma isCompact_GG : IsCompact (GG : Set (GL (Fin 8) ℂ)) := by
  rw [MonoidHom.coe_range]; exact isCompact_range continuous_rho

lemma isCompact_HH : IsCompact (HH : Set GG) := by
  rw [MonoidHom.coe_range]; exact isCompact_range continuous_io

instance : CompactSpace GG := isCompact_iff_compactSpace.1 isCompact_GG

/-- The equivariant retraction `G → H ≅ SU(2)`. -/
noncomputable def re (g : GG) : S :=
  let p := Function.surjInv pr_surj g
  (p.2.1 * p.2.2)⁻¹ * p.1

lemma re_pr (p : P) : re (pr p) = (p.2.1 * p.2.2)⁻¹ * p.1 := by
  have hq : pr (Function.surjInv pr_surj (pr p)) = pr p := Function.surjInv_eq pr_surj _
  unfold re
  generalize Function.surjInv pr_surj (pr p) = q at hq
  have h1 : pr (p⁻¹ * q) = 1 := by rw [map_mul, map_inv, hq, inv_mul_cancel]
  obtain ⟨h2, h3, h4⟩ := ker_rho _ ((pr_eq_one _).1 h1)
  obtain ⟨A, B, C⟩ := p
  obtain ⟨A', B', C'⟩ := q
  simp only [Prod.inv_mk, Prod.mk_mul_mk] at h2 h3 h4 ⊢
  obtain ⟨a, rfl⟩ : ∃ a, A' = A * a := ⟨A⁻¹ * A', by group⟩
  obtain ⟨b, rfl⟩ : ∃ a, B' = B * a := ⟨B⁻¹ * B', by group⟩
  obtain ⟨c, rfl⟩ : ∃ a, C' = C * a := ⟨C⁻¹ * C', by group⟩
  simp only [inv_mul_cancel_left] at h2 h3 h4
  subst h2
  rw [inv_mul_eq_iff_eq_mul]
  calc A * (b * c) = (A * b) * c := by rw [mul_assoc]
    _ = b * A * c := by rw [h3]
    _ = b * (A * c) := by rw [mul_assoc]
    _ = b * (c * A) := by rw [h4]
    _ = b * (c * ((B * C) * ((B * C)⁻¹ * A))) := by rw [mul_inv_cancel_left]
    _ = b * ((c * B) * C * ((B * C)⁻¹ * A)) := by simp only [mul_assoc]
    _ = b * (B * (c * C) * ((B * C)⁻¹ * A)) := by rw [h4]; simp only [mul_assoc]
    _ = (b * B) * (C * c) * ((B * C)⁻¹ * A) := by rw [h4]; simp only [mul_assoc]
    _ = B * b * (C * c) * ((B * C)⁻¹ * A) := by rw [h3]

lemma continuous_re : Continuous re := by
  have hq : IsQuotientMap pr :=
    (continuous_pr.isClosedMap).isQuotientMap continuous_pr pr_surj
  rw [hq.continuous_iff]
  have : re ∘ pr = fun p : P => (p.2.1 * p.2.2)⁻¹ * p.1 := by
    ext1 p; exact re_pr p
  rw [this]
  fun_prop

lemma re_mul (g : GG) (A : S) : re (g * io A) = re g * A := by
  obtain ⟨p, rfl⟩ := pr_surj g
  rw [io_apply, ← map_mul, re_pr, re_pr]
  simp [mul_assoc]

/-- The trivialization. -/
noncomputable def triv (g : GG) : (GG ⧸ HH) × HH := (QuotientGroup.mk g, ⟨io (re g), re g, rfl⟩)

lemma continuous_triv : Continuous triv :=
  continuous_quotient_mk'.prodMk ((continuous_io.comp continuous_re).subtype_mk _)

lemma triv_mul (g : GG) (h : HH) : (triv (g * h)).2 = (triv g).2 * h := by
  obtain ⟨_, A, rfl⟩ := h
  apply Subtype.ext
  change io (re (g * io A)) = io (re g) * io A
  rw [re_mul, map_mul]

lemma triv_bij : Function.Bijective triv := by
  constructor
  · intro g g' h
    have h1 : (QuotientGroup.mk g : GG ⧸ HH) = QuotientGroup.mk g' := congrArg Prod.fst h
    have h2 : io (re g) = io (re g') := congrArg (fun x => (x.2 : GG)) h
    obtain ⟨A, hA⟩ := QuotientGroup.eq.1 h1
    have h3 : g' = g * io A := by rw [hA]; group
    have h4 := io_inj h2
    rw [h3, re_mul] at h4
    have : A = 1 := by simpa using h4
    rw [h3, this]; simp
  · rintro ⟨q, ⟨_, A, rfl⟩⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    refine ⟨g * io ((re g)⁻¹ * A), ?_⟩
    refine Prod.ext ?_ (Subtype.ext ?_)
    · exact (QuotientGroup.eq.2 ⟨(re g)⁻¹ * A, by simp⟩ : (QuotientGroup.mk g : GG ⧸ HH) = _).symm
    · change io (re (g * io ((re g)⁻¹ * A))) = io A
      rw [re_mul]; simp

lemma trivial_bundle : IsTrivialBundle HH := by
  have : IsClosed (HH : Set GG) := isCompact_HH.isClosed
  have hc : Continuous (Equiv.ofBijective triv triv_bij) := continuous_triv
  exact ⟨hc.homeoOfEquivCompactToT2, fun g => ⟨rfl, fun h => triv_mul g h⟩⟩

lemma no_complement (K : Subgroup GG) (hK : K.IsComplement' HH) : False := by
  have hd : ∀ A : S, io A ∈ K → A = 1 := by
    intro A hA
    have : io A ∈ K ⊓ HH := ⟨hA, A, rfl⟩
    rw [hK.disjoint.eq_bot, Subgroup.mem_bot] at this
    exact io_inj (this.trans (map_one io).symm)
  have ex : ∀ B C : S, ∃ A : S, pr (A, B, C) ∈ K := by
    intro B C
    obtain ⟨⟨k, ⟨_, A, rfl⟩⟩, h⟩ := hK.2 (pr (1, B, C))
    refine ⟨A⁻¹, ?_⟩
    have h' : (k : GG) * io A = pr (1, B, C) := h
    have : pr (A⁻¹, B, C) = k := by
      rw [← mul_left_inj (io A), h', io_apply, ← map_mul]; simp
    rw [this]; exact k.2
  have un : ∀ A A' B C : S, pr (A, B, C) ∈ K → pr (A', B, C) ∈ K → A = A' := by
    intro A A' B C h h'
    have := K.mul_mem h (K.inv_mem h')
    rw [← map_inv, ← map_mul] at this
    have h2 := hd (A * A'⁻¹) (by rw [io_apply]; simpa using this)
    exact mul_inv_eq_one.1 h2
  have mu : ∀ {A B C A' B' C' : S}, pr (A, B, C) ∈ K → pr (A', B', C') ∈ K →
      pr (A * A', B * B', C * C') ∈ K := by
    intro A B C A' B' C' h h'
    have := K.mul_mem h h'
    rwa [← map_mul] at this
  have s1 : pr (m1, m1, 1) ∈ K := by
    rw [(pr_eq_one _).2 rho_signs1]; exact K.one_mem
  have s2 : pr (m1, 1, m1) ∈ K := by
    rw [(pr_eq_one _).2 rho_signs2]; exact K.one_mem
  obtain ⟨I, hI⟩ := ex qi 1
  obtain ⟨J, hJ⟩ := ex qj 1
  obtain ⟨T, hT⟩ := ex 1 qi
  refine no_triple I J T ?_ ?_ ?_ ?_ ?_ ?_
  · have := mu hI hI
    rw [qi_sq, mul_one] at this
    exact un _ _ _ _ this s1
  · have := mu hJ hJ
    rw [qj_sq, mul_one] at this
    exact un _ _ _ _ this s1
  · have := mu hT hT
    rw [qi_sq, mul_one] at this
    exact un _ _ _ _ this s2
  · have h1 := mu hI hJ
    have h2 := mu s1 (mu hJ hI)
    rw [qij] at h1
    simp only [mul_one] at h1 h2
    exact un _ _ _ _ h1 h2
  · have h1 := mu hT hI
    have h2 := mu hI hT
    simp only [mul_one, one_mul] at h1 h2
    exact un _ _ _ _ h1 h2
  · have h1 := mu hT hJ
    have h2 := mu hJ hT
    simp only [mul_one, one_mul] at h1 h2
    exact un _ _ _ _ h1 h2

end OMA.P_mo_314038_c2

open OMA.P_mo_314038_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_314038_c2.main := by
  refine ⟨8, GG, HH, isCompact_GG, ?_, isCompact_HH.isClosed, ?_, trivial_bundle, ?_⟩
  · rw [MonoidHom.coe_range]; exact isConnected_range continuous_rho
  · rw [MonoidHom.coe_range]; exact isConnected_range continuous_io
  · rintro ⟨K, hK⟩; exact no_complement K hK
