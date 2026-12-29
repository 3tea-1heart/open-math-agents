import OMAStatements.S_mo_468371_c2

open OMA.S_mo_468371_c2

namespace OMA.P_mo_468371_c2

theorem zero_of_mul {f : ℂ → ℂ} (hf : Continuous f) (h : ∀ t, t * f t = 0) (t : ℂ) : f t = 0 := by
  have : f = fun _ => 0 := by
    refine Continuous.ext_on (dense_compl_singleton (0 : ℂ)) hf continuous_const ?_
    intro s hs
    exact (mul_eq_zero.mp (h s)).resolve_left hs
  exact congrFun this t

theorem diff_dslope {f : ℂ → ℂ} (hf : Differentiable ℂ f) : Differentiable ℂ (dslope f 0) := by
  rw [← differentiableOn_univ]
  exact (Complex.differentiableOn_dslope Filter.univ_mem).2 hf.differentiableOn

theorem cont_deriv {f : ℂ → ℂ} (hf : Differentiable ℂ f) : Continuous (deriv f) :=
  (hf.contDiff (n := 1)).continuous_deriv le_rfl

noncomputable def f0 (t : ℂ) : ℂ := t - 1 + Complex.exp (-t)
noncomputable def k : ℂ → ℂ := dslope (dslope f0 0) 0
noncomputable def a : ℂ → ℂ := dslope Complex.exp 0

theorem f0_diff : Differentiable ℂ f0 := by unfold f0; fun_prop
theorem k_diff : Differentiable ℂ k := diff_dslope (diff_dslope f0_diff)
theorem a_diff : Differentiable ℂ a := diff_dslope Complex.differentiable_exp

theorem a_spec (t : ℂ) : t * a t = Complex.exp t - 1 := by
  simpa [a] using sub_smul_dslope Complex.exp 0 t

theorem f0_deriv : deriv f0 0 = 0 := by
  have h : HasDerivAt f0 (1 + Complex.exp (-0) * (-1)) 0 :=
    ((hasDerivAt_id (0 : ℂ)).sub_const 1).add ((hasDerivAt_id (0 : ℂ)).neg.cexp)
  rw [h.deriv]; simp

theorem k_spec (t : ℂ) : t ^ 2 * k t = t - 1 + Complex.exp (-t) := by
  have h1 := sub_smul_dslope (dslope f0 0) 0 t
  have h2 := sub_smul_dslope f0 0 t
  rw [dslope_same, f0_deriv] at h1
  have h3 : f0 0 = 0 := by simp [f0]
  rw [h3] at h2
  simp only [sub_zero, smul_eq_mul] at h1 h2
  have : t ^ 2 * k t = f0 t := by
    rw [← h2, ← h1]; unfold k; ring
  rw [this, f0]

theorem k_ode (t : ℂ) : 2 * k t + t * deriv k t + t * k t - 1 = 0 := by
  have hc := cont_deriv k_diff
  have hk := k_diff.continuous
  refine zero_of_mul (f := fun t => 2 * k t + t * deriv k t + t * k t - 1) (by fun_prop) ?_ t
  intro s
  have h1 : HasDerivAt (fun t : ℂ => t ^ 2 * k t) (((2 : ℕ) : ℂ) * s ^ (2 - 1) * k s + s ^ 2 * deriv k s) s :=
    (hasDerivAt_pow 2 s).mul (k_diff s).hasDerivAt
  have h2 : HasDerivAt (fun t : ℂ => t - 1 + Complex.exp (-t)) (1 + Complex.exp (-s) * (-1)) s :=
    ((hasDerivAt_id s).sub_const 1).add ((hasDerivAt_id s).neg.cexp)
  have h3 : (fun t : ℂ => t ^ 2 * k t) = fun t : ℂ => t - 1 + Complex.exp (-t) := funext k_spec
  rw [h3] at h1
  have h4 := h1.unique h2
  have h5 := k_spec s
  norm_num at h4
  linear_combination h4 + h5

theorem a_ode1 (t : ℂ) : a t + t * deriv a t = Complex.exp t := by
  have h1 : HasDerivAt (fun t : ℂ => t * a t) (1 * a t + t * deriv a t) t :=
    (hasDerivAt_id t).mul (a_diff t).hasDerivAt
  have h2 : HasDerivAt (fun t : ℂ => Complex.exp t - 1) (Complex.exp t) t :=
    (Complex.hasDerivAt_exp t).sub_const 1
  rw [funext a_spec] at h1
  have := h1.unique h2
  linear_combination this

theorem exp_mul_neg (t : ℂ) : Complex.exp t * Complex.exp (-t) = 1 := by
  rw [← Complex.exp_add]; simp

theorem a_ode (t : ℂ) : deriv a t = Complex.exp t * k t := by
  have hc := cont_deriv a_diff
  have hk := k_diff.continuous
  have : deriv a t - Complex.exp t * k t = 0 := by
    refine zero_of_mul (f := fun t => deriv a t - Complex.exp t * k t) (by fun_prop) ?_ t
    refine zero_of_mul (f := fun t => t * (deriv a t - Complex.exp t * k t)) (by fun_prop) ?_
    intro s
    linear_combination s * a_ode1 s - a_spec s - Complex.exp s * k_spec s - exp_mul_neg s
  linear_combination this

noncomputable def U (p : ℂ × ℂ) : ℂ × ℂ := (Complex.exp (-(p.1 * p.2)), 0)
noncomputable def V (p : ℂ × ℂ) : ℂ × ℂ := (-p.1 ^ 2 * k (p.1 * p.2), 1)

theorem U_diff : Differentiable ℂ U := by unfold U; fun_prop
theorem V_diff : Differentiable ℂ V := by
  have := k_diff
  unfold V; fun_prop

theorem indep (p : ℂ × ℂ) : LinearIndependent ℂ ![U p, V p] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp [U, V] at h1 h2
  subst h2
  simpa using h1

theorem bracket (p : ℂ × ℂ) : VectorField.lieBracket ℂ U V p = 0 := by
  have h1 : HasFDerivAt (fun p : ℂ × ℂ => p.1) (ContinuousLinearMap.fst ℂ ℂ ℂ) p := hasFDerivAt_fst
  have h2 : HasFDerivAt (fun p : ℂ × ℂ => p.2) (ContinuousLinearMap.snd ℂ ℂ ℂ) p := hasFDerivAt_snd
  have hm := h1.mul h2
  have hk := (k_diff (p.1 * p.2)).hasDerivAt.comp_hasFDerivAt p hm
  have hV : HasFDerivAt V _ p := ((h1.pow 2).neg.mul hk).prodMk (hasFDerivAt_const (1 : ℂ) p)
  have hU : HasFDerivAt U _ p := (hm.neg.cexp).prodMk (hasFDerivAt_const (0 : ℂ) p)
  rw [VectorField.lieBracket, hV.fderiv, hU.fderiv]
  have := k_ode (p.1 * p.2)
  ext
  · simp [U, V]
    linear_combination (-p.1 * Complex.exp (-(p.1 * p.2))) * this
  · simp [U, V]

noncomputable def Φ (t : ℂ) : ℂ × ℂ := (t / (Complex.exp t - 1), Complex.exp t - 1)

theorem Φ_mul {t : ℂ} (h : Complex.exp t ≠ 1) : (Φ t).1 * (Φ t).2 = t := by
  have : Complex.exp t - 1 ≠ 0 := sub_ne_zero.2 h
  simp only [Φ]; field_simp

theorem Φ_deriv {t : ℂ} (h : Complex.exp t ≠ 1) :
    HasDerivAt Φ (Complex.exp t • V (Φ t)) t := by
  have h0 : Complex.exp t - 1 ≠ 0 := sub_ne_zero.2 h
  have h2 : HasDerivAt (fun t : ℂ => Complex.exp t - 1) (Complex.exp t) t :=
    (Complex.hasDerivAt_exp t).sub_const 1
  have h1 := ((hasDerivAt_id t).div h2 h0).prodMk h2
  have e : Complex.exp t • V (Φ t) =
      ((1 * (Complex.exp t - 1) - id t * Complex.exp t) / (Complex.exp t - 1) ^ 2,
        Complex.exp t) := by
    unfold V
    rw [Φ_mul h]
    ext
    · simp only [Φ, Prod.smul_mk, smul_eq_mul, id]
      have hk := k_spec t
      have hx := exp_mul_neg t
      rw [eq_div_iff (pow_ne_zero 2 h0)]
      field_simp
      linear_combination (-Complex.exp t) * hk - hx
    · simp
  rw [e]
  exact h1

noncomputable def G (p : ℂ × ℂ) : ℂ := p.1 * a (p.1 * p.2)

theorem G_mul (p : ℂ × ℂ) : p.2 * G p = Complex.exp (p.1 * p.2) - 1 := by
  rw [← a_spec, G]; ring

theorem G_leaf {p q : ℂ × ℂ} (h : q ∈ leaf V p) : G q = G p := by
  obtain ⟨γ, c, -, hγ, h0, h1⟩ := h
  have key : ∀ t, HasDerivAt (fun t => G (γ t)) 0 t := by
    intro t
    have d1 : HasDerivAt (fun t => (γ t).1) (c t • V (γ t)).1 t :=
      (hasFDerivAt_fst (𝕜 := ℝ) (p := γ t)).comp_hasDerivAt t (hγ t)
    have d2 : HasDerivAt (fun t => (γ t).2) (c t • V (γ t)).2 t :=
      (hasFDerivAt_snd (𝕜 := ℝ) (p := γ t)).comp_hasDerivAt t (hγ t)
    have d3 := (a_diff ((γ t).1 * (γ t).2)).hasDerivAt.comp t (d1.mul d2)
    have d4 := d1.mul d3
    convert! d4 using 1
    have e1 := a_ode ((γ t).1 * (γ t).2)
    have e2 := a_ode1 ((γ t).1 * (γ t).2)
    simp only [V, Prod.smul_mk, smul_eq_mul, Function.comp]
    linear_combination (-c t * (γ t).1 ^ 2) * e1 + (c t * (γ t).1 ^ 2 * k ((γ t).1 * (γ t).2)) * e2
  have := is_const_of_deriv_eq_zero (fun t => (key t).differentiableAt) (fun t => (key t).deriv) 1 0
  simpa [h0, h1] using this

open Complex in
theorem exp_ne {w : ℂ} (hw : ‖w‖ = 1) : cexp (2 * Real.pi * I + w) ≠ 1 := by
  intro h
  rw [Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul, Complex.exp_eq_one_iff] at h
  obtain ⟨n, rfl⟩ := h
  have h3 := Real.pi_gt_three
  have e : ‖(n : ℂ) * (2 * Real.pi * I)‖ = |(n : ℝ)| * (2 * Real.pi) := by
    simp [abs_of_pos Real.pi_pos]
  rw [e] at hw
  rcases eq_or_ne n 0 with rfl | hn
  · simp at hw
  · have : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
    nlinarith

open Complex in
noncomputable def τ (u : ℝ) : ℂ := 2 * Real.pi * I + cexp (2 * Real.pi * I * u)

open Complex in
theorem τ_ne (u : ℝ) : cexp (τ u) ≠ 1 := by
  refine exp_ne ?_
  rw [show 2 * (Real.pi : ℂ) * I * u = ((2 * Real.pi * u : ℝ) : ℂ) * I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

open Complex in
theorem τ_deriv (u : ℝ) : HasDerivAt τ (cexp (2 * Real.pi * I * u) * (2 * Real.pi * I * 1)) u := by
  unfold τ
  have h : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 u := by
    simpa using (hasDerivAt_id u).ofReal_comp
  exact ((h.const_mul (2 * Real.pi * I)).cexp).const_add _

theorem Φτ_deriv (u : ℝ) : HasDerivAt (fun u => Φ (τ u))
    ((Complex.exp (2 * Real.pi * Complex.I * u) * (2 * Real.pi * Complex.I * 1) *
      Complex.exp (τ u)) • V (Φ (τ u))) u := by
  have := (Φ_deriv (τ_ne u)).scomp u (τ_deriv u)
  rw [smul_smul] at this
  exact this

theorem Φτ_cont : Continuous fun u => Φ (τ u) :=
  continuous_iff_continuousAt.2 fun u => (Φτ_deriv u).continuousAt

theorem τ_cont : Continuous τ :=
  continuous_iff_continuousAt.2 fun u => (τ_deriv u).continuousAt

theorem mem (u : ℝ) : Φ (τ u) ∈ leaf V (Φ (τ 0)) := by
  have hc := τ_cont
  refine ⟨fun s => Φ (τ (s * u)), fun s => u * (Complex.exp (2 * Real.pi * Complex.I * (s * u : ℝ)) *
    (2 * Real.pi * Complex.I * 1) * Complex.exp (τ (s * u))), by fun_prop, ?_, by simp, by simp⟩
  intro s
  have h1 : HasDerivAt (fun s : ℝ => s * u) (1 * u) s := (hasDerivAt_id s).mul_const u
  have := (Φτ_deriv (s * u)).scomp s h1
  rw [one_mul, ← Complex.coe_smul, smul_smul] at this
  exact this

theorem τ_one : τ 1 = τ 0 := by simp [τ]

theorem G_base : G (Φ (τ 0)) = 1 := by
  have h := G_mul (Φ (τ 0))
  rw [Φ_mul (τ_ne 0)] at h
  have h0 : Complex.exp (τ 0) - 1 ≠ 0 := sub_ne_zero.2 (τ_ne 0)
  exact mul_left_cancel₀ h0 (by simpa [Φ] using h)

theorem leaf_ne {q : ℂ × ℂ} (h : q ∈ leaf V (Φ (τ 0))) :
    q.1 * q.2 - 2 * Real.pi * Complex.I ≠ 0 := by
  intro e
  have hG : G q = 1 := (G_leaf h).trans G_base
  have h1 := G_mul q
  rw [sub_eq_zero.1 e, Complex.exp_two_pi_mul_I, hG] at h1
  have h2 : q.2 = 0 := by simpa using h1
  rw [h2] at e
  simp at e

noncomputable def φ : C(leaf V (Φ (τ 0)), {z : ℂ // z ≠ 0}) :=
  ⟨fun q => ⟨q.1.1 * q.1.2 - 2 * Real.pi * Complex.I, leaf_ne q.2⟩, by fun_prop⟩

noncomputable def loop : Path (⟨_, mem 0⟩ : leaf V (Φ (τ 0))) ⟨_, mem 0⟩ where
  toFun u := ⟨Φ (τ u), mem u⟩
  continuous_toFun := (Φτ_cont.comp continuous_subtype_val).subtype_mk _
  source' := by simp
  target' := by simp [τ_one]

open unitInterval in
theorem not_sc : ¬ SimplyConnectedSpace (leaf V (Φ (τ 0))) := by
  intro hs
  have H := (SimplyConnectedSpace.paths_homotopic loop (Path.refl _)).map φ
  have b : ∀ u : ℝ, (Φ (τ u)).1 * (Φ (τ u)).2 - 2 * Real.pi * Complex.I
      = Complex.exp (2 * Real.pi * Complex.I * u) := by
    intro u
    rw [Φ_mul (τ_ne u), τ]; ring
  have cov := Complex.isCoveringMap_exp
  have z1 : ((loop.map φ.continuous : Path _ _) : C(I, {z : ℂ // z ≠ 0})) 0
      = ⟨_, Complex.exp_ne_zero 0⟩ := by
    apply Subtype.ext
    have := b 0
    simpa [loop, φ] using this
  have z2 : (((Path.refl _).map φ.continuous : Path (φ ⟨_, mem 0⟩) _) : C(I, {z : ℂ // z ≠ 0})) 0
      = ⟨_, Complex.exp_ne_zero 0⟩ := by
    apply Subtype.ext
    have := b 0
    simpa [φ] using this
  have E := cov.liftPath_apply_one_eq_of_homotopicRel H 0 z1 z2
  have l1 := (cov.eq_liftPath_iff' z1
    (Γ := ⟨fun u => 2 * Real.pi * Complex.I * (u : ℝ), by fun_prop⟩)).2 ⟨by
      funext u
      apply Subtype.ext
      exact (b u).symm, by simp⟩
  have l2 := (cov.eq_liftPath_iff' z2 (Γ := ⟨fun _ => 0, by fun_prop⟩)).2 ⟨by
      funext u
      exact z2.symm, by simp⟩
  have F := (DFunLike.congr_fun l1 1).trans (E.trans (DFunLike.congr_fun l2 1).symm)
  simp at F

end OMA.P_mo_468371_c2

open OMA.P_mo_468371_c2 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_468371_c2.main) := by
  intro h
  exact not_sc (h U V U_diff V_diff bracket indep _).2
