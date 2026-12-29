import OMAStatements.S_mo_384150_c2

open scoped Manifold ContDiff Topology

namespace OMA.P_mo_384150_c2

open OMA.S_mo_384150_c2

lemma calc2 {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
    [NormedSpace ℝ G] {F : E → G} {u : ℝ → E} {s : ℝ}
    (hF : ContDiffAt ℝ 2 F (u s)) (hu : ContDiffAt ℝ 2 u s) :
    iteratedDeriv 2 (fun r => F (u r)) s =
      fderiv ℝ (fderiv ℝ F) (u s) (deriv u s) (deriv u s) +
        fderiv ℝ F (u s) (iteratedDeriv 2 u s) := by
  have h1 : ∀ᶠ y in 𝓝 (u s), ContDiffAt ℝ 2 F y := hF.eventually (by simp)
  have h2 : ∀ᶠ r in 𝓝 s, ContDiffAt ℝ 2 u r := hu.eventually (by simp)
  have h3 : deriv (fun r => F (u r)) =ᶠ[𝓝 s] fun r => fderiv ℝ F (u r) (deriv u r) := by
    filter_upwards [hu.continuousAt.eventually h1, h2] with r hr hr2
    exact ((hr.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt r
      (hr2.differentiableAt (by simp)).hasDerivAt).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, h3.deriv_eq, iteratedDeriv_succ, iteratedDeriv_one]
  have h4 : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) (u s)) (u s) :=
    ((hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have h5 : HasDerivAt u (deriv u s) s := (hu.differentiableAt (by simp)).hasDerivAt
  have h6 : HasDerivAt (deriv u) (deriv (deriv u) s) s := by
    have := (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
    have h7 : DifferentiableAt ℝ (deriv u) s := by
      have : deriv u = fun r => fderiv ℝ u r 1 := by ext r; simp
      rw [this]; fun_prop
    exact h7.hasDerivAt
  exact ((h4.comp_hasDerivAt s h5).clm_apply h6).deriv

/-- second order Taylor bound -/
lemma taylor2 {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {c : ℝ → G} {a b K t : ℝ}
    (hc : ContDiffOn ℝ 2 c (Set.Ioo a b)) (h0 : (0 : ℝ) ∈ Set.Ioo a b) (ht : t ∈ Set.Ioo a b)
    (ht0 : 0 ≤ t) (hK : ∀ s ∈ Set.Ioo a b, ‖iteratedDeriv 2 c s‖ ≤ K) :
    ‖c t - (c 0 + t • deriv c 0)‖ ≤ K / 2 * t ^ 2 := by
  have hsub : ∀ s ∈ Set.Icc 0 t, s ∈ Set.Ioo a b := fun s hs =>
    ⟨h0.1.trans_le hs.1, hs.2.trans_lt ht.2⟩
  have hat : ∀ s ∈ Set.Ioo a b, ContDiffAt ℝ 2 c s := fun s hs =>
    hc.contDiffAt (isOpen_Ioo.mem_nhds hs)
  have hd1 : ∀ s ∈ Set.Ioo a b, HasDerivAt c (deriv c s) s := fun s hs =>
    ((hat s hs).differentiableAt (by simp)).hasDerivAt
  have hd2 : ∀ s ∈ Set.Ioo a b, HasDerivAt (deriv c) (iteratedDeriv 2 c s) s := fun s hs => by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have := ((hat s hs).fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
    have h7 : DifferentiableAt ℝ (deriv c) s := by
      have : deriv c = fun r => fderiv ℝ c r 1 := by ext r; simp
      rw [this]; fun_prop
    exact h7.hasDerivAt
  have hv : ∀ s ∈ Set.Icc 0 t, ‖deriv c s - deriv c 0‖ ≤ K * (s - 0) := by
    apply norm_image_sub_le_of_norm_deriv_le_segment' (f' := fun s => iteratedDeriv 2 c s)
    · intro s hs; exact (hd2 s (hsub s hs)).hasDerivWithinAt
    · intro s hs; exact hK s (hsub s ⟨hs.1, hs.2.le⟩)
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (f := fun s => c s - (c 0 + s • deriv c 0)) (f' := fun s => deriv c s - deriv c 0)
    (a := 0) (b := t) (B := fun s => K / 2 * s ^ 2) (B' := fun s => K * s)
    ?_ ?_ ?_ ?_ ?_ (x := t) ⟨ht0, le_rfl⟩
  · exact key
  · intro s hs
    have h1 := hd1 s (hsub s hs)
    have h2 : HasDerivAt (fun s : ℝ => c 0 + s • deriv c 0) (deriv c 0) s := by
      simpa using ((hasDerivAt_id s).smul_const (deriv c 0)).const_add (c 0)
    exact (h1.sub h2).continuousAt.continuousWithinAt
  · intro s hs
    have h1 := hd1 s (hsub s ⟨hs.1, hs.2.le⟩)
    have h2 : HasDerivAt (fun s : ℝ => c 0 + s • deriv c 0) (deriv c 0) s := by
      simpa using ((hasDerivAt_id s).smul_const (deriv c 0)).const_add (c 0)
    exact (h1.sub h2).hasDerivWithinAt
  · simp
  · intro s
    have e : ((2 : ℕ) : ℝ) * s ^ (2 - 1) = 2 * s := by simp
    have e2 : K / 2 * (((2 : ℕ) : ℝ) * s ^ (2 - 1)) = K * s := by rw [e]; ring
    exact ((hasDerivAt_pow 2 s).const_mul (K / 2)).congr_deriv e2
  · intro s hs
    simpa using hv s ⟨hs.1, hs.2.le⟩

lemma speed {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] {c : ℝ → G} {a b : ℝ}
    (hc : ContDiffOn ℝ 2 c (Set.Ioo a b)) 
    (ho : ∀ s ∈ Set.Ioo a b, inner ℝ (deriv c s) (iteratedDeriv 2 c s) = 0) :
    ∀ s ∈ Set.Ioo a b, ∀ t ∈ Set.Ioo a b, ‖deriv c s‖ = ‖deriv c t‖ := by
  have hd2 : ∀ s ∈ Set.Ioo a b, HasDerivAt (deriv c) (iteratedDeriv 2 c s) s := fun s hs => by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have := ((hc.contDiffAt (isOpen_Ioo.mem_nhds hs)).fderiv_right (m := 1)
      (by norm_num)).differentiableAt (by simp)
    have h7 : DifferentiableAt ℝ (deriv c) s := by
      have : deriv c = fun r => fderiv ℝ c r 1 := by ext r; simp
      rw [this]; fun_prop
    exact h7.hasDerivAt
  have hd : ∀ s ∈ Set.Ioo a b, HasDerivAt (fun s => ‖deriv c s‖ ^ 2) 0 s := fun s hs => by
    have := (hd2 s hs).norm_sq
    simpa [ho s hs] using this
  intro s hs t ht
  have := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => (hd s hs).deriv) hs ht
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this

section Geometry

variable {m n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

/-- `ι` read in the chart at `x`. -/
noncomputable def Fc (ι : M → EuclideanSpace ℝ (Fin m)) (x : M) (u : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin m) :=
  ι ((chartAt (EuclideanSpace ℝ (Fin n)) x).symm u)

lemma Fc_smooth [IsManifold (𝓡 n) ∞ M] {ι : M → EuclideanSpace ℝ (Fin m)}
    (hι : ContMDiff (𝓡 n) (𝓡 m) ∞ ι) (x : M) {u : EuclideanSpace ℝ (Fin n)}
    (hu : u ∈ (chartAt (EuclideanSpace ℝ (Fin n)) x).target) : ContDiffAt ℝ ∞ (Fc ι x) u := by
  have h1 : ContMDiffAt (𝓡 n) (𝓡 n) ∞ (chartAt (EuclideanSpace ℝ (Fin n)) x).symm u :=
    (contMDiffOn_chart_symm (I := 𝓡 n) (n := ∞) (x := x)).contMDiffAt
      ((chartAt (EuclideanSpace ℝ (Fin n)) x).open_target.mem_nhds hu)
  exact ((hι _).comp u h1).contDiffAt

lemma J_eq [IsManifold (𝓡 n) ∞ M] {ι : M → EuclideanSpace ℝ (Fin m)}
    (hι : ContMDiff (𝓡 n) (𝓡 m) ∞ ι) (x : M) (w : EuclideanSpace ℝ (Fin n)) :
    J (n := n) ι x w = fderiv ℝ (Fc ι x) (chartAt (EuclideanSpace ℝ (Fin n)) x x) w := by
  unfold J
  rw [((hι x).mdifferentiableAt (by simp)).mvfderiv]
  simp only [fderivWithin_univ, mfld_simps]
  rfl

lemma accel [IsManifold (𝓡 n) ∞ M] {ι : M → EuclideanSpace ℝ (Fin m)}
    (hι : ContMDiff (𝓡 n) (𝓡 m) ∞ ι) (γ : ℝ → M) (s : ℝ)
    (hγ : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ s) :
    ∃ w w' : TangentSpace (𝓡 n) (γ s), J ι (γ s) w = deriv (fun r => ι (γ r)) s ∧
      iteratedDeriv 2 (fun r => ι (γ r)) s =
        iteratedDeriv 2 (fun r => ι (coordLine (γ s) w r)) 0 + J ι (γ s) w' := by
  set φ := chartAt (EuclideanSpace ℝ (Fin n)) (γ s) with hφ
  have hs : γ s ∈ φ.source := mem_chart_source _ _
  let u : ℝ → EuclideanSpace ℝ (Fin n) := fun r => φ (γ r)
  have hu : ContDiffAt ℝ ∞ u s := by
    have h1 : ContMDiffAt (𝓡 n) (𝓡 n) ∞ φ (γ s) :=
      (contMDiffOn_chart (I := 𝓡 n) (n := ∞) (x := γ s)).contMDiffAt (φ.open_source.mem_nhds hs)
    exact (h1.comp s hγ).contDiffAt
  have hF : ContDiffAt ℝ ∞ (Fc ι (γ s)) (u s) := Fc_smooth hι _ (φ.map_source hs)
  have heq : (fun r => ι (γ r)) =ᶠ[𝓝 s] fun r => Fc ι (γ s) (u r) := by
    filter_upwards [hγ.continuousAt.eventually (φ.open_source.mem_nhds hs)] with r hr
    show ι (γ r) = ι (φ.symm (φ (γ r)))
    rw [φ.left_inv hr]
  have h2 : (2 : ℕ∞ω) ≤ ∞ := by
    first | exact mod_cast (le_top : (2 : ℕ∞) ≤ ⊤) | simp | decide
  obtain ⟨d, hd⟩ : ∃ d : EuclideanSpace ℝ (Fin n), d = deriv u s := ⟨_, rfl⟩
  obtain ⟨d2, hd2⟩ : ∃ d : EuclideanSpace ℝ (Fin n), d = iteratedDeriv 2 u s := ⟨_, rfl⟩
  refine ⟨d, d2, ?_, ?_⟩
  · refine (J_eq hι (γ s) d).trans ?_
    rw [heq.deriv_eq, hd]
    exact ((hF.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s
      (hu.differentiableAt (by simp)).hasDerivAt).deriv.symm
  · have hl : ∀ r : ℝ, HasDerivAt (fun r : ℝ => u s + r • d) d r := fun r => by
      simpa using ((hasDerivAt_id r).smul_const d).const_add (u s)
    have hl1 : deriv (fun r : ℝ => u s + r • d) = fun _ => d :=
      funext fun r => (hl r).deriv
    have h0 : u s + (0 : ℝ) • d = u s := by simp
    have h4 := calc2 (F := Fc ι (γ s)) (u := fun r : ℝ => u s + r • d) (s := 0)
      (by rw [h0]; exact hF.of_le h2) (by fun_prop)
    have h3 : iteratedDeriv 2 (fun r : ℝ => u s + r • d) 0 = 0 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, hl1]; simp
    rw [h3, hl1, h0, map_zero, add_zero] at h4
    have h5 := calc2 (hF.of_le h2) (hu.of_le h2)
    rw [← hd, ← hd2] at h5
    refine (heq.iteratedDeriv_eq 2).trans (h5.trans ?_)
    exact congrArg₂ (· + ·) h4.symm (J_eq hι (γ s) d2).symm

lemma Q_eq [IsManifold (𝓡 n) ∞ M] {ι : M → EuclideanSpace ℝ (Fin m)}
    (hι : ContMDiff (𝓡 n) (𝓡 m) ∞ ι) (γ : ℝ → M) (s : ℝ)
    (hγ : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ s)
    (hn : iteratedDeriv 2 (fun r => ι (γ r)) s ∈ (J (n := n) ι (γ s)).rangeᗮ) :
    ∃ w : TangentSpace (𝓡 n) (γ s), J ι (γ s) w = deriv (fun r => ι (γ r)) s ∧
      Q ι (γ s) w = iteratedDeriv 2 (fun r => ι (γ r)) s := by
  obtain ⟨w, w', h1, h2⟩ := accel hι γ s hγ
  refine ⟨w, h1, ?_⟩
  unfold Q
  have h3 : iteratedDeriv 2 (fun r => ι (coordLine (γ s) w r)) 0 =
      iteratedDeriv 2 (fun r => ι (γ r)) s - J ι (γ s) w' := by rw [h2]; abel
  rw [h3, map_sub, Submodule.starProjection_eq_self_iff.2 hn,
    (Submodule.starProjection_apply_eq_zero_iff _).2, sub_zero]
  exact Submodule.le_orthogonal_orthogonal _ ⟨w', rfl⟩

lemma bound : RemainderBound := by
  intro m n M _ _ _ ι hι x v hv t ht y hy
  obtain ⟨a, b, γ, h0, htab, ⟨hγ, hac⟩, hx, hd, rfl⟩ := hy
  have hιc : ContMDiff (𝓡 n) (𝓡 m) ∞ ι := hι.contMDiff
  have h2 : (2 : ℕ∞ω) ≤ ∞ := by
    first | exact mod_cast (le_top : (2 : ℕ∞) ≤ ⊤) | simp | decide
  have hc : ContDiffOn ℝ 2 (fun s => ι (γ s)) (Set.Ioo a b) :=
    ((hιc.comp_contMDiffOn hγ).contDiffOn).of_le h2
  have hat : ∀ s ∈ Set.Ioo a b, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ s := fun s hs =>
    hγ.contMDiffAt (isOpen_Ioo.mem_nhds hs)
  by_cases hA : A (n := n) ι = ⊤
  · rcases ht.eq_or_lt with rfl | ht
    · simp [hx]
    · rw [hA, ENNReal.top_div_of_ne_top (by simp), ENNReal.top_mul]
      · exact le_top
      · simpa using ht.ne'
  have hsp := speed hc (fun s hs => by
    obtain ⟨w, -, hw, -⟩ := accel hιc γ s (hat s hs)
    have hm : deriv (fun s => ι (γ s)) s ∈ (J (n := n) ι (γ s)).range := ⟨w, hw⟩
    exact Submodule.inner_right_of_mem_orthogonal hm (hac s hs))
  have hK : ∀ s ∈ Set.Ioo a b, ‖iteratedDeriv 2 (fun s => ι (γ s)) s‖ ≤ (A (n := n) ι).toReal := by
    intro s hs
    obtain ⟨w, hw, hQ⟩ := Q_eq hιc γ s (hat s hs) (hac s hs)
    rw [← hQ, ← ENNReal.ofReal_le_iff_le_toReal hA]
    have hw1 : ‖J ι (γ s) w‖ ≤ 1 := by rw [hw, hsp s hs 0 h0, hd, hv]
    unfold A
    exact le_iSup_of_le (γ s) (le_iSup_of_le w (le_iSup_of_le hw1 le_rfl))
  have key := taylor2 hc h0 htab ht hK
  rw [hd, hx] at key
  refine (ENNReal.ofReal_le_ofReal key).trans ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_div_of_pos (by norm_num),
    ENNReal.ofReal_toReal hA]
  simp

end Geometry

section Immersion

variable {m n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

lemma immersion_of_complement [IsManifold (𝓡 n) ∞ M] {ι : M → EuclideanSpace ℝ (Fin m)}
    (hι : ContMDiff (𝓡 n) (𝓡 m) ∞ ι) (x : M)
    (B : (EuclideanSpace ℝ (Fin n) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (hB : ∀ u, B (u, 0) = fderiv ℝ (Fc ι x) (chartAt (EuclideanSpace ℝ (Fin n)) x x) u) :
    Manifold.IsImmersionAtOfComplement ℝ (𝓡 n) (𝓡 m) ∞ ι x := by
  set φ := chartAt (EuclideanSpace ℝ (Fin n)) x with hφ
  have hxs : x ∈ φ.source := mem_chart_source _ _
  let G : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin m) :=
    fun p => Fc ι x p.1 + B (0, p.2)
  let U : Set (EuclideanSpace ℝ (Fin n) × ℝ) := Prod.fst ⁻¹' φ.target
  have hU : IsOpen U := φ.open_target.preimage continuous_fst
  have hGU : ∀ p ∈ U, ContDiffAt ℝ ∞ G p := by
    intro p hp
    have h1 : ContDiffAt ℝ ∞ (Fc ι x) p.1 := Fc_smooth hι x hp
    have h2 : ContDiffAt ℝ ∞ (fun p : EuclideanSpace ℝ (Fin n) × ℝ => Fc ι x p.1) p :=
      h1.comp p contDiffAt_fst
    have h3 : ContDiffAt ℝ ∞ (fun p : EuclideanSpace ℝ (Fin n) × ℝ => B (0, p.2)) p := by fun_prop
    exact h2.add h3
  have hp0 : (φ x, (0 : ℝ)) ∈ U := φ.map_source hxs
  have hG0 : HasFDerivAt G (B : (EuclideanSpace ℝ (Fin n) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin m))
      (φ x, (0 : ℝ)) := by
    have h1 : HasFDerivAt (Fc ι x) (fderiv ℝ (Fc ι x) (φ x)) (φ x) :=
      ((Fc_smooth hι x (φ.map_source hxs)).differentiableAt (by simp)).hasFDerivAt
    have h2 : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin n) × ℝ => Fc ι x p.1)
        ((fderiv ℝ (Fc ι x) (φ x)).comp (ContinuousLinearMap.fst ℝ _ _)) (φ x, (0 : ℝ)) :=
      HasFDerivAt.comp (φ x, (0 : ℝ)) (g := Fc ι x) h1 hasFDerivAt_fst
    let BB : (EuclideanSpace ℝ (Fin n) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
      (B : (EuclideanSpace ℝ (Fin n) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin m)).comp
        ((ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) ℝ).comp
          (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) ℝ))
    have e3 : (fun p : EuclideanSpace ℝ (Fin n) × ℝ => B (0, p.2)) = ⇑BB := by
      funext p; rfl
    have h3 : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin n) × ℝ => B (0, p.2)) BB
        (φ x, (0 : ℝ)) := by
      rw [e3]; exact BB.hasFDerivAt
    have e4 : (fderiv ℝ (Fc ι x) (φ x)).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ) + BB =
        (B : (EuclideanSpace ℝ (Fin n) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin m)) := by
      refine ContinuousLinearMap.ext fun p => ?_
      have h5 : B p = B (p.1, 0) + B (0, p.2) := by rw [← map_add]; simp
      have h6 : BB p = B (0, p.2) := (congrFun e3 p).symm
      rw [add_apply, h6, ContinuousLinearEquiv.coe_coe, h5, hB]
      rfl
    rw [← e4]
    exact h2.add h3
  let e := (hGU _ hp0).toOpenPartialHomeomorph G hG0 (by simp)
  have hecoe : (e : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin m)) = G :=
    (hGU _ hp0).toOpenPartialHomeomorph_coe hG0 (by simp)
  have he0 : (φ x, (0 : ℝ)) ∈ e.source :=
    (hGU _ hp0).mem_toOpenPartialHomeomorph_source hG0 (by simp)
  let V := U ∩ fderiv ℝ G ⁻¹' (Set.range ((↑) : ((EuclideanSpace ℝ (Fin n) × ℝ) ≃L[ℝ]
    EuclideanSpace ℝ (Fin m)) → ((EuclideanSpace ℝ (Fin n) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin m))))
  have hV : IsOpen V := by
    refine ContinuousOn.isOpen_inter_preimage ?_ hU ContinuousLinearEquiv.isOpen
    intro p hp
    exact ((hGU p hp).fderiv_right (m := 0) (by simp)).continuousAt.continuousWithinAt
  have hV0 : (φ x, (0 : ℝ)) ∈ V := ⟨hp0, B, hG0.fderiv.symm⟩
  let e' := e.restrOpen V hV
  have he's : e'.source = e.source ∩ V := e.restrOpen_source V hV
  have he'c : (e' : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin m)) = G := hecoe
  have hsymm : ∀ y ∈ e'.target, ContDiffAt ℝ ∞ e'.symm y := by
    intro y hy
    have h1 := e'.map_target hy
    rw [he's] at h1
    obtain ⟨-, h1U, B', hB'⟩ := h1
    refine e'.contDiffAt_symm (f₀' := B') hy ?_ ?_
    · rw [he'c, hB']
      exact ((hGU _ h1U).differentiableAt (by simp)).hasFDerivAt
    · rw [he'c]; exact hGU _ h1U
  let ψ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m)) :=
    e'.symm.transHomeomorph B.toHomeomorph
  have hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 m) ∞ (EuclideanSpace ℝ (Fin m)) := by
    refine StructureGroupoid.mem_maximalAtlas_of_mem_groupoid _ ?_
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
    constructor
    · simp only [contDiffPregroupoid, mfld_simps]
      intro y hy
      exact (B.contDiff.contDiffAt.comp y (hsymm y hy)).contDiffWithinAt
    · simp only [contDiffPregroupoid, mfld_simps]
      intro y hy
      have hy' : B.symm y ∈ e'.source := hy
      rw [he's] at hy'
      have h5 : ContDiffAt ℝ ∞ (fun z => G (B.symm z)) y :=
        ContDiffAt.comp (g := G) y (hGU _ hy'.2.1) B.symm.contDiff.contDiffAt
      exact h5.contDiffWithinAt
  let W : Set (EuclideanSpace ℝ (Fin n)) := (fun u => (u, (0 : ℝ))) ⁻¹' e'.source
  have hW : IsOpen W := e'.open_source.preimage (by fun_prop)
  let s : Set M := φ.source ∩ φ ⁻¹' W
  have hs : IsOpen s := φ.isOpen_inter_preimage hW
  have hxe : (φ x, (0 : ℝ)) ∈ e'.source := by rw [he's]; exact ⟨he0, hV0⟩
  refine Manifold.IsImmersionAtOfComplement.mk_of_continuousAt hι.continuous.continuousAt B
    (φ.restr s) ψ ?_ ?_ ?_ hψ ?_
  · rw [φ.restr_source, hs.interior_eq]; exact ⟨hxs, hxs, hxe⟩
  · have : G (φ x, 0) = ι x := by
      show ι (φ.symm (φ x)) + B (0, 0) = ι x
      rw [φ.left_inv hxs, Prod.mk_zero_zero, map_zero, add_zero]
    show ι x ∈ e'.target
    rw [← this, ← he'c]
    exact e'.map_source hxe
  · exact restr_mem_maximalAtlas _ (IsManifold.chart_mem_maximalAtlas x) hs
  · intro u hu
    have hu' : u ∈ φ.target ∧ φ.symm u ∈ s := by
      simpa [hs.interior_eq, mfld_simps] using hu
    have hu2 : (u, (0 : ℝ)) ∈ e'.source := by
      have := hu'.2.2
      simp only [Set.mem_preimage, φ.right_inv hu'.1, W] at this
      exact this
    have h6 : ι (φ.symm u) = e' (u, 0) := by
      rw [he'c]
      show _ = ι (φ.symm u) + B (0, 0)
      rw [Prod.mk_zero_zero, map_zero, add_zero]
    show B (e'.symm (ι (φ.symm u))) = B (u, 0)
    rw [h6, e'.left_inv hu2]

end Immersion

section Circle

instance factTwo : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) := ⟨by simp⟩

abbrev Circ : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1

lemma circ_smooth : ContMDiff (𝓡 1) (𝓡 2) ∞ ((↑) : Circ → EuclideanSpace ℝ (Fin 2)) :=
  contMDiff_coe_sphere

lemma circ_range (x : Circ) : (J (n := 1) ((↑) : Circ → EuclideanSpace ℝ (Fin 2)) x).range =
    (Submodule.span ℝ {(x : EuclideanSpace ℝ (Fin 2))})ᗮ :=
  range_mvfderiv_subtypeVal x

lemma circ_embedding : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞
    ((↑) : Circ → EuclideanSpace ℝ (Fin 2)) := by
  refine ⟨Manifold.IsImmersionOfComplement.isImmersion (F := ℝ) fun x => ?_,
    Topology.IsEmbedding.subtypeVal⟩
  have hx : ‖(x : EuclideanSpace ℝ (Fin 2))‖ = 1 := by simp
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    fderiv ℝ (Fc ((↑) : Circ → EuclideanSpace ℝ (Fin 2)) x) (chartAt (EuclideanSpace ℝ (Fin 1)) x x)
  have hL : ∀ u, L u = J (n := 1) ((↑) : Circ → EuclideanSpace ℝ (Fin 2)) x u := fun u =>
    (J_eq circ_smooth x u).symm
  have hLinj : Function.Injective L := by
    have := injective_mvfderiv_subtypeVal_sphere (n := 1) x
    intro u u' h
    rw [hL, hL] at h
    exact this h
  let T : (EuclideanSpace ℝ (Fin 1) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    L.coprod (ContinuousLinearMap.toSpanSingleton ℝ (x : EuclideanSpace ℝ (Fin 2)))
  have hT : ∀ p, T p = L p.1 + p.2 • (x : EuclideanSpace ℝ (Fin 2)) := fun p => by simp [T]
  have horth : ∀ u, inner ℝ (x : EuclideanSpace ℝ (Fin 2)) (L u) = 0 := fun u => by
    have h1 : L u ∈ (Submodule.span ℝ {(x : EuclideanSpace ℝ (Fin 2))})ᗮ := by
      rw [← circ_range, hL]; exact ⟨u, rfl⟩
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 h1
  have hTinj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    rw [hT] at hp
    have h2 : p.2 = 0 := by
      have := congrArg (fun z => inner ℝ (x : EuclideanSpace ℝ (Fin 2)) z) hp
      simpa [inner_add_right, horth, inner_smul_right, hx] using this
    have h1 : p.1 = 0 := by
      rw [h2, zero_smul, add_zero] at hp
      exact hLinj (by simpa using hp)
    exact Prod.ext h1 h2
  let B0 : (EuclideanSpace ℝ (Fin 1) × ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearEquiv.ofInjectiveOfFinrankEq T.toLinearMap hTinj (by simp)
  refine immersion_of_complement circ_smooth x B0.toContinuousLinearEquiv fun u => ?_
  show T (u, 0) = L u
  rw [hT]; simp

noncomputable def g (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  Real.cos t • EuclideanSpace.single 0 1 + Real.sin t • EuclideanSpace.single 1 1

lemma g_norm (t : ℝ) : ‖g t‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_two]
  simp [g]

lemma g_smooth : ContDiff ℝ ∞ g := by
  unfold g
  exact (Real.contDiff_cos.smul contDiff_const).add (Real.contDiff_sin.smul contDiff_const)

lemma g_deriv : deriv g = fun t => -Real.sin t • EuclideanSpace.single 0 1 +
    Real.cos t • EuclideanSpace.single 1 1 := by
  ext1 t
  exact (((Real.hasDerivAt_cos t).smul_const _).add ((Real.hasDerivAt_sin t).smul_const _)).deriv

lemma g_deriv2 (t : ℝ) : iteratedDeriv 2 g t = -g t := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, g_deriv]
  have := (((Real.hasDerivAt_sin t).neg.smul_const
    (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add
    ((Real.hasDerivAt_cos t).smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))).deriv
  refine Eq.trans this ?_
  simp only [g, neg_smul]; abel

noncomputable def γ (t : ℝ) : Circ := ⟨g t, by simp [g_norm]⟩

lemma γ_smooth : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ γ :=
  ContMDiff.codRestrict_sphere g_smooth.contMDiff _

lemma inner01 : inner ℝ (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2))
    (EuclideanSpace.single 1 1) = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp

lemma g_inner (t : ℝ) : inner ℝ (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2)) (g t) =
    Real.sin t := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [g]

lemma g_zero : g 0 = EuclideanSpace.single 0 1 := by simp [g]

lemma no_formula : ¬ RemainderFormula := by
  intro H
  have h1 : (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2)) ∈
      (J (n := 1) ((↑) : Circ → EuclideanSpace ℝ (Fin 2)) (γ 0)).range := by
    rw [circ_range, Submodule.mem_orthogonal_singleton_iff_inner_right]
    show inner ℝ (g 0) _ = 0
    rw [g_zero]; exact inner01
  have h1' := h1
  obtain ⟨v, hv⟩ := h1
  have hv' : J (n := 1) ((↑) : Circ → EuclideanSpace ℝ (Fin 2)) (γ 0) v =
    EuclideanSpace.single 1 1 := hv
  obtain ⟨C, hC, h⟩ := H 2 1 Circ (↑) circ_embedding (γ 0) v (by rw [hv']; simp)
  obtain ⟨w, -, hw⟩ := h (C / 2) (by linarith) (by linarith) (γ (C / 2))
    ⟨-1, C, γ, ⟨by norm_num, hC⟩, ⟨by linarith, by linarith⟩,
      ⟨γ_smooth.contMDiffOn, fun s _ => by
        rw [circ_range]
        refine Submodule.le_orthogonal_orthogonal _ ?_
        show iteratedDeriv 2 g s ∈ _
        rw [g_deriv2]
        exact neg_mem (Submodule.mem_span_singleton_self _)⟩, rfl, by
        rw [hv']
        show deriv g 0 = _
        rw [g_deriv]; simp, rfl⟩
  have h2 : Q (n := 1) ((↑) : Circ → EuclideanSpace ℝ (Fin 2)) (γ 0) w ∈
      (J (n := 1) ((↑) : Circ → EuclideanSpace ℝ (Fin 2)) (γ 0)).rangeᗮ :=
    Submodule.starProjection_apply_mem _ _
  have h3 := Submodule.inner_right_of_mem_orthogonal h1' h2
  rw [hv'] at hw
  have h4 := congrArg
    (fun z => inner ℝ (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2)) z) hw
  simp only [inner_add_right, inner_smul_right, h3] at h4
  have h6 : inner ℝ (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace.single 1 1) = (1 : ℝ) := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp
  have h7 : inner ℝ (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2))
      ((γ (C / 2) : Circ) : EuclideanSpace ℝ (Fin 2)) = Real.sin (C / 2) := g_inner _
  have h8 : inner ℝ (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2))
      ((γ 0 : Circ) : EuclideanSpace ℝ (Fin 2)) = 0 := (g_inner 0).trans Real.sin_zero
  rw [h6, h7, h8] at h4
  have h5 := Real.sin_lt (x := C / 2) (by linarith)
  linarith

end Circle

end OMA.P_mo_384150_c2

theorem OMA.solution : type_of% @OMA.S_mo_384150_c2.main := by
  exact ⟨OMA.P_mo_384150_c2.no_formula, OMA.P_mo_384150_c2.bound⟩
