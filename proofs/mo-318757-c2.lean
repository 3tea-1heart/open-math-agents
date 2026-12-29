import OMAStatements.S_mo_318757_c2
namespace OMA.P_mo_318757_c2
open scoped Manifold ContDiff Topology

section Calc
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma extDeriv_one {β : E → (E →L[ℝ] ℝ)} {y : E} (hβ : DifferentiableAt ℝ β y) (a b : E) :
    extDeriv (fun z : E => ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1) (β z)) y ![a, b]
      = fderiv ℝ β y a b - fderiv ℝ β y b a := by
  have h1 : DifferentiableAt ℝ
      (fun z : E => ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1) (β z)) y :=
    ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)).differentiableAt).comp y hβ
  have h2 : ∀ c : E, fderiv ℝ (fun z => β z c) y = (fderiv ℝ β y).flip c := by
    intro c
    ext v
    rw [fderiv_clm_apply hβ (differentiableAt_const c)]
    simp
  rw [extDeriv_apply h1]
  simp [Fin.sum_univ_two, Fin.removeNth, h2, sub_eq_add_neg]

lemma second_nonneg {f : E → ℝ} {y : E} (hf : ContDiffAt ℝ 2 f y)
    (h0 : ∀ᶠ z in 𝓝 y, 0 ≤ f z) (hy : f y = 0) (a : E) : 0 ≤ fderiv ℝ (fderiv ℝ f) y a a := by
  by_contra hneg
  push Not at hneg
  have hmin : IsLocalMin f y := by
    filter_upwards [h0] with z hz
    rw [hy]; exact hz
  have hd0 : fderiv ℝ f y = 0 := hmin.fderiv_eq_zero
  have hl : Continuous (fun t : ℝ => y + t • a) := by fun_prop
  have hl' : ∀ t : ℝ, HasDerivAt (fun t : ℝ => y + t • a) a t := by
    intro t
    simpa using ((hasDerivAt_id t).smul_const a).const_add y
  have ht : Filter.Tendsto (fun t : ℝ => y + t • a) (𝓝 0) (𝓝 y) := by
    have := hl.tendsto 0
    simpa using this
  have hdiff : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ f z := by
    have := hf.eventually (by simp)
    filter_upwards [this] with z hz
    exact hz.differentiableAt (by norm_num)
  have e1 : deriv (fun t : ℝ => f (y + t • a)) =ᶠ[𝓝 0] fun t => fderiv ℝ f (y + t • a) a := by
    filter_upwards [ht.eventually hdiff] with t htt
    exact (htt.hasFDerivAt.comp_hasDerivAt t (hl' t)).deriv
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) y :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have e2 : deriv (deriv (fun t : ℝ => f (y + t • a))) 0 = fderiv ℝ (fderiv ℝ f) y a a := by
    rw [e1.deriv_eq]
    have hy0 : y + (0 : ℝ) • a = y := by simp
    have h3 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) y) (y + (0 : ℝ) • a) := by
      rw [hy0]; exact hfd.hasFDerivAt
    have h4 := h3.comp_hasDerivAt (0 : ℝ) (hl' 0)
    have h5 := h4.clm_apply (hasDerivAt_const (0 : ℝ) a)
    simpa using h5.deriv
  have hmax := isLocalMax_of_deriv_deriv_neg (f := fun t : ℝ => f (y + t • a)) (x₀ := 0)
    (by rw [e2]; exact hneg) (by rw [e1.self_of_nhds]; simp [hd0])
    ((hf.continuousAt.tendsto.comp ht).congr (fun _ => rfl) |> fun h => by
      simpa [ContinuousAt, Function.comp_def] using h)
  have e3 : (fun t : ℝ => f (y + t • a)) =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [hmax, ht.eventually h0] with t h1 h2
    simp only [zero_smul, add_zero, hy] at h1
    exact le_antisymm h1 h2
  have e4 : deriv (deriv (fun t : ℝ => f (y + t • a))) 0 = 0 := by
    rw [e3.deriv.deriv_eq]; simp
  rw [e2] at e4
  exact absurd e4 hneg.ne

lemma kernel_of_zero (B : E →L[ℝ] E →L[ℝ] ℝ) (hs : ∀ a b, B a b = B b a) (hp : ∀ a, 0 ≤ B a a)
    {a : E} (h : B a a = 0) (b : E) : B a b = 0 := by
  by_contra hne
  have := hp ((-(B b b + 1) / (2 * B a b)) • a + b)
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, h, hs b a] at this
  have h2 : (-(B b b + 1) / (2 * B a b)) * B a b = -(B b b + 1) / 2 := by field_simp
  nlinarith [hp b]

lemma calc_main [FiniteDimensional ℝ E] {f : E → ℝ} {K : E → (E →L[ℝ] E)} {y : E}
    (hf : ContDiffAt ℝ 2 f y) (hK : ContDiffAt ℝ 1 K y)
    (h0 : ∀ᶠ z in 𝓝 y, 0 ≤ f z) (hy : f y = 0) (hJ : ∀ a, K y (K y a) = -a)
    (hn : ∀ a, (∀ b, fderiv ℝ (fderiv ℝ f) y a b = 0) →
      (∀ b, fderiv ℝ (fderiv ℝ f) y (K y a) b = 0) → a = 0) :
    ∀ᶠ z in 𝓝 y, ∀ a : E, a ≠ 0 →
      0 < extDeriv (fun z : E => ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1)
        (-(fderiv ℝ f z).comp (K z))) z ![a, K z a] := by
  set β : E → (E →L[ℝ] ℝ) := fun z => -(fderiv ℝ f z).comp (K z) with hβdef
  have hmin : IsLocalMin f y := by
    filter_upwards [h0] with z hz
    rw [hy]; exact hz
  have hd0 : fderiv ℝ f y = 0 := hmin.fderiv_eq_zero
  have hf1 : ContDiffAt ℝ 1 (fderiv ℝ f) y := hf.fderiv_right (m := 1) (by norm_num)
  have hβ : ContDiffAt ℝ 1 β y := (hf1.clm_comp hK).neg
  have hβd : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ β z := by
    filter_upwards [hβ.eventually (by simp)] with z hz
    exact hz.differentiableAt (by norm_num)
  have hB : ContinuousAt (fderiv ℝ β) y :=
    (hβ.fderiv_right (m := 0) (by norm_num)).continuousAt
  have hform : ∀ a b, fderiv ℝ β y a b = - fderiv ℝ (fderiv ℝ f) y a (K y b) := by
    intro a b
    have h1 := (hf1.differentiableAt (by norm_num)).hasFDerivAt
    have h2 := (hK.differentiableAt (by norm_num)).hasFDerivAt
    have h3 := (h1.clm_comp h2).neg
    rw [show fderiv ℝ β y = _ from h3.fderiv]
    simp [hd0]
  have hsym : ∀ a b, fderiv ℝ (fderiv ℝ f) y a b = fderiv ℝ (fderiv ℝ f) y b a :=
    fun a b => (hf.isSymmSndFDerivAt (by simp)) a b
  have hpos : ∀ a, 0 ≤ fderiv ℝ (fderiv ℝ f) y a a := second_nonneg hf h0 hy
  have key : ∀ a, a ≠ 0 → 0 < fderiv ℝ β y a (K y a) - fderiv ℝ β y (K y a) a := by
    intro a ha
    rw [hform, hform, hJ]
    have h1 := hpos a
    have h2 := hpos (K y a)
    simp only [map_neg, neg_neg, sub_neg_eq_add]
    by_contra hc
    apply ha
    apply hn
    · exact kernel_of_zero _ hsym hpos (by linarith)
    · exact kernel_of_zero _ hsym hpos (by linarith)
  have hsph : ∀ᶠ z in 𝓝 y, ∀ a ∈ Metric.sphere (0 : E) 1,
      0 < fderiv ℝ β z a (K z a) - fderiv ℝ β z (K z a) a := by
    apply (isCompact_sphere (0 : E) 1).eventually_forall_of_forall_eventually
    intro a ha
    have hane : a ≠ 0 := by
      rintro rfl
      simp at ha
    have c1 : ContinuousAt (fun p : E × E => fderiv ℝ β p.1) (y, a) :=
      ContinuousAt.comp (f := Prod.fst) (g := fderiv ℝ β) hB continuousAt_fst
    have c2 : ContinuousAt (fun p : E × E => K p.1) (y, a) :=
      ContinuousAt.comp (f := Prod.fst) (g := K) hK.continuousAt continuousAt_fst
    have c3 : ContinuousAt (fun p : E × E => p.2) (y, a) := continuousAt_snd
    have c4 := c2.clm_apply c3
    have c5 := ((c1.clm_apply c3).clm_apply c4).sub ((c1.clm_apply c4).clm_apply c3)
    exact c5.eventually (lt_mem_nhds (key a hane))
  filter_upwards [hsph, hβd] with z hz hzd a ha
  rw [extDeriv_one hzd]
  have hna : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have := hz (‖a‖⁻¹ • a) (by simp [norm_smul, hna.ne'])
  simp only [map_smul, smul_apply, smul_eq_mul] at this
  have h2 : 0 < ‖a‖⁻¹ * (‖a‖⁻¹ * (fderiv ℝ β z a (K z a) - fderiv ℝ β z (K z a) a)) := by
    linarith
  have hi : 0 < ‖a‖⁻¹ := inv_pos.mpr hna
  exact (mul_pos_iff_of_pos_left hi).mp ((mul_pos_iff_of_pos_left hi).mp h2)

end Calc

section Mfd
open OMA.S_mo_318757_c2 Manifold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X]

/-- coordinate expression of a 1-form in the chart at `p` -/
noncomputable def G (α : X → (E →L[ℝ] ℝ)) (p : X) (y : E) : E →L[ℝ] ℝ :=
  (α ((extChartAt 𝓘(ℝ, E) p).symm y)).comp
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm y)

/-- derivative of the chart -/
noncomputable def D (p x : X) : E →L[ℝ] E :=
  mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p) x

/-- derivative of the inverse chart -/
noncomputable def Di (p : X) (y : E) : E →L[ℝ] E :=
  mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm y

variable [IsManifold 𝓘(ℝ, E) ∞ X]

lemma D_Di {p x : X} (hx : x ∈ (extChartAt 𝓘(ℝ, E) p).source) :
    (D p x).comp (Di p (extChartAt 𝓘(ℝ, E) p x)) = ContinuousLinearMap.id ℝ E := by
  have := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm' hx
  rw [modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ] at this
  exact this

lemma Di_D {p x : X} (hx : x ∈ (extChartAt 𝓘(ℝ, E) p).source) :
    (Di p (extChartAt 𝓘(ℝ, E) p x)).comp (D p x) = ContinuousLinearMap.id ℝ E := by
  have := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' hx
  rw [modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ] at this
  exact this

lemma mdiff_symm {p : X} {y : E} (hy : y ∈ (extChartAt 𝓘(ℝ, E) p).target) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (extChartAt 𝓘(ℝ, E) p).symm y :=
  (contMDiffOn_extChartAt_symm p).contMDiffAt ((isOpen_extChartAt_target p).mem_nhds hy)

lemma mdiff_chart {p x : X} (hx : x ∈ (extChartAt 𝓘(ℝ, E) p).source) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (extChartAt 𝓘(ℝ, E) p) x :=
  contMDiffAt_extChartAt' (by simpa using hx)

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
lemma G_chart (α : X → (E →L[ℝ] ℝ)) {p x : X} (hx : x ∈ (extChartAt 𝓘(ℝ, E) p).source) :
    G α p (extChartAt 𝓘(ℝ, E) p x) = (α x).comp (Di p (extChartAt 𝓘(ℝ, E) p x)) := by
  unfold G Di
  rw [(extChartAt 𝓘(ℝ, E) p).left_inv hx]

lemma extDeriv_chart (α : X → (E →L[ℝ] ℝ)) {p x : X}
    (hx : x ∈ (extChartAt 𝓘(ℝ, E) p).source)
    (hd : DifferentiableAt ℝ (G α p) (extChartAt 𝓘(ℝ, E) p x)) (v w : E) :
    extDerivOneForm (E := E) (X := X) α x v w
      = extDeriv (fun y : E => ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1) (G α p y))
        (extChartAt 𝓘(ℝ, E) p x) ![D p x v, D p x w] := by
  set φ := extChartAt 𝓘(ℝ, E) p with hφ
  set ψ := extChartAt 𝓘(ℝ, E) x with hψ
  have hxs : x ∈ ψ.source := mem_extChartAt_source x
  have hxt : ψ x ∈ ψ.target := mem_extChartAt_target x
  have hl : ψ.symm (ψ x) = x := ψ.left_inv hxs
  set τ : E → E := fun y => φ (ψ.symm y) with hτdef
  have hτx : τ (ψ x) = φ x := by simp only [hτdef, hl]
  have hev : ∀ᶠ y in 𝓝 (ψ x), y ∈ ψ.target ∧ ψ.symm y ∈ φ.source := by
    have h1 : ψ.target ∈ 𝓝 (ψ x) := (isOpen_extChartAt_target x).mem_nhds hxt
    have h2 : ContinuousAt ψ.symm (ψ x) := (mdiff_symm hxt).continuousAt
    have h3 : φ.source ∈ 𝓝 (ψ.symm (ψ x)) := by
      rw [hl]; exact (isOpen_extChartAt_source p).mem_nhds hx
    filter_upwards [h1, h2 h3] with y a b using ⟨a, b⟩
  have hτd : ∀ y, y ∈ ψ.target → ψ.symm y ∈ φ.source →
      fderiv ℝ τ y = (D p (ψ.symm y)).comp (Di x y) := by
    intro y hy1 hy2
    have := mfderiv_comp (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) (I'' := 𝓘(ℝ, E)) y
      ((mdiff_chart hy2).mdifferentiableAt (by simp))
      ((mdiff_symm hy1).mdifferentiableAt (by simp))
    rw [← mfderiv_eq_fderiv]
    exact this
  have hτc : ContDiffAt ℝ 2 τ (ψ x) := by
    have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ (ψ.symm (ψ x)) := by
      rw [hl]; exact mdiff_chart hx
    exact ((h1.comp (ψ x) (mdiff_symm hxt)).contDiffAt).of_le (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
  have hG : (fun y : E => ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1) (G α x y))
      =ᶠ[𝓝 (ψ x)] fun y => (ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1)
        (G α p (τ y))).compContinuousLinearMap (fderiv ℝ τ y) := by
    filter_upwards [hev] with y hy
    have h1 : G α x y = (G α p (τ y)).comp (fderiv ℝ τ y) := by
      rw [hτd y hy.1 hy.2, hτdef]
      simp only
      rw [G_chart α hy.2, ← ContinuousLinearMap.comp_assoc,
        ContinuousLinearMap.comp_assoc (α (ψ.symm y)), Di_D hy.2]
      rfl
    rw [h1]
    ext u
    simp
  have hdd : DifferentiableAt ℝ
      (fun y : E => ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1) (G α p y))
      (τ (ψ x)) := by
    rw [hτx]
    exact ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ)
      (0 : Fin 1)).differentiableAt).comp _ hd
  have hmain := extDeriv_pullback (r := 2) hdd hτc (by simp)
  have hvec : ∀ u : E, fderiv ℝ τ (ψ x) (D x x u) = D p x u := by
    intro u
    rw [hτd _ hxt (by rw [hl]; exact hx), hl]
    have := congrArg (fun T : E →L[ℝ] E => T u) (Di_D hxs)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at this ⊢
    rw [this]
  change extDeriv (fun y : E => ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1)
    (G α x y)) (ψ x) ![D x x v, D x x w] = _
  rw [hG.extDeriv_eq, hmain, hτx, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1
  ext i
  fin_cases i <;> simp [hvec]

/-- `J` in the chart at `p` -/
noncomputable def K (J : X → (E →L[ℝ] E)) (p : X) (y : E) : E →L[ℝ] E :=
  inTangentCoordinates 𝓘(ℝ, E) 𝓘(ℝ, E) (id : X → X) (id : X → X) J p
    ((extChartAt 𝓘(ℝ, E) p).symm y)

lemma K_chart (J : X → (E →L[ℝ] E)) {p x : X} (hx : x ∈ (extChartAt 𝓘(ℝ, E) p).source) :
    K J p (extChartAt 𝓘(ℝ, E) p x)
      = (D p x).comp ((J x).comp (Di p (extChartAt 𝓘(ℝ, E) p x))) := by
  have hx' : x ∈ (chartAt E p).source := by simpa using hx
  unfold K
  rw [(extChartAt 𝓘(ℝ, E) p).left_inv hx]
  have := inTangentCoordinates_eq_mfderiv_comp (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E))
    (f := (id : X → X)) (g := (id : X → X)) (ϕ := J) (x₀ := p) (x := x) hx' hx'
  rw [this, modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ]
  rfl

lemma K_apply (J : X → (E →L[ℝ] E)) {p x : X} (hx : x ∈ (extChartAt 𝓘(ℝ, E) p).source) (v : E) :
    K J p (extChartAt 𝓘(ℝ, E) p x) (D p x v) = D p x (J x v) := by
  rw [K_chart J hx]
  have := congrArg (fun T : E →L[ℝ] E => T v) (Di_D hx)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at this ⊢
  rw [this]

/-- differential of a function, with values in the model space dual -/
noncomputable def dE (ρ : X → ℝ) (x : X) : E →L[ℝ] ℝ := mvfderiv 𝓘(ℝ, E) ρ x

/-- the form `d^J ρ` with values in the model space dual -/
noncomputable def dJE (J : X → (E →L[ℝ] E)) (ρ : X → ℝ) : X → (E →L[ℝ] ℝ) :=
  dJ (E := E) (X := X) J ρ

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
lemma dJE_eq (J : X → (E →L[ℝ] E)) (ρ : X → ℝ) (x : X) :
    dJE J ρ x = -(dE ρ x).comp (J x) := rfl

lemma G_dJ (J : X → (E →L[ℝ] E)) {ρ : X → ℝ} {p x : X}
    (hx : x ∈ (extChartAt 𝓘(ℝ, E) p).source) (hρ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ρ x) :
    G (dJE J ρ) p (extChartAt 𝓘(ℝ, E) p x)
      = -(fderiv ℝ (ρ ∘ (extChartAt 𝓘(ℝ, E) p).symm) (extChartAt 𝓘(ℝ, E) p x)).comp
          (K J p (extChartAt 𝓘(ℝ, E) p x)) := by
  have hl := (extChartAt 𝓘(ℝ, E) p).left_inv hx
  have hy := (extChartAt 𝓘(ℝ, E) p).map_source hx
  have h1 : fderiv ℝ (ρ ∘ (extChartAt 𝓘(ℝ, E) p).symm) (extChartAt 𝓘(ℝ, E) p x)
      = (dE ρ x).comp (Di p (extChartAt 𝓘(ℝ, E) p x)) := by
    rw [← mfderiv_eq_fderiv]
    have := mfderiv_comp_of_eq (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) (I'' := 𝓘(ℝ, ℝ)) hρ
      ((mdiff_symm hy).mdifferentiableAt (by simp)) hl
    rw [hl] at this
    exact this
  rw [G_chart _ hx, h1, K_chart J hx, dJE_eq]
  ext u
  have := congrArg (fun T : E →L[ℝ] E => T (J x (Di p (extChartAt 𝓘(ℝ, E) p x) u))) (Di_D hx)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at this
  simp only [ContinuousLinearMap.comp_apply, neg_apply, this]

lemma key_lemma [FiniteDimensional ℝ E] (J : X → (E →L[ℝ] E)) (ρ : X → ℝ) (p : X) (T : Set E)
    (U : Set X) (hU : IsOpen U) (hpU : p ∈ U) (hρ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 ρ U)
    (h0 : ∀ x ∈ U, 0 ≤ ρ x) (hz : ρ p = 0) (hJ : ∀ v : E, J p (J p v) = -v)
    (hJs : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] E) ∞
      (fun x => inTangentCoordinates 𝓘(ℝ, E) 𝓘(ℝ, E) (id : X → X) (id : X → X) J p x) p)
    (hT : ∀ v : E, v ∈ T → J p v ∈ T → v = 0)
    (hn : ∀ v : E, (∀ w : E, fderiv ℝ (fderiv ℝ (ρ ∘ (extChartAt 𝓘(ℝ, E) p).symm))
      (extChartAt 𝓘(ℝ, E) p p) (D p p v) (D p p w) = 0) → v ∈ T) :
    ∀ᶠ x in 𝓝 p, x ∈ U ∧ ∀ v : E, v ≠ 0 →
      0 < extDerivOneForm (E := E) (X := X) (dJE J ρ) x v (J x v) := by
  have hps : p ∈ (extChartAt 𝓘(ℝ, E) p).source := mem_extChartAt_source p
  have hpt := mem_extChartAt_target (I := 𝓘(ℝ, E)) p
  have hl : (extChartAt 𝓘(ℝ, E) p).symm (extChartAt 𝓘(ℝ, E) p p) = p :=
    (extChartAt 𝓘(ℝ, E) p).left_inv hps
  have hsc : ContinuousAt (extChartAt 𝓘(ℝ, E) p).symm (extChartAt 𝓘(ℝ, E) p p) :=
    (mdiff_symm hpt).continuousAt
  have hUn : ∀ᶠ y in 𝓝 (extChartAt 𝓘(ℝ, E) p p), y ∈ (extChartAt 𝓘(ℝ, E) p).target ∧
      (extChartAt 𝓘(ℝ, E) p).symm y ∈ U := by
    have h2 : U ∈ 𝓝 ((extChartAt 𝓘(ℝ, E) p).symm (extChartAt 𝓘(ℝ, E) p p)) := by
      rw [hl]; exact hU.mem_nhds hpU
    filter_upwards [(isOpen_extChartAt_target p).mem_nhds hpt, hsc h2] with y a b using ⟨a, b⟩
  have hf : ContDiffAt ℝ 2 (ρ ∘ (extChartAt 𝓘(ℝ, E) p).symm) (extChartAt 𝓘(ℝ, E) p p) := by
    have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 ρ
        ((extChartAt 𝓘(ℝ, E) p).symm (extChartAt 𝓘(ℝ, E) p p)) := by
      rw [hl]; exact hρ.contMDiffAt (hU.mem_nhds hpU)
    exact (h1.comp _ ((mdiff_symm hpt).of_le (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)))).contDiffAt
  have hK : ContDiffAt ℝ 1 (K (X := X) J p) (extChartAt 𝓘(ℝ, E) p p) := by
    have h2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] E) ∞
        (fun x => inTangentCoordinates 𝓘(ℝ, E) 𝓘(ℝ, E) (id : X → X) (id : X → X) J p x)
        ((extChartAt 𝓘(ℝ, E) p).symm (extChartAt 𝓘(ℝ, E) p p)) := by
      rw [hl]; exact hJs
    exact ((h2.comp _ (mdiff_symm hpt)).contDiffAt).of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))
  have hDi : ∀ a : E, D p p (Di p (extChartAt 𝓘(ℝ, E) p p) a) = a := fun a =>
    congrArg (fun T : E →L[ℝ] E => T a) (D_Di hps)
  have hmain := calc_main hf hK
    (by filter_upwards [hUn] with y hy using h0 _ hy.2)
    (by simp only [Function.comp_apply, hl]; exact hz)
    (by
      intro a
      rw [← hDi a, K_apply J hps, K_apply J hps]
      have := hJ (Di p (extChartAt 𝓘(ℝ, E) p p) a)
      exact (congrArg (D p p) this).trans (map_neg _ _))
    (by
      intro a ha hb
      rw [← hDi a, K_apply J hps] at hb
      rw [← hDi a] at ha ⊢
      have hv := hT (Di p (extChartAt 𝓘(ℝ, E) p p) a) (hn _ fun w => ha _) (hn _ fun w => hb _)
      exact (congrArg (D p p) hv).trans (map_zero _))
  have hρd : ∀ x ∈ U, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ρ x := fun x hx =>
    (hρ.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by norm_num)
  have hGeq : ∀ᶠ y in 𝓝 (extChartAt 𝓘(ℝ, E) p p), G (dJE (E := E) (X := X) J ρ) p y
      = -(fderiv ℝ (ρ ∘ (extChartAt 𝓘(ℝ, E) p).symm) y).comp (K J p y) := by
    filter_upwards [hUn] with y hy
    have := G_dJ J ((extChartAt 𝓘(ℝ, E) p).map_target hy.1) (hρd _ hy.2)
    rwa [(extChartAt 𝓘(ℝ, E) p).right_inv hy.1] at this
  have hβd : ∀ᶠ y in 𝓝 (extChartAt 𝓘(ℝ, E) p p), DifferentiableAt ℝ
      (fun y => -(fderiv ℝ (ρ ∘ (extChartAt 𝓘(ℝ, E) p).symm) y).comp (K J p y)) y := by
    have hβ : ContDiffAt ℝ 1
        (fun y => -(fderiv ℝ (ρ ∘ (extChartAt 𝓘(ℝ, E) p).symm) y).comp (K (X := X) J p y))
        (extChartAt 𝓘(ℝ, E) p p) :=
      ((hf.fderiv_right (m := 1) (by norm_num)).clm_comp hK).neg
    filter_upwards [hβ.eventually (by simp)] with y hy
    exact hy.differentiableAt (by norm_num)
  have hpc : ContinuousAt (extChartAt 𝓘(ℝ, E) p) p := (mdiff_chart hps).continuousAt
  filter_upwards [(isOpen_extChartAt_source (I := 𝓘(ℝ, E)) p).mem_nhds hps, hU.mem_nhds hpU,
    hpc.eventually hmain, hpc.eventually hGeq.eventually_nhds, hpc.eventually hβd]
    with x hxs hxU hx1 hx2 hx3
  refine ⟨hxU, fun v hv => ?_⟩
  have hd : DifferentiableAt ℝ (G (dJE (E := E) (X := X) J ρ) p) (extChartAt 𝓘(ℝ, E) p x) :=
    hx3.congr_of_eventuallyEq hx2
  have hne : D p x v ≠ 0 := by
    intro h
    apply hv
    have := congrArg (fun T : E →L[ℝ] E => T v) (Di_D hxs)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at this
    rw [h, map_zero] at this
    exact this.symm
  have h1 := hx1 _ hne
  rw [K_apply J hxs] at h1
  have h2 := extDeriv_chart (dJE (E := E) (X := X) J ρ) hxs hd v (J x v)
  refine lt_of_lt_of_eq h1 (Eq.trans ?_ h2.symm)
  have h3 : (fun y : E => ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1)
      (G (dJE (E := E) (X := X) J ρ) p y)) =ᶠ[𝓝 (extChartAt 𝓘(ℝ, E) p x)]
      fun y => ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1)
        (-(fderiv ℝ (ρ ∘ (extChartAt 𝓘(ℝ, E) p).symm) y).comp (K J p y)) := by
    filter_upwards [hx2] with y hy
    rw [hy]
  rw [h3.extDeriv_eq]

end Mfd
end OMA.P_mo_318757_c2

open OMA.S_mo_318757_c2 OMA.P_mo_318757_c2 in
open scoped Manifold ContDiff Topology in
theorem OMA.solution : type_of% @OMA.S_mo_318757_c2.main := by
  intro E _ _ _ X _ _ _ F _ _ _ S _ _ _ J hJs hJ ι hι hT U ρ hU hιU hρ h0 hz hn
  have key : ∀ s, ∀ᶠ x in 𝓝 (ι s), x ∈ U ∧ StrictlyPshAt J ρ x := by
    intro s
    refine key_lemma (E := E) (X := X) J ρ (ι s)
      ((mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι s).range : Set (TangentSpace 𝓘(ℝ, E) (ι s))) U hU
      (hιU ⟨s, rfl⟩) hρ h0 (hz s) (hJ (ι s)) ?_ (hT s) (hn s)
    exact ((contMDiffAt_hom_bundle _).1 (hJs (ι s))).2
  refine ⟨interior {x | x ∈ U ∧ StrictlyPshAt J ρ x}, isOpen_interior, ?_, ?_, ?_⟩
  · rintro _ ⟨s, rfl⟩
    exact mem_interior_iff_mem_nhds.2 (key s)
  · exact fun x hx => (interior_subset hx).1
  · exact fun x hx => (interior_subset hx).2
