import OMAStatements.S_mo_405127_c2

open MeasureTheory OMA.S_mo_405127_c2
namespace OMA.P_mo_405127_c2

lemma schur {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    [Nontrivial W] (T : W →L[ℂ] W) (hT : IsStarNormal T)
    (h : ∀ K : Submodule ℂ W, IsClosed (K : Set W) →
      (∀ B : W →L[ℂ] W, Commute T B → Commute (star T) B → ∀ x ∈ K, B x ∈ K) → K = ⊥ ∨ K = ⊤) :
    ∃ c : ℂ, ∀ x, T x = c • x := by
  obtain ⟨a, ha⟩ := spectrum.nonempty T
  by_cases hs : ∀ b ∈ spectrum ℂ T, b = a
  · refine ⟨a, fun x => ?_⟩
    have h1 : T = algebraMap ℂ (W →L[ℂ] W) a := by
      conv_lhs => rw [← cfc_id ℂ T]
      rw [← cfc_const a T]
      exact cfc_congr (fun z hz => hs z hz)
    conv_lhs => rw [h1]
    simp [Algebra.algebraMap_eq_smul_one]
  · push Not at hs
    obtain ⟨b, hb, hab⟩ := hs
    exfalso
    have hr : 0 < dist b a := dist_pos.2 hab
    let f : ℂ → ℂ → ℂ := fun c z => ((max 0 (dist b a / 2 - dist z c) : ℝ) : ℂ)
    have hf : ∀ c, Continuous (f c) := fun c => by fun_prop
    have hne : ∀ c ∈ spectrum ℂ T, cfc (f c) T ≠ 0 := by
      intro c hc h0
      have h1 : f c c ∈ spectrum ℂ (cfc (f c) T) := by
        rw [cfc_map_spectrum (f c) T hT (hf c).continuousOn]
        exact ⟨c, hc, rfl⟩
      rw [h0, spectrum.zero_eq] at h1
      simp only [f, dist_self, sub_zero, Set.mem_singleton_iff, Complex.ofReal_eq_zero] at h1
      rw [max_eq_right (by positivity)] at h1
      linarith
    have hmul : cfc (f a) T * cfc (f b) T = 0 := by
      rw [← cfc_mul (f a) (f b) T (hf a).continuousOn (hf b).continuousOn]
      have : (fun x => f a x * f b x) = fun _ => 0 := by
        funext z
        have := dist_triangle_left b a z
        simp only [f, ← Complex.ofReal_mul, Complex.ofReal_eq_zero, mul_eq_zero]
        rcases le_total (dist b a / 2) (dist z a) with h | h
        · left; exact max_eq_left (by linarith)
        · right; exact max_eq_left (by linarith)
      rw [this]; simp
    rcases h (LinearMap.ker (cfc (f a) T : W →L[ℂ] W).toLinearMap)
      (ContinuousLinearMap.isClosed_ker _) (by
        intro B h1 h2 x hx
        have := h1.cfc h2 (f a)
        have h3 := congrArg (fun L : W →L[ℂ] W => L x) this.eq
        simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hx ⊢
        simpa [hx] using h3) with h | h
    · apply hne b hb
      ext x
      have h3 : (cfc (f b) T) x ∈ LinearMap.ker (cfc (f a) T : W →L[ℂ] W).toLinearMap := by
        have h3 := congrArg (fun L : W →L[ℂ] W => L x) hmul
        simpa using h3
      rw [h] at h3
      simpa using h3
    · apply hne a ha
      ext x
      have h3 : x ∈ LinearMap.ker (cfc (f a) T : W →L[ℂ] W).toLinearMap := by rw [h]; trivial
      simpa using h3

noncomputable abbrev H := Lp ℂ 2 (volume : Measure ℝ)
instance instInv : SMulInvariantMeasure (Multiplicative ℝ) ℝ volume :=
  ⟨fun c _ _ => measure_preimage_add volume (Multiplicative.toAdd c) _⟩

instance instMeas : MeasurableConstSMul (Multiplicative ℝ) ℝ :=
  ⟨fun c => measurable_const_add (Multiplicative.toAdd c)⟩

instance instCont : ContinuousSMul (Multiplicative ℝ) ℝ :=
  ⟨(continuous_toAdd.comp continuous_fst).add continuous_snd⟩

instance instTG : IsTopologicalGroup (DomMulAct (Multiplicative ℝ)) where
  continuous_mul := DomMulAct.continuous_mk.comp
    ((DomMulAct.continuous_mk_symm.comp continuous_snd).mul
      (DomMulAct.continuous_mk_symm.comp continuous_fst))
  continuous_inv := DomMulAct.continuous_mk.comp DomMulAct.continuous_mk_symm.inv

abbrev R := DomMulAct (Multiplicative ℝ)

noncomputable def rho : Representation ℂ R H where
  toFun g := DistribSMul.toLinearMap ℂ H g
  map_one' := by ext1 x; simp
  map_mul' a b := by ext1 x; simp [mul_smul]

lemma rho_apply (g : R) (v : H) : rho g v = g • v := rfl

lemma rho_cont : Continuous (fun p : R × H => rho p.1 p.2) := by
  simp only [rho_apply]
  have : Fact ((1:ENNReal) ≤ 2) := ⟨by norm_num⟩
  have : Fact ((2:ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  letI : MeasurableSpace (Multiplicative ℝ) := borel _
  haveI : BorelSpace (Multiplicative ℝ) := ⟨rfl⟩
  exact continuous_smul

lemma rho_norm (g : R) (v : H) : ‖rho g v‖ = ‖v‖ := by
  rw [rho_apply]; exact DomMulAct.norm_smul_Lp g v

lemma rho_ae (t : ℝ) (v : H) :
    (rho (DomMulAct.mk (Multiplicative.ofAdd t)) v : ℝ → ℂ) =ᵐ[volume] fun x => v (t + x) := by
  rw [rho_apply]; exact DomMulAct.smul_Lp_ae_eq _ v

lemma eq_zero_of_periodic (φ : ℝ → ENNReal) (hfin : ∫⁻ x, φ x ≠ ⊤)
    (hper : (fun x => φ (1 + x)) =ᵐ[volume] φ) : ∫⁻ x, φ x = 0 := by
  have hstep : ∀ n : ℤ, ∫⁻ x in Set.Ioc (n : ℝ) (n + 1), φ x
      = ∫⁻ x in Set.Ioc ((n + 1 : ℤ) : ℝ) ((n + 1 : ℤ) + 1), φ x := by
    intro n
    rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc,
      ← lintegral_add_left_eq_self (μ := volume)
        ((Set.Ioc ((n + 1 : ℤ) : ℝ) ((n + 1 : ℤ) + 1)).indicator φ) 1]
    apply lintegral_congr_ae
    filter_upwards [hper] with x hx
    simp only [Set.indicator_apply, Set.mem_Ioc, hx]
    push_cast
    congr 1
    apply propext
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hall : ∀ n : ℤ, ∫⁻ x in Set.Ioc (n : ℝ) (n + 1), φ x
      = ∫⁻ x in Set.Ioc ((0 : ℤ) : ℝ) ((0 : ℤ) + 1), φ x := by
    intro n
    induction n using Int.induction_on with
    | zero => rfl
    | succ i ih => rw [← hstep, ih]
    | pred i ih =>
      rw [hstep, ← ih]
      simp
  have hsum : ∫⁻ x, φ x = ∑' n : ℤ, ∫⁻ x in Set.Ioc (n : ℝ) (n + 1), φ x := by
    rw [← lintegral_iUnion (fun n => measurableSet_Ioc) (Set.pairwise_disjoint_Ioc_intCast ℝ),
      iUnion_Ioc_intCast, Measure.restrict_univ]
  rw [tsum_congr hall] at hsum
  by_contra h0
  apply hfin
  rw [hsum]
  apply ENNReal.tsum_const_eq_top_of_ne_zero
  intro h1
  apply h0
  rw [hsum, h1]
  simp

lemma eq_zero_of_eigen (f : H) (c : ℂ)
    (h : rho (DomMulAct.mk (Multiplicative.ofAdd (1 : ℝ))) f = c • f) : f = 0 := by
  by_contra hf
  have hc : ‖c‖ = 1 := by
    have h1 := congrArg norm h
    rw [rho_norm, norm_smul] at h1
    have : ‖f‖ ≠ 0 := norm_ne_zero_iff.2 hf
    field_simp at h1
    exact h1.symm
  have hI : Integrable (fun x => ‖f x‖ ^ 2) := by
    simpa using (Lp.memLp f).integrable_norm_pow (by norm_num)
  have h0 := eq_zero_of_periodic (fun x => ‖‖f x‖ ^ 2‖ₑ) hI.hasFiniteIntegral.ne (by
    have h1 := rho_ae 1 f
    rw [h] at h1
    filter_upwards [h1, Lp.coeFn_smul c f] with x h2 h3
    have h4 : f (1 + x) = c * f x := by rw [← h2, h3]; rfl
    simp [h4, hc])
  rw [lintegral_eq_zero_iff' hI.aestronglyMeasurable.enorm] at h0
  apply hf
  rw [Lp.eq_zero_iff_ae_eq_zero]
  filter_upwards [h0] with x hx
  simpa using hx

lemma rho_inner (g : R) (x y : H) : inner ℂ (rho g x) (rho g y) = inner ℂ x y :=
  LinearIsometry.inner_map_map (⟨rho g, rho_norm g⟩ : H →ₗᵢ[ℂ] H) x y

lemma rho_inv (g : R) (x : H) : rho g (rho g⁻¹ x) = x := by
  simp only [rho_apply, smul_inv_smul]

lemma rho_inv' (g : R) (x : H) : rho g⁻¹ (rho g x) = x := by
  simp only [rho_apply, inv_smul_smul]

lemma rho_comm (g h : R) (x : H) : rho g (rho h x) = rho h (rho g x) := by
  simp only [rho_apply, smul_smul, mul_comm]

noncomputable def T (W : Submodule ℂ H) (hW : ∀ g : R, ∀ v ∈ W, rho g v ∈ W) (g : R) :
    W →L[ℂ] W :=
  ((((⟨rho g, rho_norm g⟩ : H →ₗᵢ[ℂ] H).toContinuousLinearMap).comp W.subtypeL).codRestrict W
    (fun x => hW g x x.2))

lemma T_coe (W : Submodule ℂ H) (hW : ∀ g : R, ∀ v ∈ W, rho g v ∈ W) (g : R) (x : W) :
    (T W hW g x : H) = rho g x := rfl

lemma no_irred (W : Submodule ℂ H) : ¬ IsTopIrreducible rho W := by
  rintro ⟨⟨hcl, hW⟩, hne, hirr⟩
  have : CompleteSpace W := hcl.completeSpace_coe
  have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.2 hne
  have hcomm : ∀ g h, Commute (T W hW g) (T W hW h) := by
    intro g h
    ext1 x
    apply Subtype.ext
    exact rho_comm g h x
  have hstar : ∀ g, star (T W hW g) = T W hW g⁻¹ := by
    intro g
    symm
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.eq_adjoint_iff]
    intro x y
    rw [Submodule.coe_inner, Submodule.coe_inner, T_coe, T_coe, ← rho_inner g, rho_inv]
  obtain ⟨c, hc⟩ := schur (T W hW (DomMulAct.mk (Multiplicative.ofAdd (1 : ℝ))))
    ⟨by rw [hstar]; exact hcomm _ _⟩ (by
      intro K hK hB
      have hU : IsTopSubrep rho (K.map W.subtype) := by
        refine ⟨?_, ?_⟩
        · rw [Submodule.map_coe]
          exact hcl.isClosedEmbedding_subtypeVal.isClosedMap _ hK
        · rintro g _ ⟨x, hx, rfl⟩
          exact ⟨T W hW g x, hB _ (hcomm _ _) (by rw [hstar]; exact hcomm _ _) x hx, rfl⟩
      rcases hirr _ hU (Submodule.map_subtype_le W K) with h | h
      · left
        exact Submodule.map_injective_of_injective W.injective_subtype (by rw [h, Submodule.map_bot])
      · right
        rw [eq_top_iff]
        rintro x -
        have hx : (x : H) ∈ K.map W.subtype := by rw [h]; exact x.2
        obtain ⟨y, hy, hyx⟩ := hx
        have : y = x := Subtype.ext hyx
        exact this ▸ hy)
  obtain ⟨x, hx⟩ := exists_ne (0 : W)
  apply hx
  apply Subtype.ext
  exact eq_zero_of_eigen (x : H) c (congrArg Subtype.val (hc x))

lemma compl : HasTopComplements rho := by
  rintro W ⟨hcl, hW⟩
  have : CompleteSpace W := hcl.completeSpace_coe
  refine ⟨Wᗮ, ⟨Submodule.isClosed_orthogonal W, ?_⟩,
    Submodule.isCompl_orthogonal W⟩
  intro g v hv
  rw [Submodule.mem_orthogonal] at hv ⊢
  intro u hu
  rw [← rho_inner g⁻¹, rho_inv']
  exact hv _ (hW _ u hu)

lemma nontriv : Nontrivial H := by
  refine ⟨indicatorConstLp 2 (measurableSet_Icc (a := (0 : ℝ)) (b := 1)) (by simp) (1 : ℂ), 0, ?_⟩
  rw [← norm_ne_zero_iff, norm_indicatorConstLp (by norm_num) (by norm_num)]
  simp

lemma infdim : ¬ FiniteDimensional ℂ H := by
  intro hfd
  have := nontriv
  obtain ⟨W, hW⟩ := exists_minimal_of_wellFoundedLT
    (fun W : Submodule ℂ H => IsTopSubrep rho W ∧ W ≠ ⊥)
    ⟨⊤, ⟨by simp, fun _ _ _ => trivial⟩, top_ne_bot⟩
  refine no_irred W ⟨hW.prop.1, hW.prop.2, fun U hU hle => ?_⟩
  by_cases h : U = ⊥
  · exact Or.inl h
  · exact Or.inr (hW.eq_of_le ⟨hU, h⟩ hle)

end OMA.P_mo_405127_c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_405127_c2.main) := by
  intro h
  have := OMA.P_mo_405127_c2.nontriv
  obtain ⟨ι, W, h1, -, h3⟩ := (h OMA.P_mo_405127_c2.R OMA.P_mo_405127_c2.H OMA.P_mo_405127_c2.rho
    OMA.P_mo_405127_c2.infdim OMA.P_mo_405127_c2.rho_cont).2 OMA.P_mo_405127_c2.compl
  have : IsEmpty ι := ⟨fun i => OMA.P_mo_405127_c2.no_irred _ (h1 i)⟩
  rw [iSup_of_empty, IsClosed.submodule_topologicalClosure_eq (by simp)] at h3
  exact bot_ne_top h3
