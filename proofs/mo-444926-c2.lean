import OMAStatements.S_mo_444926_c2

open MeasureTheory Set
namespace OMA.P_mo_444926_c2

/-- second derivative at `x` in directions `v`, `w` -/
noncomputable def fd2 {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : V → ℝ) (x v w : V) : ℝ :=
  fderiv ℝ (fderiv ℝ f) x v w

noncomputable def lap {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, fd2 f x (Pi.single i 1) (Pi.single i 1)

lemma fd2_comp {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (L : V →L[ℝ] E) (u : E → ℝ) (x v w : V) (hu : ContDiffAt ℝ 2 u (L x)) :
    fd2 (fun y => u (L y)) x v w = fd2 u (L x) (L v) (L w) := by
  unfold fd2
  have h1 : fderiv ℝ (fun y => u (L y)) =ᶠ[nhds x] fun y => (fderiv ℝ u (L y)).comp L := by
    have h := (hu.eventually (by simp))
    have h2 := L.continuous.continuousAt.eventually h
    filter_upwards [h2] with y hy
    exact ((hy.differentiableAt (by simp)).hasFDerivAt.comp y L.hasFDerivAt).fderiv
  rw [h1.fderiv_eq]
  have h3 : HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) (L x)) (L x) :=
    ((hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have h4 := (h3.comp x L.hasFDerivAt).clm_comp (hasFDerivAt_const L x)
  have h5 := h4.fderiv
  simp only [Function.comp_def] at h5
  rw [h5]
  simp

lemma green {m : ℕ} (a b : Fin (m+1) → ℝ) (hab : a ≤ b) (U φ : (Fin (m+1) → ℝ) → ℝ)
    (hU : ∀ x ∈ Icc a b, ContDiffAt ℝ 2 U x) (hφ : ContDiff ℝ 2 φ)
    (h0 : ∀ x ∈ Icc a b, ∀ i, (x i = a i ∨ x i = b i) → φ x = 0) :
    ∫ x in Icc a b, (U x * lap φ x - φ x * lap U x) =
      ∑ i : Fin (m+1), ((∫ x : Fin m → ℝ in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
          U (i.insertNth (b i) x) * fderiv ℝ φ (i.insertNth (b i) x) (Pi.single i 1)) -
        ∫ x : Fin m → ℝ in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
          U (i.insertNth (a i) x) * fderiv ℝ φ (i.insertNth (a i) x) (Pi.single i 1)) := by
  have hU1 : ∀ x ∈ Icc a b, HasFDerivAt U (fderiv ℝ U x) x := fun x hx =>
    ((hU x hx).differentiableAt (by simp)).hasFDerivAt
  have hU2 : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 (fderiv ℝ U) x := fun x hx =>
    (hU x hx).fderiv_right (m := 1) (by norm_num)
  have hU3 : ∀ x ∈ Icc a b, HasFDerivAt (fderiv ℝ U) (fderiv ℝ (fderiv ℝ U) x) x := fun x hx =>
    ((hU2 x hx).differentiableAt (by simp)).hasFDerivAt
  have hU4 : ∀ x ∈ Icc a b, ContinuousAt (fderiv ℝ (fderiv ℝ U)) x := fun x hx =>
    ((hU2 x hx).fderiv_right (m := 0) (by norm_num)).continuousAt
  have hp1 : ∀ x, HasFDerivAt φ (fderiv ℝ φ x) x := fun x =>
    (hφ.contDiffAt.differentiableAt (by simp)).hasFDerivAt
  have hp2 : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right (m := 1) (by norm_num)
  have hp3 : ∀ x, HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) x) x := fun x =>
    (hp2.contDiffAt.differentiableAt (by simp)).hasFDerivAt
  have hp4 : Continuous (fderiv ℝ (fderiv ℝ φ)) :=
    (hp2.fderiv_right (m := 0) (by norm_num)).continuous
  let e : Fin (m+1) → (Fin (m+1) → ℝ) := fun i => Pi.single i 1
  let f : Fin (m+1) → (Fin (m+1) → ℝ) → ℝ := fun i x =>
    U x * fderiv ℝ φ x (e i) - φ x * fderiv ℝ U x (e i)
  let ev : Fin (m+1) → (((Fin (m+1) → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ) := fun i =>
    ContinuousLinearMap.apply ℝ ℝ (e i)
  let f' : Fin (m+1) → (Fin (m+1) → ℝ) → (Fin (m+1) → ℝ) →L[ℝ] ℝ := fun i x =>
    (U x • ((ev i).comp (fderiv ℝ (fderiv ℝ φ) x)) + (fderiv ℝ φ x (e i)) • fderiv ℝ U x) -
    (φ x • ((ev i).comp (fderiv ℝ (fderiv ℝ U) x)) + (fderiv ℝ U x (e i)) • fderiv ℝ φ x)
  have hf : ∀ x ∈ Icc a b, ∀ i, HasFDerivAt (f i) (f' i x) x := by
    intro x hx i
    have h1 : HasFDerivAt (fun y => fderiv ℝ φ y (e i)) ((ev i).comp (fderiv ℝ (fderiv ℝ φ) x)) x :=
      (ev i).hasFDerivAt.comp x (hp3 x)
    have h2 : HasFDerivAt (fun y => fderiv ℝ U y (e i)) ((ev i).comp (fderiv ℝ (fderiv ℝ U) x)) x :=
      (ev i).hasFDerivAt.comp x (hU3 x hx)
    exact ((hU1 x hx).mul h1).sub ((hp1 x).mul h2)
  have hf'e : ∀ x, ∑ i, f' i x (e i) = U x * lap φ x - φ x * lap U x := by
    intro x
    simp only [lap, fd2, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [f', ev, e]
    ring
  have key := integral_divergence_of_hasFDerivAt_off_countable' a b hab f f' ∅ countable_empty
    (fun i x hx => (hf x hx i).continuousAt.continuousWithinAt)
    (fun x hx i => hf x ⟨fun j => (hx.1 j trivial).1.le, fun j => (hx.1 j trivial).2.le⟩ i) (by
      have : ContinuousOn (fun x => ∑ i, f' i x (e i)) (Icc a b) := by
        simp only [hf'e]
        have hl : ContinuousOn (fun x => lap U x) (Icc a b) := by
          unfold lap fd2
          refine continuousOn_finsetSum _ fun i _ => ?_
          intro x hx
          exact (((hU4 x hx).clm_apply continuousAt_const).clm_apply
            continuousAt_const).continuousWithinAt
        have hl2 : Continuous (fun x => lap φ x) := by
          unfold lap fd2
          fun_prop
        have hUc : ContinuousOn U (Icc a b) := fun x hx => (hU1 x hx).continuousAt.continuousWithinAt
        exact (hUc.mul hl2.continuousOn).sub (hφ.continuous.continuousOn.mul hl)
      exact this.integrableOn_compact isCompact_Icc)
  change ∫ x in Icc a b, ∑ i, f' i x (e i) = _ at key
  simp only [hf'e] at key
  rw [key]
  have hins : ∀ (i : Fin (m+1)) (c : ℝ), a i ≤ c → c ≤ b i →
      ∀ x ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove), (i.insertNth c x : Fin (m+1) → ℝ) ∈ Icc a b := by
    intro i c h1 h2 x hx
    rw [Fin.insertNth_mem_Icc]
    exact ⟨⟨h1, h2⟩, hx⟩
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  · refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
    simp only [f, e]
    rw [h0 _ (hins i _ (hab i) le_rfl x hx) i (Or.inr (by simp))]
    ring
  · refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
    simp only [f, e]
    rw [h0 _ (hins i _ le_rfl (hab i) x hx) i (Or.inl (by simp))]
    ring

lemma green_zero {m : ℕ} (a b : Fin (m+1) → ℝ) (ha : ∀ i, a i < 0) (hb : ∀ i, 0 < b i)
    (W φ : (Fin (m+1) → ℝ) → ℝ) (μ lam : ℝ) (hW : Continuous W)
    (hW0 : ∀ x, ¬ (∀ i, a i < x i ∧ x i < b i) → W x = 0)
    (hW2 : ∀ x, (∀ i, a i < x i ∧ x i < b i) → ContDiffAt ℝ 2 W x ∧ lap W x = - μ * W x)
    (hφ : ContDiff ℝ 2 φ) (hφl : ∀ x, lap φ x = - lam * φ x)
    (h0 : ∀ x ∈ Icc a b, ∀ i, (x i = a i ∨ x i = b i) → φ x = 0) :
    (μ - lam) * ∫ x in Icc a b, W x * φ x = 0 := by
  have hab : a ≤ b := fun i => ((ha i).trans (hb i)).le
  let F : ℝ → ℝ := fun r => (r ^ 2 * μ - lam) * ∫ x in Icc a b, W (r • x) * φ x
  let G : ℝ → ℝ := fun r => ∑ i : Fin (m+1), ((∫ x : Fin m → ℝ in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
          W (r • (i.insertNth (b i) x : Fin (m+1) → ℝ)) * fderiv ℝ φ (i.insertNth (b i) x) (Pi.single i 1)) -
        ∫ x : Fin m → ℝ in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
          W (r • (i.insertNth (a i) x : Fin (m+1) → ℝ)) * fderiv ℝ φ (i.insertNth (a i) x) (Pi.single i 1))
  have hφc := hφ.continuous
  have hφ' : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by simp)
  have hF : Continuous F := by
    refine Continuous.mul (by fun_prop) ?_
    refine continuous_parametric_integral_of_continuous ?_ isCompact_Icc
    simp only [Function.uncurry_def]
    fun_prop
  have hins : ∀ (i : Fin (m+1)) (c : ℝ), Continuous fun x : Fin m → ℝ => (i.insertNth c x : Fin (m+1) → ℝ) :=
    fun i c => Continuous.finInsertNth i continuous_const continuous_id
  have hfc : ∀ (i : Fin (m+1)) (c : ℝ), Continuous fun r : ℝ =>
      ∫ x : Fin m → ℝ in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
          W (r • (i.insertNth c x : Fin (m+1) → ℝ)) * fderiv ℝ φ (i.insertNth c x) (Pi.single i 1) := by
    intro i c
    refine continuous_parametric_integral_of_continuous ?_ isCompact_Icc
    simp only [Function.uncurry_def]
    have := (hins i c).comp (continuous_snd (X := ℝ))
    simp only [Function.comp_def] at this
    exact (hW.comp (continuous_fst.smul this)).mul ((hφ'.comp this).clm_apply continuous_const)
  have hG : Continuous G := continuous_finsetSum _ fun i _ => (hfc i _).sub (hfc i _)
  have hFG : EqOn F G (Ioo 0 1) := by
    intro r hr
    have hin : ∀ x ∈ Icc a b, ∀ i, a i < (r • x) i ∧ (r • x) i < b i := by
      intro x hx i
      have h1 := hx.1 i
      have h2 := hx.2 i
      have h3 := ha i
      have h4 := hb i
      simp only [Pi.smul_apply, smul_eq_mul]
      constructor <;> nlinarith [hr.1, hr.2]
    let L : (Fin (m+1) → ℝ) →L[ℝ] (Fin (m+1) → ℝ) := r • ContinuousLinearMap.id ℝ _
    have hg := green a b hab (fun x => W (L x)) φ
      (fun x hx => (ContDiffAt.comp x (hW2 _ (hin x hx)).1 L.contDiff.contDiffAt)) hφ h0
    change _ = G r at hg
    rw [← hg]
    change (r ^ 2 * μ - lam) * ∫ x in Icc a b, W (r • x) * φ x = _
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
    have h1 : lap (fun x => W (L x)) x = r ^ 2 * lap W (r • x) := by
      unfold lap
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [fd2_comp L W x _ _ (hW2 _ (hin x hx)).1]
      simp [L, fd2]
      ring
    rw [h1, (hW2 _ (hin x hx)).2, hφl]
    simp only [L, _root_.smul_apply, ContinuousLinearMap.id_apply]
    ring
  have h1 : F 1 = G 1 := by
    have := hFG.closure hF hG
    rw [closure_Ioo (by norm_num)] at this
    exact this ⟨by norm_num, le_rfl⟩
  have h2 : G 1 = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have : ∀ (c : ℝ), (c = a i ∨ c = b i) → ∀ x : Fin m → ℝ, W ((1:ℝ) • (i.insertNth c x : Fin (m+1) → ℝ)) = 0 := by
      intro c hc x
      refine hW0 _ fun h => ?_
      have := h i
      simp at this
      rcases hc with rfl | rfl
      · exact lt_irrefl _ this.1
      · exact lt_irrefl _ this.2
    simp only [this _ (Or.inl rfl), this _ (Or.inr rfl)]
    simp
  rw [h2] at h1
  simpa [F] using h1

/-- product of sines -/
noncomputable def S {n : ℕ} (w a : Fin n → ℝ) (k : Fin n → ℕ) (x : Fin n → ℝ) : ℝ :=
  ∏ i, Real.sin (k i * (w i * (x i - a i)))

lemma S_contDiff {n : ℕ} (w a : Fin n → ℝ) (k : Fin n → ℕ) (N : WithTop ℕ∞) : ContDiff ℝ N (S w a k) := by
  unfold S
  refine contDiff_prod fun i _ => ?_
  refine Real.contDiff_sin.comp ?_
  fun_prop

lemma fderiv_line {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x v : Fin n → ℝ) (g : ℝ) (hf : DifferentiableAt ℝ f x)
    (h : HasDerivAt (fun t : ℝ => f (x + t • v)) g 0) : fderiv ℝ f x v = g := by
  rw [← hf.lineDeriv_eq_fderiv]
  exact h.deriv

lemma S_line {n : ℕ} (w a : Fin n → ℝ) (k : Fin n → ℕ) (x : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    S w a k (x + t • Pi.single i 1) = Real.sin (k i * (w i * (x i + t - a i))) *
      ∏ j ∈ Finset.univ.erase i, Real.sin (k j * (w j * (x j - a j))) := by
  unfold S
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  congr 1
  · simp
  · refine Finset.prod_congr rfl fun j hj => ?_
    have : j ≠ i := Finset.ne_of_mem_erase hj
    simp [this]

lemma S_fderiv {n : ℕ} (w a : Fin n → ℝ) (k : Fin n → ℕ) (x : Fin n → ℝ) (i : Fin n) :
    fderiv ℝ (S w a k) x (Pi.single i 1) = (k i * w i) * Real.cos (k i * (w i * (x i - a i))) *
      ∏ j ∈ Finset.univ.erase i, Real.sin (k j * (w j * (x j - a j))) := by
  refine fderiv_line _ _ _ _ ((S_contDiff w a k 1).differentiable (by simp) x) ?_
  simp only [S_line]
  refine HasDerivAt.mul_const ?_ _
  have h1 : HasDerivAt (fun t : ℝ => (k i * (w i * (x i + t - a i)))) (k i * w i) 0 := by
    have := ((((hasDerivAt_id (0:ℝ)).const_add (x i)).sub_const (a i)).const_mul (w i)).const_mul (k i : ℝ)
    simpa using this
  have := h1.sin
  simp only [add_zero] at this
  exact this.congr_deriv (by ring)

lemma S_fd2 {n : ℕ} (w a : Fin n → ℝ) (k : Fin n → ℕ) (x : Fin n → ℝ) (i : Fin n) :
    fd2 (S w a k) x (Pi.single i 1) (Pi.single i 1) = - (k i * w i) ^ 2 * S w a k x := by
  unfold fd2
  have h1 : fderiv ℝ (fderiv ℝ (S w a k)) x (Pi.single i 1) (Pi.single i 1) =
      fderiv ℝ (fun y => fderiv ℝ (S w a k) y (Pi.single i 1)) x (Pi.single i 1) := by
    have hd : DifferentiableAt ℝ (fderiv ℝ (S w a k)) x :=
      ((S_contDiff w a k 2).fderiv_right (m := 1) (by norm_num)).differentiable (by simp) x
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [h1]
  refine fderiv_line _ _ _ _ ?_ ?_
  · exact ((((S_contDiff w a k 2).fderiv_right (m := 1) (by norm_num)).differentiable (by simp)) x).clm_apply
      (differentiableAt_const _)
  · simp only [S_fderiv]
    have hp : ∀ t : ℝ, ∏ j ∈ Finset.univ.erase i,
        Real.sin (k j * (w j * ((x + t • Pi.single i (1:ℝ) : Fin n → ℝ) j - a j))) =
        ∏ j ∈ Finset.univ.erase i, Real.sin (k j * (w j * (x j - a j))) := by
      intro t
      refine Finset.prod_congr rfl fun j hj => ?_
      have : j ≠ i := Finset.ne_of_mem_erase hj
      simp [this]
    simp only [hp]
    have h1 : HasDerivAt (fun t : ℝ => (k i * (w i * (x i + t - a i)))) (k i * w i) 0 := by
      have := ((((hasDerivAt_id (0:ℝ)).const_add (x i)).sub_const (a i)).const_mul (w i)).const_mul (k i : ℝ)
      simpa using this
    have h2 := (h1.cos.const_mul ((k i : ℝ) * w i)).mul_const
      (∏ j ∈ Finset.univ.erase i, Real.sin (k j * (w j * (x j - a j))))
    simp only [add_zero] at h2
    have h3 := S_line w a k x i 0
    simp only [zero_smul, add_zero] at h3
    rw [h3]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    exact h2.congr_deriv (by ring)

lemma S_lap {n : ℕ} (w a : Fin n → ℝ) (k : Fin n → ℕ) (x : Fin n → ℝ) :
    lap (S w a k) x = - (∑ i, (k i * w i) ^ 2) * S w a k x := by
  unfold lap
  simp only [S_fd2, ← Finset.sum_mul, Finset.sum_neg_distrib]

lemma S_face {n : ℕ} (w a b : Fin n → ℝ) (hw : ∀ i, w i * (b i - a i) = Real.pi) (k : Fin n → ℕ)
    (x : Fin n → ℝ) (i : Fin n) (h : x i = a i ∨ x i = b i) : S w a k x = 0 := by
  unfold S
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  rcases h with h | h
  · simp [h]
  · rw [h, hw, Real.sin_nat_mul_pi]

lemma cos_mul_S {n : ℕ} (w a : Fin n → ℝ) (k : Fin n → ℕ) (x : Fin n → ℝ) (j : Fin n) (q : ℕ)
    (hq : k j = q + 1) : Real.cos (w j * (x j - a j)) * S w a k x =
      (S w a (Function.update k j (q+2)) x + S w a (Function.update k j q) x) / 2 := by
  unfold S
  have hp : ∀ r : ℕ, ∏ i, Real.sin ((Function.update k j r i : ℕ) * (w i * (x i - a i))) =
      Real.sin (r * (w j * (x j - a j))) *
        ∏ i ∈ Finset.univ.erase j, Real.sin (k i * (w i * (x i - a i))) := by
    intro r
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    congr 1
    · simp
    · refine Finset.prod_congr rfl fun i hi => ?_
      simp [Finset.ne_of_mem_erase hi]
  rw [hp, hp, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), hq]
  have h1 : Real.sin (((q+2 : ℕ):ℝ) * (w j * (x j - a j))) + Real.sin ((q:ℝ) * (w j * (x j - a j)))
      = 2 * (Real.cos (w j * (x j - a j)) * Real.sin (((q+1 : ℕ):ℝ) * (w j * (x j - a j)))) := by
    set θ := w j * (x j - a j)
    have e1 : ((q+2 : ℕ):ℝ) * θ = ((q+1 : ℕ):ℝ) * θ + θ := by push_cast; ring
    have e2 : (q:ℝ) * θ = ((q+1 : ℕ):ℝ) * θ - θ := by push_cast; ring
    rw [e1, e2, Real.sin_add, Real.sin_sub]
    ring
  rw [← add_mul, h1]
  ring

lemma complete {n : ℕ} (w a b : Fin n → ℝ) (hw0 : ∀ i, 0 < w i) (hw : ∀ i, w i * (b i - a i) = Real.pi)
    (W : (Fin n → ℝ) → ℝ) (hW : Continuous W)
    (h : ∀ k : Fin n → ℕ, ∫ x in Icc a b, W x * S w a (fun i => k i + 1) x = 0) :
    ∀ x, (∀ i, a i < x i ∧ x i < b i) → W x = 0 := by
  let K := Icc a b
  have hall : ∀ k : Fin n → ℕ, ∫ x in Icc a b, W x * S w a k x = 0 := by
    intro k
    by_cases hk : ∃ i, k i = 0
    · obtain ⟨i, hi⟩ := hk
      have : ∀ x, S w a k x = 0 := fun x => Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
      simp [this]
    · push Not at hk
      have := h (fun i => k i - 1)
      have e : (fun i => k i - 1 + 1) = k := by
        funext i; have := hk i; omega
      rwa [e] at this
  have : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_Icc
  let ν : Measure K := volume.comap Subtype.val
  have hint : ∀ f : (Fin n → ℝ) → ℝ, ∫ x : K, f x ∂ν = ∫ x in Icc a b, f x := fun f =>
    integral_subtype_comap measurableSet_Icc f
  have hfin : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    simp only [ν]
    rw [comap_subtype_coe_apply measurableSet_Icc, Set.image_univ.trans Subtype.range_coe]
    exact (isCompact_Icc (a := a) (b := b)).measure_lt_top
  have hSc : ∀ k, Continuous (S w a k) := fun k => (S_contDiff w a k 0).continuous
  -- the functional
  let P : C(K, ℝ) → (Fin n → ℕ) → ℝ := fun g k => ∫ x : K, (W x * S w a k x) * g x ∂ν
  have hintg : ∀ (g : C(K, ℝ)), Integrable g ν := fun g =>
    g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)
  let T : (Fin n → ℕ) → C(K, ℝ) := fun k => ⟨fun x : K => W x * S w a k x, by
    have := hSc k
    fun_prop⟩
  have hintP : ∀ (g : C(K, ℝ)) k, Integrable (fun x : K => (W x * S w a k x) * g x) ν :=
    fun g k => hintg (T k * g)
  have hPc : ∀ k, Continuous fun g => P g k := by
    intro k
    have h1 : Continuous fun g : C(K, ℝ) => ∫ x, (ContinuousMap.toLp 1 ν ℝ (T k * g)) x ∂ν :=
      continuous_integral.comp ((ContinuousMap.toLp 1 ν ℝ).continuous.comp (continuous_const.mul continuous_id))
    convert h1 using 2 with g
    refine integral_congr_ae ?_
    filter_upwards [ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℝ) ν (T k * g)] with x hx
    rw [hx]
    rfl
  let c : Fin n → C(K, ℝ) := fun j => ⟨fun x : K => Real.cos (w j * (x.1 j - a j)),
    Real.continuous_cos.comp (continuous_const.mul
      (((continuous_apply j).comp continuous_subtype_val).sub continuous_const))⟩
  let A : Subalgebra ℝ C(K, ℝ) := Algebra.adjoin ℝ (range c)
  let N : Submodule ℝ C(K, ℝ) :=
    { carrier := {g | ∀ k, P g k = 0}
      zero_mem' := by intro k; simp [P]
      add_mem' := by
        intro g g' hg hg' k
        have : P (g + g') k = P g k + P g' k := by
          simp only [P]
          rw [← integral_add (hintP g k) (hintP g' k)]
          refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
          simp only [ContinuousMap.add_apply]; ring
        rw [this, hg k, hg' k, add_zero]
      smul_mem' := by
        intro r g hg k
        have : P (r • g) k = r * P g k := by
          simp only [P]
          rw [← integral_const_mul]
          refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
          simp only [ContinuousMap.smul_apply, smul_eq_mul]; ring
        rw [this, hg k, mul_zero] }
  have hAN : Subalgebra.toSubmodule A ≤ N := by
    rw [Algebra.adjoin_eq_span]
    refine Submodule.span_le.mpr ?_
    intro g hg
    refine Submonoid.closure_induction_left (motive := fun g _ => ∀ k, P g k = 0) ?_ ?_ hg
    · intro k
      simp only [P, ContinuousMap.one_apply, mul_one]
      rw [hint (fun x => W x * S w a k x)]
      exact hall k
    · rintro _ ⟨j, rfl⟩ g _ hg k
      rcases Nat.eq_zero_or_pos (k j) with h0 | h0
      · have : ∀ x, S w a k x = 0 := fun x => Finset.prod_eq_zero (Finset.mem_univ j) (by simp [h0])
        simp [P, this]
      · obtain ⟨q, hq⟩ : ∃ q, k j = q + 1 := ⟨k j - 1, by omega⟩
        have : P (c j * g) k = (1/2) * (P g (Function.update k j (q+2)) + P g (Function.update k j q)) := by
          simp only [P]
          rw [← integral_add (hintP g (Function.update k j (q+2))) (hintP g (Function.update k j q)),
            ← integral_const_mul]
          refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
          have := cos_mul_S w a k x j q hq
          simp only [ContinuousMap.mul_apply]
          have e : (c j) x = Real.cos (w j * (x.1 j - a j)) := rfl
          rw [e]
          linear_combination (W x * g x) * this
        rw [this, hg, hg]; simp
  have hsep : A.SeparatesPoints := by
    intro x y hxy
    have : ∃ j, x.1 j ≠ y.1 j := by
      by_contra hcon
      push Not at hcon
      exact hxy (Subtype.ext (funext hcon))
    obtain ⟨j, hj⟩ := this
    refine ⟨c j, ⟨c j, Algebra.subset_adjoin ⟨j, rfl⟩, rfl⟩, ?_⟩
    intro hcos
    have hmem : ∀ z : K, w j * (z.1 j - a j) ∈ Icc 0 Real.pi := by
      intro z
      have h1 := z.2.1 j
      have h2 := z.2.2 j
      have h3 := hw0 j
      constructor
      · exact mul_nonneg h3.le (by linarith)
      · rw [← hw j]; exact mul_le_mul_of_nonneg_left (by linarith) h3.le
    have := Real.injOn_cos (hmem x) (hmem y) hcos
    have := mul_left_cancel₀ (hw0 j).ne' this
    exact hj (by linarith)
  have htop := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  have hWN : ∀ k, P ⟨fun x : K => W x, by fun_prop⟩ k = 0 := by
    intro k
    have hmem : (⟨fun x : K => W x, by fun_prop⟩ : C(K, ℝ)) ∈ closure (A : Set C(K, ℝ)) := by
      rw [← Subalgebra.topologicalClosure_coe, htop]; trivial
    have hcl : IsClosed {g : C(K, ℝ) | P g k = 0} := isClosed_eq (hPc k) continuous_const
    exact closure_minimal (fun g hg => hAN hg k) hcl hmem
  have h1 := hWN (fun _ => 1)
  simp only [P, ContinuousMap.coe_mk] at h1
  rw [hint (fun x => W x * S w a (fun _ => 1) x * W x)] at h1
  have hang : ∀ x ∈ Icc a b, ∀ i, w i * (x i - a i) ∈ Icc 0 Real.pi := by
    intro x hx j
    have h1 := hx.1 j
    have h2 := hx.2 j
    have h3 := hw0 j
    constructor
    · exact mul_nonneg h3.le (by linarith)
    · rw [← hw j]; exact mul_le_mul_of_nonneg_left (by linarith) h3.le
  have hcont : Continuous fun x => W x * S w a (fun _ => 1) x * W x := by
    have := hSc (fun _ => 1)
    fun_prop
  have hnn : 0 ≤ᵐ[volume.restrict (Icc a b)] fun x => W x * S w a (fun _ => 1) x * W x := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    have : 0 ≤ S w a (fun _ => 1) x := Finset.prod_nonneg fun i _ => by
      have := hang x hx i
      simpa using Real.sin_nonneg_of_mem_Icc this
    have h2 := mul_nonneg this (mul_self_nonneg (W x))
    simp only [Pi.zero_apply]
    linarith
  rw [setIntegral_eq_zero_iff_of_nonneg_ae hnn (hcont.continuousOn.integrableOn_compact isCompact_Icc)] at h1
  have hsub : (univ.pi fun i => Ioo (a i) (b i)) ⊆ Icc a b := fun x hx =>
    ⟨fun i => (hx i trivial).1.le, fun i => (hx i trivial).2.le⟩
  have h2 := ae_restrict_of_ae_restrict_of_subset hsub h1
  have h3 := Measure.eqOn_open_of_ae_eq h2 (isOpen_set_pi finite_univ fun i _ => isOpen_Ioo)
    hcont.continuousOn continuousOn_const
  intro x hx
  have h4 := h3 (x := x) (fun i _ => hx i)
  have h5 : 0 < S w a (fun _ => 1) x := Finset.prod_pos fun i _ => by
    have h6 := hx i
    have h7 := hw0 i
    have : 0 < w i * (x i - a i) := mul_pos h7 (by linarith)
    have h8 : w i * (x i - a i) < Real.pi := by
      rw [← hw i]; exact mul_lt_mul_of_pos_left (by linarith) h7
    simpa using Real.sin_pos_of_pos_of_lt_pi this h8
  simp only [Pi.zero_apply] at h4
  by_contra hne
  exact (mul_ne_zero (mul_ne_zero hne h5.ne') hne) h4

/-- open box -/
def B {n : ℕ} (a b : Fin n → ℝ) : Set (Fin n → ℝ) := univ.pi fun i => Ioo (a i) (b i)

lemma mem_B {n : ℕ} {a b x : Fin n → ℝ} : x ∈ B a b ↔ ∀ i, a i < x i ∧ x i < b i := by
  simp [B]

lemma B_open {n : ℕ} (a b : Fin n → ℝ) : IsOpen (B a b) :=
  isOpen_set_pi finite_univ fun i _ => isOpen_Ioo

lemma B_closure {n : ℕ} (a b : Fin n → ℝ) (hab : ∀ i, a i < b i) : closure (B a b) = Icc a b := by
  unfold B
  rw [closure_pi_set, ← pi_univ_Icc]
  exact pi_congr rfl fun i _ => closure_Ioo (hab i).ne

/-- continuous, zero outside the box, solves the equation in the box -/
structure Good {n : ℕ} (a b : Fin n → ℝ) (μ : ℝ) (W : (Fin n → ℝ) → ℝ) : Prop where
  cont : Continuous W
  zero : ∀ x, ¬ (∀ i, a i < x i ∧ x i < b i) → W x = 0
  eqn : ∀ x, (∀ i, a i < x i ∧ x i < b i) → ContDiffAt ℝ 2 W x ∧ lap W x = - μ * W x

lemma lap_congr {n : ℕ} {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} (h : f =ᶠ[nhds x] g) : lap f x = lap g x := by
  unfold lap fd2
  rw [(h.fderiv).fderiv_eq]

lemma good_ext {n : ℕ} (a b : Fin n → ℝ) (hab : ∀ i, a i < b i) (μ : ℝ) (g : (Fin n → ℝ) → ℝ)
    (h1 : ContinuousOn g (Icc a b)) (h2 : ∀ x ∈ Icc a b, x ∉ B a b → g x = 0)
    (h3 : ∀ x ∈ B a b, ContDiffAt ℝ 2 g x ∧ lap g x = - μ * g x) :
    Good a b μ ((B a b).indicator g) := by
  have he : ∀ x ∈ B a b, (B a b).indicator g =ᶠ[nhds x] g := fun x hx => by
    filter_upwards [(B_open a b).mem_nhds hx] with y hy
    exact indicator_of_mem hy g
  refine ⟨?_, ?_, ?_⟩
  · refine continuous_indicator ?_ (by rwa [B_closure a b hab])
    intro x hx
    rw [(B_open a b).frontier_eq, B_closure a b hab] at hx
    exact h2 x hx.1 hx.2
  · intro x hx
    exact indicator_of_notMem (fun h => hx (mem_B.mp h)) g
  · intro x hx
    have hx := mem_B.mpr hx
    refine ⟨(h3 x hx).1.congr_of_eventuallyEq (he x hx), ?_⟩
    rw [lap_congr (he x hx), (h3 x hx).2, indicator_of_mem hx]

noncomputable def ev {n : ℕ} (w : Fin n → ℝ) (k : Fin n → ℕ) : ℝ := ∑ i, ((k i + 1 : ℕ) * w i) ^ 2

lemma face_of {n : ℕ} {a b x : Fin n → ℝ} (h : x ∈ Icc a b) (h' : x ∉ B a b) : ∃ i, x i = a i ∨ x i = b i := by
  by_contra hcon
  push Not at hcon
  exact h' (mem_B.mpr fun i => ⟨lt_of_le_of_ne (h.1 i) (hcon i).1.symm, lt_of_le_of_ne (h.2 i) (hcon i).2⟩)

lemma good_S {n : ℕ} (a b w : Fin n → ℝ) (hab : ∀ i, a i < b i) (hw : ∀ i, w i * (b i - a i) = Real.pi)
    (k : Fin n → ℕ) : Good a b (ev w k) ((B a b).indicator (S w a fun i => k i + 1)) := by
  refine good_ext a b hab _ _ (S_contDiff w a _ 0).continuous.continuousOn ?_ ?_
  · intro x hx hx'
    obtain ⟨i, hi⟩ := face_of hx hx'
    exact S_face w a b hw _ x i hi
  · intro x _
    exact ⟨(S_contDiff w a _ 2).contDiffAt, S_lap w a _ x⟩

lemma core {m : ℕ} (a b w : Fin (m+1) → ℝ) (ha : ∀ i, a i < 0) (hb : ∀ i, 0 < b i) (hw0 : ∀ i, 0 < w i)
    (hw : ∀ i, w i * (b i - a i) = Real.pi) (hinj : Function.Injective (ev w))
    (μ : ℝ) (W : (Fin (m+1) → ℝ) → ℝ) (hG : Good a b μ W) (hne : ∃ x ∈ B a b, W x ≠ 0) :
    ∃ (k : Fin (m+1) → ℕ) (c : ℝ), μ = ev w k ∧ ∀ x ∈ B a b, W x = c * S w a (fun i => k i + 1) x := by
  have hab : ∀ i, a i < b i := fun i => (ha i).trans (hb i)
  have orth : ∀ ν V, Good a b ν V → ∀ k, ν ≠ ev w k →
      ∫ x in Icc a b, V x * S w a (fun i => k i + 1) x = 0 := by
    intro ν V hV k hk
    have := green_zero a b ha hb V (S w a fun i => k i + 1) ν (ev w k) hV.cont hV.zero hV.eqn
      (S_contDiff w a _ 2) (S_lap w a _) (fun x _ i hi => S_face w a b hw _ x i hi)
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hk)
  obtain ⟨x0, hx0, hWx0⟩ := hne
  have hex : ∃ k : Fin (m+1) → ℕ, ∫ x in Icc a b, W x * S w a (fun i => k i + 1) x ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hWx0 (complete w a b hw0 hw W hG.cont hcon x0 (mem_B.mp hx0))
  obtain ⟨k, hk⟩ := hex
  have hμ : μ = ev w k := by
    by_contra h
    exact hk (orth μ W hG k h)
  let V := (B a b).indicator (S w a fun i => k i + 1)
  have hV : Good a b (ev w k) V := good_S a b w hab hw k
  let I := ∫ x in Icc a b, V x * S w a (fun i => k i + 1) x
  let J := ∫ x in Icc a b, W x * S w a (fun i => k i + 1) x
  have hI : I ≠ 0 := by
    intro hI
    have h0 : ∀ j : Fin (m+1) → ℕ, ∫ x in Icc a b, V x * S w a (fun i => j i + 1) x = 0 := by
      intro j
      by_cases hj : ev w k = ev w j
      · rw [← hinj hj]; exact hI
      · exact orth _ V hV j hj
    have h1 := complete w a b hw0 hw V hV.cont h0
    refine hk ?_
    have h2 : ∀ x ∈ Icc a b, W x * S w a (fun i => k i + 1) x = 0 := by
      intro x hx
      by_cases hxB : x ∈ B a b
      · have := h1 x (mem_B.mp hxB)
        rw [show V x = S w a (fun i => k i + 1) x from indicator_of_mem hxB _] at this
        rw [this, mul_zero]
      · rw [hG.zero x (fun h => hxB (mem_B.mpr h)), zero_mul]
    rw [setIntegral_congr_fun measurableSet_Icc h2]
    simp
  refine ⟨k, J / I, hμ, ?_⟩
  have hint : ∀ (f : (Fin (m+1) → ℝ) → ℝ) (j : Fin (m+1) → ℕ), Continuous f →
      IntegrableOn (fun x => f x * S w a (fun i => j i + 1) x) (Icc a b) := fun f j hf =>
    (hf.mul (S_contDiff w a _ 0).continuous).continuousOn.integrableOn_compact isCompact_Icc
  have h := complete w a b hw0 hw (fun x => W x - J / I * V x)
    (hG.cont.sub (continuous_const.mul hV.cont)) (by
      intro j
      have e : ∀ x, (W x - J / I * V x) * S w a (fun i => j i + 1) x =
        W x * S w a (fun i => j i + 1) x - J / I * (V x * S w a (fun i => j i + 1) x) := fun x => by ring
      simp only [e]
      rw [integral_sub (hint W j hG.cont) ((hint V j hV.cont).const_mul _), integral_const_mul]
      by_cases hj : ev w k = ev w j
      · rw [← hinj hj]
        change J - J / I * I = 0
        field_simp
        simp
      · rw [orth _ V hV j hj, orth _ W hG j (hμ ▸ hj)]
        simp)
  intro x hx
  have h1 := h x (mem_B.mp hx)
  rw [show V x = S w a (fun i => k i + 1) x from indicator_of_mem hx _] at h1
  linarith

lemma ev_inj {n : ℕ} (t : ℝ) (ht : Transcendental ℤ t) :
    Function.Injective (ev fun i : Fin n => |t| ^ (i : ℕ)) := by
  intro k j h
  let p : Polynomial ℤ := ∑ i : Fin n, Polynomial.monomial (2 * (i : ℕ)) (((k i + 1 : ℕ) : ℤ) ^ 2 - ((j i + 1 : ℕ) : ℤ) ^ 2)
  have hp : Polynomial.aeval t p = 0 := by
    simp only [p, map_sum, Polynomial.aeval_monomial]
    unfold ev at h
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at h
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : (|t| ^ (i : ℕ)) ^ 2 = t ^ (2 * (i : ℕ)) := by
      rw [← pow_mul, mul_comm, pow_mul, sq_abs, ← pow_mul]
    simp only [mul_pow, this]
    simp
    ring
  have hp0 : p = 0 := by
    by_contra hne
    exact ht ⟨p, hne, hp⟩
  funext i
  have h1 : p.coeff (2 * (i : ℕ)) = ((k i + 1 : ℕ) : ℤ) ^ 2 - ((j i + 1 : ℕ) : ℤ) ^ 2 := by
    simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    rw [Finset.sum_eq_single i]
    · simp
    · intro l _ hl
      rw [if_neg]
      intro h
      exact hl (Fin.ext (by omega))
    · simp
  rw [hp0, Polynomial.coeff_zero] at h1
  have h2 : ((k i + 1 : ℕ) : ℤ) ^ 2 = ((j i + 1 : ℕ) : ℤ) ^ 2 := by linarith
  have h3 : (k i + 1) ^ 2 = (j i + 1) ^ 2 := by exact_mod_cast h2
  have := Nat.pow_left_injective (n := 2) (by norm_num) h3
  omega

lemma sin_ne (k : ℕ) : Real.sin ((k + 1 : ℕ) * (Real.pi / √2)) ≠ 0 := by
  intro h
  rw [Real.sin_eq_zero_iff] at h
  obtain ⟨z, hz⟩ := h
  have hpi := Real.pi_pos.ne'
  have h2 : (√2) ≠ 0 := by positivity
  have h3 : (z : ℝ) * √2 = (k + 1 : ℕ) := by
    field_simp at hz
    exact hz
  have hz0 : z ≠ 0 := by
    rintro rfl
    simp at h3
    norm_cast at h3
  exact (irrational_sqrt_two.intCast_mul hz0).ne_nat _ h3

open scoped Laplacian
open OMA.S_mo_444926_c2

lemma lap_E {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : Fin n → ℝ)
    (hu : ContDiffAt ℝ 2 u (WithLp.toLp 2 x)) :
    lap (fun y => u (WithLp.toLp 2 y)) x = Δ u (WithLp.toLp 2 x) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u (EuclideanSpace.basisFun (Fin n) ℝ)]
  unfold lap
  refine Finset.sum_congr rfl fun i _ => ?_
  let L : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ((EuclideanSpace.equiv (Fin n) ℝ).symm : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n))
  have := fd2_comp L u x (Pi.single i 1) (Pi.single i 1) hu
  change fd2 (fun y => u (L y)) x _ _ = _
  rw [this, iteratedFDeriv_two_apply]
  have e : L (Pi.single i 1) = EuclideanSpace.basisFun (Fin n) ℝ i := by
    ext j
    simp [L, EuclideanSpace.basisFun_apply]
  simp only [fd2, e]
  rfl

lemma final (m : ℕ) : ∃ Ω : Set (EuclideanSpace ℝ (Fin (m+1))),
      IsOpen Ω ∧ Convex ℝ Ω ∧ Bornology.IsBounded Ω ∧ 0 ∈ Ω ∧
      ∃ (lam : ℕ → ℝ) (φ : ℕ → EuclideanSpace ℝ (Fin (m+1)) → ℝ),
        (∀ k, IsDirichletEigenfunction Ω (lam k) (φ k)) ∧
        (∀ (μ : ℝ) (u : EuclideanSpace ℝ (Fin (m+1)) → ℝ), IsDirichletEigenfunction Ω μ u →
          ∃ (k : ℕ) (c : ℝ), μ = lam k ∧ ∀ x ∈ Ω, u x = c * φ k x) ∧
        Function.Injective lam ∧
        (∀ k, φ k 0 ≠ 0) := by
  let t : ℝ := liouvilleNumber ((2 : ℕ) : ℝ)
  have ht : Transcendental ℤ t := transcendental_liouvilleNumber le_rfl
  have ht0 : t ≠ 0 := by
    intro h
    exact ht (h ▸ isAlgebraic_zero)
  let w : Fin (m+1) → ℝ := fun i => |t| ^ (i : ℕ)
  have hw0 : ∀ i, 0 < w i := fun i => pow_pos (abs_pos.mpr ht0) _
  have hinj : Function.Injective (ev w) := ev_inj t ht
  have h2 : 1 < √2 := by
    rw [Real.lt_sqrt] <;> norm_num
  let a : Fin (m+1) → ℝ := fun i => - (Real.pi / w i / √2)
  let b : Fin (m+1) → ℝ := fun i => a i + Real.pi / w i
  have hpos : ∀ i, 0 < Real.pi / w i := fun i => div_pos Real.pi_pos (hw0 i)
  have ha : ∀ i, a i < 0 := fun i => neg_neg_of_pos (div_pos (hpos i) (by linarith))
  have hb : ∀ i, 0 < b i := fun i => by
    have := div_lt_self (hpos i) h2
    simp only [b, a]
    linarith
  have hw : ∀ i, w i * (b i - a i) = Real.pi := fun i => by
    have := (hw0 i).ne'
    simp only [b]
    field_simp
    ring
  have hab : ∀ i, a i < b i := fun i => (ha i).trans (hb i)
  let e : EuclideanSpace ℝ (Fin (m+1)) ≃L[ℝ] (Fin (m+1) → ℝ) := EuclideanSpace.equiv (Fin (m+1)) ℝ
  let Ω : Set (EuclideanSpace ℝ (Fin (m+1))) := e ⁻¹' B a b
  have hΩo : IsOpen Ω := (B_open a b).preimage e.continuous
  have hcl : closure Ω = e ⁻¹' Icc a b := by
    rw [← B_closure a b hab]
    exact (e.toHomeomorph.preimage_closure (B a b)).symm
  have hzero : (0 : EuclideanSpace ℝ (Fin (m+1))) ∈ Ω := by
    change e 0 ∈ B a b
    rw [map_zero, mem_B]
    exact fun i => ⟨ha i, hb i⟩
  let φ : (Fin (m+1) → ℕ) → EuclideanSpace ℝ (Fin (m+1)) → ℝ := fun k x => S w a (fun i => k i + 1) (e x)
  have hφ0 : ∀ k, φ k 0 ≠ 0 := by
    intro k
    simp only [φ, map_zero]
    unfold S
    refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
    have : w i * ((0 : Fin (m+1) → ℝ) i - a i) = Real.pi / √2 := by
      have := (hw0 i).ne'
      simp only [a, Pi.zero_apply]
      field_simp
      ring
    rw [this]
    exact sin_ne (k i)
  have hφc : ∀ k, ContDiff ℝ 2 (φ k) := fun k => (S_contDiff w a _ 2).comp e.contDiff
  have hφE : ∀ k, IsDirichletEigenfunction Ω (ev w k) (φ k) := by
    intro k
    refine ⟨(hφc k).contDiffOn, (hφc k).continuous.continuousOn, ?_, ?_, ⟨0, hzero, hφ0 k⟩⟩
    · intro x hx
      rw [hΩo.frontier_eq, hcl] at hx
      obtain ⟨i, hi⟩ := face_of hx.1 hx.2
      exact S_face w a b hw _ _ i hi
    · intro x _
      have h1 := lap_E (φ k) (e x) (hφc k).contDiffAt
      have h3 : lap (fun y => φ k (WithLp.toLp 2 y)) (e x) = lap (S w a (fun i => k i + 1)) (e x) := rfl
      rw [h3, S_lap] at h1
      change -(Δ (φ k) (WithLp.toLp 2 (e x))) = _
      rw [← h1]
      simp only [φ, ev]
      ring
  obtain ⟨d⟩ : Nonempty (ℕ ≃ (Fin (m+1) → ℕ)) := by
    obtain ⟨d⟩ := nonempty_denumerable (Fin (m+1) → ℕ)
    exact ⟨(Denumerable.eqv _).symm⟩
  refine ⟨Ω, hΩo, ?_, ?_, hzero, fun k => ev w (d k), fun k => φ (d k), fun k => hφE _, ?_,
    hinj.comp d.injective, fun k => hφ0 _⟩
  · refine Convex.linear_preimage (𝕜 := ℝ) (s := B a b) ?_ (e : EuclideanSpace ℝ (Fin (m+1)) →ₗ[ℝ] _)
    exact convex_pi fun i _ => convex_Ioo _ _
  · refine Bornology.IsBounded.subset ?_ (subset_closure : Ω ⊆ closure Ω)
    rw [hcl]
    exact (e.toHomeomorph.isClosedEmbedding.isCompact_preimage isCompact_Icc).isBounded
  · intro μ u hu
    have hsm : ∀ x ∈ B a b, ContDiffAt ℝ 2 u (WithLp.toLp 2 x) := fun x hx =>
      hu.contDiffOn.contDiffAt (hΩo.mem_nhds hx)
    have hcs : Continuous fun x : Fin (m+1) → ℝ => (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin (m+1))) :=
      e.symm.continuous
    have hG := good_ext a b hab μ (fun x => u (WithLp.toLp 2 x)) (by
        refine hu.continuousOn.comp hcs.continuousOn ?_
        intro x hx
        rw [hcl]
        exact hx) (by
        intro x hx hx'
        refine hu.eq_zero_of_mem_frontier _ ?_
        rw [hΩo.frontier_eq, hcl]
        exact ⟨hx, hx'⟩) (by
        intro x hx
        refine ⟨(hsm x hx).comp x e.symm.contDiff.contDiffAt, ?_⟩
        rw [lap_E u x (hsm x hx)]
        have := hu.neg_laplacian_eq (WithLp.toLp 2 x) hx
        linarith)
    obtain ⟨x0, hx0, hne⟩ := hu.exists_ne_zero
    obtain ⟨k, c, h1, h3⟩ := core a b w ha hb hw0 hw hinj μ _ hG
      ⟨e x0, hx0, by rw [indicator_of_mem (show e x0 ∈ B a b from hx0)]; exact hne⟩
    refine ⟨d.symm k, c, by simpa using h1, ?_⟩
    intro x hx
    have h4 := h3 (e x) hx
    rw [indicator_of_mem (show e x ∈ B a b from hx)] at h4
    simp only [Equiv.apply_symm_apply]
    exact h4

end OMA.P_mo_444926_c2

theorem OMA.solution : type_of% @OMA.S_mo_444926_c2.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact OMA.P_mo_444926_c2.final m
