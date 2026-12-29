import OMAStatements.S_mo_473127

noncomputable section
open MeasureTheory OMA.S_mo_473127
open scoped BigOperators ENNReal ContDiff Topology

namespace Counterexample

variable {d : ℕ} {U : Set (E d)}

lemma mul_test_integrable {f g : E d → ℝ} (hf : LocallyIntegrableOn f U)
    (hg : Continuous g) (hc : HasCompactSupport g) (hs : tsupport g ⊆ U) :
    Integrable (fun x ↦ f x * g x) := by
  apply IntegrableOn.integrable_of_forall_notMem_eq_zero
    ((hf.integrableOn_compact_subset hs hc).mul_continuousOn hg.continuousOn hc)
  intro x hx
  have hz : g x = 0 := by
    by_contra hn
    exact hx (subset_tsupport g hn)
  exact mul_eq_zero_of_right _ hz

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cb6fbb7aaab4698a806cdac088590021424c36ad/proofs/mo-473127.R1.H1.lean#L68-L140 (via LTS Wiki)
-- Credit: @bigdegenenergy

private theorem continuous_partial {d : ℕ} {f : E d → ℝ}
    (hf : ContDiff ℝ ∞ f) (i : Fin d) : Continuous (partialDerivative f i) := by
  exact (hf.continuous_fderiv (by simp)).clm_apply continuous_const

private theorem partial_zero_off {d : ℕ} {f : E d → ℝ} (i : Fin d)
    {s : Set (E d)} (hs : tsupport f ⊆ s) {x : E d} (hx : x ∉ s) :
    partialDerivative f i x = 0 := by
  have hz : fderiv ℝ f x = 0 := by
    by_contra hn
    exact hx (hs (support_fderiv_subset (𝕜 := ℝ) hn))
  simp [partialDerivative, hz]

lemma mul_test_derivative {f φ : E d → ℝ} (hf : LocallyIntegrableOn f U)
    (hφ : IsTestFunction U φ) (i : Fin d) :
    Integrable (fun x ↦ f x * partialDerivative φ i x) := by
  exact mul_test_integrable hf (continuous_partial hφ.1 i)
    (hφ.2.1.fderiv_apply (𝕜 := ℝ) (coordinateVector i))
    ((tsupport_fderiv_apply_subset (𝕜 := ℝ) (coordinateVector i)).trans hφ.2.2)

lemma parts {f φ : E d → ℝ} (df : ∀ x ∈ U, DifferentiableAt ℝ f x)
    (hf : LocallyIntegrableOn f U) (i : Fin d)
    (hdf : LocallyIntegrableOn (partialDerivative f i) U) (hφ : IsTestFunction U φ) :
    (∫ x in U, f x * partialDerivative φ i x) =
      -(∫ x in U, partialDerivative f i x * φ x) := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦
        show f x * partialDerivative φ i x = 0 by rw [partial_zero_off i hφ.2.2 hx, mul_zero]),
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦
        show partialDerivative f i x * φ x = 0 by
          have hz : φ x = 0 := by
            by_contra hn
            exact hx (hφ.2.2 (subset_tsupport φ hn))
          rw [hz, mul_zero])]
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (mul_test_integrable hdf hφ.1.continuous hφ.2.1 hφ.2.2) (mul_test_derivative hf hφ i)
    (mul_test_integrable hf hφ.1.continuous hφ.2.1 hφ.2.2)
    (fun x hx ↦ df x (hφ.2.2 hx)) (fun x _ ↦ hφ.1.differentiable (by simp) x)

lemma inW {p : ℝ≥0∞} (hp : 1 ≤ p) (hv : volume U < ⊤)
    {f : E d → ℝ} (df : ∀ x ∈ U, DifferentiableAt ℝ f x)
    (hf : MemLp f p (volume.restrict U))
    (hdf : ∀ i, MemLp (partialDerivative f i) p (volume.restrict U)) :
    MemW1p U p f := by
  have : IsFiniteMeasure (volume.restrict U) := ⟨by simpa⟩
  have hl := IntegrableOn.locallyIntegrableOn (s := U) (hf.integrable hp)
  have hd (i : Fin d) := IntegrableOn.locallyIntegrableOn (s := U) ((hdf i).integrable hp)
  exact ⟨hf, fun x i ↦ partialDerivative f i x, ⟨hl, hd, fun i _ ↦ parts df hl i (hd i)⟩, hdf⟩
lemma localLp {f : E d → ℝ} (hf : ContinuousOn f U) (p : ℝ≥0∞) : LocallyMemLp U p f := by
  intro K hK hs
  have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top (μ := volume)⟩
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hf.mono hs)
  exact MemLp.of_bound ((hf.mono hs).aestronglyMeasurable hK.measurableSet) C
    ((ae_restrict_mem hK.measurableSet).mono hC)

lemma contU {f : E d → ℝ} (df : ∀ x ∈ U, DifferentiableAt ℝ f x) : ContinuousOn f U :=
  fun x hx ↦ (df x hx).continuousAt.continuousWithinAt

lemma Dmul {f g : E d → ℝ} {x : E d} (i : Fin d)
    (df : DifferentiableAt ℝ f x) (dg : DifferentiableAt ℝ g x) :
    partialDerivative (fun y ↦ f y * g y) i x =
    partialDerivative f i x * g x + f x * partialDerivative g i x := by
  change fderiv ℝ (f * g) x _ = _
  rw [fderiv_mul df dg]
  simp only [add_apply, smul_apply, smul_eq_mul,
    partialDerivative]
  ring

lemma localDmul (hU : IsOpen U) {f g : E d → ℝ} (df : ∀ x ∈ U, DifferentiableAt ℝ f x)
    (dg : ∀ x ∈ U, DifferentiableAt ℝ g x) {i : Fin d}
    (hf : LocallyIntegrableOn (partialDerivative f i) U)
    (hg : LocallyIntegrableOn (partialDerivative g i) U) :
    LocallyIntegrableOn (partialDerivative (fun y ↦ f y * g y) i) U := by
  refine ((hf.mul_continuousOn (contU dg) hU.isLocallyClosed).add
    (hg.continuousOn_mul (contU df) hU.isLocallyClosed)).congr ?_
  filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
  exact (Dmul i (df x hx) (dg x hx)).symm

lemma divIntegral (hU : IsOpen U) (F : Fin d → Fin d → E d → ℝ)
    (dF : ∀ i j, ∀ x ∈ U, DifferentiableAt ℝ (F i j) x)
    (lF : ∀ i j, LocallyIntegrableOn (partialDerivative (F i j) i) U)
    (hdiv : ∀ x ∈ U, ∑ i, ∑ j, partialDerivative (F i j) i x = 0)
    {φ : E d → ℝ} (hφ : IsTestFunction U φ) :
    (∫ x in U, ∑ i, ∑ j, F i j x * partialDerivative φ i x) = 0 := by
  have hF (i j) := (contU (dF i j)).locallyIntegrableOn (μ := volume) hU.measurableSet
  have h₁ (i j) := (mul_test_derivative (hF i j) hφ i).integrableOn (s := U)
  have h₂ (i j) :=
    (mul_test_integrable (lF i j) hφ.1.continuous hφ.2.1 hφ.2.2).integrableOn (s := U)
  calc
    _ = -∫ x in U, ∑ i, ∑ j, partialDerivative (F i j) i x * φ x := by
      rw [integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦ h₁ i j)),
          integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦ h₂ i j)),
          ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum _ (fun j _ ↦ h₁ i j), integral_finsetSum _ (fun j _ ↦ h₂ i j),
          ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ parts (dF i j) (hF i j) i (lF i j) hφ
    _ = 0 := by
      apply neg_eq_zero.mpr
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro x hx
      simp only [← Finset.sum_mul, hdiv x hx, zero_mul]
abbrev Coeff (d : ℕ) := E d → Matrix (Fin d) (Fin d) ℝ

def colDiv (A : Coeff d) (j : Fin d) (x : E d) : ℝ :=
  ∑ i, partialDerivative (fun y ↦ A y i j) i x

def hess (u : E d → ℝ) : Coeff d :=
  fun x i j ↦ partialDerivative (partialDerivative u j) i x

def contract (M N : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ∑ i, ∑ j, M i j * N i j

lemma weakSol (hU : IsOpen U) {A : Coeff d} {u : E d → ℝ}
    (dA : ∀ i j, ∀ x ∈ U, DifferentiableAt ℝ (fun y ↦ A y i j) x)
    (lA : ∀ i j, LocallyIntegrableOn (partialDerivative (fun y ↦ A y i j) i) U)
    (du : ∀ x ∈ U, DifferentiableAt ℝ u x)
    (du' : ∀ j, ∀ x ∈ U, DifferentiableAt ℝ (partialDerivative u j) x)
    (cu'' : ∀ i j, ContinuousOn (fun x ↦ hess u x i j) U)
    (hcol : ∀ j, ∀ x ∈ U, colDiv A j x * partialDerivative u j x = 0)
    (heq : ∀ x ∈ U, contract (A x) (hess u x) = 0) : IsWeakSolution U A u := by
  have hl := (contU du).locallyIntegrableOn (μ := volume) hU.measurableSet
  have hd (j) := (contU (du' j)).locallyIntegrableOn (μ := volume) hU.measurableSet
  refine ⟨localLp (contU du) 2, fun x i ↦ partialDerivative u i x,
    ⟨hl, hd, fun i _ ↦ parts du hl i (hd i)⟩, fun j ↦ localLp (contU (du' j)) 2, ?_⟩
  intro φ hφ
  refine divIntegral hU (fun i j y ↦ A y i j * partialDerivative u j y)
    (fun i j x hx ↦ (dA i j x hx).mul (du' j x hx))
    (fun i j ↦ localDmul hU (dA i j) (du' j) (lA i j)
      ((cu'' i j).locallyIntegrableOn hU.measurableSet)) ?_ hφ
  intro x hx
  calc
    _ = ∑ i, ∑ j, (partialDerivative (fun y ↦ A y i j) i x * partialDerivative u j x +
        A x i j * hess u x i j) :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        Dmul i (dA i j x hx) (du' j x hx)
    _ = 0 := by
      simp only [Finset.sum_add_distrib]
      rw [show ∑ i, ∑ j, A x i j * hess u x i j = 0 from heq x hx, add_zero,
        Finset.sum_comm]
      exact Finset.sum_eq_zero fun j _ ↦ by rw [← Finset.sum_mul]; exact hcol j x hx
lemma nearPositive {M : Matrix (Fin d) (Fin d) ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hM : ∀ i j, |M i j - (1 : Matrix (Fin d) (Fin d) ℝ) i j| ≤ δ) (v : Fin d → ℝ) :
    (1 - d * δ) * ∑ i, (v i) ^ 2 ≤ ∑ i, ∑ j, M i j * v i * v j := by
  let I : Matrix (Fin d) (Fin d) ℝ := 1
  have hb (i j : Fin d) : I i j * v i * v j - (δ / 2 * v i ^ 2 + δ / 2 * v j ^ 2) ≤
      M i j * v i * v j := by
    have h : |(M i j - I i j) * (v i * v j)| ≤ δ * |v i * v j| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hM i j) (abs_nonneg _)
    have h' : 2 * |v i * v j| ≤ v i ^ 2 + v j ^ 2 := by
      rw [abs_mul]
      nlinarith [sq_nonneg (|v i| - |v j|), sq_abs (v i), sq_abs (v j)]
    linarith [(abs_le.mp h).1, mul_le_mul_of_nonneg_left h' hδ]
  refine le_trans ?_ (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hb i j)
  have hi (i : Fin d) : ∑ j, I i j * v i * v j = v i ^ 2 := by
    simp [I, Matrix.one_apply, ite_mul, sq]
  simp only [Finset.sum_sub_distrib, hi, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  exact le_of_eq (by ring)

lemma nearOne {A : Coeff d} (hd : 0 < d)
    (ha : ∀ i j, ContinuousAt (fun y ↦ A y i j) 0) (hz : A 0 = 1) :
    ∃ r > 0, UniformlyPositive (Metric.ball (0 : E d) r) A := by
  let δ : ℝ := 1 / (2 * (d : ℝ))
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hp : 0 < δ := by unfold δ; positivity
  have hb : ∀ᶠ x in 𝓝 (0 : E d), ∀ i j, |A x i j - (1 : Matrix (Fin d) (Fin d) ℝ) i j| ≤ δ := by
    refine Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr fun j ↦ ?_
    have hh := (ha i j).tendsto.eventually (Metric.ball_mem_nhds _ hp)
    filter_upwards [hh] with x hx
    simpa [Metric.mem_ball, Real.dist_eq, hz] using (Metric.mem_ball.mp hx).le
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.mp hb
  refine ⟨r, hr, 1 - d * δ, ?_, ?_⟩
  · unfold δ
    field_simp
    linarith
  filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
  exact nearPositive hp.le (hb hx)

lemma Dzero {x : E d} {f : E d → ℝ} (hf : ∀ᶠ y in 𝓝 x, f y = 0) (i : Fin d) :
    partialDerivative f i x = 0 := by
  have h : f =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := hf
  simp [partialDerivative, h.fderiv_eq (𝕜 := ℝ)]

lemma hessZero {x : E d} {f : E d → ℝ} (hf : ∀ᶠ y in 𝓝 x, f y = 0) :
    hess f x = 0 := by
  ext i j
  exact Dzero (f := partialDerivative f j) (hf.eventually_nhds.mono fun _ h ↦ Dzero h j) i
lemma fromClassical (hd : 2 < d) (hU : IsOpen U) (h0 : (0 : E d) ∈ U)
    {A : Coeff d} {u : E d → ℝ} (hz : A 0 = 1)
    (dA : ∀ i j, ∀ x ∈ U, DifferentiableAt ℝ (fun y ↦ A y i j) x)
    (lA : ∀ i j k, MemLp (partialDerivative (fun y ↦ A y i j) k) d (volume.restrict U))
    (du : ∀ x ∈ U, DifferentiableAt ℝ u x)
    (du' : ∀ j, ∀ x ∈ U, DifferentiableAt ℝ (partialDerivative u j) x)
    (cu'' : ∀ i j, ContinuousOn (fun x ↦ hess u x i j) U)
    (hcol : ∀ j, ∀ x ∈ U, colDiv A j x * partialDerivative u j x = 0)
    (heq : ∀ x ∈ U, contract (A x) (hess u x) = 0)
    (hv : ∃ᶠ x in 𝓝 (0 : E d), ∀ᶠ y in 𝓝 x, u y = 0)
    (hn : ∃ᶠ x in 𝓝 (0 : E d), hess u x ≠ 0) :
    ¬ (type_of% @OMA.S_mo_473127.main) := by
  intro H
  obtain ⟨r, hr, hrA⟩ := nearOne (by omega : 0 < d)
    (fun i j ↦ (dA i j _ h0).continuousAt) hz
  obtain ⟨s, hs, hsU⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds h0)
  let W := Metric.ball (0 : E d) (min r s)
  have hW : IsOpen W := Metric.isOpen_ball
  have hW₀ : W ∈ 𝓝 (0 : E d) := Metric.ball_mem_nhds _ (lt_min hr hs)
  have hWs : W ⊆ Metric.closedBall (0 : E d) s :=
    (Metric.ball_subset_ball (min_le_right r s)).trans Metric.ball_subset_closedBall
  have hWU : W ⊆ U := hWs.trans hsU
  have hμ : volume W < ⊤ := measure_ball_lt_top
  have : IsFiniteMeasure (volume.restrict W) := ⟨by simpa using hμ⟩
  have hp : 1 ≤ (d : ℝ≥0∞) := by exact_mod_cast (by omega : 1 ≤ d)
  have hw i j k := (lA i j k).mono_measure (Measure.restrict_mono hWU le_rfl)
  have ha : UniformlyPositive W A := by
    obtain ⟨c, hc, hh⟩ := hrA
    exact ⟨c, hc, hh.filter_mono (ae_mono (Measure.restrict_mono
      (Metric.ball_subset_ball (min_le_left r s)) le_rfl))⟩
  have hb (i j) : MemW1p W d (fun y ↦ A y i j) := by
    refine inW hp hμ (fun x hx ↦ dA i j x (hWU hx)) ?_ (hw i j)
    exact (localLp (contU (dA i j)) d _ (isCompact_closedBall 0 s) hsU).mono_measure
      (Measure.restrict_mono hWs le_rfl)
  have hc : IsWeakSolution W A u :=
    weakSol hW (fun i j x hx ↦ dA i j x (hWU hx))
      (fun i j ↦ IntegrableOn.locallyIntegrableOn ((hw i j i).integrable hp))
      (fun x hx ↦ du x (hWU hx)) (fun j x hx ↦ du' j x (hWU hx))
      (fun i j ↦ (cu'' i j).mono hWU) (fun j x hx ↦ hcol j x (hWU hx))
      (fun x hx ↦ heq x (hWU hx))
  obtain ⟨x, hx, hxW⟩ := (hv.and_eventually (Filter.eventually_mem_set.mpr hW₀)).exists
  obtain ⟨V, hV, hVo, hVx⟩ := mem_nhds_iff.mp (Filter.Eventually.and hx (hW.mem_nhds hxW))
  have hvan := H d hd W hW (Metric.isConnected_ball (lt_min hr hs)) A ha hb u hc
    ⟨V, hVo, ⟨x, hVx⟩, fun _ hy ↦ (hV hy).2,
      (ae_restrict_mem hVo.measurableSet).mono fun _ hy ↦ (hV hy).1⟩
  have hall : Set.EqOn u (fun _ ↦ (0 : ℝ)) W :=
    Measure.eqOn_open_of_ae_eq hvan hW ((contU du).mono hWU) continuousOn_const
  obtain ⟨y, hy, hyW⟩ := (hn.and_eventually (Filter.eventually_mem_set.mpr hW₀)).exists
  exact hy (hessZero ((Filter.eventually_mem_set.mpr (hW.mem_nhds hyW)).mono
    fun _ hy' ↦ hall hy'))

end Counterexample

namespace Counterexample

variable {d : ℕ} {U : Set (E d)}

def correct (M H : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  fun i j ↦ M i j - contract M H / contract H H * H i j

lemma contract_positive {H : Matrix (Fin d) (Fin d) ℝ} (h : H ≠ 0) :
    0 < contract H H := by
  obtain ⟨i, j, hij⟩ : ∃ i j, H i j ≠ 0 := by
    by_contra! hall
    exact h (Matrix.ext fun i j ↦ hall i j)
  apply Finset.sum_pos' (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (H i j))
  exact ⟨i, Finset.mem_univ _, Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (H i j))
    ⟨j, Finset.mem_univ _, mul_self_pos.mpr hij⟩⟩

lemma correct_eq (M H : Matrix (Fin d) (Fin d) ℝ) : contract (correct M H) H = 0 := by
  by_cases h : H = 0
  · simp [contract, h]
  have hp := (contract_positive h).ne'
  calc
    _ = contract M H - contract M H / contract H H * contract H H := by
      simp only [correct, contract, sub_mul, mul_assoc, Finset.sum_sub_distrib, Finset.mul_sum]
    _ = 0 := by rw [div_mul_cancel₀ _ hp, sub_self]

lemma correct_zero (M : Matrix (Fin d) (Fin d) ℝ) : correct M 0 = M := by
  ext i j
  simp [correct]

lemma coordD (i : Fin d) (x : E d) : DifferentiableAt ℝ (fun y : E d ↦ y i) x :=
  (EuclideanSpace.proj i : E d →L[ℝ] ℝ).differentiableAt

lemma Dcoord (i j : Fin d) (x : E d) :
    partialDerivative (fun y : E d ↦ y j) i x = if j = i then 1 else 0 := by
  change fderiv ℝ (EuclideanSpace.proj j : E d →L[ℝ] ℝ) x (coordinateVector i) = _
  rw [ContinuousLinearMap.fderiv]
  simp [coordinateVector]

lemma Dsub {f g : E d → ℝ} {x : E d} (i : Fin d)
    (df : DifferentiableAt ℝ f x) (dg : DifferentiableAt ℝ g x) :
    partialDerivative (fun y ↦ f y - g y) i x =
    partialDerivative f i x - partialDerivative g i x := by
  change fderiv ℝ (f - g) x _ = _
  rw [fderiv_sub df dg]
  rfl

def side (s : Fin d) (M : Coeff d) (i j : Fin d) (x : E d) : ℝ :=
  if i = s then x s * colDiv M j x else if j = s then x s * colDiv M i x else 0

def lift (s : Fin d) (M : Coeff d) : Coeff d :=
  fun x i j ↦ M x i j - side s M i j x

lemma side_reg {M : Coeff d} (h : ∀ j, ContDiffOn ℝ 1 (colDiv M j) U) (s i j : Fin d) :
    ContDiffOn ℝ 1 (side s M i j) U := by
  have hc : ContDiffOn ℝ 1 (fun x : E d ↦ x s) U :=
    (EuclideanSpace.proj s : E d →L[ℝ] ℝ).contDiff.contDiffOn
  unfold side
  by_cases hi : i = s
  · simpa only [hi, if_true] using hc.mul (h j)
  by_cases hj : j = s
  · simpa only [if_neg hi, hj, if_true] using hc.mul (h i)
  simpa only [if_neg hi, if_neg hj] using
    (contDiffOn_const : ContDiffOn ℝ 1 (fun _ : E d ↦ (0 : ℝ)) U)
def Static {α : Type} (s : Fin d) (f : E d → α) : Prop :=
  ∀ (x : E d) (r : ℝ), f (x + r • coordinateVector s) = f x

lemma Static.diff {s : Fin d} {f : E d → ℝ} (h : Static s f) (j : Fin d) :
    Static s (partialDerivative f j) := by
  intro x r
  unfold partialDerivative
  rw [← fderiv_comp_add_right]
  simp only [h _ _]

lemma Static.zero {s : Fin d} {f : E d → ℝ} (h : Static s f) (x : E d) :
    partialDerivative f s x = 0 := by
  unfold partialDerivative
  by_cases h' : DifferentiableAt ℝ f x
  · rw [← h'.lineDeriv_eq_fderiv]
    simp [lineDeriv, h _ _]
  · simp [fderiv_zero_of_not_differentiableAt h']

lemma Static.matrix {s : Fin d} {M : Coeff d} (h : Static s M) (i j : Fin d) :
    Static s (fun x ↦ M x i j) := by
  intro x r
  simp only [h x r]

lemma Static.div {s : Fin d} {M : Coeff d} (h : Static s M) (j : Fin d) :
    Static s (colDiv M j) := by
  intro x r
  exact Finset.sum_congr rfl fun i _ ↦ ((h.matrix i j).diff i) x r

lemma Static.hessian {s : Fin d} {u : E d → ℝ} (h : Static s u) :
    Static s (hess u) := by
  intro x r
  exact Matrix.ext fun i j ↦ ((h.diff j).diff i) x r

lemma Static.corrected {s : Fin d} {M : Coeff d} {u : E d → ℝ}
    (h : Static s M) (hu : Static s u) :
    Static s (fun x ↦ correct (M x) (hess u x)) := by
  intro x r
  simp only [h x r, hu.hessian x r]

lemma lift_eq {s : Fin d} {u : E d → ℝ} (hu : Static s u) (M : Coeff d) (x : E d) :
    contract (lift s M x) (hess u x) = contract (M x) (hess u x) := by
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hi : i = s
  · rw [show hess u x i j = 0 from hi.symm ▸ (hu.diff j).zero x, mul_zero, mul_zero]
  by_cases hj : j = s
  · have hz : hess u x i j = 0 := Dzero
      (f := partialDerivative u j) (.of_forall fun y ↦ hj.symm ▸ hu.zero y) i
    rw [hz, mul_zero, mul_zero]
  simp [lift, side, hi, hj]

lemma lift_div {s : Fin d} {M : Coeff d} (hm : Static s M)
    (hM : ∀ i j, ∀ x ∈ U, DifferentiableAt ℝ (fun y ↦ M y i j) x)
    (hc : ∀ j, ContDiffOn ℝ 1 (colDiv M j) U) (hU : IsOpen U)
    {j : Fin d} (hj : j ≠ s) (x : E d) (hx : x ∈ U) : colDiv (lift s M) j x = 0 := by
  have h (i : Fin d) : partialDerivative (fun y ↦ lift s M y i j) i x =
      partialDerivative (fun y ↦ M y i j) i x - if i = s then colDiv M j x else 0 := by
    rw [show (fun y ↦ lift s M y i j) = (fun y ↦ M y i j - side s M i j y) from rfl,
      Dsub i (hM i j _ hx)
        (((side_reg hc s i j).contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero)]
    by_cases hi : i = s
    · subst i
      have hd := ((hc j).contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
      have hs : side s M s j = (fun y ↦ y s * colDiv M j y) := by ext; simp [side]
      rw [hs, Dmul s (coordD s x) hd, Dcoord, (hm.div j).zero]
      simp
    · have hs : side s M i j = (fun _ ↦ 0) := by ext; simp [side, hi, hj]
      simp [hs, hi, partialDerivative]
  unfold colDiv
  simp_rw [h, Finset.sum_sub_distrib]
  simp [colDiv]
lemma fromNondiv (hd : 2 < d) (hU : IsOpen U) (h0 : (0 : E d) ∈ U)
    {s : Fin d} {M : Coeff d} {u : E d → ℝ} (hm : Static s M) (hu : Static s u)
    (hz : M 0 = 1) (dM : ∀ i j, ∀ x ∈ U, DifferentiableAt ℝ (fun y ↦ M y i j) x)
    (lM : ∀ i j k, MemLp (partialDerivative (fun y ↦ M y i j) k) d (volume.restrict U))
    (dc : ∀ j, ContDiffOn ℝ 1 (colDiv M j) U)
    (du : ContDiffOn ℝ 2 u U)
    (heq : ∀ x ∈ U, contract (M x) (hess u x) = 0)
    (hv : ∃ᶠ x in 𝓝 (0 : E d), ∀ᶠ y in 𝓝 x, u y = 0)
    (hn : ∃ᶠ x in 𝓝 (0 : E d), hess u x ≠ 0) :
    ¬ (type_of% @OMA.S_mo_473127.main) := by
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds h0)
  let W := Metric.ball (0 : E d) r
  have hW : IsOpen W := Metric.isOpen_ball
  have hWU : W ⊆ U := Metric.ball_subset_closedBall.trans hsub
  have dS (i j) (x) (hx : x ∈ U) :=
    ((side_reg dc s i j).contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
  have du' (j) : ContDiffOn ℝ 1 (partialDerivative u j) U :=
    (du.fderiv_of_isOpen hU (m := 1) (by norm_num)).clm_apply contDiffOn_const
  refine fromClassical hd hW (Metric.mem_ball_self hr) (A := lift s M) (u := u) ?_
    (fun i j x hx ↦ (dM i j x (hWU hx)).sub (dS i j x (hWU hx))) ?_
    (fun x hx ↦ (du.contDiffAt (hU.mem_nhds (hWU hx))).differentiableAt (by norm_num))
    (fun j x hx ↦ ((du' j).contDiffAt (hU.mem_nhds (hWU hx))).differentiableAt one_ne_zero)
    (fun i j ↦ (((du' j).continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply
      continuousOn_const).mono hWU) ?_ (fun x hx ↦ (lift_eq hu M x).trans (heq x (hWU hx)))
    hv hn
  · ext i j
    simp [lift, side, hz]
  · intro i j k
    have hs : ContinuousOn (partialDerivative (side s M i j) k) U :=
      ((side_reg dc s i j).continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const
    have hsp := localLp hs d _ (isCompact_closedBall 0 r) hsub
    have hsp' := hsp.mono_measure (Measure.restrict_mono Metric.ball_subset_closedBall le_rfl)
    refine (((lM i j k).mono_measure (Measure.restrict_mono hWU le_rfl)).sub hsp').ae_eq ?_
    filter_upwards [ae_restrict_mem hW.measurableSet] with x hx
    exact (Dsub k (dM i j x (hWU hx)) (dS i j x (hWU hx))).symm
  · intro j x hx
    by_cases hj : j = s
    · rw [hj, hu.zero, mul_zero]
    rw [lift_div hm dM dc hU hj _ (hWU hx), zero_mul]

lemma fromApprox (hd : 2 < d) (hU : IsOpen U) (h0 : (0 : E d) ∈ U)
    {s : Fin d} {A : Coeff d} {u : E d → ℝ} (ha : Static s A) (hu : Static s u)
    (hz : A 0 = 1) (du : ContDiffOn ℝ 2 u U) (hu₀ : hess u 0 = 0)
    (hv : ∃ᶠ x in 𝓝 (0 : E d), ∀ᶠ y in 𝓝 x, u y = 0)
    (hn : ∃ᶠ x in 𝓝 (0 : E d), hess u x ≠ 0)
    (M : Coeff d)
    (hm : M = fun x ↦ correct (A x) (hess u x))
    (dM : ∀ i j, ∀ x ∈ U, DifferentiableAt ℝ (fun y ↦ M y i j) x)
    (lM : ∀ i j k, MemLp (partialDerivative (fun y ↦ M y i j) k) d (volume.restrict U))
    (dc : ∀ j, ContDiffOn ℝ 1 (colDiv M j) U) :
    ¬ (type_of% @OMA.S_mo_473127.main) := by
  subst M
  exact fromNondiv hd hU h0 (ha.corrected hu) hu (by simp [hu₀, correct_zero, hz]) dM lM dc
    du (fun x _ ↦ correct_eq _ _) hv hn

end Counterexample

open MeasureTheory OMA.S_mo_473127
open scoped BigOperators ENNReal ContDiff Topology

namespace Counterexample

variable {d : ℕ} {U : Set (E d)}

abbrev V := E 9
abbrev I := Fin 9
abbrev Family := V → V → ℝ

def L (x : V) : ℝ := max 1 (x 0)⁻¹

lemma Lge (x : V) : 1 ≤ L x := le_max_left _ _

lemma Lpos (x : V) : 0 < L x := zero_lt_one.trans_le (Lge x)

def Poly (s : Set V) (f : V → ℝ) : Prop :=
  ∃ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ s, |f x| ≤ C * L x ^ m

variable {s t : Set V} {a b w w' : V → ℝ} {f g : Family} {n : ℕ}

lemma Poly.mono (ha : Poly s a) (h : ∀ x ∈ t, x ∈ s ∧ |b x| ≤ |a x|) : Poly t b := by
  obtain ⟨m, C, hC, hb⟩ := ha
  exact ⟨m, C, hC, fun x hx ↦ (h x hx).2.trans (hb x (h x hx).1)⟩

lemma Poly.bound {C : ℝ} (h : ∀ x ∈ s, |a x| ≤ C) : Poly s a :=
  ⟨0, |C|, abs_nonneg _, fun x hx ↦ by simpa using (h x hx).trans (le_abs_self _)⟩

lemma Poly.const (c : ℝ) : Poly s (fun _ ↦ c) := .bound (fun _ _ ↦ le_rfl)

lemma Poly.pair (ha : Poly s a) (hb : Poly t b) :
    ∃ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ (∀ x ∈ s, |a x| ≤ C * L x ^ m) ∧
      ∀ x ∈ t, |b x| ≤ C * L x ^ m := by
  obtain ⟨m, A, hA, ha⟩ := ha
  obtain ⟨k, B, hB, hb⟩ := hb
  refine ⟨m + k, A + B, by positivity, fun x hx ↦ (ha x hx).trans ?_,
    fun x hx ↦ (hb x hx).trans ?_⟩
  · exact mul_le_mul (by linarith) (pow_le_pow_right₀ (Lge x) (by omega))
      (pow_nonneg (Lpos x).le _) (by positivity)
  · exact mul_le_mul (by linarith) (pow_le_pow_right₀ (Lge x) (by omega))
      (pow_nonneg (Lpos x).le _) (by positivity)

lemma Poly.add (ha : Poly s a) (hb : Poly s b) : Poly s (fun x ↦ a x + b x) := by
  obtain ⟨m, C, hC, ha, hb⟩ := ha.pair hb
  refine ⟨m, C + C, by positivity, fun x hx ↦ ?_⟩
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add (ha x hx) (hb x hx))

lemma Poly.mul (ha : Poly s a) (hb : Poly s b) : Poly s (fun x ↦ a x * b x) := by
  obtain ⟨m, A, hA, ha⟩ := ha
  obtain ⟨k, B, hB, hb⟩ := hb
  refine ⟨m + k, A * B, by positivity, fun x hx ↦ ?_⟩
  rw [abs_mul, pow_add, mul_mul_mul_comm A]
  exact mul_le_mul (ha x hx) (hb x hx) (abs_nonneg _)
    (mul_nonneg hA (pow_nonneg (Lpos x).le _))

lemma Poly.union (ha : Poly s a) (hb : Poly t a) : Poly (s ∪ t) a := by
  obtain ⟨m, C, hC, ha, hb⟩ := ha.pair hb
  exact ⟨m, C, hC, fun x hx ↦ hx.elim (ha x) (hb x)⟩

def pd (i : I) (f : Family) : Family := fun x ↦ partialDerivative (f x) i

def Tiny (s : Set V) (w : V → ℝ) (f : Family) : Prop :=
  (∀ x ∈ s, ContDiffAt ℝ ∞ (f x) x) ∧ Poly s (fun x ↦ w x * f x x)

def Jet (s : Set V) (w : V → ℝ) : ℕ → Family → Prop
  | 0, f => Tiny s w f
  | n + 1, f => Tiny s w f ∧ ∀ i, Jet s w n (pd i f)

def Jets (s : Set V) (w : V → ℝ) (f : Family) : Prop := ∀ n, Jet s w n f

lemma Jet.base (h : Jet s w n f) : Tiny s w f := by
  cases n with
  | zero => exact h
  | succ k => exact h.1

lemma Jet.sm (h : Jet s w n f) {x : V} (hx : x ∈ s) : ContDiffAt ℝ ∞ (f x) x :=
  h.base.1 _ hx

lemma Jet.dv (h : Jet s w (n + 1) f) (i : I) : Jet s w n (pd i f) := h.2 i

lemma Jet.down (h : Jet s w (n + 1) f) : Jet s w n f := by
  induction n generalizing f with
  | zero => exact h.base
  | succ n ih => exact ⟨h.base, fun i ↦ ih (h.dv i)⟩

lemma Jet.loc (h : Jet s w n f) (hs : t ⊆ s) (he : ∀ x ∈ t, f x =ᶠ[𝓝 x] g x) :
    Jet t w n g := by
  induction n generalizing f g with
  | zero =>
    refine ⟨fun x hx ↦ (h.sm (hs hx)).congr_of_eventuallyEq (he x hx).symm,
      h.base.2.mono fun x hx ↦ ⟨hs hx, ?_⟩⟩
    rw [(he x hx).eq_of_nhds]
  | succ n ih =>
    refine ⟨⟨fun x hx ↦ (h.sm (hs hx)).congr_of_eventuallyEq (he x hx).symm,
      h.base.2.mono fun x hx ↦ ⟨hs hx, ?_⟩⟩, fun i ↦ ih (h.dv i) ?_⟩
    · rw [(he x hx).eq_of_nhds]
    intro x hx
    exact ((he x hx).fderiv (𝕜 := ℝ)).mono fun y hy ↦ by simp only [pd, partialDerivative, hy]

lemma Jet.congr (h : Jet s w n f) (he : ∀ x ∈ s, f x =ᶠ[𝓝 x] g x) : Jet s w n g :=
  h.loc (Set.Subset.refl s) he

lemma Jet.wt (h : Jet s w n f) (hw : ∀ x ∈ s, |w' x| ≤ |w x|) : Jet s w' n f := by
  have aux : Tiny s w' f := by
    refine ⟨h.base.1, h.base.2.mono fun x hx ↦ ⟨hx, ?_⟩⟩
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right (hw x hx) (abs_nonneg _)
  induction n generalizing f with
  | zero => exact aux
  | succ n ih =>
    refine ⟨aux, fun i ↦ ih (h.dv i) ?_⟩
    refine ⟨(h.dv i).base.1, (h.dv i).base.2.mono fun x hx ↦ ⟨hx, ?_⟩⟩
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right (hw x hx) (abs_nonneg _)

lemma Jet.union (h : Jet s w n f) (h' : Jet t w n f) : Jet (s ∪ t) w n f := by
  induction n generalizing f with
  | zero => exact ⟨fun x hx ↦ hx.elim (h.base.1 x) (h'.base.1 x), h.base.2.union h'.base.2⟩
  | succ n ih =>
    exact ⟨⟨fun x hx ↦ hx.elim (h.base.1 x) (h'.base.1 x), h.base.2.union h'.base.2⟩,
      fun i ↦ ih (h.dv i) (h'.dv i)⟩
lemma ediff {a : V → ℝ} {x : V} (h : ContDiffAt ℝ ∞ a x) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ a y :=
  ((h.of_le (show (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)).eventually (by simp)).mono
    fun _ hy ↦ hy.differentiableAt one_ne_zero

lemma Jet.add (h : Jet s w n f) (h' : Jet s w n g) :
    Jet s w n (fun x y ↦ f x y + g x y) := by
  have aux {k : ℕ} {F G : Family} (hf : Jet s w k F) (hg : Jet s w k G) :
      Tiny s w (fun x y ↦ F x y + G x y) := by
    refine ⟨fun x hx ↦ (hf.sm hx).add (hg.sm hx), ?_⟩
    simp only [mul_add]
    exact hf.base.2.add hg.base.2
  induction n generalizing f g with
  | zero => exact aux h h'
  | succ n ih =>
    refine ⟨aux h h', fun i ↦ (ih (h.dv i) (h'.dv i)).congr ?_⟩
    intro x hx
    filter_upwards [ediff (h.sm hx), ediff (h'.sm hx)] with y hy hy'
    change _ = fderiv ℝ (f x + g x) y _
    rw [fderiv_add hy hy']
    rfl

lemma Jet.mul (h : Jet s w n f) (h' : Jet s w' n g) :
    Jet s (w * w') n (fun x y ↦ f x y * g x y) := by
  have aux {k : ℕ} {F G : Family} (hf : Jet s w k F) (hg : Jet s w' k G) :
      Tiny s (w * w') (fun x y ↦ F x y * G x y) := by
    refine ⟨fun x hx ↦ (hf.sm hx).mul (hg.sm hx),
      (hf.base.2.mul hg.base.2).mono fun x hx ↦ ⟨hx, ?_⟩⟩
    simp only [Pi.mul_apply]
    exact le_of_eq (congrArg abs (by ring))
  induction n generalizing f g with
  | zero => exact aux h h'
  | succ n ih =>
    refine ⟨aux h h', fun i ↦ ((ih (h.dv i) h'.down).add (ih h.down (h'.dv i))).congr ?_⟩
    intro x hx
    filter_upwards [ediff (h.sm hx), ediff (h'.sm hx)] with y hy hy'
    change _ = fderiv ℝ (f x * g x) y _
    rw [fderiv_mul hy hy']
    simp only [pd, partialDerivative, add_apply, smul_apply, smul_eq_mul]
    ring

lemma Jet.times (h : Jet s w n f) (h' : Jet s 1 n g) :
    Jet s w n (fun x y ↦ f x y * g x y) := by simpa only [mul_one] using h.mul h'

lemma Jet.zero : Jet s w n (fun _ _ ↦ 0) := by
  have aux : Tiny s w (fun _ _ ↦ 0) :=
    ⟨fun _ _ ↦ contDiffAt_const, by simp only [mul_zero]; exact Poly.const _⟩
  induction n with
  | zero => exact aux
  | succ n ih =>
    refine ⟨aux, fun i ↦ ih.congr fun x _ ↦ .of_forall fun y ↦ ?_⟩
    simp [pd, partialDerivative]

lemma Jet.fixed (h : Poly s a) : Jet s 1 n (fun x _ ↦ a x) := by
  have aux : Tiny s 1 (fun x _ ↦ a x) :=
    ⟨fun _ _ ↦ contDiffAt_const, by simpa only [Pi.one_apply, one_mul]⟩
  cases n with
  | zero => exact aux
  | succ n =>
    refine ⟨aux, fun i ↦ Jet.zero.congr fun x _ ↦ .of_forall fun y ↦ ?_⟩
    simp [pd, partialDerivative]

lemma Jet.const (c : ℝ) : Jet s 1 n (fun _ _ ↦ c) := .fixed (.const _)

lemma Jet.neg (h : Jet s w n f) : Jet s w n (fun x y ↦ -f x y) := by
  simpa only [mul_neg, mul_one] using h.times (Jet.const (-1))

lemma Jet.sub (h : Jet s w n f) (h' : Jet s w n g) :
    Jet s w n (fun x y ↦ f x y - g x y) := by simpa only [sub_eq_add_neg] using h.add h'.neg

lemma Jet.inv (h : Jet s w n f) (hl : ∀ x ∈ s, 1 ≤ |w x * f x x|) :
    Jet s w⁻¹ n (fun x y ↦ (f x y)⁻¹) := by
  have nz (x) (hx : x ∈ s) : w x ≠ 0 ∧ f x x ≠ 0 :=
    mul_ne_zero_iff.mp (abs_pos.mp (zero_lt_one.trans_le (hl _ hx)))
  have aux : Tiny s w⁻¹ (fun x y ↦ (f x y)⁻¹) := by
    refine ⟨fun x hx ↦ (h.sm hx).inv (nz _ hx).2, Poly.bound (C := 1) fun x hx ↦ ?_⟩
    rw [Pi.inv_apply, ← mul_inv, abs_inv]
    exact inv_le_one_of_one_le₀ (hl _ hx)
  induction n with
  | zero => exact aux
  | succ n ih =>
    have hi := ih h.down
    refine ⟨aux, fun i ↦ (((hi.mul hi).mul (h.dv i)).neg.wt ?_).congr ?_⟩
    · intro x hx
      simp only [Pi.mul_apply, Pi.inv_apply, mul_assoc, inv_mul_cancel₀ (nz x hx).1, mul_one]
      exact le_rfl
    intro x hx
    filter_upwards [ediff (h.sm hx), (h.sm hx).continuousAt.eventually_ne (nz x hx).2]
      with y hy hn
    have hD := (hasDerivAt_inv hn).comp_hasFDerivAt y hy.hasFDerivAt
    change _ = fderiv ℝ ((fun r : ℝ ↦ r⁻¹) ∘ f x) y _
    rw [hD.fderiv]
    simp only [pd, partialDerivative, smul_apply, smul_eq_mul]
    ring
lemma Jet.chain (h : Jet s 1 n f) {D : (ℝ → ℝ) → Prop}
    (hg : ∀ G, D G → ContDiff ℝ ∞ G)
    (hb : ∀ G, D G → Poly s (fun x ↦ w x * G (f x x)))
    (hd : ∀ G, D G → ∃ H, D H ∧ ∀ r, HasDerivAt G (H r) r)
    {G : ℝ → ℝ} (hG : D G) : Jet s w n (fun x y ↦ G (f x y)) := by
  induction n generalizing G with
  | zero =>
    exact ⟨fun x hx ↦ (hg G hG).contDiffAt.comp x (h.sm hx), hb G hG⟩
  | succ n ih =>
    refine ⟨⟨fun x hx ↦ (hg G hG).contDiffAt.comp x (h.sm hx), hb G hG⟩, fun i ↦ ?_⟩
    obtain ⟨H, hh, hd⟩ := hd G hG
    refine ((ih h.down hh).times (h.dv i)).congr fun x hx ↦ ?_
    filter_upwards [ediff (h.sm hx)] with y hy
    change _ = fderiv ℝ (G ∘ f x) y _
    rw [((hd _).comp_hasFDerivAt y hy.hasFDerivAt).fderiv]
    rfl

lemma Jet.exp (h : Jet s 1 n f) (hb : ∀ x ∈ s, w x * Real.exp (f x x) ≤ 1)
    (hw : ∀ x ∈ s, 0 ≤ w x) : Jet s w n (fun x y ↦ Real.exp (f x y)) := by
  apply h.chain (D := fun G ↦ G = Real.exp) _ _ _ rfl
  · rintro _ rfl
    exact Real.contDiff_exp
  · rintro _ rfl
    apply Poly.bound (C := 1)
    intro x hx
    rw [abs_of_nonneg (mul_nonneg (hw x hx) (Real.exp_pos _).le)]
    exact hb x hx
  · rintro _ rfl
    exact ⟨_, rfl, Real.hasDerivAt_exp⟩

lemma Jet.cos (h : Jet s 1 n f) : Jet s 1 n (fun x y ↦ Real.cos (f x y)) := by
  apply h.chain (D := fun G ↦ G = Real.cos ∨ G = -Real.sin ∨ G = -Real.cos ∨ G = Real.sin)
    _ _ _ (.inl rfl)
  · rintro _ (rfl | rfl | rfl | rfl)
    · exact Real.contDiff_cos
    · exact Real.contDiff_sin.neg
    · exact Real.contDiff_cos.neg
    · exact Real.contDiff_sin
  · rintro _ (rfl | rfl | rfl | rfl) <;> apply Poly.bound (C := 1) <;> intro x hx <;>
      simp only [Pi.one_apply, Pi.neg_apply, one_mul, abs_neg] <;>
      first | exact Real.abs_cos_le_one _ | exact Real.abs_sin_le_one _
  · rintro _ (rfl | rfl | rfl | rfl)
    · exact ⟨-Real.sin, .inr (.inl rfl), Real.hasDerivAt_cos⟩
    · exact ⟨-Real.cos, .inr (.inr (.inl rfl)), fun x ↦ (Real.hasDerivAt_sin x).neg⟩
    · exact ⟨Real.sin, .inr (.inr (.inr rfl)), fun x ↦ by simpa using (Real.hasDerivAt_cos x).neg⟩
    · exact ⟨Real.cos, .inl rfl, Real.hasDerivAt_sin⟩

lemma Jet.profile (h : Jet s 1 n f) {G : ℝ → ℝ} (hg : ContDiff ℝ ∞ G)
    {C : ℝ} (hb : ∀ x ∈ s, |f x x| ≤ C) : Jet s 1 n (fun x y ↦ G (f x y)) := by
  apply h.chain (D := ContDiff ℝ ∞) (fun _ h ↦ h) _ _ hg
  · intro H hH
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := -C) (b := C)).exists_bound_of_continuousOn
      hH.continuous.continuousOn
    apply Poly.bound (C := M)
    intro x hx
    simpa using hM _ (abs_le.mp (hb x hx))
  · intro H hH
    exact ⟨deriv H, ContDiff.deriv' (by simpa using hH), fun r ↦ (hH.differentiable (by simp) r).hasDerivAt⟩

lemma Jet.coord (i : I) (hb : ∀ x ∈ s, ‖x‖ ≤ 1) : Jet s 1 n (fun _ y ↦ y i) := by
  have aux : Tiny s 1 (fun _ y ↦ y i) := by
    refine ⟨fun _ _ ↦ (EuclideanSpace.proj i : V →L[ℝ] ℝ).contDiff.contDiffAt,
      Poly.bound (C := 1) fun x hx ↦ ?_⟩
    simp only [Pi.one_apply, one_mul]
    exact (PiLp.norm_apply_le x i).trans (hb x hx)
  cases n with
  | zero => exact aux
  | succ n =>
    refine ⟨aux, fun j ↦ (Jet.const (if i = j then 1 else 0)).congr fun x _ ↦
      .of_forall fun y ↦ ?_⟩
    change _ = fderiv ℝ (EuclideanSpace.proj i : V →L[ℝ] ℝ) y _
    rw [ContinuousLinearMap.fderiv]
    simp [coordinateVector]

lemma Jet.pow (h : Jet s 1 n f) (m : ℕ) : Jet s 1 n (fun x y ↦ f x y ^ m) := by
  induction m with
  | zero => simpa using (Jet.const (s := s) (n := n) 1)
  | succ m ih => simpa only [pow_succ] using ih.times h

lemma Jet.sum {α : Type} (u : Finset α) {F : α → Family}
    (h : ∀ j ∈ u, Jet s w n (F j)) :
    Jet s w n (fun x y ↦ ∑ j ∈ u, F j x y) := by
  classical
  induction u using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Jet.zero
  | @insert i u hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj ↦ h j (by simp [hj]))

lemma Jet.split (p : V → Prop) (h : Jet {x ∈ s | p x} w n f)
    (h' : Jet {x ∈ s | ¬p x} w n f) : Jet s w n f := by
  apply (h.union h').loc _ (fun _ _ ↦ .rfl)
  intro x hx
  by_cases hp : p x
  · exact Or.inl ⟨hx, hp⟩
  · exact Or.inr ⟨hx, hp⟩

lemma Jet.rest (h : Jet s w n f) (hs : t ⊆ s) : Jet t w n f :=
  h.loc hs (fun _ _ ↦ .rfl)
def front (s : Set V) : Set V := {x ∈ s | 0 < x 0}

def rapid (x : V) : ℝ := Real.exp (L x)

lemma rapid_sq (h : Poly (front s) (fun x ↦ rapid x * a x)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ front s, |a x| ≤ C * x 0 ^ 2 := by
  obtain ⟨m, C, hC, hb⟩ := h
  refine ⟨C * (Nat.factorial (m + 2) : ℝ), by positivity, fun x hx ↦ ?_⟩
  have hL := Lpos x
  have hL' : (L x)⁻¹ ≤ x 0 := inv_le_of_inv_le₀ hx.2 (le_max_right _ _)
  have hf : 0 < (Nat.factorial (m + 2) : ℝ) := by positivity
  have hp := Real.pow_div_factorial_le_exp _ hL.le (m + 2)
  have ho := hb x hx
  rw [abs_mul, abs_of_pos (show 0 < rapid x from Real.exp_pos _)] at ho
  have he := (mul_le_mul_of_nonneg_right hp (abs_nonneg (a x))).trans ho
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (inv_pos.mpr hL).le hL' 2) (mul_nonneg hC hf.le))
  rw [pow_add] at he
  field_simp at he ⊢
  linarith

lemma flat_at (hs : IsOpen s) (hz : ∀ x ∈ s, x 0 ≤ 0 → a x = 0)
    {C : ℝ} (hc : 0 ≤ C) (hb : ∀ x ∈ front s, |a x| ≤ C * x 0 ^ 2)
    {x : V} (hx : x ∈ s) (hx' : x 0 ≤ 0) : HasFDerivAt a (0 : V →L[ℝ] ℝ) x := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have he : ∀ᶠ y in 𝓝 x, C * ‖y - x‖ < ε :=
    (show Continuous (fun y : V ↦ C * ‖y - x‖) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa))
  filter_upwards [he, hs.mem_nhds hx] with y hy hy'
  simp only [hz x hx hx', zero_apply, sub_zero, Real.norm_eq_abs]
  rcases le_or_gt (y 0) 0 with hy₀|hy₀
  · rw [hz y hy' hy₀, abs_zero]
    exact mul_nonneg hε.le (norm_nonneg _)
  have hd : y 0 ≤ ‖y - x‖ :=
    (show y 0 ≤ (y - x) 0 by simp [hx']).trans
      ((le_abs_self _).trans (PiLp.norm_apply_le (y - x) 0))
  refine (hb y ⟨hy', hy₀⟩).trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hy₀.le hd 2) hc).trans ?_)
  rw [sq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hy.le (norm_nonneg _)

lemma Jet.flat (h : Jet (front s) rapid n (fun _ ↦ a)) (hs : IsOpen s)
    (hz : ∀ x ∈ s, x 0 ≤ 0 → a x = 0) {x : V} (hx : x ∈ s) (hx' : x 0 ≤ 0) :
    HasFDerivAt a (0 : V →L[ℝ] ℝ) x := by
  obtain ⟨C, hc, hb⟩ := rapid_sq (a := a) h.base.2
  exact flat_at hs hz hc hb hx hx'

lemma Jet.da (h : Jet (front s) rapid n (fun _ ↦ a)) (hs : IsOpen s)
    (hz : ∀ x ∈ s, x 0 ≤ 0 → a x = 0) (x) (hx : x ∈ s) : DifferentiableAt ℝ a x := by
  rcases le_or_gt (x 0) 0 with h₀|h₀
  · exact (h.flat hs hz hx h₀).differentiableAt
  exact (h.sm (show x ∈ front s from ⟨hx, h₀⟩)).differentiableAt (by simp)

lemma Jet.extend (h : Jet (front s) rapid n (fun _ ↦ a)) (hs : IsOpen s)
    (hz : ∀ x ∈ s, x 0 ≤ 0 → a x = 0) : ContDiffOn ℝ n a s := by
  induction n generalizing a with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun x hx ↦ (h.da hs hz x hx).continuousAt.continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hs]
    refine ⟨fun x hx ↦ (h.da hs hz x hx).differentiableWithinAt, by simp, ?_⟩
    rw [contDiffOn_clm_apply]
    intro y
    have he : y = ∑ i : I, y i • coordinateVector i := by
      ext j
      simp [coordinateVector, Pi.single_apply]
    rw [he]
    simp only [map_sum, map_smul]
    refine ContDiffOn.sum fun i _ ↦ (contDiffOn_const (c := y i)).mul
      (g := partialDerivative a i) ?_
    refine ih (a := partialDerivative a i) (h.dv i) fun x hx hx' ↦ ?_
    simp only [partialDerivative, (h.flat hs hz hx hx').fderiv, zero_apply]

end Counterexample

namespace Counterexample

variable {s : Set V}

variable {A : Coeff 9} {u : V → ℝ} {W : V → ℝ}

def err (A : Coeff 9) (u : V → ℝ) (x : V) : ℝ := contract (A x) (hess u x)

def normH (u : V → ℝ) (x : V) : ℝ := contract (hess u x) (hess u x)

def modif (A : Coeff 9) (u : V → ℝ) (i j : I) (x : V) : ℝ :=
  err A u x / normH u x * hess u x i j

lemma modifBound (hu : Jet s W 4 (fun _ ↦ u))
    (he : Jet s (rapid * W) 2 (fun _ ↦ err A u))
    (hn : ∀ x ∈ s, 1 ≤ W x * W x * normH u x) (i j : I) :
    Jet s rapid 2 (fun _ ↦ modif A u i j) := by
  have h (k l : I) : Jet s W 2 (fun _ y ↦ hess u y k l) := (hu.dv l).dv k
  have h' : Jet s (W * W) 2 (fun _ ↦ normH u) := by
    unfold normH contract
    exact Jet.sum _ fun k _ ↦ Jet.sum _ fun l _ ↦ (h k l).mul (h k l)
  have hn' (x) (hx : x ∈ s) : 1 ≤ |(W * W) x * normH u x| := (hn x hx).trans (le_abs_self _)
  have H := (he.mul (h'.inv hn')).mul (h i j)
  have hw (x) (hx : x ∈ s) : |rapid x| ≤ |(rapid * W * (W * W)⁻¹ * W) x| := by
    have hne : W x ≠ 0 := by
      intro h0
      have h1 := hn x hx
      rw [h0] at h1
      norm_num at h1
    simp only [Pi.mul_apply, Pi.inv_apply]
    exact le_of_eq (congrArg abs (by field_simp))
  unfold modif
  simpa only [div_eq_mul_inv] using H.wt hw

lemma bothSides (hs : IsOpen s) (h0 : (0 : V) ∈ s) :
    (∃ᶠ x in 𝓝 (0 : V), x ∈ front s) ∧
    (∃ᶠ x in 𝓝 (0 : V), x ∈ s ∧ x 0 < 0) := by
  have ht : Filter.Tendsto (fun t : ℝ ↦ t • (coordinateVector 0 : V)) (𝓝 0) (𝓝 0) := by
    simpa using (show Continuous (fun t : ℝ ↦ t • (coordinateVector 0 : V)) by fun_prop).tendsto 0
  constructor
  · have h := ht.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    apply h.frequently
    apply Filter.Eventually.frequently
    filter_upwards [h (hs.mem_nhds h0), self_mem_nhdsWithin] with r hr hr'
    exact ⟨hr, by simpa [coordinateVector] using (show 0 < r from hr')⟩
  · have h := ht.mono_left (nhdsWithin_le_nhds (s := Set.Iio 0))
    apply h.frequently
    apply Filter.Eventually.frequently
    filter_upwards [h (hs.mem_nhds h0), self_mem_nhdsWithin] with r hr hr'
    exact ⟨hr, by simpa [coordinateVector] using (show r < 0 from hr')⟩

lemma colModif (hs : IsOpen s)
    (dA : ∀ i j, ∀ x ∈ s, DifferentiableAt ℝ (fun y ↦ A y i j) x)
    (hA : ∀ j, ∀ x ∈ s, colDiv A j x = 0)
    (hb : ∀ i j, ContDiffOn ℝ 2 (modif A u i j) s) (j : I) :
    ContDiffOn ℝ 1 (colDiv (fun x ↦ correct (A x) (hess u x)) j) s := by
  have h (i) : ContDiffOn ℝ 1 (partialDerivative (modif A u i j) i) s :=
    ((hb i j).fderiv_of_isOpen hs (m := 1) (by norm_num)).clm_apply contDiffOn_const
  apply (ContDiffOn.sum (s := Finset.univ) (fun i _ ↦ h i)).neg.congr
  intro x hx
  rw [show -(∑ i, partialDerivative (modif A u i j) i x) =
      colDiv A j x - ∑ i, partialDerivative (modif A u i j) i x by rw [hA _ _ hx, zero_sub]]
  unfold colDiv
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ Dsub i (dA i j x hx)
    (((hb i j).contDiffAt (hs.mem_nhds hx)).differentiableAt (by norm_num))

lemma viaJets (hs : IsOpen s) (h0 : (0 : V) ∈ s)
    (hu : Static 8 u) (ha : Static 8 A)
    (hu0 : ∀ x ∈ s, x 0 ≤ 0 → u x = 0)
    (ha0 : A 0 = 1)
    (dA : ∀ i j, ∀ x ∈ s, DifferentiableAt ℝ (fun y ↦ A y i j) x)
    (lA : ∀ i j k, MemLp (partialDerivative (fun y ↦ A y i j) k) 9 (volume.restrict s))
    (hA : ∀ j, ∀ x ∈ s, colDiv A j x = 0)
    (hW : ∀ x ∈ front s, rapid x ≤ W x)
    (ju : Jet (front s) W 4 (fun _ ↦ u))
    (he : Jet (front s) (rapid * W) 2 (fun _ ↦ err A u))
    (hn : ∀ x ∈ front s, 1 ≤ W x * W x * normH u x) :
    ¬ (type_of% @OMA.S_mo_473127.main) := by
  have jr := ju.wt (w' := rapid) (fun x hx ↦ by
    rw [abs_of_pos (show 0 < rapid x from Real.exp_pos _)]
    exact (hW x hx).trans (le_abs_self _))
  have hdz (j : I) (x) (hx : x ∈ s) (hx' : x 0 ≤ 0) : partialDerivative u j x = 0 := by
    simp [partialDerivative, (jr.flat hs hu0 hx hx').fderiv]
  have hhz (x) (hx : x ∈ s) (hx' : x 0 ≤ 0) : hess u x = 0 := by
    ext i j
    have h : Jet (front s) rapid 3 (fun _ ↦ partialDerivative u j) := jr.dv j
    simp [hess, partialDerivative, (h.flat hs (hdz j) hx hx').fderiv]
  have hB (i j) : ContDiffOn ℝ 2 (modif A u i j) s := by
    have h := modifBound ju he hn i j
    have hz (x) (hx : x ∈ s) (hx' : x 0 ≤ 0) : modif A u i j x = 0 := by
      simp [modif, hhz x hx hx']
    simpa using h.extend hs hz
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hs.mem_nhds h0)
  have hsub' := Metric.ball_subset_closedBall.trans hsub
  obtain ⟨hp, hm⟩ := bothSides hs h0
  refine fromApprox (d := 9) (by decide) Metric.isOpen_ball (Metric.mem_ball_self hr)
    ha hu ha0 ?_ (hhz _ h0 le_rfl) ?_ ?_ _ rfl ?_ ?_
    (fun j ↦ (colModif hs dA hA hB j).mono hsub')
  · simpa using (jr.down.down.extend hs hu0).mono hsub'
  · apply hm.mono
    rintro x ⟨hx, hx'⟩
    have hlt : ∀ᶠ y in 𝓝 x, y 0 < 0 :=
      (coordD 0 x).continuousAt.eventually (gt_mem_nhds hx')
    filter_upwards [hs.mem_nhds hx, hlt] with y hy hy'
    exact hu0 _ hy hy'.le
  · apply hp.mono
    intro x hx hz
    have h := hn _ hx
    norm_num [normH, contract, hz] at h
  · intro i j x hx
    exact (dA i j x (hsub' hx)).sub
      (((hB i j).contDiffAt (hs.mem_nhds (hsub' hx))).differentiableAt (by norm_num))
  · intro i j k
    have hc : ContinuousOn (partialDerivative (modif A u i j) k) s :=
      ((hB i j).continuousOn_fderiv_of_isOpen hs (by norm_num)).clm_apply continuousOn_const
    have hl := localLp hc 9 _ (isCompact_closedBall 0 r) hsub
    refine (((lA i j k).mono_measure (Measure.restrict_mono hsub' le_rfl)).sub
      (hl.mono_measure (Measure.restrict_mono Metric.ball_subset_closedBall le_rfl))).ae_eq ?_
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    exact (Dsub k (dA i j x (hsub' hx))
      (((hB i j).contDiffAt (hs.mem_nhds (hsub' hx))).differentiableAt (by norm_num))).symm

end Counterexample

open MeasureTheory OMA.S_mo_473127
open scoped BigOperators ENNReal ContDiff Topology

namespace Counterexample

variable {d : ℕ} {U : Set (E d)}

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8a1fe9c76856fba078a5ccf127d92c40e9f48c59/proofs/mo-214402.lean#L937-L1011 (via LTS Wiki)

open Set

lemma band (j : Fin d) (y w : ℝ) :
    volume {x : E d | ‖x‖ ≤ 1 ∧ |x j - y| ≤ w} ≤
      ENNReal.ofReal (2 * w * 2 ^ (d - 1)) := by
  let a : Fin d → ℝ := Function.update (fun _ ↦ -1) j (y - w)
  let b : Fin d → ℝ := Function.update (fun _ ↦ 1) j (y + w)
  have hsub : {x : E d | ‖x‖ ≤ 1 ∧ |x j - y| ≤ w} ⊆
      WithLp.ofLp ⁻¹' (Icc a b) := by
    rintro x ⟨hx, h⟩
    have hc (l : Fin d) : -1 ≤ x l ∧ x l ≤ 1 :=
      abs_le.mp ((PiLp.norm_apply_le x l).trans hx)
    change a ≤ x.ofLp ∧ x.ofLp ≤ b
    constructor
    · intro l
      by_cases hlj : l = j
      · subst l
        simp only [a, Function.update_self]
        linarith [(abs_le.mp h).1]
      · simpa [a, Function.update_of_ne hlj] using (hc l).1
    · intro l
      by_cases hlj : l = j
      · subst l
        simp only [b, Function.update_self]
        linarith [(abs_le.mp h).2]
      · simpa [b, Function.update_of_ne hlj] using (hc l).2
  calc
    _ ≤ volume (WithLp.ofLp ⁻¹' Icc a b) := measure_mono hsub
    _ = volume (Icc a b) := (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
      (show MeasurableSet (Icc a b) from measurableSet_Icc).nullMeasurableSet
    _ = _ := by
      rw [Real.volume_Icc_pi, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
      have hprod : ∏ l ∈ Finset.univ.erase j, ENNReal.ofReal (b l - a l) =
          (ENNReal.ofReal 2) ^ (d - 1) := by
        calc
          _ = ∏ _l ∈ Finset.univ.erase j, ENNReal.ofReal 2 := by
            apply Finset.prod_congr rfl
            intro l hl
            norm_num [a, b, Function.update_of_ne (Finset.ne_of_mem_erase hl)]
          _ = _ := by simp
      rw [hprod, show b j - a j = 2 * w by simp [a, b]; ring,
        ENNReal.ofReal_mul' (by positivity : (0 : ℝ) ≤ 2 ^ (d - 1)), ENNReal.ofReal_pow (by norm_num)]

def strips (j : Fin d) (r : ℝ) : Set (E d) :=
  {x | ‖x‖ ≤ 1 ∧ ∃ k : ℤ, |x j - k * r ^ 20| ≤ 10 * r ^ 32}

lemma strips_measure (j : Fin d) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) :
    volume (strips j r) ≤ ENNReal.ofReal (460 * 2 ^ (d - 1) * r ^ 12) := by
  let m := ⌊11 / r ^ 20⌋
  let I := Finset.Icc (-m) m
  let B (k : ℤ) := {x : E d | ‖x‖ ≤ 1 ∧ |x j - k * r ^ 20| ≤ 10 * r ^ 32}
  have hsub : strips j r ⊆ ⋃ k ∈ I, B k := by
    rintro x ⟨hx, k, hk⟩
    refine mem_iUnion₂.mpr ⟨k, ?_, hx, hk⟩
    have hb : |x j| ≤ 1 := (PiLp.norm_apply_le x j).trans hx
    have hk' : |(k : ℝ) * r ^ 20| ≤ 11 := by
      rw [abs_le] at *
      have h32 := pow_le_one₀ hr.le hr' (n := 32)
      constructor <;> linarith
    rw [abs_mul, abs_of_pos (pow_pos hr 20)] at hk'
    have hk'' : |k| ≤ m := Int.le_floor.mpr (by
      rw [Int.cast_abs]
      exact (le_div_iff₀ (by positivity)).mpr hk')
    exact Finset.mem_Icc.mpr (abs_le.mp hk'')
  have hm : 0 ≤ m := Int.floor_nonneg.mpr (by positivity)
  have hc : (I.card : ℝ) * r ^ 20 ≤ 23 := by
    have hmc : (I.card : ℝ) = 2 * (m : ℝ) + 1 := by
      have hi : (I.card : ℤ) = m + 1 - -m := by
        unfold I
        rw [Int.card_Icc, Int.toNat_of_nonneg (by omega)]
      have hh := congrArg Int.cast (α := ℤ) (β := ℝ) hi
      push_cast at hh
      linarith
    have hmf := (le_div_iff₀ (pow_pos hr 20)).mp (Int.floor_le (11 / r ^ 20))
    rw [hmc]
    unfold m
    nlinarith [pow_le_one₀ hr.le hr' (n := 20)]
  calc
    _ ≤ volume (⋃ k ∈ I, B k) := measure_mono hsub
    _ ≤ ∑ k ∈ I, volume (B k) := measure_biUnion_finset_le I B
    _ ≤ ∑ _k ∈ I, ENNReal.ofReal (2 * (10 * r ^ 32) * 2 ^ (d - 1)) :=
      Finset.sum_le_sum fun k _ ↦ band j _ _
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      convert mul_le_mul_of_nonneg_right hc
        (by positivity : 0 ≤ 20 * r ^ 12 * (2 : ℝ) ^ (d - 1)) using 1 <;> first | rfl | ring

def scale (n : ℕ) : ℝ := (1000 / 1001 : ℝ) ^ n

lemma scale_pos (n : ℕ) : 0 < scale n := by unfold scale; positivity

lemma scale_le (n : ℕ) : scale n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)

lemma int9 {f : E d → ℝ} {s : Set (E d)} {C : ℝ} (hc : 0 ≤ C)
    (hb : ∀ x ∈ s, ‖f x‖ ≤ C) :
    ∫⁻ x in s, ‖f x‖ₑ ^ (9 : ℕ) ≤ ENNReal.ofReal (C ^ 9) * volume s := by
  rw [← setLIntegral_const]
  apply setLIntegral_mono measurable_const
  intro x hx
  rw [ENNReal.ofReal_pow hc, ← ofReal_norm]
  exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal (hb x hx)) _

lemma bandLp {f : E d → ℝ} (j : Fin d) (hf : Measurable f)
    (hv : volume U < ⊤) {C : ℝ} (hc : 0 ≤ C)
    (hb : ∀ x ∈ U, ‖f x‖ ≤ C ∨ ∃ n : ℕ, x ∈ strips j (scale n) ∧ ‖f x‖ ≤ C / scale n) :
    MemLp f 9 (volume.restrict U) := by
  let V := {x | x ∈ U ∧ ‖f x‖ ≤ C}
  let S (n : ℕ) := {x | x ∈ strips j (scale n) ∧ ‖f x‖ ≤ C / scale n}
  have hsub : U ⊆ V ∪ ⋃ n, S n := by
    intro x hx
    rcases hb x hx with h|h
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr (mem_iUnion.mpr h)
  let F (x : E d) := ‖f x‖ₑ ^ (9 : ℕ)
  let B : ℝ := 460 * 2 ^ (d - 1) * C ^ 9
  have hB : 0 ≤ B := by unfold B; positivity
  have he (n : ℕ) : ∫⁻ x in S n, F x ≤ ENNReal.ofReal (B * ((1000 / 1001 : ℝ) ^ 3) ^ n) := by
    have hr := scale_pos n
    have hμ : volume (S n) ≤ ENNReal.ofReal (460 * 2 ^ (d - 1) * scale n ^ 12) :=
      (measure_mono (show S n ⊆ strips j (scale n) from fun _ h ↦ h.1)).trans
        (strips_measure j hr (scale_le n))
    refine (int9 (s := S n) (f := f) (div_nonneg hc hr.le) (fun _ h ↦ h.2)).trans ?_
    refine (mul_le_mul_right hμ _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← pow_mul, mul_comm 3, pow_mul]
    change ENNReal.ofReal _ ≤ ENNReal.ofReal (B * scale n ^ 3)
    apply le_of_eq
    congr 1
    unfold B
    field_simp
  refine ⟨hf.aestronglyMeasurable, ?_⟩
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat]
  change ∫⁻ x in U, F x < ⊤
  refine lt_of_le_of_lt ((lintegral_mono_set hsub).trans (lintegral_union_le F _ _)) ?_
  apply ENNReal.add_lt_top.mpr
  constructor
  · exact lt_of_le_of_lt (int9 hc (fun _ h ↦ h.2))
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (lt_of_le_of_lt (measure_mono (show V ⊆ U from fun _ h ↦ h.1)) hv))
  · refine lt_of_le_of_lt ((lintegral_iUnion_le S F).trans (ENNReal.tsum_le_tsum he)) ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
      ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ (1000 / 1001 : ℝ) ^ 3)
        (by norm_num)).mul_left B)]
    exact ENNReal.ofReal_lt_top

end Counterexample


namespace Counterexample

variable {d : ℕ} {U : Set (E d)}

open Real

structure Dx (i : I) (f g : V → ℝ) : Prop where
  df : Differentiable ℝ f
  eq : ∀ x, partialDerivative f i x = g x

namespace Dx

variable {i : I} {a b c f g h : V → ℝ}

lemma congr (hf : Dx i f a) (e : ∀ x, a x = b x) : Dx i f b :=
  ⟨hf.df, fun x ↦ (hf.eq x).trans (e x)⟩

lemma const (i : I) (r : ℝ) : Dx i (fun _ ↦ r) (fun _ ↦ 0) :=
  ⟨differentiable_const _, fun x ↦ by simp [partialDerivative]⟩

lemma coord (i : I) : Dx i (fun x ↦ x i) (fun _ ↦ 1) :=
  ⟨coordD i, fun x ↦ by rw [Dcoord, if_pos rfl]⟩

lemma other {j : I} (h : j ≠ i) : Dx i (fun x ↦ x j) (fun _ ↦ 0) :=
  ⟨coordD j, fun x ↦ by rw [Dcoord, if_neg h]⟩

lemma mul (hf : Dx i f a) (hg : Dx i g b) :
    Dx i (fun x ↦ f x * g x) (fun x ↦ a x * g x + f x * b x) := by
  refine ⟨hf.df.mul hg.df, fun x ↦ ?_⟩
  rw [Dmul _ (hf.df x) (hg.df x), hf.eq, hg.eq]

lemma add (hf : Dx i f a) (hg : Dx i g b) :
    Dx i (fun x ↦ f x + g x) (fun x ↦ a x + b x) := by
  refine ⟨hf.df.add hg.df, fun x ↦ ?_⟩
  change fderiv ℝ (f + g) x _ = _
  rw [fderiv_add (hf.df x) (hg.df x), ← hf.eq, ← hg.eq]
  rfl

lemma sub (hf : Dx i f a) (hg : Dx i g b) :
    Dx i (fun x ↦ f x - g x) (fun x ↦ a x - b x) := by
  refine ⟨hf.df.sub hg.df, fun x ↦ ?_⟩
  rw [Dsub _ (hf.df x) (hg.df x), hf.eq, hg.eq]

lemma sq (hf : Dx i f a) : Dx i (fun x ↦ f x ^ 2) (fun x ↦ 2 * f x * a x) := by
  simp only [pow_two]
  exact (hf.mul hf).congr fun x ↦ by ring

lemma divc (hf : Dx i f a) (r : ℝ) : Dx i (fun x ↦ f x / r) (fun x ↦ a x / r) := by
  simp only [div_eq_mul_inv]
  exact (hf.mul (const _ _)).congr fun x ↦ by ring

lemma chain {F G : ℝ → ℝ} (hf : Dx i f a) (hd : ∀ t, HasDerivAt F (G t) t) :
    Dx i (fun x ↦ F (f x)) (fun x ↦ a x * G (f x)) := by
  refine ⟨fun x ↦ (hd _).differentiableAt.comp x (hf.df x), fun x ↦ ?_⟩
  change fderiv ℝ (F ∘ f) x _ = _
  rw [((hd _).comp_hasFDerivAt x (hf.df x).hasFDerivAt).fderiv, ← hf.eq, mul_comm]
  rfl

lemma wave (hf : Dx i f a) (hg : Dx i g b) :
    Dx i (fun x ↦ exp (f x) * cos (g x))
      (fun x ↦ exp (f x) * (a x * cos (g x) - b x * sin (g x))) := by
  refine ((hf.chain hasDerivAt_exp).mul (hg.chain hasDerivAt_cos)).congr ?_
  intro x
  ring

lemma wave2 {d' : V → ℝ} (hf : Dx i f a) (hg : Dx i g b) (ha : Dx i a c) (hb : Dx i b d')
    (x : V) :
    partialDerivative (partialDerivative (fun y ↦ exp (f y) * cos (g y)) i) i x =
      exp (f x) * ((a x ^ 2 + c x - b x ^ 2) * cos (g x) -
        (2 * a x * b x + d' x) * sin (g x)) := by
  rw [funext (hf.wave hg).eq]
  rw [((hf.chain hasDerivAt_exp).mul ((ha.mul (hg.chain hasDerivAt_cos)).sub
    (hb.mul (hg.chain hasDerivAt_sin)))).eq]
  ring

end Dx




def R (n : ℕ) : ℝ := (scale n)⁻¹
def eps (n : ℕ) : ℝ := scale n ^ 12
def spanX (n : ℕ) : ℝ := scale n ^ 20
def width (n : ℕ) : ℝ := scale n ^ 32
def M (n : ℕ) : ℝ := 1000000 * R n ^ 42
def N (n : ℕ) : ℝ := R n ^ 18
def Q (n : ℕ) (x : V) : ℝ := 1000 * (x 0 * R n - 1)
def shape (q : ℝ) : ℝ := -100 + 8*q - q^2
def F (n : ℕ) (x : V) : ℝ := R n ^ 80 * shape (Q n x)

def X (n : ℕ) (j : ℤ) (x : V) : ℝ := x 1 / spanX n - 2*j
def Y (n : ℕ) (j : ℤ) (x : V) : ℝ := (x 1 / spanX n - (2*j + 1)) / eps n
def T (n : ℕ) (l : ℤ) (x : V) : ℝ := x 0 / width n - l

def domain : Set V := Metric.ball 0 (1 / 1000)

lemma openDom : IsOpen domain := Metric.isOpen_ball
lemma zeroDom : (0 : V) ∈ domain := Metric.mem_ball_self (by norm_num)

variable {x : V} {n m : ℕ} {j l : ℤ}

lemma small (hx : x ∈ domain) (i : I) : |x i| < 1/1000 :=
  lt_of_le_of_lt (PiLp.norm_apply_le x i) (by simpa using Metric.mem_ball.mp hx)

lemma Rpos (n : ℕ) : 0 < R n := inv_pos.mpr (scale_pos _)
lemma Rge (n : ℕ) : 1 ≤ R n := one_le_inv₀ (scale_pos n) |>.mpr (scale_le n)
lemma epos (n : ℕ) : 0 < eps n := pow_pos (scale_pos _) _
lemma spos (n : ℕ) : 0 < spanX n := pow_pos (scale_pos _) _
lemma wpos (n : ℕ) : 0 < width n := pow_pos (scale_pos _) _
lemma Mpos (n : ℕ) : 0 < M n := by have := Rpos n; unfold M; positivity
lemma Npos (n : ℕ) : 0 < N n := pow_pos (Rpos _) _

lemma M_rel (n : ℕ) : M n * eps n = 1000000 * R n ^ 30 := by
  have := scale_pos n
  unfold M eps R
  field_simp

lemma w_rel (n : ℕ) : spanX n * eps n = width n := by
  unfold spanX eps width
  rw [← pow_add]

lemma R_succ (n : ℕ) : R (n+1) = R n * (1001/1000) := by
  simp only [R, scale, pow_succ, mul_inv]
  ring

lemma Q_succ (n : ℕ) (x : V) : Q (n+1) x = (1001/1000) * Q n x + 1 := by
  unfold Q
  rw [R_succ]
  ring

lemma Q_times (n : ℕ) (x : V) : Q n x * scale n = 1000 * (x 0 - scale n) := by
  have := scale_pos n
  unfold Q R
  field_simp

lemma Q_bounds (h : |Q n x| ≤ 4/5) :
    (999/1000) * scale n ≤ x 0 ∧ x 0 ≤ (1001/1000) * scale n := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  have hs := scale_pos n
  constructor <;> linarith [Q_times n x, mul_le_mul_of_nonneg_right h₁ hs.le,
    mul_le_mul_of_nonneg_right h₂ hs.le]

lemma Q_small (hx : x ∈ domain) (h : |Q n x| ≤ 4/5) : scale n ≤ 1/100 := by
  linarith [(Q_bounds h).1, (small hx 0), le_abs_self (x 0)]

lemma eps_small (hx : x ∈ domain) (h : |Q n x| ≤ 4/5) : eps n ≤ 1/10000 := by
  exact (pow_le_pow_left₀ (scale_pos n).le (Q_small hx h) 12).trans (by norm_num)

lemma bigR (hx : x ∈ domain) (h : |Q n x| ≤ 4/5) : 100 ≤ R n := by
  rw [R, le_inv_comm₀ (by norm_num) (scale_pos n), ← one_div]
  exact Q_small hx h

lemma Q_L (h : |Q n x| ≤ 4/5) : L x ≤ 2 * R n ∧ R n ≤ 2 * L x := by
  obtain ⟨h₁,h₂⟩ := Q_bounds h
  have hr := scale_pos n
  have ht : 0 < x 0 := by linarith
  have h₃ : (x 0)⁻¹ ≤ 2 * R n := by unfold R; field_simp; linarith
  have h₄ : R n ≤ 2 * (x 0)⁻¹ := by unfold R; field_simp; linarith
  exact ⟨max_le (by linarith [Rge n]) h₃,
    h₄.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))⟩

lemma N_L (hx : x ∈ domain) (h : |Q n x| ≤ 4/5) : 10 * L x ≤ N n := by
  have h₁ : R n ^ 2 ≤ R n ^ 18 := pow_le_pow_right₀ (Rge n) (by norm_num)
  unfold N
  nlinarith [(Q_L h).1, bigR hx h]

lemma M_N (n : ℕ) : N n ≤ M n * eps n := by
  rw [M_rel, N]
  linarith [pow_le_pow_right₀ (Rge n) (show 18 ≤ 30 by decide), pow_pos (Rpos n) 18]

lemma M_R (hx : x ∈ domain) (h : |Q n x| ≤ 4/5) : 100 * M n ≤ R n ^ 80 := by
  have h₁ := pow_le_pow_right₀ (Rge n) (show 46 ≤ 80 by decide)
  have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100)
    (bigR hx h) 4) (pow_pos (Rpos n) 42).le
  rw [show 46 = 42 + 4 by decide, pow_add] at h₁
  unfold M
  linarith



lemma Q_cover (hx : x ∈ front domain) : ∃ n, |Q n x| ≤ 51/100 := by
  obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near_of_lt_one hx.2
    (show x 0 ≤ 1 by linarith [small hx.1 0, le_abs_self (x 0)])
    (show (0 : ℝ) < 1000/1001 by norm_num) (by norm_num)
  change scale (n+1) < x 0 at hn
  change x 0 ≤ scale n at hn'
  have h₁ : Q n x ≤ 0 := by
    apply le_of_mul_le_mul_right _ (scale_pos n)
    rw [Q_times]
    linarith
  have h₂ : 0 < Q (n+1) x := by
    apply pos_of_mul_pos_left _ (scale_pos (n+1)).le
    rw [Q_times]
    linarith
  by_cases h : -51/100 ≤ Q n x
  · exact ⟨n, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  exact ⟨n+1, abs_le.mpr ⟨by linarith, by linarith [Q_succ n x]⟩⟩

lemma Q_disj (h : |Q n x| ≤ 4/5) (h' : |Q m x| ≤ 4/5) (he : n % 2 = m % 2) :
    n = m := by
  have lt (k l : ℕ) (hk : |Q k x| ≤ 4/5) (hl : |Q l x| ≤ 4/5) : l < k + 2 := by
    by_contra! hn
    have h₁ : scale l ≤ scale (k + 2) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
    have h₂ : scale (k + 2) = scale k * (1000/1001)^2 := pow_add _ _ _
    have h₃ : (9991/10000) * scale k ≤ x 0 := by
      linarith [Q_times k x, mul_le_mul_of_nonneg_right (abs_le.mp hk).1 (scale_pos k).le,
        scale_pos k]
    linarith [(Q_bounds hl).2, scale_pos k]
  have := lt _ _ h h'
  have := lt _ _ h' h
  omega

lemma qRise {q : ℝ} (hq : -4/5 ≤ q) (hq' : q ≤ -13/20) :
    shape q + 1/10 ≤ (1001/1000)^80 * shape ((1001/1000)*q+1) := by
  have hc : (1001/1000 : ℝ)^80 ≤ 10833/10000 := by norm_num
  have hn : shape ((1001/1000)*q+1) ≤ 0 := by
    unfold shape
    nlinarith
  apply le_trans _ (mul_le_mul_of_nonpos_right hc hn)
  unfold shape
  nlinarith [sq_nonneg (q + 13/20), mul_le_mul_of_nonpos_right hq
    (show q + 13/20 ≤ 0 by linarith)]

lemma qFall {q : ℝ} (hq : 13/20 ≤ q) (hq' : q ≤ 4/5) :
    shape q + 1/10 ≤ (1000/1001)^80 * shape ((1000/1001)*(q-1)) := by
  have hc : (1000/1001 : ℝ)^80 ≤ 9232/10000 := by norm_num
  have hn : shape ((1000/1001)*(q-1)) ≤ 0 := by
    unfold shape
    nlinarith
  apply le_trans _ (mul_le_mul_of_nonpos_right hc hn)
  unfold shape
  nlinarith [sq_nonneg (q - 13/20)]

lemma Q_move (hx : x ∈ domain) (h : |Q n x| ≤ 4/5) (h' : 13/20 ≤ |Q n x|) :
    ∃ m, |Q m x| ≤ 1/2 ∧ F n x + 2 * M n + L x ≤ F m x := by
  have h₁ := M_R hx h
  have h₂ := N_L hx h
  have h₃ : N n ≤ M n := (M_N n).trans
    (mul_le_of_le_one_right (Mpos n).le ((eps_small hx h).trans (by norm_num)))
  have ht : F n x + 2*M n + L x ≤ R n ^ 80 * (shape (Q n x) + 1/10) := by
    unfold F
    linarith [Mpos n]
  obtain ⟨hl,hr⟩ := abs_le.mp h
  rcases le_abs.mp h' with hp | hp
  · cases n with
    | zero => have := Q_small hx h; norm_num [scale] at this
    | succ n =>
      refine ⟨n, abs_le.mpr ⟨by linarith [Q_succ n x], by linarith [Q_succ n x]⟩, ht.trans ?_⟩
      apply le_trans (mul_le_mul_of_nonneg_left (qFall hp hr) (pow_pos (Rpos _) 80).le)
      rw [← mul_assoc, ← mul_pow, R_succ, Q_succ, F]
      apply le_of_eq
      rw [show R n * (1001 / 1000) * (1000 / 1001) = R n by ring,
        show 1000 / 1001 * (1001 / 1000 * Q n x + 1 - 1) = Q n x by ring]
  · refine ⟨n+1, abs_le.mpr ⟨by linarith [Q_succ n x], by linarith [Q_succ n x]⟩, ht.trans ?_⟩
    apply le_trans (mul_le_mul_of_nonneg_left (qRise (q := Q n x) (by linarith) (by linarith)) (pow_pos (Rpos _) 80).le)
    rw [← mul_assoc, ← mul_pow, F, R_succ, Q_succ]

inductive Wave
  | cell (n : ℕ) (j : ℤ)
  | edge (n : ℕ) (j l : ℤ)

namespace Wave

def layer : Wave → ℕ
  | cell n _ | edge n _ _ => n

def tag : Wave → I
  | cell n _ => if n % 2 = 0 then 2 else 5
  | edge n _ l => if n % 2 = 0 then if l % 2 = 0 then 3 else 4
                  else if l % 2 = 0 then 6 else 7

def P : Wave → V → ℝ
  | cell n j, x => F n x + M n * X n j x ^ 2
  | edge n j l, x => F n x + M n * (1 + eps n * (16 - Y n j x ^ 2)) - N n * T n l x ^ 2

def box : Wave → V → Prop
  | cell n j, x => |Q n x| ≤ 3/4 ∧ |X n j x| ≤ 1 - eps n
  | edge n j l, x => |Q n x| ≤ 3/4 ∧ |Y n j x| ≤ 8 ∧ |T n l x| ≤ 3/4

def wide : Wave → V → Prop
  | cell n j, x => |Q n x| ≤ 4/5 ∧ |X n j x| ≤ 1 - eps n
  | edge n j l, x => |Q n x| ≤ 4/5 ∧ |Y n j x| ≤ 9 ∧ |T n l x| ≤ 4/5

def core : Wave → V → Prop
  | cell n j, x => |Q n x| < 13/20 ∧ |X n j x| < 1 - 2*eps n
  | edge n j l, x => |Q n x| < 13/20 ∧ |Y n j x| < 7 ∧ |T n l x| < 13/20

variable {v u : Wave}

lemma tagrange (v : Wave) : 2 ≤ v.tag.val ∧ v.tag.val < 8 := by
  cases v <;> simp only [tag] <;> split_ifs <;> decide

lemma qwide (h : v.wide x) : |Q v.layer x| ≤ 4/5 := by cases v <;> exact h.1

lemma inWide (h : v.box x) : v.wide x := by
  cases v with
  | cell n j => exact ⟨le_trans h.1 (by norm_num), h.2⟩
  | edge n j l =>
    exact ⟨le_trans h.1 (by norm_num), le_trans h.2.1 (by norm_num), le_trans h.2.2 (by norm_num)⟩

lemma inBox (h : v.core x) : v.box x := by
  cases v with
  | cell n j =>
    exact ⟨le_trans h.1.le (by norm_num), le_trans h.2.le (by linarith [epos n])⟩
  | edge n j l =>
    exact ⟨le_trans h.1.le (by norm_num), le_trans h.2.1.le (by norm_num),
      le_trans h.2.2.le (by norm_num)⟩

lemma jClose {k : ℤ} {a : ℝ} (hj : |a - 2*j| < 1) (hk : |a - 2*k| < 1) : j = k := by
  have he : (j : ℝ) < k + 1 := by linarith [(abs_lt.mp hj).1, (abs_lt.mp hk).2]
  have he' : (k : ℝ) < j + 1 := by linarith [(abs_lt.mp hj).2, (abs_lt.mp hk).1]
  have hjk : j < k + 1 := by exact_mod_cast he
  have hkj : k < j + 1 := by exact_mod_cast he'
  omega

lemma yClose (hx : x ∈ domain) (h : |Q n x| ≤ 4/5) (hy : |Y n j x| ≤ 9) :
    |x 1 / spanX n - 1 - 2*j| < 1 := by
  have he : x 1 / spanX n - 1 - 2*j = Y n j x * eps n := by
    unfold Y
    rw [div_mul_cancel₀ _ (epos _).ne']
    ring
  rw [he, abs_mul, abs_of_pos (epos _)]
  exact (mul_le_mul_of_nonneg_right hy (epos n).le).trans_lt (by linarith [eps_small hx h])

lemma unique (hx : x ∈ domain) (h : v.wide x) (h' : u.wide x) (ht : v.tag = u.tag) :
    v = u := by
  have hpar : v.layer % 2 = u.layer % 2 := by
    cases v <;> cases u <;> simp only [layer, tag] at * <;> split_ifs at ht <;> first | contradiction | omega
  have he := Q_disj (qwide h) (qwide h') hpar
  cases v <;> cases u <;> simp only [layer] at he <;> subst_vars
  · rename_i j n k
    exact congrArg (cell n) (jClose (lt_of_le_of_lt h.2 (by linarith [epos n]))
      (lt_of_le_of_lt h'.2 (by linarith [epos n])))
  · simp only [tag] at ht; split_ifs at ht <;> contradiction
  · simp only [tag] at ht; split_ifs at ht <;> contradiction
  · rename_i j l n k p
    have hj := jClose (yClose hx h.1 h.2.1) (yClose hx h'.1 h'.2.1)
    have hl : l % 2 = p % 2 := by simp only [tag] at ht; split_ifs at ht <;> first | contradiction | omega
    have h₁ := abs_le.mp h.2.2
    have h₂ := abs_le.mp h'.2.2
    unfold T at h₁ h₂
    have hp₁ : (l : ℝ) < p + 2 := by linarith
    have hp₂ : (p : ℝ) < l + 2 := by linarith
    have hp₃ : l < p + 2 := by exact_mod_cast hp₁
    have hp₄ : p < l + 2 := by exact_mod_cast hp₂
    rw [hj, show l = p by omega]

lemma toEdge (h : |X n j x| ≤ 1) (h' : 1 - 2*eps n ≤ |X n j x|) :
    ∃ k, |Y n k x| ≤ 2 := by
  have hs : 0 < eps n := epos n
  unfold X at *
  rcases le_total 0 (x 1 / spanX n - 2*j) with hp|hp
  · rw [abs_of_nonneg hp] at h h'
    refine ⟨j, ?_⟩
    rw [Y, abs_div, abs_of_pos hs, div_le_iff₀ hs]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rw [abs_of_nonpos hp] at h h'
    refine ⟨j-1, ?_⟩
    rw [Y, abs_div, abs_of_pos hs, div_le_iff₀ hs]
    push_cast
    exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma nearTime (n : ℕ) (x : V) : ∃ l, |T n l x| ≤ 1/2 := ⟨_, abs_sub_round _⟩

lemma highEdge (n : ℕ) (j l : ℤ) (x : V) (hy : |Y n j x| ≤ 2) (ht : |T n l x| ≤ 1/2) :
    F n x + M n + N n ≤ (edge n j l).P x := by
  have h₁ : Y n j x ^ 2 ≤ 4 := by nlinarith [sq_abs (Y n j x), pow_le_pow_left₀ (abs_nonneg _) hy 2]
  have h₂ : T n l x ^ 2 ≤ 1 := by nlinarith [sq_abs (T n l x), pow_le_pow_left₀ (abs_nonneg _) ht 2]
  rw [P]
  linarith [M_N n, mul_le_mul_of_nonneg_left h₁ (mul_pos (Mpos n) (epos n)).le,
    mul_le_mul_of_nonneg_left h₂ (Npos n).le, Npos n]

lemma findOne (h : |Q n x| ≤ 3/4) : ∃ v : Wave, v.box x ∧ F n x ≤ v.P x := by
  obtain ⟨j, hj⟩ : ∃ j, |X n j x| ≤ 1 := by
    let a := x 1 / spanX n
    refine ⟨round (a/2), ?_⟩
    have he : X n (round (a/2)) x = 2 * (a/2 - round (a/2)) := by unfold X a; ring
    rw [he, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_sub_round (a/2)]
  by_cases h' : |X n j x| ≤ 1 - eps n
  · exact ⟨cell n j, ⟨h, h'⟩, le_add_of_nonneg_right (mul_nonneg (Mpos n).le (sq_nonneg _))⟩
  obtain ⟨k, hk⟩ := toEdge hj (by linarith [epos n])
  obtain ⟨l, hl⟩ := nearTime n x
  exact ⟨edge n k l, ⟨h, by linarith, by linarith⟩,
    le_trans (by linarith [Mpos n, Npos n]) (highEdge _ _ _ _ hk hl)⟩

lemma toCell (hx : x ∈ domain) (h : |Q n x| ≤ 4/5)
    (hy : |Y n j x| ≤ 8) (hy' : 7 ≤ |Y n j x|) :
    ∃ k, |X n k x| ≤ 1 - eps n ∧ 1 - 16 * eps n ≤ X n k x ^ 2 := by
  have he : x 1 / spanX n - (2*j+1) = Y n j x * eps n := by
    unfold Y
    rw [div_mul_cancel₀ _ (epos _).ne']
  obtain ⟨h₁,h₂⟩ := abs_le.mp hy
  rcases le_abs.mp hy' with hp|hp
  · have h₃ := mul_le_mul_of_nonneg_right hp (epos n).le
    have h₄ := mul_le_mul_of_nonneg_right h₂ (epos n).le
    refine ⟨j+1, ?_, ?_⟩
    · unfold X; push_cast
      exact abs_le.mpr ⟨by linarith, by linarith [eps_small hx h]⟩
    · have hb : X n (j+1) x ≤ -1 + 8*eps n := by unfold X; push_cast; linarith
      linarith [sq_nonneg (X n (j+1) x + 1)]
  · have h₃ := mul_le_mul_of_nonneg_right hp (epos n).le
    have h₄ := mul_le_mul_of_nonneg_right h₁ (epos n).le
    refine ⟨j, ?_, ?_⟩
    · unfold X
      exact abs_le.mpr ⟨by linarith [eps_small hx h], by linarith⟩
    · have hb : 1 - 8*eps n ≤ X n j x := by unfold X; linarith
      linarith [sq_nonneg (X n j x - 1)]

lemma topBound (hx : x ∈ domain) (h : v.wide x) :
    v.P x ≤ F v.layer x + 2 * M v.layer := by
  cases v with
  | cell n j =>
    have hb : |X n j x| ≤ 1 := h.2.trans (by linarith [epos n])
    have hb' : X n j x ^ 2 ≤ 2 := by nlinarith [sq_abs (X n j x), pow_le_pow_left₀ (abs_nonneg _) hb 2]
    simp only [P, layer]
    linarith [mul_le_mul_of_nonneg_left hb' (Mpos n).le]
  | edge n j l =>
    have hb : 1 + eps n * (16 - Y n j x ^ 2) ≤ 2 := by
      linarith [eps_small hx h.1, mul_nonneg (epos n).le (sq_nonneg (Y n j x))]
    simp only [P, layer]
    linarith [mul_le_mul_of_nonneg_left hb (Mpos n).le,
      mul_nonneg (Npos n).le (sq_nonneg (T n l x))]

lemma negative (hx : x ∈ domain) (h : v.wide x) : v.P x ≤ -L x := by
  have hq := qwide h
  have he : shape (Q v.layer x) ≤ -1 := by unfold shape; nlinarith
  have hb : N v.layer ≤ M v.layer := (M_N _).trans
    (mul_le_of_le_one_right (Mpos _).le ((eps_small hx hq).trans (by norm_num)))
  refine (topBound hx h).trans ?_
  unfold F
  linarith [mul_le_mul_of_nonneg_left he (pow_pos (Rpos v.layer) 80).le, M_R hx hq,
    N_L hx hq, Mpos v.layer]

lemma gap (hx : x ∈ domain) (h : v.box x) (hc : ¬v.core x) :
    ∃ u : Wave, u.box x ∧ v.P x + L x ≤ u.P x := by
  have hq := qwide (inWide h)
  by_cases hq' : |Q v.layer x| < 13/20
  · have hl := N_L hx hq
    cases v with
    | cell n j =>
      have hp : 1 - 2*eps n ≤ |X n j x| := le_of_not_gt fun h' ↦ hc ⟨hq', h'⟩
      have hj : |X n j x| ≤ 1 := h.2.trans (by linarith [epos n])
      obtain ⟨k, hk⟩ := toEdge hj hp
      obtain ⟨l, ht⟩ := nearTime n x
      refine ⟨edge n k l, ⟨h.1, by linarith, by linarith⟩, le_trans ?_ (highEdge _ _ _ _ hk ht)⟩
      have h₁ : X n j x ^ 2 ≤ 1 := by
        nlinarith [sq_abs (X n j x), pow_le_pow_left₀ (abs_nonneg _) hj 2]
      simp only [layer] at hl
      rw [P]
      linarith [mul_le_mul_of_nonneg_left h₁ (Mpos n).le, Npos n]
    | edge n j l =>
      simp only [layer] at hl hq
      by_cases hy : |Y n j x| < 7
      · have ht : 13/20 ≤ |T n l x| := le_of_not_gt fun h' ↦ hc ⟨hq', hy, h'⟩
        obtain ⟨p, hp⟩ := nearTime n x
        refine ⟨edge n j p, ⟨h.1, h.2.1, by linarith⟩, ?_⟩
        have h₁ : T n p x ^ 2 + 1/10 ≤ T n l x ^ 2 := by
          nlinarith [sq_abs (T n p x), sq_abs (T n l x),
            pow_le_pow_left₀ (abs_nonneg _) hp 2, pow_le_pow_left₀ (by norm_num) ht 2]
        rw [P, P]
        linarith [mul_le_mul_of_nonneg_left h₁ (Npos n).le]
      obtain ⟨k, hk, hk'⟩ := toCell hx hq h.2.1 (le_of_not_gt hy)
      have h₁ : 49 ≤ Y n j x ^ 2 := by
        nlinarith [sq_abs (Y n j x), pow_le_pow_left₀ (by norm_num) (le_of_not_gt hy) 2]
      refine ⟨cell n k, ⟨h.1,hk⟩, ?_⟩
      rw [P, P]
      linarith [M_N n, mul_le_mul_of_nonneg_left hk' (Mpos n).le,
        mul_le_mul_of_nonneg_left h₁ (mul_pos (Mpos n) (epos n)).le,
        mul_nonneg (Npos n).le (sq_nonneg (T n l x)), Npos n]
  obtain ⟨m, hm, hm'⟩ := Q_move hx hq (le_of_not_gt hq')
  obtain ⟨u, hu, hu'⟩ := findOne (n := m) (x := x) (by linarith)
  exact ⟨u, hu, (add_le_add_left (topBound hx (inWide h)) _).trans (hm'.trans hu')⟩

lemma winner (hx : x ∈ front domain) :
    ∃ v : Wave, v.box x ∧ ∀ u : Wave, u.box x → u.P x ≤ v.P x := by
  obtain ⟨n, hn⟩ := Q_cover hx
  obtain ⟨v, hv, _⟩ := findOne (n := n) (x := x) (by linarith)
  have hfin : {u : Wave | u.box x}.Finite :=
    Set.Finite.of_injOn (t := Set.univ) (f := tag) (fun _ _ ↦ Set.mem_univ _)
      (fun _ h _ h' ht ↦ unique hx.1 (inWide h) (inWide h') ht) (Set.finite_univ)
  classical
  obtain ⟨u, hu, hu'⟩ := hfin.toFinset.exists_max_image (fun w ↦ w.P x)
    ⟨v, by simpa using hv⟩
  exact ⟨u, by simpa using hu, fun w hw ↦ hu' w (by simpa using hw)⟩

open Classical in
def best (x : V) : Wave :=
  if h : x ∈ front domain then (winner h).choose else cell 0 0

lemma bestSpec (hx : x ∈ front domain) :
    (best x).box x ∧ ∀ u : Wave, u.box x → u.P x ≤ (best x).P x := by
  rw [best, dif_pos hx]
  exact (winner hx).choose_spec

lemma gapBest (hx : x ∈ front domain) (h : v.box x) (hc : ¬v.core x) :
    v.P x + L x ≤ (best x).P x := by
  obtain ⟨u, hu, hu'⟩ := gap hx.1 h hc
  exact hu'.trans ((bestSpec hx).2 _ hu)

lemma bestCore (hx : x ∈ front domain) : (best x).core x := by
  by_contra hc
  linarith [gapBest hx (bestSpec hx).1 hc, Lge x]

def weight (x : V) : ℝ := Real.exp (-(best x).P x)

lemma weight_ge (hx : x ∈ front domain) : Real.exp (L x) ≤ weight x :=
  Real.exp_le_exp.mpr (by linarith [negative hx.1 (inWide (bestSpec hx).1)])

lemma gridFixed {g : V → ℝ} {b : ℝ} (hg : Continuous g) (x : V) :
    ∀ᶠ y in 𝓝 x, ∀ j : ℤ, |g y - j| ≤ b → |g x - j| ≤ b := by
  let l := ⌈g x - b⌉
  let k := ⌊g x + b⌋
  have hl : (l : ℝ) - 1 < g x - b := by unfold l; linarith [Int.ceil_lt_add_one (g x - b)]
  have hk : g x + b < (k : ℝ) + 1 := Int.lt_floor_add_one _
  have he : ∀ᶠ y in 𝓝 x, (l : ℝ) - 1 < g y - b :=
    (hg.sub continuous_const).continuousAt.eventually (lt_mem_nhds hl)
  have he' : ∀ᶠ y in 𝓝 x, g y + b < (k : ℝ) + 1 :=
    (hg.add continuous_const).continuousAt.eventually (gt_mem_nhds hk)
  filter_upwards [he, he'] with y hy hy' j hj
  obtain ⟨h₁,h₂⟩ := abs_le.mp hj
  have hj₁ : (l : ℝ) - 1 < j := by linarith
  have hj₂ : (j : ℝ) < k + 1 := by linarith
  have hj₃ : l - 1 < j := by exact_mod_cast hj₁
  have hj₄ : j < k + 1 := by exact_mod_cast hj₂
  have hb₁ : g x - b ≤ j := Int.ceil_le.mp (show l ≤ j by omega)
  have hb₂ : (j : ℝ) ≤ g x + b := Int.le_floor.mp (show j ≤ k by omega)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma closedLocal (g : V → ℝ) (hg : Continuous g) (x : V) (b : ℝ) :
    ∀ᶠ y in 𝓝 x, |g y| ≤ b → |g x| ≤ b := by
  by_cases h : |g x| ≤ b
  · exact .of_forall fun _ _ ↦ h
  filter_upwards [hg.abs.continuousAt.eventually (lt_mem_nhds (lt_of_not_ge h))] with y hy
  exact fun hy' ↦ (not_le_of_gt hy hy').elim

lemma cQ (n : ℕ) : Continuous (Q n) := by unfold Q; fun_prop
lemma cX (n : ℕ) (j : ℤ) : Continuous (X n j) := by unfold X; fun_prop
lemma cY (n : ℕ) (j : ℤ) : Continuous (Y n j) := by unfold Y; fun_prop
lemma cT (n : ℕ) (l : ℤ) : Continuous (T n l) := by unfold T; fun_prop

lemma boxClosed (v : Wave) (x : V) : ∀ᶠ y in 𝓝 x, v.box y → v.box x := by
  cases v with
  | cell n j =>
    filter_upwards [closedLocal _ (cQ n) x (3/4),
      closedLocal _ (cX n j) x (1-eps n)] with y hy hy' h
    exact ⟨hy h.1, hy' h.2⟩
  | edge n j l =>
    filter_upwards [closedLocal _ (cQ n) x (3/4), closedLocal _ (cY n j) x 8,
      closedLocal _ (cT n l) x (3/4)] with y hy hy' hy'' h
    exact ⟨hy h.1, hy' h.2.1, hy'' h.2.2⟩

lemma grids (n : ℕ) (x : V) :
    ∀ᶠ y in 𝓝 x, ∀ v : Wave, v.layer = n → v.wide y → v.wide x := by
  have h₁ := gridFixed (g := fun x ↦ x 1 / spanX n) (b := 1 - eps n) (by fun_prop) x
  have h₂ := gridFixed (g := fun x ↦ x 1 / spanX n) (b := 9 * eps n) (by fun_prop) x
  have h₃ := gridFixed (g := fun x ↦ x 0 / width n) (b := 4/5) (by fun_prop) x
  filter_upwards [closedLocal _ (cQ n) x (4/5), h₁,h₂,h₃] with y hq hX hY hT v hv h
  cases v with
  | cell m j =>
    change m = n at hv; subst m
    refine ⟨hq h.1, ?_⟩
    simpa [X] using hX (2*j) (by simpa [X] using h.2)
  | edge m j l =>
    change m = n at hv; subst m
    refine ⟨hq h.1, ?_, hT _ h.2.2⟩
    have he := h.2.1
    rw [Y, abs_div, abs_of_pos (epos _), div_le_iff₀ (epos _)] at he ⊢
    simpa using hY (2*j+1) (by simpa using he)

lemma localBox (hx : 0 < x 0) : ∀ᶠ y in 𝓝 x, ∀ v : Wave, v.wide y → v.wide x := by
  have ht : Filter.Tendsto scale Filter.atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨k,hk⟩ := Filter.eventually_atTop.mp (ht.eventually
    (gt_mem_nhds (show 0 < x 0 / 4 by linarith)))
  have hl : ∀ᶠ y in 𝓝 x, x 0 / 2 < y 0 :=
    (show Continuous (fun y : V ↦ y 0) by fun_prop).continuousAt.eventually
      (lt_mem_nhds (by linarith))
  have he : ∀ᶠ y in 𝓝 x, ∀ n ∈ Set.Iio k, ∀ v : Wave, v.layer = n → v.wide y → v.wide x :=
    (Filter.eventually_all_finite (Set.finite_Iio _)).mpr fun n _ ↦ grids n x
  filter_upwards [he,hl] with y hy hy' v hv
  refine hy v.layer ?_ v rfl hv
  change v.layer < k
  by_contra! h
  have h' : scale v.layer < x 0 / 4 := hk _ h
  linarith [(Q_bounds (qwide hv)).2]

def glue (f : Wave → V → ℝ) (i : I) (x : V) : ℝ :=
  ∑' v : Wave, if v.tag = i then f v x else 0

def Supported (f : Wave → V → ℝ) : Prop := ∀ v x, ¬v.wide x → f v x = 0

variable {f : Wave → V → ℝ} {i : I}

lemma glue_on (hf : Supported f) (hx : x ∈ front domain) (h : v.wide x) (ht : v.tag = i) :
    glue f i =ᶠ[𝓝 x] f v := by
  filter_upwards [localBox hx.2] with y hy
  unfold glue
  rw [tsum_eq_single v, if_pos ht]
  intro u hu
  split
  · rename_i he
    exact hf _ _ fun hw ↦ hu (unique hx.1 (hy u hw) h (he.trans ht.symm))
  · rfl

lemma glue_off (hf : Supported f) (hx : x ∈ front domain)
    (h : ¬∃ v : Wave, v.tag = i ∧ v.wide x) :
    glue f i =ᶠ[𝓝 x] fun _ ↦ 0 := by
  filter_upwards [localBox hx.2] with y hy
  refine (tsum_congr (g := fun _ : Wave ↦ (0 : ℝ)) ?_).trans tsum_zero
  intro v
  split
  · rename_i ht
    exact hf _ _ fun hv ↦ h ⟨v, ht, hy v hv⟩
  · rfl

lemma glue_zero (hf : Supported f) (i : I) (hz : x 0 ≤ 0) : glue f i x = 0 := by
  refine (tsum_congr (g := fun _ : Wave ↦ (0 : ℝ)) ?_).trans tsum_zero
  intro v
  split
  · apply hf
    intro h
    linarith [(Q_bounds (qwide h)).1, scale_pos v.layer]
  · rfl


open Real

lemma tag0 (v : Wave) : v.tag ≠ 0 := by
  intro e
  have h := tagrange v
  rw [e] at h
  norm_num at h
lemma tag1 (v : Wave) : v.tag ≠ 1 := by
  intro e
  have h := tagrange v
  rw [e] at h
  norm_num at h
lemma tag8 (v : Wave) : v.tag ≠ 8 := by
  intro e
  have h := tagrange v
  rw [e] at h
  norm_num at h

def ρ (n : ℕ) := R n ^ 81
def vel (n : ℕ) (x : V) := 1000 * ρ n * (8 - 2 * Q n x)
def acc (n : ℕ) := 2000000 * R n ^ 82
def hv (n : ℕ) (j : ℤ) (x : V) := acc n * spanX n * X n j x
def K (n : ℕ) (l : ℤ) : ℝ := 1000 * (8 - 2 * (1000 * (l * width n * R n - 1)))
def freq (n : ℕ) (l : ℤ) := ρ n * K n l

def phase : Wave → V → ℝ
  | cell n j, x => vel n x * spanX n * X n j x
  | edge n j l, x => freq n l * x (edge n j l).tag

def raw (v : Wave) (x : V) := exp (v.P x) * cos (v.phase x)
def wave : Wave → V → ℝ
  | cell n j, x => x (cell n j).tag * (cell n j).raw x
  | edge n j l, x => (edge n j l).raw x

lemma shft {i k : I} (e : k ≠ i) (x : V) (r : ℝ) : (x + r • coordinateVector i) k = x k := by
  simp [coordinateVector, e]

lemma sP (v : Wave) {i : I} (a : i ≠ 0) (b : i ≠ 1) : Static i v.P := by
  intro x r
  cases v <;> simp [P, F, Q, X, Y, T, shft a.symm, shft b.symm]

lemma sPhase (v : Wave) {i : I} (a : i ≠ 0) (b : i ≠ 1) (c : i ≠ v.tag) :
    Static i v.phase := by
  intro x r
  cases v <;> simp only [phase, vel, Q, X, shft a.symm, shft b.symm, shft c.symm]

lemma sWave (v : Wave) {i : I} (a : i ≠ 0) (b : i ≠ 1) (c : i ≠ v.tag) :
    Static i v.wave := by
  intro x r
  have h := sPhase v a b c x r
  have h' := sP v a b x r
  cases v <;> simp only [wave, raw, h, h', shft c.symm]

lemma dX (n : ℕ) (j : ℤ) : Dx 1 (X n j) (fun _ ↦ 1 / spanX n) :=
  (((Dx.coord 1).divc (spanX n)).sub (.const _ (2*j))).congr fun x ↦ by ring

lemma dY (n : ℕ) (j : ℤ) : Dx 1 (Y n j) (fun _ ↦ 1 / width n) := by
  refine ((((Dx.coord 1).divc (spanX n)).sub (.const _ (2*j+1))).divc (eps n)).congr ?_
  intro x
  rw [← w_rel, div_mul_eq_div_div, sub_zero]

lemma dT (n : ℕ) (l : ℤ) : Dx 0 (T n l) (fun _ ↦ 1 / width n) :=
  (((Dx.coord 0).divc (width n)).sub (.const _ l)).congr fun x ↦ by ring

lemma dQ (n : ℕ) : Dx 0 (Q n) (fun _ ↦ 1000 * R n) :=
  ((Dx.const 0 1000).mul (((Dx.coord 0).mul (.const _ (R n))).sub (.const _ 1))).congr
    fun x ↦ by ring

lemma dF (n : ℕ) : Dx 0 (F n) (vel n) := by
  refine ((Dx.const 0 (R n ^ 80)).mul (((Dx.const _ (-100)).add
    ((Dx.const _ 8).mul (dQ n))).sub (dQ n).sq)).congr ?_
  intro x
  unfold vel ρ
  ring

lemma dvel (n : ℕ) : Dx 0 (vel n) (fun _ ↦ -acc n) := by
  refine ((Dx.const 0 (1000 * ρ n)).mul ((Dx.const _ 8).sub
    ((Dx.const _ 2).mul (dQ n)))).congr ?_
  intro x
  unfold ρ acc
  ring

lemma dhv (n : ℕ) (j : ℤ) : Dx 1 (hv n j) (fun _ ↦ acc n) := by
  refine ((Dx.const 1 (acc n * spanX n)).mul (dX n j)).congr ?_
  intro x
  have := spos n
  field_simp
  ring

lemma dX0 (n : ℕ) (j : ℤ) : Dx 0 (X n j) (fun _ ↦ 0) :=
  ⟨(dX n j).df, Static.zero (s := 0) (f := X n j)
    (by intro x r; simp [X, shft (show (1 : I) ≠ 0 by decide)])⟩

lemma dF1 (n : ℕ) : Dx 1 (F n) (fun _ ↦ 0) :=
  ⟨(dF n).df, Static.zero (s := 1) (f := F n)
    (by intro x r; simp [F, Q, shft (show (0 : I) ≠ 1 by decide)])⟩

lemma dP0c (n : ℕ) (j : ℤ) : Dx 0 (cell n j).P (vel n) :=
  ((dF n).add ((Dx.const _ (M n)).mul (dX0 n j).sq)).congr fun x ↦ by ring

lemma dP1c (n : ℕ) (j : ℤ) : Dx 1 (cell n j).P (hv n j) := by
  refine ((dF1 n).add ((Dx.const _ (M n)).mul (dX n j).sq)).congr ?_
  intro x
  have := scale_pos n
  unfold hv acc M R spanX
  field_simp
  ring

lemma dp0c (n : ℕ) (j : ℤ) : Dx 0 (cell n j).phase (fun x ↦ -hv n j x) := by
  refine (((dvel n).mul (.const _ (spanX n))).mul (dX0 n j)).congr ?_
  intro x
  unfold hv
  ring

lemma dp1c (n : ℕ) (j : ℤ) : Dx 1 (cell n j).phase (vel n) := by
  have h : Dx 1 (vel n) (fun _ ↦ 0) :=
    ⟨(dvel n).df, Static.zero (s := 1) (f := vel n)
      (by intro x r; simp [vel, Q, shft (show (0 : I) ≠ 1 by decide)])⟩
  refine ((h.mul (.const _ (spanX n))).mul (dX n j)).congr ?_
  intro x
  have := spos n
  field_simp
  ring
def et (n : ℕ) (l : ℤ) (x : V) :=
  ρ n * (K n l - 2000002 * scale n ^ 31 * T n l x)
def ex (n : ℕ) (j : ℤ) (x : V) :=
  ρ n * (-2000000 * scale n ^ 19 * Y n j x)
def ett (n : ℕ) := ρ n ^ 2 * (-2000002 * scale n ^ 80)
def exx (n : ℕ) := ρ n ^ 2 * (-2000000 * scale n ^ 68)

lemma K_eq (n : ℕ) (l : ℤ) (x : V) :
    K n l = 1000 * (8 - 2 * Q n x) + 2000000 * scale n ^ 31 * T n l x := by
  have := scale_pos n
  unfold K Q T R width
  field_simp
  ring

lemma dP0e (n : ℕ) (j l : ℤ) : Dx 0 (edge n j l).P (et n l) := by
  have h : Dx 0 (Y n j) (fun _ ↦ 0) :=
    ⟨(dY n j).df, Static.zero (s := 0) (f := Y n j)
      (by intro x r; simp [Y, shft (show (1 : I) ≠ 0 by decide)])⟩
  refine (((dF n).add ((Dx.const _ (M n)).mul ((Dx.const _ 1).add
    ((Dx.const _ (eps n)).mul ((Dx.const _ 16).sub h.sq))))).sub
    ((Dx.const _ (N n)).mul (dT n l).sq)).congr ?_
  intro x
  unfold et vel
  rw [K_eq n l x]
  simp only [zero_mul, mul_zero, sub_zero, zero_add, add_zero]
  have := scale_pos n
  unfold N width ρ R
  field_simp
  ring

lemma dP1e (n : ℕ) (j l : ℤ) : Dx 1 (edge n j l).P (ex n j) := by
  have h : Dx 1 (T n l) (fun _ ↦ 0) :=
    ⟨(dT n l).df, Static.zero (s := 1) (f := T n l)
      (by intro x r; simp [T, shft (show (0 : I) ≠ 1 by decide)])⟩
  refine (((dF1 n).add ((Dx.const _ (M n)).mul ((Dx.const _ 1).add
    ((Dx.const _ (eps n)).mul ((Dx.const _ 16).sub (dY n j).sq))))).sub
    ((Dx.const _ (N n)).mul h.sq)).congr ?_
  intro x
  simp only [zero_mul, mul_zero, sub_zero, zero_add, add_zero]
  have := scale_pos n
  unfold ex M eps ρ R width
  field_simp
  ring

lemma dett (n : ℕ) (l : ℤ) : Dx 0 (et n l) (fun _ ↦ ett n) := by
  refine ((Dx.const _ (ρ n)).mul ((Dx.const _ (K n l)).sub
    ((Dx.const _ (2000002 * scale n ^ 31)).mul (dT n l)))).congr ?_
  intro x
  have := scale_pos n
  unfold ett ρ R width
  field_simp
  ring

lemma dexx (n : ℕ) (j : ℤ) : Dx 1 (ex n j) (fun _ ↦ exx n) := by
  refine ((Dx.const _ (ρ n)).mul ((Dx.const _ (-2000000 * scale n ^ 19)).mul (dY n j))).congr ?_
  intro x
  have := scale_pos n
  unfold exx ρ R width
  field_simp
  ring

lemma dPz (v : Wave) : Dx v.tag v.P (fun _ ↦ 0) := by
  refine ⟨?_, (sP v v.tag0 v.tag1).zero⟩
  cases v with
  | cell n j => exact (dP0c n j).df
  | edge n j l => exact (dP0e n j l).df

lemma dpze (n : ℕ) (j l : ℤ) : Dx (edge n j l).tag (edge n j l).phase (fun _ ↦ freq n l) :=
  ((Dx.const _ (freq n l)).mul (Dx.coord (edge n j l).tag)).congr fun x ↦ by ring

lemma dpe {i : I} (hi : (edge n j l).tag ≠ i) :
    Dx i (edge n j l).phase (fun _ ↦ 0) :=
  ((Dx.const _ (freq n l)).mul (Dx.other hi)).congr fun x ↦ by ring

lemma dpzc (n : ℕ) (j : ℤ) : Dx (cell n j).tag (cell n j).phase (fun _ ↦ 0) := by
  refine ⟨(dp0c n j).df, Static.zero ?_⟩
  intro x r
  simp only [phase, vel, Q, X, shft (tag0 (cell n j)).symm, shft (tag1 (cell n j)).symm]

lemma waveC (n : ℕ) (j : ℤ) :
    (cell n j).wave = fun y ↦ y (cell n j).tag * (cell n j).raw y := rfl

lemma waveE (n : ℕ) (j l : ℤ) : (edge n j l).wave = (edge n j l).raw := rfl

lemma zMult {i z : I} {f a : V → ℝ} (h : z ≠ i) (hf : Dx i f a)
    (ha : Differentiable ℝ a) (x : V) :
    hess (fun y ↦ y z * f y) x i i = x z * hess f x i i := by
  have h' : Dx i (fun y ↦ y z * f y) (fun y ↦ y z * a y) :=
    ((Dx.other h).mul hf).congr fun y ↦ by ring
  unfold hess
  rw [funext h'.eq, funext hf.eq, Dmul _ (coordD _ _) (ha x), (Dx.other h).eq]
  ring

lemma zCell (n : ℕ) (j : ℤ) :
    partialDerivative (cell n j).wave (cell n j).tag = (cell n j).raw := by
  refine funext fun x ↦ ?_
  rw [waveC]
  unfold raw
  rw [Dmul _ (coordD _ _) (((cell n j).dPz.wave (dpzc n j)).df x),
    ((cell n j).dPz.wave (dpzc n j)).eq, (Dx.coord _).eq]
  ring

lemma zEdge (n : ℕ) (j l : ℤ) (x : V) :
    hess (edge n j l).wave x (edge n j l).tag (edge n j l).tag =
    -(freq n l ^ 2) * (edge n j l).raw x := by
  rw [waveE]
  unfold raw
  rw [hess, Dx.wave2 (edge n j l).dPz (dpze n j l)
    (Dx.const _ _) (Dx.const _ _) x]
  ring

lemma tzEdge (n : ℕ) (j l : ℤ) (x : V) :
    hess (edge n j l).wave x 0 (edge n j l).tag =
    -freq n l * et n l x * exp ((edge n j l).P x) * sin ((edge n j l).phase x) := by
  have hd := ((edge n j l).dPz.wave (dpze n j l)).congr
    (b := fun y ↦ -freq n l * exp ((edge n j l).P y) * sin ((edge n j l).phase y))
    (fun y ↦ by ring)
  rw [waveE]
  unfold raw
  rw [hess, funext hd.eq, (((Dx.const 0 (-freq n l)).mul
    ((dP0e n j l).chain hasDerivAt_exp)).mul
    ((dpe (edge n j l).tag0).chain hasDerivAt_sin)).eq]
  ring

lemma traceCell (n : ℕ) (j : ℤ) (x : V) (a : ℝ) :
    hess (cell n j).wave x 0 0 + hess (cell n j).wave x 1 1 +
    a * hess (cell n j).wave x (cell n j).tag (cell n j).tag = 0 := by
  have h₀ : Dx 0 (fun y ↦ -hv n j y) (fun _ ↦ 0) :=
    ⟨(dhv n j).df.neg, Static.zero (s := 0) (f := fun y ↦ -hv n j y)
      (by intro x r; simp [hv, X, shft (show (1 : I) ≠ 0 by decide)])⟩
  have h₁ : Dx 1 (vel n) (fun _ ↦ 0) :=
    ⟨(dvel n).df, Static.zero (s := 1) (f := vel n)
      (by intro x r; simp [vel, Q, shft (show (0 : I) ≠ 1 by decide)])⟩
  have d₀ := (dP0c n j).wave (dp0c n j)
  have d₁ := (dP1c n j).wave (dp1c n j)
  have d₀' := ((dP0c n j).chain hasDerivAt_exp).mul (((dvel n).mul
    ((dp0c n j).chain hasDerivAt_cos)).sub (h₀.mul ((dp0c n j).chain hasDerivAt_sin)))
  have d₁' := ((dP1c n j).chain hasDerivAt_exp).mul (((dhv n j).mul
    ((dp1c n j).chain hasDerivAt_cos)).sub (h₁.mul ((dp1c n j).chain hasDerivAt_sin)))
  have hz : hess (cell n j).wave x (cell n j).tag (cell n j).tag = 0 := by
    rw [hess, zCell]
    unfold raw
    rw [((cell n j).dPz.wave (dpzc n j)).eq]
    ring
  rw [hz]
  rw [waveC]
  unfold raw
  rw [zMult (cell n j).tag0 d₀ d₀'.df, zMult (cell n j).tag1 d₁ d₁'.df,
    hess, (dP0c n j).wave2 (dp0c n j) (dvel n) h₀, hess, (dP1c n j).wave2 (dp1c n j) (dhv n j) h₁]
  ring

def polyC (r k t y : ℝ) : ℝ :=
  (-4000004*k*t + 2000002^2*r^31*t^2 + 2000000^2*r^7*y^2 -
    2000002*r^49 - 2000000*r^37) * (k⁻¹)^2

def cRaw (n : ℕ) (j l : ℤ) (x : V) :=
  scale n ^ 31 * polyC (scale n) (K n l) (T n l x) (Y n j x)

lemma Kbounds (hx : x ∈ domain) (h : (edge n j l).wide x) :
    5000 ≤ K n l ∧ K n l ≤ 11000 ∧ 1 ≤ et n l x := by
  obtain ⟨hq,_,ht⟩ := h
  have hr := pow_le_pow_left₀ (scale_pos n).le (Q_small hx hq) 31
  have hr' : scale n ^ 31 ≤ 1 / 100000 := hr.trans (by norm_num)
  have hv : |scale n ^ 31 * T n l x| ≤ 1/100000 := by
    rw [abs_mul, abs_of_pos (pow_pos (scale_pos n) _)]
    exact mul_le_of_le_one_right (pow_pos (scale_pos n) _).le (ht.trans (by norm_num)) |>.trans hr'
  have hk : 5000 ≤ K n l ∧ K n l ≤ 11000 := by
    constructor <;> linarith [(abs_le.mp hq).1, (abs_le.mp hq).2, (abs_le.mp hv).1,
      (abs_le.mp hv).2, K_eq n l x]
  exact ⟨hk.1, hk.2, one_le_mul_of_one_le_of_one_le (one_le_pow₀ (Rge n))
    (by linarith [hk.1, (abs_le.mp hv).2])⟩

lemma cRawEq (n : ℕ) (j l : ℤ) (x : V) (hk : K n l ≠ 0) :
    (1 + cRaw n j l x) * freq n l ^ 2 = et n l x ^ 2 + ett n + ex n j x ^ 2 + exx n := by
  unfold cRaw polyC freq et ex ett exx
  field_simp
  ring

lemma traceEdge (n : ℕ) (j l : ℤ) (x : V) (hk : K n l ≠ 0) :
    hess (edge n j l).wave x 0 0 + hess (edge n j l).wave x 1 1 +
    (1 + cRaw n j l x) * hess (edge n j l).wave x (edge n j l).tag (edge n j l).tag = 0 := by
  rw [zEdge, ← mul_assoc, mul_neg, cRawEq _ _ _ _ hk, waveE]
  unfold raw hess
  rw [(dP0e n j l).wave2 (dpe (edge n j l).tag0) (dett n l) (.const _ _),
    (dP1e n j l).wave2 (dpe (edge n j l).tag1) (dexx n j) (.const _ _)]
  ring

lemma cellLarge (n : ℕ) (j : ℤ) (x : V) (h : (cell n j).wide x) :
    exp ((cell n j).P x) ^ 2 ≤ hess (cell n j).wave x 0 (cell n j).tag ^ 2 +
      hess (cell n j).wave x 1 (cell n j).tag ^ 2 := by
  have hlam : 1 ≤ vel n x := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (Rge n)))
    (by linarith [(abs_le.mp h.1).2])
  unfold hess
  rw [zCell]
  unfold raw
  rw [((dP0c n j).wave (dp0c n j)).eq, ((dP1c n j).wave (dp1c n j)).eq]
  calc
    _ ≤ exp ((cell n j).P x) ^ 2 * (vel n x ^ 2 + hv n j x ^ 2) := by
      apply le_mul_of_one_le_right (sq_nonneg _)
      nlinarith [sq_nonneg (hv n j x)]
    _ = _ := by
      conv_lhs => rw [← mul_one (_ * _), ← sin_sq_add_cos_sq ((cell n j).phase x)]
      ring

lemma edgeLarge (hx : x ∈ domain) (h : (edge n j l).wide x) :
    exp ((edge n j l).P x) ^ 2 ≤ hess (edge n j l).wave x 0 (edge n j l).tag ^ 2 +
      hess (edge n j l).wave x (edge n j l).tag (edge n j l).tag ^ 2 := by
  have hk : 1 ≤ freq n l := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (Rge n))
    (by linarith [(Kbounds hx h).1])
  have h₁ := (Kbounds hx h).2.2
  rw [tzEdge, zEdge, raw]
  calc
    _ = (exp ((edge n j l).P x) * sin ((edge n j l).phase x)) ^ 2 +
        (exp ((edge n j l).P x) * cos ((edge n j l).phase x)) ^ 2 := by
      rw [mul_pow, mul_pow, ← mul_add, sin_sq_add_cos_sq, mul_one]
    _ ≤ _ := by
      rw [mul_assoc (-freq _ _ * _), mul_pow (-freq _ _ * _), mul_pow (-(freq _ _ ^ 2)),
        neg_sq, neg_mul, neg_sq]
      exact add_le_add (le_mul_of_one_le_left (sq_nonneg _)
        (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hk h₁)))
        (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (one_le_pow₀ hk)))

lemma large (hx : x ∈ domain) (h : v.wide x) : ∃ i : I, i ≠ 0 ∧
    exp (v.P x) ^ 2 ≤ hess v.wave x 0 v.tag ^ 2 + hess v.wave x i v.tag ^ 2 := by
  cases v with
  | cell n j => exact ⟨1, by decide, cellLarge n j x h⟩
  | edge n j l => exact ⟨_, tag0 _, edgeLarge hx h⟩




def window (a b t : ℝ) :=
  smoothTransition ((b - t) / (b - a)) * smoothTransition ((b + t) / (b - a))

lemma winOn {a b t : ℝ} (hab : a < b) (ht : |t| ≤ a) : window a b t = 1 := by
  obtain ⟨h,h'⟩ := abs_le.mp ht
  rw [window, smoothTransition.one_of_one_le ((le_div_iff₀ (by linarith : 0 < b-a)).mpr
    (by linarith)), smoothTransition.one_of_one_le ((le_div_iff₀ (by linarith : 0 < b-a)).mpr
    (by linarith)), mul_one]

lemma winOff {a b t : ℝ} (hab : a < b) (ht : ¬ |t| ≤ b) : window a b t = 0 := by
  rw [window]
  rcases lt_abs.mp (lt_of_not_ge ht) with h|h
  · rw [smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr h.le) (by linarith)), zero_mul]
  · rw [smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (show b+t ≤ 0 by linarith) (by linarith)), mul_zero]

lemma winSm (a b : ℝ) : ContDiff ℝ ∞ (window a b) :=
  (smoothTransition.contDiff.comp (show ContDiff ℝ ∞ (fun t ↦ (b-t)/(b-a)) by fun_prop)).mul
    (smoothTransition.contDiff.comp (show ContDiff ℝ ∞ (fun t ↦ (b+t)/(b-a)) by fun_prop))

def mainCut := window (13/20) (3/4)
def extCut := window (31/40) (4/5)
def spaceCut := window 7 8
def extSpace := window (17/2) 9

def mask : Wave → V → ℝ
  | cell n j, x => mainCut (Q n x) * window (1-2*eps n) (1-eps n) (X n j x)
  | edge n j l, x => mainCut (Q n x) * spaceCut (Y n j x) * mainCut (T n l x)

def part (v : Wave) (x : V) := v.wave x * v.mask x
def modC (n : ℕ) (j l : ℤ) (x : V) :=
  polyC (scale n) (K n l) (T n l x) (Y n j x) * extCut (Q n x) *
    extSpace (Y n j x) * extCut (T n l x)
def patch : Wave → V → ℝ
  | cell _ _, _ => 0
  | edge n j l, x => scale n ^ 31 * modC n j l x

lemma partBox (v : Wave) (x : V) (h : ¬v.box x) : v.part x = 0 := by
  apply mul_eq_zero_of_right
  cases v with
  | cell n j =>
    rw [mask]
    by_cases hq : |Q n x| ≤ 3/4
    · rw [winOff (by linarith [epos n]) (fun hX ↦ h ⟨hq,hX⟩), mul_zero]
    · rw [mainCut, winOff (by norm_num) hq, zero_mul]
  | edge n j l =>
    simp only [mask, mainCut, spaceCut]
    by_cases hq : |Q n x| ≤ 3/4
    · by_cases hy : |Y n j x| ≤ 8
      · rw [winOff (by norm_num) (fun ht ↦ h ⟨hq,hy,ht⟩), mul_zero]
      · rw [winOff (by norm_num) hy, mul_zero, zero_mul]
    · rw [winOff (by norm_num) hq, zero_mul, zero_mul]

lemma partSupp : Supported part := fun v x h ↦ partBox v x (fun h' ↦ h (inWide h'))

lemma patchSupp : Supported patch := by
  intro v x h
  cases v with
  | cell n j => rfl
  | edge n j l =>
    simp only [patch, modC, extCut, extSpace]
    by_cases hq : |Q n x| ≤ 4/5
    · by_cases hy : |Y n j x| ≤ 9
      · rw [winOff (by norm_num) (fun ht ↦ h ⟨hq,hy,ht⟩), mul_zero, mul_zero]
      · rw [winOff (by norm_num) hy, mul_zero, zero_mul, mul_zero]
    · rw [winOff (by norm_num) hq, mul_zero, zero_mul, zero_mul, mul_zero]

lemma partOff (h : ¬v.box x) : v.part =ᶠ[𝓝 x] fun _ ↦ 0 := by
  filter_upwards [boxClosed v x] with y hy
  exact partBox v y (fun h' ↦ h (hy h'))

lemma coreNear (h : v.core x) : ∀ᶠ y in 𝓝 x, v.core y := by
  cases v with
  | cell n j =>
    exact ((cQ n).abs.continuousAt.eventually (gt_mem_nhds h.1)).and
      ((cX n j).abs.continuousAt.eventually (gt_mem_nhds h.2))
  | edge n j l =>
    exact ((cQ n).abs.continuousAt.eventually (gt_mem_nhds h.1)).and
      (((cY n j).abs.continuousAt.eventually (gt_mem_nhds h.2.1)).and
        ((cT n l).abs.continuousAt.eventually (gt_mem_nhds h.2.2)))

lemma partOn (h : v.core x) : v.part =ᶠ[𝓝 x] v.wave := by
  filter_upwards [coreNear h] with y hy
  cases v with
  | cell n j =>
    rw [part, mask, mainCut, winOn (by norm_num) hy.1.le, winOn (by linarith [epos n]) hy.2.le,
      one_mul, mul_one]
  | edge n j l =>
    simp only [part, mask, mainCut, spaceCut, winOn (by norm_num : (13:ℝ)/20 < 3/4) hy.1.le,
      winOn (by norm_num : (7:ℝ) < 8) hy.2.1.le,
      winOn (by norm_num : (13:ℝ)/20 < 3/4) hy.2.2.le, mul_one]

lemma patchOn (h : (edge n j l).box x) : (edge n j l).patch x = cRaw n j l x := by
  have hq : |Q n x| ≤ 31/40 := h.1.trans (by norm_num)
  have hy : |Y n j x| ≤ 17/2 := h.2.1.trans (by norm_num)
  have ht : |T n l x| ≤ 31/40 := h.2.2.trans (by norm_num)
  simp only [patch, modC, extCut, extSpace, cRaw, winOn (by norm_num : (31:ℝ)/40 < 4/5) hq,
    winOn (by norm_num : (17:ℝ)/2 < 9) hy, winOn (by norm_num : (31:ℝ)/40 < 4/5) ht, mul_one]

def signal (x : V) := ∑ i : I, glue part i x
def coeff : Coeff 9 := fun x i j ↦ if j = i then 1 + glue patch i x else 0

lemma sMask (v : Wave) {i : I} (a : i ≠ 0) (b : i ≠ 1) : Static i v.mask := by
  intro x r
  cases v <;> simp only [mask, Q, X, Y, T, shft a.symm, shft b.symm]

lemma sPatch (v : Wave) {i : I} (a : i ≠ 0) (b : i ≠ 1) : Static i v.patch := by
  intro x r
  cases v <;> simp only [patch, modC, Q, Y, T, shft a.symm, shft b.symm]

lemma sGlue {i k : I} {g : Wave → V → ℝ}
    (h : ∀ v : Wave, v.tag = i → Static k (g v)) : Static k (glue g i) := by
  intro x r
  apply tsum_congr
  intro v
  split
  · exact h v ‹_› x r
  · rfl

lemma sPart {i k : I} (a : k ≠ 0) (b : k ≠ 1) (c : k ≠ i) : Static k (glue part i) := by
  apply sGlue
  rintro v rfl x r
  rw [part, (sWave v a b c) x r, (sMask v a b) x r]
  rfl

lemma sSignal : Static 8 signal := by
  intro x r
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  apply sGlue (k := 8) (i := i) (g := part) _ x r
  rintro v rfl y t
  rw [part, (sWave v (by decide) (by decide) (tag8 v).symm) y t,
    (sMask v (by decide) (by decide)) y t]
  rfl

lemma sCoeff : Static 8 coeff := by
  intro x r
  ext i j
  have h : Static 8 (glue patch i) := sGlue fun v _ ↦ sPatch v (by decide) (by decide)
  rw [coeff, coeff, h x r]

lemma noTag {i : I} (h : ∀ v : Wave, v.tag ≠ i) (x : V) : glue patch i x = 0 := by
  simp [glue, h]

lemma coeffDiv (j : I) (x : V) : colDiv coeff j x = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  apply Static.zero
  intro y r
  simp only [coeff]
  split
  · by_cases h : i = 0
    · rw [h, noTag tag0, noTag tag0]
    by_cases h' : i = 1
    · rw [h', noTag tag1, noTag tag1]
    rw [(sGlue (i := i) (g := patch) (fun v _ ↦ sPatch v h h')) y r]
  · rfl

end Wave

end Counterexample


namespace Counterexample

variable {d : ℕ} {U : Set (E d)}

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8a1fe9c76856fba078a5ccf127d92c40e9f48c59/proofs/mo-489396.lean#L731-L766 (via LTS Wiki)
open Set Filter in
private lemma smoothTransition_deriv_bound (k : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ u : ℝ, |iteratedDeriv k Real.smoothTransition u| ≤ B := by
  have hcont : Continuous (iteratedDeriv k Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).continuous_iteratedDeriv k
      (WithTop.coe_le_coe.mpr le_top)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨max M 1 + 1, by positivity, fun u => ?_⟩
  by_cases hu : u ∈ Icc (0 : ℝ) 1
  · have h1 : |iteratedDeriv k Real.smoothTransition u| ≤ M := by
      simpa [Real.norm_eq_abs] using hM u hu
    linarith [le_max_left M 1]
  · cases k with
    | zero =>
      simp only [iteratedDeriv_zero]
      have h0 := Real.smoothTransition.nonneg u
      have h1 := Real.smoothTransition.le_one u
      rw [abs_of_nonneg h0]
      linarith [le_max_right M 1]
    | succ k =>
      have hzero : iteratedDeriv (k + 1) Real.smoothTransition u = 0 := by
        rcases not_and_or.mp hu with hlt | hgt
        · have hlt' : u < 0 := not_le.mp hlt
          have hev : Real.smoothTransition =ᶠ[𝓝 u] fun _ => (0 : ℝ) :=
            Filter.mem_of_superset (Iio_mem_nhds hlt') fun x hx =>
              Real.smoothTransition.zero_of_nonpos hx.le
          rw [hev.iteratedDeriv_eq, iteratedDeriv_const]
          simp
        · have hgt' : 1 < u := not_le.mp hgt
          have hev : Real.smoothTransition =ᶠ[𝓝 u] fun _ => (1 : ℝ) :=
            Filter.mem_of_superset (Ioi_mem_nhds hgt') fun x hx =>
              Real.smoothTransition.one_of_one_le hx.le
          rw [hev.iteratedDeriv_eq, iteratedDeriv_const]
          simp
      rw [hzero, abs_zero]
      positivity


open Real

variable {s : Set V} {n : ℕ} {f : Family} {a : V → ℝ}

lemma Jet.transition (h : Jet s 1 n f) : Jet s 1 n (fun x y ↦ smoothTransition (f x y)) := by
  have hd (k : ℕ) : ContDiff ℝ ∞ (iteratedDeriv k smoothTransition) := by
    induction k with
    | zero => rw [iteratedDeriv_zero]; exact smoothTransition.contDiff
    | succ k ih =>
      rw [iteratedDeriv_succ]
      exact ContDiff.deriv' (by simpa using ih)
  apply h.chain (D := fun G ↦ ∃ k, G = iteratedDeriv k smoothTransition) _ _ _
    (show ∃ k, smoothTransition = iteratedDeriv k smoothTransition from ⟨0, by simp⟩)
  · rintro _ ⟨k,rfl⟩
    exact hd k
  · rintro _ ⟨k,rfl⟩
    obtain ⟨B,_,hB⟩ := smoothTransition_deriv_bound k
    simp only [Pi.one_apply, one_mul]
    exact Poly.bound (C := B) fun _ _ ↦ hB _
  · rintro _ ⟨k,rfl⟩
    exact ⟨_, ⟨k+1, (iteratedDeriv_succ (f := smoothTransition) (n := k)).symm⟩,
      fun t ↦ ((hd k).differentiable (by simp) t).hasDerivAt⟩

lemma Jet.shift (h : Jet s 1 n f) {C : ℝ} (hb : ∀ x ∈ s, |f x x - a x| ≤ C) :
    Jet s 1 n (fun x y ↦ f x y - a x) := by
  have h₁ : Poly s (fun x ↦ f x x) := by simpa using h.base.2
  have h₂ : Poly s (fun x ↦ -(f x x - a x)) :=
    Poly.bound (C := C) (fun x hx ↦ by rw [abs_neg]; exact hb x hx)
  exact h.sub (Jet.fixed ((h₁.add h₂).mono fun x hx ↦ ⟨hx, by simp⟩))

lemma Jet.rmul (h : Jet s 1 n f) {b : V → ℝ} (hb : Poly s (fun x ↦ (b x)⁻¹)) :
    Jet s 1 n (fun x y ↦ f x y / b x) := by
  simp only [div_eq_mul_inv]
  exact h.times (Jet.fixed hb)

end Counterexample

namespace Counterexample.Wave

open Real

variable {x : V} {n : ℕ} {j l : ℤ} {v : Wave}


structure Layer (s : Set V) (p : V → ℕ) : Prop where
  dom : s ⊆ domain
  q : ∀ x ∈ s, |Q (p x) x| ≤ 4/5

variable {s : Set V} {p : V → ℕ} {a b : V → ℤ} {m : ℕ} {i : I} {w : V → ℝ}

lemma normBd (hx : x ∈ domain) : ‖x‖ ≤ 1 := by
  have h : ‖x‖ < 1/1000 := by simpa using Metric.mem_ball.mp hx
  linarith

lemma Layer.coord (h : Layer s p) (i : I) : Jet s 1 m (fun _ y ↦ y i) :=
  Jet.coord i fun _ hx ↦ normBd (h.dom hx)

lemma Layer.inv (h : Layer s p) (k : ℕ) : Poly s (fun x ↦ (scale (p x) ^ k)⁻¹) := by
  refine ⟨k, 2^k, by positivity, fun x hx ↦ ?_⟩
  dsimp only
  rw [← inv_pow, abs_of_pos (pow_pos (inv_pos.mpr (scale_pos _)) _), ← mul_pow]
  exact pow_le_pow_left₀ (Rpos _).le (Q_L (h.q _ hx)).2 _

lemma jr (p : V → ℕ) : Jet s 1 m (fun x _ ↦ scale (p x)) :=
  Jet.fixed (Poly.bound (C := 1) fun _ _ ↦ by rw [abs_of_pos (scale_pos _)]; exact scale_le _)

lemma Layer.jR (h : Layer s p) : Jet s 1 m (fun x _ ↦ R (p x)) :=
  Jet.fixed ⟨1,2, by norm_num, fun x hx ↦ by rw [abs_of_pos (Rpos _), pow_one]; exact (Q_L (h.q _ hx)).2⟩

lemma Layer.jQ (h : Layer s p) : Jet s 1 m (fun x ↦ Q (p x)) :=
  (Jet.const 1000).times (((h.coord 0).times h.jR).sub (.const 1))

lemma Layer.jF (h : Layer s p) : Jet s 1 m (fun x ↦ F (p x)) :=
  (h.jR.pow 80).times (((Jet.const (-100)).add ((Jet.const 8).times h.jQ)).sub (h.jQ.pow 2))

lemma Layer.jVel (h : Layer s p) : Jet s 1 m (fun x ↦ vel (p x)) :=
  ((Jet.const 1000).times (h.jR.pow 81)).times ((Jet.const 8).sub ((Jet.const 2).times h.jQ))

lemma Layer.jM (h : Layer s p) : Jet s 1 m (fun x _ ↦ M (p x)) :=
  (Jet.const 1000000).times (h.jR.pow 42)

lemma Layer.jX (h : Layer s p) (hb : ∀ x ∈ s, |X (p x) (a x) x| ≤ 1) :
    Jet s 1 m (fun x ↦ X (p x) (a x)) :=
  ((h.coord 1).rmul (b := fun x ↦ spanX (p x)) (h.inv 20)).shift
    (a := fun x ↦ 2 * a x) hb

lemma Layer.jT (h : Layer s p) (hb : ∀ x ∈ s, |T (p x) (b x) x| ≤ 4/5) :
    Jet s 1 m (fun x ↦ T (p x) (b x)) :=
  ((h.coord 0).rmul (b := fun x ↦ width (p x)) (h.inv 32)).shift
    (a := fun x ↦ (b x : ℝ)) hb

lemma Layer.jY (h : Layer s p) (hb : ∀ x ∈ s, |Y (p x) (a x) x| ≤ 9) :
    Jet s 1 m (fun x ↦ Y (p x) (a x)) := by
  refine (((h.coord 1).rmul (b := fun x ↦ spanX (p x)) (h.inv 20)).shift
    (a := fun x ↦ 2 * a x + 1) (C := 9) ?_).rmul (b := fun x ↦ eps (p x)) (h.inv 12)
  intro x hx
  have ht := hb x hx
  rw [Y, abs_div, abs_of_pos (epos _), div_le_iff₀ (epos _)] at ht
  exact ht.trans (mul_le_of_le_one_right (by norm_num)
    ((eps_small (h.dom hx) (h.q x hx)).trans (by norm_num)))

lemma jCell (hd : s ⊆ domain)
    (hw : ∀ x ∈ s, (cell (p x) (a x)).wide x)
    (hi : ∀ x ∈ s, (cell (p x) (a x)).tag = i)
    (he : ∀ x ∈ s, w x * exp ((cell (p x) (a x)).P x) ≤ 1) (hn : ∀ x ∈ s, 0 ≤ w x) :
    Jet s w m (fun x ↦ (cell (p x) (a x)).part) := by
  have h : Layer s p := ⟨hd, fun x hx ↦ (hw x hx).1⟩
  have hX : Jet s 1 m (fun x ↦ X (p x) (a x)) :=
    h.jX fun x hx ↦ (hw x hx).2.trans (by linarith [epos (p x)])
  have hP : Jet s 1 m (fun x ↦ (cell (p x) (a x)).P) := h.jF.add (h.jM.times (hX.pow 2))
  have ht : Jet s 1 m (fun x ↦ (cell (p x) (a x)).phase) :=
    (h.jVel.times ((jr p).pow 20)).times hX
  have hz : Jet s 1 m (fun x y ↦ y (cell (p x) (a x)).tag) :=
    (h.coord i).congr fun x hx ↦ .of_forall fun y ↦ by rw [hi x hx]
  have hc : Jet s 1 m (fun x y ↦ mainCut (Q (p x) y)) :=
    h.jQ.profile (winSm _ _) h.q
  have hd' : Jet s 1 m (fun x _ ↦ 1 - eps (p x)) :=
    (Jet.const 1).sub ((jr p).pow 12)
  have hdiv : Poly s (fun x ↦ ((1 - eps (p x)) - (1 - 2*eps (p x)))⁻¹) := by
    apply (h.inv 12).mono
    intro x hx
    refine ⟨hx, le_of_eq ?_⟩
    unfold eps
    ring_nf
  have hm : Jet s 1 m (fun x ↦ (cell (p x) (a x)).mask) :=
    hc.times (((hd'.sub hX).rmul (b := fun x ↦ (1 - eps (p x)) - (1 - 2*eps (p x)))
      hdiv).transition.times (((hd'.add hX).rmul
        (b := fun x ↦ (1 - eps (p x)) - (1 - 2*eps (p x))) hdiv).transition))
  refine ((((hP.exp he hn).times ht.cos).times hz).times hm).congr fun x hx ↦
    .of_forall fun y ↦ ?_
  rw [part, wave, raw, mul_comm (y _)]

lemma jEdge (hd : s ⊆ domain)
    (hw : ∀ x ∈ s, (edge (p x) (a x) (b x)).wide x)
    (hi : ∀ x ∈ s, (edge (p x) (a x) (b x)).tag = i)
    (he : ∀ x ∈ s, w x * exp ((edge (p x) (a x) (b x)).P x) ≤ 1) (hn : ∀ x ∈ s, 0 ≤ w x) :
    Jet s w m (fun x ↦ (edge (p x) (a x) (b x)).part) ∧
    Jet s 1 m (fun x ↦ (edge (p x) (a x) (b x)).patch) := by
  have h : Layer s p := ⟨hd, fun x hx ↦ (hw x hx).1⟩
  have hY : Jet s 1 m (fun x ↦ Y (p x) (a x)) := h.jY fun x hx ↦ (hw x hx).2.1
  have hT : Jet s 1 m (fun x ↦ T (p x) (b x)) := h.jT fun x hx ↦ (hw x hx).2.2
  have hk : Jet s 1 m (fun x _ ↦ K (p x) (b x)) := by
    refine Jet.fixed (Poly.bound (C := 11000) fun x hx ↦ ?_)
    obtain ⟨h₁,h₂,_⟩ := Kbounds (hd hx) (hw x hx)
    exact abs_le.mpr ⟨by linarith, h₂⟩
  have hki : Jet s 1 m (fun x _ ↦ (K (p x) (b x))⁻¹) := by
    refine Jet.fixed (Poly.bound (C := 1) fun x hx ↦ ?_)
    have hk' := (Kbounds (hd hx) (hw x hx)).1
    rw [abs_inv]
    exact inv_le_one_of_one_le₀ (by linarith [le_abs_self (K (p x) (b x))])
  have ht : Jet s 1 m (fun x ↦ (edge (p x) (a x) (b x)).phase) := by
    have hz : Jet s 1 m (fun x y ↦ y (edge (p x) (a x) (b x)).tag) :=
      (h.coord i).congr fun x hx ↦ .of_forall fun y ↦ by rw [hi x hx]
    exact ((h.jR.pow 81).times hk).times hz
  have hP : Jet s 1 m (fun x ↦ (edge (p x) (a x) (b x)).P) :=
    (h.jF.add (h.jM.times ((Jet.const 1).add (((jr p).pow 12).times
      ((Jet.const 16).sub (hY.pow 2)))))).sub ((h.jR.pow 18).times (hT.pow 2))
  have hc (d e : ℝ) : Jet s 1 m (fun x y ↦ window d e (Q (p x) y)) :=
    h.jQ.profile (winSm d e) h.q
  have hy (d e : ℝ) : Jet s 1 m (fun x y ↦ window d e (Y (p x) (a x) y)) :=
    hY.profile (winSm d e) (C := 9) fun x hx ↦ (hw x hx).2.1
  have ht' (d e : ℝ) : Jet s 1 m (fun x y ↦ window d e (T (p x) (b x) y)) :=
    hT.profile (winSm d e) (C := 4/5) fun x hx ↦ (hw x hx).2.2
  constructor
  · exact ((hP.exp he hn).times ht.cos).times
      (((hc (13/20) (3/4)).times (hy 7 8)).times (ht' (13/20) (3/4)))
  · have hr : Jet s 1 m (fun x _ ↦ scale (p x)) := jr p
    have hpoly : Jet s 1 m (fun x y ↦ polyC (scale (p x)) (K (p x) (b x))
        (T (p x) (b x) y) (Y (p x) (a x) y)) := by
      have u := ((Jet.const (-4000004)).times hk).times hT
      have v := ((Jet.const (2000002^2)).times (hr.pow 31)).times (hT.pow 2)
      have w := ((Jet.const (2000000^2)).times (hr.pow 7)).times (hY.pow 2)
      exact ((((u.add v).add w).sub ((Jet.const 2000002).times (hr.pow 49))).sub
        ((Jet.const 2000000).times (hr.pow 37))).times (hki.pow 2)
    exact (hr.pow 31).times ((((hpoly.times (hc (31/40) (4/5))).times
      (hy (17/2) 9))).times (ht' (31/40) (4/5)))
lemma jColor (hs : s ⊆ front domain) (hn : ∀ x ∈ s, 0 ≤ w x)
    (he : ∀ x ∈ s, ∀ v : Wave, v.tag = i → v.box x → w x * exp (v.P x) ≤ 1) :
    Jet s w m (fun _ ↦ glue part i) := by
  classical
  apply Jet.split (fun x ↦ ∃ n j, (cell n j).tag = i ∧ (cell n j).box x)
  · generalize ht : {x ∈ s | ∃ n j, (cell n j).tag = i ∧ (cell n j).box x} = t
    have hh : ∀ x ∈ t, ∃ n j, (cell n j).tag = i ∧ (cell n j).box x := by
      rw [← ht]; exact fun _ h ↦ h.2
    have hts : t ⊆ s := by rw [← ht]; exact fun _ h ↦ h.1
    choose! p a h₁ h₂ using hh
    refine (jCell (p := p) (a := a) (m := m) (s := t) (w := w)
      (fun _ hx ↦ (hs (hts hx)).1) (fun x hx ↦ inWide (h₂ x hx)) h₁
      (fun x hx ↦ he _ (hts hx) _ (h₁ x hx) (h₂ x hx)) (fun _ hx ↦ hn _ (hts hx))).congr ?_
    exact fun x hx ↦ (glue_on partSupp (hs (hts hx)) (inWide (h₂ x hx)) (h₁ x hx)).symm
  apply Jet.split (fun x ↦ ∃ n j l, (edge n j l).tag = i ∧ (edge n j l).box x)
  · generalize ht : {x ∈ {x ∈ s | ¬ ∃ n j, (cell n j).tag = i ∧ (cell n j).box x} |
        ∃ n j l, (edge n j l).tag = i ∧ (edge n j l).box x} = t
    have hh : ∀ x ∈ t, ∃ n j l, (edge n j l).tag = i ∧ (edge n j l).box x := by
      rw [← ht]; exact fun _ h ↦ h.2
    have hts : t ⊆ s := by rw [← ht]; exact fun _ h ↦ h.1.1
    choose! p a b h₁ h₂ using hh
    refine (jEdge (p := p) (a := a) (b := b) (m := m) (s := t) (w := w)
      (fun _ hx ↦ (hs (hts hx)).1) (fun x hx ↦ inWide (h₂ x hx)) h₁
      (fun x hx ↦ he _ (hts hx) _ (h₁ x hx) (h₂ x hx)) (fun _ hx ↦ hn _ (hts hx))).1.congr ?_
    exact fun x hx ↦ (glue_on partSupp (hs (hts hx)) (inWide (h₂ x hx)) (h₁ x hx)).symm
  refine Jet.zero.congr fun x hx ↦ Filter.EventuallyEq.symm ?_
  have hf := hs hx.1.1
  by_cases h : ∃ v : Wave, v.tag = i ∧ v.wide x
  · obtain ⟨v,ht,hv⟩ := h
    refine (glue_on partSupp hf hv ht).trans (partOff ?_)
    intro hb
    cases v with
    | cell n j => exact hx.1.2 ⟨n,j,ht,hb⟩
    | edge n j l => exact hx.2 ⟨n,j,l,ht,hb⟩
  exact glue_off partSupp hf h

lemma offPatch (hx : x ∈ front domain)
    (ho : ¬ ∃ n j l, (edge n j l).tag = i ∧ (edge n j l).wide x) :
    glue patch i =ᶠ[𝓝 x] fun _ ↦ 0 := by
  by_cases h : ∃ v : Wave, v.tag = i ∧ v.wide x
  · obtain ⟨v,ht,hv⟩ := h
    refine (glue_on patchSupp hx hv ht).trans ?_
    cases v with
    | cell n j => exact .rfl
    | edge n j l => exact (ho ⟨n,j,l,ht,hv⟩).elim
  exact glue_off patchSupp hx h

lemma jPatch (i : I) : Jet (front domain) 1 m (fun _ ↦ glue patch i) := by
  classical
  apply Jet.split (fun x ↦ ∃ n j l, (edge n j l).tag = i ∧ (edge n j l).wide x)
  · generalize ht : {x ∈ front domain | ∃ n j l, (edge n j l).tag = i ∧
        (edge n j l).wide x} = t
    have hh : ∀ x ∈ t, ∃ n j l, (edge n j l).tag = i ∧ (edge n j l).wide x := by
      rw [← ht]; exact fun _ h ↦ h.2
    have hts : t ⊆ front domain := by rw [← ht]; exact fun _ h ↦ h.1
    choose! p a b h₁ h₂ using hh
    refine (jEdge (p := p) (a := a) (b := b) (m := m) (s := t) (w := 0)
      (fun _ hx ↦ (hts hx).1) h₂ h₁ (by simp) (by simp)).2.congr ?_
    exact fun x hx ↦ (glue_on patchSupp (hts hx) (h₂ x hx) (h₁ x hx)).symm
  exact Jet.zero.congr fun _ hx ↦ (offPatch hx.1 hx.2).symm

lemma jWeighted (i : I) : Jet (front domain) weight m (fun _ ↦ glue part i) := by
  refine jColor (fun _ h ↦ h) (fun x _ ↦ (exp_pos _).le) ?_
  intro x hx v _ hv
  rw [weight, ← exp_add, exp_le_one_iff]
  linarith [(bestSpec hx).2 v hv]

lemma jSignal : Jet (front domain) weight 4 (fun _ ↦ signal) :=
  Jet.sum (F := fun i _ ↦ glue part i) Finset.univ fun _ _ ↦ jWeighted _

lemma jCoeff (i j : I) : Jet (front domain) 1 m (fun _ y ↦ coeff y i j) := by
  by_cases h : j = i
  · simp only [coeff, if_pos h]
    exact (Jet.const 1).add (jPatch i)
  simp only [coeff, if_neg h]
  exact Jet.zero
lemma frontOpen : IsOpen (front domain) :=
  openDom.inter (isOpen_lt continuous_const (show Continuous (fun x : V ↦ x 0) by fun_prop))

lemma dSum (G : I → V → ℝ) (hd : ∀ k : I, DifferentiableAt ℝ (G k) x) (i : I) :
    partialDerivative (fun y ↦ ∑ k, G k y) i x = ∑ k, partialDerivative (G k) i x := by
  unfold partialDerivative
  rw [fderiv_fun_sum (A := G) (fun k _ ↦ hd k), sum_apply]

lemma dSignal (hx : x ∈ front domain) (j : I) :
    partialDerivative signal j x = ∑ k, partialDerivative (glue part k) j x :=
  dSum _ (fun k ↦ ((jWeighted (m := 1) k).sm hx).differentiableAt (by simp)) j

lemma hSignal (hx : x ∈ front domain) (i j : I) :
    hess signal x i j = ∑ k, hess (glue part k) x i j := by
  have he : partialDerivative signal j =ᶠ[𝓝 x] fun y ↦ ∑ k, partialDerivative (glue part k) j y :=
    Filter.eventually_of_mem (frontOpen.mem_nhds hx) fun _ hy ↦ dSignal hy j
  have h : ∀ k : I, DifferentiableAt ℝ (partialDerivative (glue part k) j) x :=
    fun k ↦ (((jWeighted (m := 1) k).dv j).sm hx).differentiableAt (by simp)
  refine Eq.trans ?_ (dSum (fun k ↦ partialDerivative (glue part k) j) h i)
  exact congrArg (fun f : V →L[ℝ] ℝ ↦ f (coordinateVector i)) (he.fderiv_eq (𝕜 := ℝ))

lemma hEq {u g : V → ℝ} (he : u =ᶠ[𝓝 x] g) (i j : I) :
    hess u x i j = hess g x i j := by
  have he' : partialDerivative u j =ᶠ[𝓝 x] partialDerivative g j :=
    (he.fderiv (𝕜 := ℝ)).mono fun y hy ↦ by simp only [partialDerivative, hy]
  exact congrArg (fun f : V →L[ℝ] ℝ ↦ f (coordinateVector i)) (he'.fderiv_eq (𝕜 := ℝ))

lemma tagged (hx : x ∈ front domain) (hv : v.core x) (i : I) :
    hess signal x i v.tag = hess v.wave x i v.tag := by
  rw [hSignal hx, Finset.sum_eq_single v.tag]
  · exact hEq ((glue_on partSupp hx (inWide (inBox hv)) rfl).trans (partOn hv)) _ _
  · intro k _ hk
    have h := sPart v.tag0 v.tag1 hk.symm
    rw [hess, funext h.zero]
    simp [partialDerivative]
  · simp

lemma normLower (hx : x ∈ front domain) :
    1 ≤ weight x * weight x * normH signal x := by
  obtain ⟨k,hk,h⟩ := large hx.1 (inWide (bestSpec hx).1)
  rw [← tagged hx (bestCore hx), ← tagged hx (bestCore hx)] at h
  let H := hess signal x
  have h' : exp ((best x).P x) ^ 2 ≤ normH signal x := by
    calc
      _ ≤ H 0 (best x).tag ^ 2 + H k (best x).tag ^ 2 := h
      _ = ∑ i ∈ ({0,k} : Finset I), H i (best x).tag ^ 2 := by
        rw [Finset.sum_pair hk.symm]
      _ ≤ ∑ i : I, H i (best x).tag ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by intros; positivity)
      _ ≤ ∑ i : I, ∑ j : I, H i j ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ Finset.single_le_sum (f := fun j ↦ H i j ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ _)
      _ = normH signal x := by simp only [normH, contract, H, pow_two]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h' (mul_self_nonneg (weight x)))
  rw [weight, exp_neg, ← pow_two, inv_pow, inv_mul_cancel₀ (by positivity)]

lemma errSum (hx : x ∈ front domain) :
    err coeff signal x = ∑ k, err coeff (glue part k) x := by
  unfold err contract
  simp only [hSignal hx, Finset.mul_sum]
  rw [Finset.sum_comm (f := fun k i ↦ ∑ j, coeff x i j * hess (glue part k) x i j)]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
lemma traceThree (v : Wave) (x : V) :
    err coeff v.wave x = hess v.wave x 0 0 + hess v.wave x 1 1 +
      (1 + glue patch v.tag x) * hess v.wave x v.tag v.tag := by
  have diag (i : I) : ∑ j : I, coeff x i j * hess v.wave x i j =
      (1 + glue patch i x) * hess v.wave x i i := by
    simp [coeff, ite_mul]
  simp only [err, contract, diag]
  rw [← Finset.sum_subset (Finset.subset_univ ({0,1,v.tag} : Finset I))]
  · simp [Finset.sum_insert, v.tag0.symm, v.tag1.symm, noTag tag0, noTag tag1, add_assoc]
  · intro k _ hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    have h := sWave v hk.1 hk.2.1 hk.2.2
    rw [hess, funext h.zero]
    simp [partialDerivative]

lemma coreEq (hx : x ∈ front domain) (hv : v.core x) :
    err coeff (glue part v.tag) x = 0 := by
  have he := (glue_on partSupp hx (inWide (inBox hv)) rfl).trans (partOn hv)
  have hh : hess (glue part v.tag) x = hess v.wave x := by ext i j; exact hEq he i j
  rw [err, hh]
  change err coeff v.wave x = _
  rw [traceThree, (glue_on patchSupp hx (inWide (inBox hv)) rfl).eq_of_nhds]
  cases v with
  | cell n j => exact traceCell n j x _
  | edge n j l =>
    rw [patchOn (inBox hv)]
    exact traceEdge _ _ _ _ (by linarith [(Kbounds hx.1 (inWide (inBox hv))).1])

lemma jErrColor (i : I) :
    Jet (front domain) (rapid * weight) 2 (fun _ ↦ err coeff (glue part i)) := by
  apply Jet.split (fun x ↦ ∃ v : Wave, v.tag = i ∧ v.core x)
  · refine Jet.zero.congr ?_
    rintro x ⟨hx,v,rfl,hv⟩
    filter_upwards [frontOpen.mem_nhds hx, coreNear hv] with y hy hy'
    exact (coreEq hy hy').symm
  let t := {x ∈ front domain | ¬ ∃ v : Wave, v.tag = i ∧ v.core x}
  have ht : t ⊆ front domain := fun _ h ↦ h.1
  have hc : Jet t (rapid * weight) 4 (fun _ ↦ glue part i) := by
    refine jColor ht (fun x _ ↦ mul_nonneg (exp_pos _).le (exp_pos _).le) ?_
    intro x hx v hv hb
    have hg := gapBest hx.1 hb (fun h ↦ hx.2 ⟨v,hv,h⟩)
    rw [Pi.mul_apply, rapid, weight, ← exp_add, ← exp_add, exp_le_one_iff]
    linarith
  have hj (a b : I) :
      Jet t (rapid * weight) 2 (fun _ y ↦ coeff y a b * hess (glue part i) y a b) := by
    refine (((hc.dv b).dv a).times ((jCoeff a b).rest ht)).congr fun _ _ ↦
      .of_forall fun _ ↦ mul_comm _ _
  exact Jet.sum (F := fun a _ y ↦ ∑ b, coeff y a b * hess (glue part i) y a b) Finset.univ
    fun a _ ↦ Jet.sum (F := fun b _ y ↦ coeff y a b * hess (glue part i) y a b)
      Finset.univ fun b _ ↦ hj a b

lemma jErr : Jet (front domain) (rapid * weight) 2 (fun _ ↦ err coeff signal) := by
  refine (Jet.sum (F := fun i _ ↦ err coeff (glue part i))
    Finset.univ (fun i _ ↦ jErrColor i)).congr fun x hx ↦ ?_
  filter_upwards [frontOpen.mem_nhds hx] with y hy
  exact (errSum hy).symm

abbrev Bundle := Fin 6 → ℝ

def model (z : Bundle) :=
  (-4000004*z 1*z 4 + 2000002^2*z 0^31*z 4^2 + 2000000^2*z 0^7*z 5^2 -
    2000002*z 0^49 - 2000000*z 0^37) * (z 2)^2 *
    extCut (z 3) * extSpace (z 5) * extCut (z 4)

lemma modelSm : ContDiff ℝ ∞ model := by
  have h₁ : ContDiff ℝ ∞ extCut := winSm _ _
  have h₂ : ContDiff ℝ ∞ extSpace := winSm _ _
  unfold model
  fun_prop

def inputsC (n : ℕ) (j l : ℤ) : Fin 6 → V → ℝ :=
  ![fun _ ↦ scale n, fun _ ↦ K n l, fun _ ↦ (K n l)⁻¹, Q n, T n l, Y n j]

def pack (n : ℕ) (j l : ℤ) (x : V) : Bundle := fun i ↦ inputsC n j l i x

lemma packBd (hx : x ∈ domain) (h : (edge n j l).wide x) :
    pack n j l x ∈ Metric.closedBall (0 : Bundle) 11000 := by
  rw [Metric.mem_closedBall, dist_eq_norm, sub_zero]
  obtain ⟨hk,hk',_⟩ := Kbounds hx h
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 11000)).mpr
  intro i
  rw [Real.norm_eq_abs]
  fin_cases i
  · exact (abs_le.mpr ⟨by linarith [scale_pos n], by linarith [scale_le n]⟩ :
      |scale n| ≤ 11000)
  · exact (abs_le.mpr ⟨by linarith, hk'⟩ : |K n l| ≤ 11000)
  · change |(K n l)⁻¹| ≤ 11000
    rw [abs_inv]
    exact (inv_le_one_of_one_le₀ (by linarith [le_abs_self (K n l)])).trans (by norm_num)
  · exact h.1.trans (by norm_num)
  · exact h.2.2.trans (by norm_num)
  · exact h.2.1.trans (by norm_num)

lemma inputsDiff (n : ℕ) (j l : ℤ) (i : Fin 6) : Differentiable ℝ (inputsC n j l i) := by
  fin_cases i
  · exact differentiable_const _
  · exact differentiable_const _
  · exact differentiable_const _
  · exact (dQ n).df
  · exact (dT n l).df
  · exact (dY n j).df

lemma dPackBd (n : ℕ) (j l : ℤ) (x : V) (k : I) :
    ‖width n • fderiv ℝ (pack n j l) x (coordinateVector k)‖ ≤ 1000 := by
  have hq : |width n * partialDerivative (Q n) k x| ≤ 1000 := by
    by_cases e : k = 0
    · subst k
      rw [(dQ n).eq]
      have he : width n * (1000 * R n) = 1000 * scale n ^ 31 := by
        have := scale_pos n
        unfold width R
        field_simp
      rw [he, abs_of_pos (by have := scale_pos n; positivity)]
      exact mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (scale_pos n).le (scale_le n))
    have hs : Static k (Q n) := by intro y r; simp [Q, shft (Ne.symm e)]
    rw [hs.zero, mul_zero, abs_zero]; norm_num
  have ht : |width n * partialDerivative (T n l) k x| ≤ 1000 := by
    by_cases e : k = 0
    · subst k
      rw [(dT n l).eq, mul_one_div_cancel (wpos n).ne']
      norm_num
    have hs : Static k (T n l) := by intro y r; simp [T, shft (Ne.symm e)]
    rw [hs.zero, mul_zero, abs_zero]; norm_num
  have hy : |width n * partialDerivative (Y n j) k x| ≤ 1000 := by
    by_cases e : k = 1
    · subst k
      rw [(dY n j).eq, mul_one_div_cancel (wpos n).ne']
      norm_num
    have hs : Static k (Y n j) := by intro y r; simp [Y, shft (Ne.symm e)]
    rw [hs.zero, mul_zero, abs_zero]; norm_num
  unfold pack
  rw [fderiv_pi (φ := inputsC n j l) (fun i ↦ inputsDiff n j l i x)]
  refine (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1000)).mpr ?_
  intro i
  change |width n * partialDerivative (inputsC n j l i) k x| ≤ 1000
  fin_cases i
  · simp [inputsC, partialDerivative]
  · simp [inputsC, partialDerivative]
  · simp [inputsC, partialDerivative]
  · exact hq
  · exact ht
  · exact hy

lemma patchFormula (n : ℕ) (j l : ℤ) :
    (edge n j l).patch = fun x ↦ scale n ^ 31 * (model ∘ pack n j l) x := rfl

lemma patchBound : ∃ C : ℝ, 0 ≤ C ∧ ∀ n j l x, x ∈ domain → (edge n j l).wide x →
    |(edge n j l).patch x| ≤ C * x 0 ^ 2 ∧ ∀ k : I,
    ‖partialDerivative (edge n j l).patch k x‖ ≤ C / scale n := by
  have hc := isCompact_closedBall (0 : Bundle) 11000
  obtain ⟨D,hD⟩ := hc.exists_bound_of_continuousOn modelSm.continuous.continuousOn
  obtain ⟨E,hE⟩ := hc.exists_bound_of_continuousOn
    (modelSm.continuous_fderiv (by simp)).continuousOn
  refine ⟨4 * |D| + 1000 * |E|, by positivity, fun n j l x hx hv ↦ ?_⟩
  have h := packBd hx hv
  have hr := scale_pos n
  rw [patchFormula]
  constructor
  · have hs : scale n ^ 31 ≤ 4 * x 0 ^ 2 := by
      apply (pow_le_pow_of_le_one hr.le (scale_le n) (by decide : 2 ≤ 31)).trans
      have h₁ : scale n ≤ 2 * x 0 := by linarith [(Q_bounds hv.1).1]
      nlinarith [pow_le_pow_left₀ hr.le h₁ 2]
    have hb := (hD _ h).trans (le_abs_self _)
    rw [Real.norm_eq_abs] at hb
    dsimp only [Function.comp_apply]
    rw [abs_mul, abs_of_pos (pow_pos hr _)]
    apply (mul_le_mul hs hb (abs_nonneg _) (by positivity)).trans
    nlinarith [mul_nonneg (abs_nonneg E) (sq_nonneg (x 0))]
  intro k
  have hp : DifferentiableAt ℝ (pack n j l) x :=
    differentiableAt_pi.mpr fun i ↦ inputsDiff n j l i x
  have hm := modelSm.differentiable (by simp) (pack n j l x)
  have hEq : scale n * partialDerivative
        (fun y ↦ scale n ^ 31 * (model ∘ pack n j l) y) k x =
      fderiv ℝ model (pack n j l x) (width n • fderiv ℝ (pack n j l) x (coordinateVector k)) := by
    unfold partialDerivative
    rw [fderiv_const_mul (hm.comp x hp), fderiv_comp x hm hp, smul_apply,
      ContinuousLinearMap.comp_apply, map_smul, smul_eq_mul, smul_eq_mul, width]
    ring
  rw [le_div_iff₀ hr, mul_comm, Real.norm_eq_abs, ← abs_of_pos hr, ← abs_mul, abs_of_pos hr, hEq,
    ← Real.norm_eq_abs]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  have hb := mul_le_mul ((hE _ h).trans (le_abs_self _)) (dPackBd n j l x k) (norm_nonneg _)
    (abs_nonneg _)
  linarith [abs_nonneg D]

lemma inStrip (hx : x ∈ domain) (h : (edge n j l).wide x) : x ∈ strips 1 (scale n) := by
  refine ⟨normBd hx, 2*j+1, ?_⟩
  have he : x 1 - ((2*j+1 : ℤ) : ℝ) * scale n ^ 20 = Y n j x * width n := by
    push_cast
    rw [← w_rel, Y, mul_comm (spanX n), ← mul_assoc, div_mul_cancel₀ _ (epos _).ne',
      sub_mul, div_mul_cancel₀ _ (spos _).ne']
    rfl
  rw [he, abs_mul, abs_of_pos (wpos n)]
  exact mul_le_mul_of_nonneg_right (h.2.1.trans (by norm_num : (9:ℝ) ≤ 10)) (wpos n).le

lemma patchFlat (i : I) (hx : x ∈ domain) (hz : x 0 ≤ 0) :
    HasFDerivAt (glue patch i) (0 : V →L[ℝ] ℝ) x := by
  obtain ⟨C,hC,hb⟩ := patchBound
  refine flat_at openDom (fun _ _ h ↦ glue_zero patchSupp i h) hC ?_ hx hz
  intro y hy
  by_cases ho : ∃ n j l, (edge n j l).tag = i ∧ (edge n j l).wide y
  · obtain ⟨n,j,l,ht,hv⟩ := ho
    rw [(glue_on patchSupp hy hv ht).eq_of_nhds]
    exact (hb n j l y hy.1 hv).1
  rw [(offPatch hy ho).eq_of_nhds, abs_zero]
  positivity

lemma patchDiff (i : I) (hx : x ∈ domain) : DifferentiableAt ℝ (glue patch i) x := by
  rcases le_or_gt (x 0) 0 with h|h
  · exact (patchFlat i hx h).differentiableAt
  exact ((jPatch (m := 1) i).sm (show x ∈ front domain from ⟨hx,h⟩)).differentiableAt (by simp)

lemma patchLp (i k : I) :
    MemLp (partialDerivative (glue patch i) k) 9 (volume.restrict domain) := by
  classical
  obtain ⟨C,hC,hb⟩ := patchBound
  let D := partialDerivative (glue patch i) k
  have hd : ContinuousOn D (front domain) :=
    fun _ hx ↦ (((jPatch (m := 1) i).dv k).sm hx).continuousAt.continuousWithinAt
  let F := (front domain).piecewise D (fun _ ↦ 0)
  have hf : Measurable F :=
    hd.measurable_piecewise continuousOn_const frontOpen.measurableSet
  have ha : F =ᵐ[volume.restrict domain] D := by
    filter_upwards [ae_restrict_mem openDom.measurableSet] with y hy
    by_cases h : y ∈ front domain
    · exact Set.piecewise_eq_of_mem _ _ _ h
    have h' : y 0 ≤ 0 := le_of_not_gt (fun ht ↦ h ⟨hy,ht⟩)
    simp [F, D, h, partialDerivative, (patchFlat i hy h').fderiv]
  refine (bandLp 1 hf (show volume domain < ⊤ from measure_ball_lt_top) hC ?_).ae_eq ha
  intro y hy
  by_cases h : y ∈ front domain
  · rw [show F y = D y by simp [F, h]]
    by_cases ho : ∃ n j l, (edge n j l).tag = i ∧ (edge n j l).wide y
    · obtain ⟨n,j,l,ht,hv⟩ := ho
      right
      refine ⟨n, inStrip hy hv, ?_⟩
      have he := glue_on patchSupp h hv ht
      unfold D partialDerivative
      rw [he.fderiv_eq]
      exact (hb n j l y hy hv).2 k
    left
    change ‖partialDerivative (glue patch i) k y‖ ≤ C
    rw [Dzero (offPatch h ho), norm_zero]
    exact hC
  left
  simpa [F, Set.piecewise, h]

lemma coeffDiff (i j : I) (x : V) (hx : x ∈ domain) :
    DifferentiableAt ℝ (fun y ↦ coeff y i j) x := by
  by_cases e : j = i
  · simp only [coeff, if_pos e]
    exact (differentiableAt_const _).add (patchDiff i hx)
  simp only [coeff, if_neg e]
  exact differentiableAt_const _

lemma coeffLp (i j k : I) :
    MemLp (partialDerivative (fun y ↦ coeff y i j) k) 9 (volume.restrict domain) := by
  by_cases e : j = i
  · refine (patchLp i k).ae_eq (Filter.Eventually.of_forall fun y ↦ ?_)
    simp only [coeff, if_pos e, partialDerivative, fderiv_const_add]
  refine (MemLp.zero (ε := ℝ)).ae_eq (Filter.Eventually.of_forall fun y ↦ ?_)
  simp [coeff, e, partialDerivative]

lemma coeffZero : coeff 0 = 1 := by
  ext i j
  simp only [coeff, glue_zero patchSupp _ (show (0 : V) 0 ≤ 0 from le_rfl), add_zero,
    Matrix.one_apply, eq_comm]

lemma signalZero (x : V) (hz : x 0 ≤ 0) : signal x = 0 := by
  simp [signal, glue_zero partSupp _ hz]

end Counterexample.Wave

open Counterexample Counterexample.Wave

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_473127.main) := by
  exact viaJets (u := signal) (A := coeff) (W := weight) openDom zeroDom sSignal sCoeff
    (fun x _ hz ↦ signalZero x hz) coeffZero coeffDiff coeffLp (fun j x _ ↦ coeffDiv j x)
    (fun _ hx ↦ weight_ge hx) jSignal jErr (fun _ hx ↦ normLower hx)
