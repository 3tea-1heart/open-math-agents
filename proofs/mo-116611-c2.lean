import OMAStatements.S_mo_116611_c2
open MeasureTheory Set Polynomial Filter Topology
open OMA.S_mo_116611_c2
namespace OMA.P_mo_116611_c2

noncomputable abbrev mu (T : ℝ) : Measure ℝ := volume.restrict (Icc 0 T)
noncomputable abbrev E (T : ℝ) := Lp ℝ 2 (mu T)

noncomputable instance (T : ℝ) : NormedAddCommGroup (E T) := inferInstance
noncomputable instance (T : ℝ) : InnerProductSpace ℝ (E T) := inferInstance
noncomputable instance (T : ℝ) : NormedSpace ℝ (E T) := inferInstance
noncomputable instance (T : ℝ) : SeminormedAddCommGroup (E T) := inferInstance
noncomputable instance (T : ℝ) : AddCommGroup (E T) := inferInstance
noncomputable instance (T : ℝ) : AddCommMonoid (E T) := inferInstance
noncomputable instance (T : ℝ) : Module ℝ (E T) := inferInstance
noncomputable instance (T : ℝ) : SMul ℝ (E T) := inferInstance
noncomputable instance (T : ℝ) : TopologicalSpace (E T) := inferInstance
instance (T : ℝ) : CompleteSpace (E T) := inferInstance
instance (T : ℝ) : IsTopologicalAddGroup (E T) := inferInstance
instance (T : ℝ) : ContinuousSMul ℝ (E T) := inferInstance
instance (T : ℝ) : ContinuousConstSMul ℝ (E T) := inferInstance
instance (T : ℝ) : T2Space (E T) := inferInstance
noncomputable instance (T : ℝ) : NormedRing (E T →L[ℝ] E T) := inferInstance
noncomputable instance (T : ℝ) : NormedAlgebra ℝ (E T →L[ℝ] E T) := inferInstance
noncomputable instance (T : ℝ) : Ring (E T →L[ℝ] E T) := inferInstance
noncomputable instance (T : ℝ) : Semiring (E T →L[ℝ] E T) := inferInstance
noncomputable instance (T : ℝ) : Monoid (E T →L[ℝ] E T) := inferInstance
noncomputable instance (T : ℝ) : AddCommMonoid (E T →L[ℝ] E T) := inferInstance
noncomputable instance (T : ℝ) : Module ℝ (E T →L[ℝ] E T) := inferInstance
noncomputable instance (T : ℝ) : SMul ℝ (E T →L[ℝ] E T) := inferInstance

lemma ii_of_memLp {T : ℝ} {f : ℝ → ℝ} (hf : MemLp f 2 (mu T)) {x : ℝ} (hx : x ∈ Icc 0 T) :
    IntervalIntegrable f volume 0 x := by
  have h1 : Integrable f (mu T) := hf.integrable (by norm_num)
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hx.1]
  exact IntegrableOn.mono_set h1 (Icc_subset_Icc_right hx.2)

noncomputable def C0 (T : ℝ) : ℝ := (mu T).real univ ^ (1 / (2:ℝ))

lemma C0_nonneg (T : ℝ) : 0 ≤ C0 T := by unfold C0; positivity

lemma C0_eq (T : ℝ) : (measureUnivNNReal (mu T) : ℝ) ^ (ENNReal.toReal 2)⁻¹ = C0 T := by
  unfold C0
  rw [one_div, ENNReal.toReal_ofNat]
  rfl

lemma prim_bound {T : ℝ} (f : E T) {x : ℝ} (hx : x ∈ Icc 0 T) :
    |∫ t in (0:ℝ)..x, f t| ≤ C0 T * ‖f‖ := by
  have hs : MeasurableSet (Ioc 0 x) := measurableSet_Ioc
  have h1 := L2.inner_indicatorConstLp_one (𝕜 := ℝ) hs (measure_ne_top (mu T) _) f
  rw [Measure.restrict_restrict hs, inter_eq_left.2 (show Ioc 0 x ⊆ Icc 0 T from fun y hy => ⟨hy.1.le, hy.2.trans hx.2⟩),
    ← intervalIntegral.integral_of_le hx.1] at h1
  rw [← h1]
  refine (abs_real_inner_le_norm _ _).trans ?_
  gcongr
  rw [norm_indicatorConstLp (by norm_num) (by norm_num)]
  unfold C0
  simp only [norm_one, one_mul, ENNReal.toReal_ofNat]
  gcongr
  · exact measure_ne_top _ _
  · exact subset_univ _

lemma prim_cont {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ} (hf : MemLp f 2 (mu T)) :
    ContinuousOn (fun x => ∫ t in (0:ℝ)..x, f t) (Icc 0 T) := by
  have := (ii_of_memLp hf (right_mem_Icc.2 hT.le)).absolutelyContinuousOnInterval_intervalIntegral
    (c := 0) (by simp) |>.continuousOn
  rwa [uIcc_of_le hT.le] at this

lemma memLp_of_cont {T : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 T)) : MemLp f 2 (mu T) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  exact MemLp.of_bound (hf.aestronglyMeasurable measurableSet_Icc) C
    ((ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall hC))

lemma prim_congr {T : ℝ} {f g : ℝ → ℝ} (h : f =ᵐ[mu T] g) {x : ℝ} (hx : x ∈ Icc 0 T) :
    ∫ t in (0:ℝ)..x, f t = ∫ t in (0:ℝ)..x, g t := by
  apply intervalIntegral.integral_congr_ae
  have := (ae_restrict_iff' measurableSet_Icc).1 h
  filter_upwards [this] with t ht htx
  rw [uIoc_of_le hx.1] at htx
  exact ht ⟨htx.1.le, htx.2.trans hx.2⟩

lemma ae_mu {T : ℝ} {p : ℝ → Prop} (h : ∀ x ∈ Icc 0 T, p x) : ∀ᵐ x ∂(mu T), p x :=
  (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall h)

noncomputable def V {T : ℝ} (hT : 0 < T) : E T →L[ℝ] E T :=
  LinearMap.mkContinuous
    { toFun := fun f => (memLp_of_cont (prim_cont hT (Lp.memLp f))).toLp _
      map_add' := by
        intro f g
        apply Lp.ext
        refine (MemLp.coeFn_toLp _).trans ?_
        refine EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm
        filter_upwards [MemLp.coeFn_toLp (memLp_of_cont (prim_cont hT (Lp.memLp f))),
          MemLp.coeFn_toLp (memLp_of_cont (prim_cont hT (Lp.memLp g))),
          ae_restrict_mem measurableSet_Icc] with x h1 h2 hx
        rw [Pi.add_apply, h1, h2, prim_congr (Lp.coeFn_add f g) hx]
        exact intervalIntegral.integral_add (ii_of_memLp (Lp.memLp f) hx)
          (ii_of_memLp (Lp.memLp g) hx)
      map_smul' := by
        intro c f
        apply Lp.ext
        refine (MemLp.coeFn_toLp _).trans ?_
        refine EventuallyEq.trans ?_ (Lp.coeFn_smul _ _).symm
        filter_upwards [MemLp.coeFn_toLp (memLp_of_cont (prim_cont hT (Lp.memLp f))),
          ae_restrict_mem measurableSet_Icc] with x h1 hx
        rw [Pi.smul_apply, RingHom.id_apply, h1, prim_congr (Lp.coeFn_smul c f) hx]
        exact intervalIntegral.integral_smul c _ }
    (C0 T * C0 T) (by
      intro f
      have := Lp.norm_le_of_ae_bound (f := (memLp_of_cont (prim_cont hT (Lp.memLp f))).toLp _)
        (C := C0 T * ‖f‖) (mul_nonneg (C0_nonneg T) (norm_nonneg _)) (by
          filter_upwards [MemLp.coeFn_toLp (memLp_of_cont (prim_cont hT (Lp.memLp f))),
            ae_restrict_mem measurableSet_Icc] with x h1 hx
          rw [h1]; exact prim_bound f hx)
      refine this.trans (le_of_eq ?_)
      rw [C0_eq, mul_assoc])

lemma V_ae {T : ℝ} (hT : 0 < T) (f : E T) :
    V hT f =ᵐ[mu T] fun x => ∫ t in (0:ℝ)..x, f t :=
  MemLp.coeFn_toLp (memLp_of_cont (prim_cont hT (Lp.memLp f)))

lemma V_pow_ae {T : ℝ} (hT : 0 < T) (f : E T) (k : ℕ) :
    ∀ᵐ x ∂(mu T), |((V hT) ^ (k + 1)) f x| ≤ C0 T * ‖f‖ * (x ^ k / k.factorial) := by
  induction k with
  | zero =>
    filter_upwards [V_ae hT f, ae_restrict_mem measurableSet_Icc] with x h1 hx
    simp only [zero_add, pow_one, h1]
    simpa using prim_bound f hx
  | succ k ih =>
    rw [pow_succ']
    filter_upwards [V_ae hT (((V hT) ^ (k + 1)) f), ae_restrict_mem measurableSet_Icc] with x h1 hx
    rw [mul_apply_eq_comp, h1]
    have h2 : ∀ᵐ t, t ∈ Ioc 0 x → ‖((V hT) ^ (k + 1)) f t‖ ≤ C0 T * ‖f‖ * (t ^ k / k.factorial) := by
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).1 ih] with t ht htx
      exact ht ⟨htx.1.le, htx.2.trans hx.2⟩
    have h3 := intervalIntegral.norm_integral_le_of_norm_le hx.1 h2
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    refine h3.trans (le_of_eq ?_)
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_div, integral_pow]
    rw [Nat.factorial_succ]
    push_cast
    have : (k.factorial : ℝ) ≠ 0 := by positivity
    have : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    simp

lemma V_pow_norm {T : ℝ} (hT : 0 < T) (k : ℕ) :
    ‖(V hT) ^ (k + 1)‖ ≤ C0 T * C0 T * (T ^ k / k.factorial) := by
  have := C0_nonneg T
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  have := Lp.norm_le_of_ae_bound (f := ((V hT) ^ (k + 1)) f)
    (C := C0 T * ‖f‖ * (T ^ k / k.factorial)) (by positivity) (by
      filter_upwards [V_pow_ae hT f k, ae_restrict_mem measurableSet_Icc] with x h1 hx
      refine h1.trans ?_
      have := hx.1
      have := hx.2
      gcongr)
  refine this.trans (le_of_eq ?_)
  rw [C0_eq]
  ring

end OMA.P_mo_116611_c2

namespace OMA.P_mo_116611_c2

lemma iter_exp (z : ℂ) (i : ℕ) :
    iteratedDeriv i (fun x : ℝ => (Complex.exp (z * x)).re) =
      fun x : ℝ => (z ^ i * Complex.exp (z * x)).re := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    have h1 : HasDerivAt (fun x : ℝ => z ^ i * Complex.exp (z * x))
        (z ^ i * (Complex.exp (z * x) * (z * 1))) x :=
      ((((hasDerivAt_id (x:ℂ)).const_mul z).cexp).const_mul (z ^ i)).comp_ofReal
    have h2 := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h1).deriv
    refine Eq.trans h2 ?_
    simp only [Complex.reCLM_apply]
    congr 1
    ring

lemma diffOp_exp (P : ℝ[X]) (z : ℂ) (hz : aeval z P = 0) (x : ℝ) :
    diffOp P univ (fun x : ℝ => (Complex.exp (z * x)).re) x = 0 := by
  unfold diffOp
  simp only [iteratedDerivWithin_univ, iter_exp]
  have : (aeval z P * Complex.exp (z * x)).re = 0 := by rw [hz]; simp
  rw [aeval_eq_sum_range, Finset.sum_mul, Complex.re_sum] at this
  rw [← this]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_mul_assoc, Complex.smul_re, smul_eq_mul]

lemma coprime_of {P Q : ℝ[X]} (h : NullSpacesDisjoint P Q) : IsCoprime P Q := by
  rw [Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℝ ℂ]
  intro z
  by_contra hcon
  push Not at hcon
  have hs : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => (Complex.exp (z * x)).re) := by
    have : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => Complex.exp (z * x)) :=
      (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp
    exact Complex.reCLM.contDiff.comp this
  have := h _ hs (diffOp_exp P z hcon.1) (diffOp_exp Q z hcon.2) 0
  simp at this

/-- test functions on `(0,T)` -/
def Test (T : ℝ) : Submodule ℝ (ℝ → ℝ) where
  carrier := {f | ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f ∧ tsupport f ⊆ Ioo 0 T}
  add_mem' := by
    rintro f g ⟨h1, h2, h3⟩ ⟨k1, k2, k3⟩
    exact ⟨h1.add k1, h2.add k2, (tsupport_add f g).trans (union_subset h3 k3)⟩
  zero_mem' := by
    refine ⟨contDiff_const, HasCompactSupport.zero, ?_⟩
    have : tsupport (0 : ℝ → ℝ) = ∅ := by simp [tsupport]
    rw [this]; exact empty_subset _
  smul_mem' := by
    rintro c f ⟨h1, h2, h3⟩
    refine ⟨h1.const_smul c, h2.smul_left (f := fun _ => c), ?_⟩
    exact (closure_mono (Function.support_const_smul_subset c f)).trans h3

noncomputable def N (T : ℝ) : Module.End ℝ (Test T) where
  toFun f := ⟨fun x => - deriv f.1 x, by
    obtain ⟨h1, h2, h3⟩ := f.2
    refine ⟨((contDiff_infty_iff_deriv.1 h1).2).neg, h2.deriv.neg, ?_⟩
    refine (closure_mono ?_).trans (tsupport_deriv_subset (f := f.1) |>.trans h3)
    intro x hx; simpa using hx⟩
  map_add' f g := by
    ext x
    have hf := (f.2.1.differentiable (by simp)) x
    have hg := (g.2.1.differentiable (by simp)) x
    have := deriv_add hf hg
    simp only [Submodule.coe_add, Pi.add_apply]
    rw [this]; ring
  map_smul' c f := by
    ext x
    have hf := (f.2.1.differentiable (by simp)) x
    have := deriv_const_smul c hf
    simp only [Submodule.coe_smul, Pi.smul_apply, RingHom.id_apply]
    rw [this]; simp

/-- chains of successive (weak) derivatives -/
def Chain (T : ℝ) (n : ℕ) (d : ℕ → ℝ → ℝ) : Prop :=
  (∀ i < n, ∀ x ∈ Icc 0 T, d i x = d i 0 + ∫ t in (0:ℝ)..x, d (i + 1) t) ∧
    ∀ i ≤ n, MemLp (d i) 2 (volume.restrict (Icc 0 T))

lemma ii' {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ} (hf : MemLp f 2 (volume.restrict (Icc 0 T))) :
    IntervalIntegrable f volume 0 T := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT.le]
  exact hf.integrable (by norm_num)

lemma test_step {T : ℝ} (hT : 0 < T) {n : ℕ} {d : ℕ → ℝ → ℝ} (hd : Chain T n d) {i : ℕ}
    (hi : i < n) (f : Test T) :
    ∫ x in (0:ℝ)..T, d (i + 1) x * f.1 x = ∫ x in (0:ℝ)..T, d i x * (N T f).1 x := by
  obtain ⟨h1, h2, h3⟩ := f.2
  have hint := ii' hT (hd.2 (i + 1) hi)
  have hF := hint.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)
  have hG : AbsolutelyContinuousOnInterval f.1 0 T := by
    obtain ⟨K, hK⟩ := (h1.of_le (m := 1) (by simp)).lipschitzWith_of_hasCompactSupport h2 (by simp)
    exact hK.lipschitzOnWith.absolutelyContinuousOnInterval
  have h0 : f.1 0 = 0 := image_eq_zero_of_notMem_tsupport fun h => lt_irrefl _ (h3 h).1
  have hT0 : f.1 T = 0 := image_eq_zero_of_notMem_tsupport fun h => lt_irrefl _ (h3 h).2
  have key := hF.integral_mul_deriv_eq_deriv_mul hG
  rw [h0, hT0] at key
  have e1 : ∫ x in (0:ℝ)..T, deriv (fun x => ∫ v in (0:ℝ)..x, d (i + 1) v) x * f.1 x =
      ∫ x in (0:ℝ)..T, d (i + 1) x * f.1 x := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hint.ae_hasDerivAt_integral] with x hx hx'
    rw [(hx (uIoc_subset_uIcc hx') 0 (by simp)).deriv]
  have e2 : ∫ x in (0:ℝ)..T, d i x * (N T f).1 x =
      - (d i 0 * ∫ x in (0:ℝ)..T, deriv f.1 x)
      - ∫ x in (0:ℝ)..T, (∫ v in (0:ℝ)..x, d (i + 1) v) * deriv f.1 x := by
    have hdc : Continuous (deriv f.1) := h1.continuous_deriv (by simp)
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg,
      ← intervalIntegral.integral_sub]
    · apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le hT.le] at hx
      simp only [N, LinearMap.coe_mk, AddHom.coe_mk]
      rw [hd.1 i hi x hx]; ring
    · exact (Continuous.intervalIntegrable (by fun_prop) _ _)
    · exact (hF.continuousOn.mul hdc.continuousOn).intervalIntegrable
  have e3 : ∫ x in (0:ℝ)..T, deriv f.1 x = 0 := by
    rw [hG.integral_deriv_eq_sub, h0, hT0]; simp
  rw [e2, e3, ← e1]
  linarith

lemma test_pow {T : ℝ} (hT : 0 < T) {n : ℕ} {d : ℕ → ℝ → ℝ} (hd : Chain T n d) (i : ℕ)
    (hi : i ≤ n) (f : Test T) :
    ∫ x in (0:ℝ)..T, d i x * f.1 x = ∫ x in (0:ℝ)..T, d 0 x * (((N T) ^ i) f).1 x := by
  induction i generalizing f with
  | zero => simp
  | succ i ih =>
    rw [test_step hT hd (by omega), ih (by omega), pow_succ, Module.End.mul_apply]

lemma prod_int {T : ℝ} (hT : 0 < T) {g : ℝ → ℝ} (hg : MemLp g 2 (volume.restrict (Icc 0 T)))
    (f : Test T) : IntervalIntegrable (fun x => g x * f.1 x) volume 0 T :=
  (ii' hT hg).mul_continuousOn f.2.1.continuous.continuousOn

lemma test_poly {T : ℝ} (hT : 0 < T) {n : ℕ} {d : ℕ → ℝ → ℝ} (hd : Chain T n d) (P : ℝ[X])
    (hP : P.natDegree ≤ n)
    (h0 : ∀ᵐ x ∂(volume.restrict (Icc 0 T)), ∑ i ∈ Finset.range (n + 1), P.coeff i * d i x = 0)
    (f : Test T) : ∫ x in (0:ℝ)..T, d 0 x * (aeval (N T) P f).1 x = 0 := by
  have e1 : ∫ x in (0:ℝ)..T, (∑ i ∈ Finset.range (n + 1), P.coeff i * d i x) * f.1 x = 0 := by
    rw [intervalIntegral.integral_of_le hT.le, ← integral_Icc_eq_integral_Ioc]
    rw [integral_eq_zero_of_ae]
    filter_upwards [h0] with x hx
    rw [hx]; simp
  refine Eq.trans ?_ e1
  have e2 : ∀ x, (aeval (N T) P f).1 x =
      ∑ i ∈ Finset.range (n + 1), P.coeff i * (((N T) ^ i) f).1 x := by
    intro x
    rw [aeval_eq_sum_range' (n := n + 1) (by omega)]
    simp [LinearMap.sum_apply, Finset.sum_apply]
  simp only [e2, Finset.mul_sum, Finset.sum_mul]
  rw [intervalIntegral.integral_finsetSum, intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun i hi => ?_
    have := test_pow hT hd i (by have := Finset.mem_range.1 hi; omega) f
    simp only [mul_assoc, mul_left_comm _ (P.coeff i)]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, this]
  · intro i hi
    simp only [mul_assoc]
    exact (prod_int hT (hd.2 i (by have := Finset.mem_range.1 hi; omega)) f).const_mul _
  · intro i hi
    simp only [mul_left_comm _ (P.coeff i)]
    exact (prod_int hT (hd.2 0 (by omega)) _).const_mul _

lemma chain_zero {T : ℝ} (hT : 0 < T) {n : ℕ} {d : ℕ → ℝ → ℝ} (hd : Chain T n d) (P Q : ℝ[X])
    (hP : P.natDegree ≤ n) (hQ : Q.natDegree ≤ n) (hc : IsCoprime P Q)
    (h1 : ∀ᵐ x ∂(volume.restrict (Icc 0 T)), ∑ i ∈ Finset.range (n + 1), P.coeff i * d i x = 0)
    (h2 : ∀ᵐ x ∂(volume.restrict (Icc 0 T)), ∑ i ∈ Finset.range (n + 1), Q.coeff i * d i x = 0) :
    ∀ᵐ x ∂(volume.restrict (Icc 0 T)), d 0 x = 0 := by
  obtain ⟨A, B, hAB⟩ := hc
  have key : ∀ f : Test T, ∫ x in (0:ℝ)..T, d 0 x * f.1 x = 0 := by
    intro f
    have e : f = aeval (N T) P (aeval (N T) A f) + aeval (N T) Q (aeval (N T) B f) := by
      rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul,
        ← LinearMap.add_apply, ← map_add, mul_comm P, mul_comm Q, hAB]
      simp
    have e' : ∀ x, d 0 x * f.1 x = d 0 x * (aeval (N T) P (aeval (N T) A f)).1 x +
        d 0 x * (aeval (N T) Q (aeval (N T) B f)).1 x := by
      intro x
      conv_lhs => rw [e]
      simp [mul_add]
    simp only [e']
    rw [intervalIntegral.integral_add (prod_int hT (hd.2 0 (by omega)) _)
      (prod_int hT (hd.2 0 (by omega)) _), test_poly hT hd P hP h1, test_poly hT hd Q hQ h2]
    simp
  have hint : IntegrableOn (d 0) (Icc 0 T) volume := (hd.2 0 (by omega)).integrable (by norm_num)
  have hloc : LocallyIntegrableOn (d 0) (Ioo 0 T) volume :=
    (hint.mono_set Ioo_subset_Icc_self).locallyIntegrableOn
  have h3 := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc (by
    intro g g1 g2 g3
    have := key ⟨g, g1, g2, g3⟩
    rw [intervalIntegral.integral_of_le hT.le] at this
    rw [← this]
    symm
    simp only [mul_comm (d 0 _), smul_eq_mul]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have : g x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (Ioo_subset_Ioc_self (g3 h))
    simp [this])
  rw [← Measure.restrict_congr_set (Ioo_ae_eq_Icc (μ := volume) (a := (0:ℝ)) (b := T))]
  exact (ae_restrict_iff' measurableSet_Ioo).2 h3
end OMA.P_mo_116611_c2

namespace OMA.P_mo_116611_c2

section gen
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- `Mg U P n = ∑ aᵢ U^(n-i)` -/
noncomputable def Mg (U : F →L[ℝ] F) (P : ℝ[X]) (n : ℕ) : F →L[ℝ] F :=
  ∑ i ∈ Finset.range (n + 1), P.coeff i • U ^ (n - i)

noncomputable def ev (U : F →L[ℝ] F) (o : F) (P : ℝ[X]) (j : ℕ) : F :=
  ∑ i ∈ Finset.range (j + 1), P.coeff i • (U ^ (j - i)) o

lemma unit_gen [CompleteSpace F] (U R : F →L[ℝ] F) (hc : Commute U R) (A B : ℝ) (hA : 0 ≤ A)
    (hB : 0 ≤ B) (hU : ∀ k : ℕ, ‖U ^ (k + 1)‖ ≤ A * (B ^ k / k.factorial)) {a : ℝ}
    (ha : a ≠ 0) : IsUnit (a • (1 : F →L[ℝ] F) + U * R) := by
  obtain ⟨R', hR'⟩ : ∃ R', R' = -a⁻¹ • R := ⟨_, rfl⟩
  have hc' : Commute U R' := hR' ▸ hc.smul_right _
  obtain ⟨x, hx⟩ : ∃ x, x = U * R' := ⟨_, rfl⟩
  have h0 : a • (1 : F →L[ℝ] F) + U * R = (a • (1 : F →L[ℝ] F)) * (1 - x) := by
    rw [hx, hR']
    simp [smul_smul, ha]
  have h1 : Tendsto (fun k : ℕ => (A * ‖R'‖) * ((B * ‖R'‖) ^ k / k.factorial)) atTop (𝓝 0) := by
    simpa using (FloorSemiring.tendsto_pow_div_factorial_atTop (B * ‖R'‖)).const_mul (A * ‖R'‖)
  obtain ⟨k, hk⟩ := (h1.eventually_lt_const one_pos).exists
  have h2 : ‖x ^ (k + 1)‖ < 1 := by
    refine lt_of_le_of_lt ?_ hk
    rw [hx, hc'.mul_pow]
    refine (norm_mul_le _ _).trans ?_
    refine (mul_le_mul (hU k) (norm_pow_le' R' (Nat.succ_pos k)) (norm_nonneg _)
      (by positivity)).trans (le_of_eq ?_)
    rw [Nat.succ_eq_add_one]
    ring
  have h3 : IsUnit (1 - x ^ (k + 1)) := isUnit_one_sub_of_norm_lt_one h2
  have h4 : IsUnit (1 - x) := by
    have e1 := mul_neg_geom_sum x (k + 1)
    have e2 := geom_sum_mul_neg x (k + 1)
    have hcc : Commute (1 - x) (∑ i ∈ Finset.range (k + 1), x ^ i) := e1.trans e2.symm
    rw [← e1, hcc.isUnit_mul_iff] at h3
    exact h3.1
  rw [h0]
  refine IsUnit.mul ?_ h4
  exact ((Units.mk0 a ha) • (1 : (F →L[ℝ] F)ˣ)).isUnit

lemma Mg_unit [CompleteSpace F] (U : F →L[ℝ] F) (A B : ℝ) (hA : 0 ≤ A)
    (hB : 0 ≤ B) (hU : ∀ k : ℕ, ‖U ^ (k + 1)‖ ≤ A * (B ^ k / k.factorial)) (P : ℝ[X]) (n : ℕ)
    (h : P.coeff n ≠ 0) : IsUnit (Mg U P n) := by
  have : Mg U P n = P.coeff n • (1 : F →L[ℝ] F) +
      U * ∑ i ∈ Finset.range n, P.coeff i • U ^ (n - i - 1) := by
    unfold Mg
    rw [Finset.sum_range_succ, add_comm, Finset.mul_sum]
    congr 1
    · simp
    · refine Finset.sum_congr rfl fun i hi => ?_
      have : n - i = (n - i - 1) + 1 := by have := Finset.mem_range.1 hi; omega
      rw [mul_smul_comm, ← pow_succ', ← this]
  rw [this]
  exact unit_gen U _ (Commute.sum_right _ _ _ fun i _ =>
    ((Commute.refl _).pow_right _).smul_right _) A B hA hB hU h

lemma formula (U : F →L[ℝ] F) (o : F) {n : ℕ} {x : ℕ → F} {c : ℕ → ℝ}
    (h : ∀ i < n, x i = c i • o + U (x (i + 1))) (m : ℕ) (hm : m ≤ n) :
    x (n - m) = (U ^ m) (x n) + ∑ j ∈ Finset.Ico (n - m) n, c j • (U ^ (j - (n - m))) o := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e : n - m = n - (m + 1) + 1 := by omega
    rw [h (n - (m + 1)) (by omega), ← e, ih (by omega), map_add, map_sum,
      Finset.sum_eq_sum_Ico_succ_bot (a := n - (m + 1)) (by omega), ← e, pow_succ',
      mul_apply_eq_comp]
    have : ∑ j ∈ Finset.Ico (n - m) n, U (c j • (U ^ (j - (n - m))) o) =
        ∑ j ∈ Finset.Ico (n - m) n, c j • (U ^ (j - (n - (m + 1)))) o := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj := Finset.mem_Ico.1 hj
      rw [map_smul, ← mul_apply_eq_comp, ← pow_succ']
      congr 4
      omega
    rw [this]
    simp only [Nat.sub_self, pow_zero, one_apply_eq_self]
    abel

lemma sum_formula (U : F →L[ℝ] F) (o : F) {n : ℕ} {x : ℕ → F} {c : ℕ → ℝ}
    (h : ∀ i < n, x i = c i • o + U (x (i + 1))) (P : ℝ[X]) :
    ∑ i ∈ Finset.range (n + 1), P.coeff i • x i =
      Mg U P n (x n) + ∑ j ∈ Finset.range n, c j • ev U o P j := by
  have h : ∀ i ∈ Finset.range (n + 1), P.coeff i • x i =
      P.coeff i • (U ^ (n - i)) (x n) +
      ∑ j ∈ Finset.Ico i n, c j • P.coeff i • (U ^ (j - i)) o := by
    intro i hi
    have hi := Finset.mem_range.1 hi
    have := formula U o h (n - i) (by omega)
    rw [show n - (n - i) = i by omega] at this
    rw [this, smul_add, Finset.smul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _
  rw [Finset.sum_congr rfl h, Finset.sum_add_distrib]
  congr 1
  · simp [Mg]
  · rw [Finset.sum_comm' (t' := Finset.range n) (s' := fun j => Finset.range (j + 1))
      (by intro x y; simp only [Finset.mem_range, Finset.mem_Ico]; omega)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ev, Finset.smul_sum]

noncomputable def Wm (U : F →L[ℝ] F) (P Q : ℝ[X]) (n : ℕ) : F →L[ℝ] WithLp 2 (F × F) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ F F).symm.toContinuousLinearMap.comp
    ((Mg U P n).prod (Mg U Q n))

noncomputable def eH (U : F →L[ℝ] F) (o : F) (P Q : ℝ[X]) (j : ℕ) : WithLp 2 (F × F) :=
  WithLp.toLp 2 (ev U o P j, ev U o Q j)

noncomputable def K (U : F →L[ℝ] F) (o : F) (P Q : ℝ[X]) (n : ℕ) :
    Submodule ℝ (WithLp 2 (F × F)) :=
  LinearMap.range (Wm U P Q n).toLinearMap ⊔
    Submodule.span ℝ (eH U o P Q '' (Finset.range n : Set ℕ))

lemma K_closed (U : F →L[ℝ] F) (o : F) (P Q : ℝ[X]) (n : ℕ)
    (h : IsUnit (Mg U P n) ∨ IsUnit (Mg U Q n)) :
    IsClosed (K U o P Q n : Set (WithLp 2 (F × F))) := by
  have : FiniteDimensional ℝ (Submodule.span ℝ (eH U o P Q '' (Finset.range n : Set ℕ))) :=
    FiniteDimensional.span_of_finite ℝ ((Finset.finite_toSet _).image _)
  refine Submodule.isClosed_sup_finiteDimensional _ _ ?_
  have key : ∃ L : WithLp 2 (F × F) →L[ℝ] F, ∀ x, L (Wm U P Q n x) = x := by
    rcases h with h | h
    · obtain ⟨u, hu⟩ := h
      refine ⟨(u⁻¹).1.comp ((ContinuousLinearMap.fst ℝ F F).comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ F F).toContinuousLinearMap), fun x => ?_⟩
      have : (u⁻¹).1 (Mg U P n x) = x := by
        rw [← hu, ← mul_apply_eq_comp, Units.inv_mul]; rfl
      simpa [Wm] using this
    · obtain ⟨u, hu⟩ := h
      refine ⟨(u⁻¹).1.comp ((ContinuousLinearMap.snd ℝ F F).comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ F F).toContinuousLinearMap), fun x => ?_⟩
      have : (u⁻¹).1 (Mg U Q n x) = x := by
        rw [← hu, ← mul_apply_eq_comp, Units.inv_mul]; rfl
      simpa [Wm] using this
  obtain ⟨L, hL⟩ := key
  have := (Function.LeftInverse.isClosedEmbedding (f := L) (g := Wm U P Q n) hL L.continuous
    (Wm U P Q n).continuous).isClosed_range
  rw [LinearMap.coe_range]
  exact this

lemma pair_eq (U : F →L[ℝ] F) (o : F) (P Q : ℝ[X]) (n : ℕ) (g : F) (c : ℕ → ℝ) :
    WithLp.toLp 2 (Mg U P n g + ∑ j ∈ Finset.range n, c j • ev U o P j,
      Mg U Q n g + ∑ j ∈ Finset.range n, c j • ev U o Q j) =
    Wm U P Q n g + ∑ j ∈ Finset.range n, c j • eH U o P Q j := by
  have h2 : ∑ j ∈ Finset.range n, c j • eH U o P Q j =
      WithLp.toLp 2 (∑ j ∈ Finset.range n, c j • ev U o P j,
        ∑ j ∈ Finset.range n, c j • ev U o Q j) := by
    apply (WithLp.prodContinuousLinearEquiv 2 ℝ F F).injective
    rw [map_sum]
    ext1 <;> simp [eH, Prod.fst_sum, Prod.snd_sum]
  rw [h2]
  rfl

lemma pair_mem (U : F →L[ℝ] F) (o : F) (P Q : ℝ[X]) (n : ℕ) (g : F) (c : ℕ → ℝ) :
    WithLp.toLp 2 (Mg U P n g + ∑ j ∈ Finset.range n, c j • ev U o P j,
      Mg U Q n g + ∑ j ∈ Finset.range n, c j • ev U o Q j) ∈ K U o P Q n := by
  rw [pair_eq, K]
  exact Submodule.add_mem_sup (LinearMap.mem_range_self (Wm U P Q n).toLinearMap g)
    (Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_image_of_mem _ (Finset.mem_coe.2 hj))))

lemma pair_surj (U : F →L[ℝ] F) (o : F) (P Q : ℝ[X]) (n : ℕ) {k : WithLp 2 (F × F)}
    (hk : k ∈ K U o P Q n) : ∃ (g : F) (c : ℕ → ℝ),
    WithLp.toLp 2 (Mg U P n g + ∑ j ∈ Finset.range n, c j • ev U o P j,
      Mg U Q n g + ∑ j ∈ Finset.range n, c j • ev U o Q j) = k := by
  obtain ⟨z, hz, y, hy, rfl⟩ := Submodule.mem_sup.1 hk
  obtain ⟨g, rfl⟩ := LinearMap.mem_range.1 hz
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_image_finset_iff_exists_fun ℝ).1 hy
  refine ⟨g, fun j => if h : j ∈ Finset.range n then c ⟨j, h⟩ else 0, ?_⟩
  rw [pair_eq]
  congr 1
  rw [← Finset.sum_coe_sort]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dif_pos i.2]

end gen
end OMA.P_mo_116611_c2

namespace OMA.P_mo_116611_c2

lemma sob_chain {T : ℝ} (hT : 0 < T) {n : ℕ} {s : ℝ → ℝ} (hs : InSobolev n T s) :
    Chain T n (fun i => iteratedDerivWithin i s (Icc 0 T)) := by
  refine ⟨fun i hi x hx => ?_, fun i hi => ?_⟩
  · have h1 := (hs.1 i hi).mono (c := 0) (d := x) (by
      rw [uIcc_of_le hx.1, uIcc_of_le hT.le]; exact Icc_subset_Icc_right hx.2)
    have h2 := h1.integral_deriv_eq_sub
    have h3 : ∫ t in (0:ℝ)..x, iteratedDerivWithin (i + 1) s (Icc 0 T) t =
        ∫ t in (0:ℝ)..x, deriv (iteratedDerivWithin i s (Icc 0 T)) t := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [Measure.ae_ne volume T] with t ht htx
      rw [uIoc_of_le hx.1] at htx
      rw [iteratedDerivWithin_succ]
      exact derivWithin_of_mem_nhds (Icc_mem_nhds htx.1 (lt_of_le_of_ne (htx.2.trans hx.2) ht))
    simp only
    rw [h3, h2]; ring
  · rcases hi.lt_or_eq with h | h
    · have := (hs.1 i h).continuousOn
      rw [uIcc_of_le hT.le] at this
      exact memLp_of_cont this
    · subst h; exact hs.2

lemma ac_congr {f g : ℝ → ℝ} {a b : ℝ} (hf : AbsolutelyContinuousOnInterval f a b)
    (h : EqOn f g (uIcc a b)) : AbsolutelyContinuousOnInterval g a b := by
  unfold AbsolutelyContinuousOnInterval at hf ⊢
  refine hf.congr' ?_
  filter_upwards [mem_inf_of_right (mem_principal_self _)] with e he
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [h (he.1 i hi).1, h (he.1 i hi).2]

lemma chain_ac {T : ℝ} (hT : 0 < T) {n : ℕ} {d : ℕ → ℝ → ℝ} (hd : Chain T n d) {i : ℕ}
    (hi : i < n) : AbsolutelyContinuousOnInterval (d i) 0 T := by
  have h1 := (ii' hT (hd.2 (i + 1) hi)).absolutelyContinuousOnInterval_intervalIntegral
    (c := 0) (by simp)
  have h2 : AbsolutelyContinuousOnInterval (fun _ : ℝ => d i 0) 0 T :=
    (LipschitzWith.const (d i 0)).lipschitzOnWith (K := 0) |>.absolutelyContinuousOnInterval
  refine ac_congr (h2.add h1) ?_
  intro x hx
  rw [uIcc_of_le hT.le] at hx
  exact (hd.1 i hi x hx).symm

lemma chain_deriv {T : ℝ} (hT : 0 < T) {n : ℕ} {d : ℕ → ℝ → ℝ} (hd : Chain T n d) (i : ℕ)
    (hi : i < n) : EqOn (iteratedDerivWithin i (d 0) (Icc 0 T)) (d i) (Icc 0 T) := by
  induction i with
  | zero => intro x _; simp
  | succ i ih =>
    intro x hx
    have ih := ih (by omega)
    have hc := (chain_ac hT hd hi).continuousOn
    rw [uIcc_of_le hT.le] at hc
    rw [iteratedDerivWithin_succ, derivWithin_congr ih (ih hx)]
    have hE : EqOn (d i) (fun x => d i 0 + ∫ t in (0:ℝ)..x, d (i + 1) t) (Icc 0 T) :=
      fun y hy => hd.1 i (by omega) y hy
    rw [derivWithin_congr hE (hE hx)]
    have : Fact (x ∈ Icc 0 T) := ⟨hx⟩
    have h1 := intervalIntegral.integral_hasDerivWithinAt_right (s := Icc 0 T) (t := Icc 0 T)
      (ii_of_memLp (hd.2 (i + 1) (by omega)) hx)
      ⟨Icc 0 T, self_mem_nhdsWithin, hc.aestronglyMeasurable measurableSet_Icc⟩ (hc x hx)
    exact (h1.const_add (d i 0)).derivWithin (uniqueDiffOn_Icc hT x hx)

lemma chain_deriv_ae {T : ℝ} (hT : 0 < T) {n : ℕ} {d : ℕ → ℝ → ℝ} (hd : Chain T n d) (i : ℕ)
    (hi : i ≤ n) : iteratedDerivWithin i (d 0) (Icc 0 T) =ᵐ[mu T] d i := by
  rcases hi.lt_or_eq with h | h
  · exact ae_mu (chain_deriv hT hd i h)
  · rcases i with _ | i
    · exact ae_mu fun x _ => by simp
    · have hE : EqOn (d i) (fun x => d i 0 + ∫ t in (0:ℝ)..x, d (i + 1) t) (Icc 0 T) :=
        fun y hy => hd.1 i (by omega) y hy
      have ih := chain_deriv hT hd i (by omega)
      have hint := ii' hT (hd.2 (i + 1) hi)
      refine (ae_restrict_iff' measurableSet_Icc).2 ?_
      filter_upwards [hint.ae_hasDerivAt_integral, Measure.ae_ne volume (0:ℝ),
        Measure.ae_ne volume T] with x h1 h2 h3 hx
      rw [iteratedDerivWithin_succ, derivWithin_congr ih (ih hx), derivWithin_congr hE (hE hx)]
      have h4 := h1 (by rwa [uIcc_of_le hT.le]) 0 (by simp)
      exact (h4.const_add (d i 0)).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hT x hx)

lemma chain_sob {T : ℝ} (hT : 0 < T) {n : ℕ} {d : ℕ → ℝ → ℝ} (hd : Chain T n d) :
    InSobolev n T (d 0) := by
  refine ⟨fun i hi => ?_, ?_⟩
  · refine ac_congr (chain_ac hT hd hi) ?_
    rw [uIcc_of_le hT.le]
    exact (chain_deriv hT hd i hi).symm
  · exact (memLp_congr_ae (chain_deriv_ae hT hd n le_rfl)).2 (hd.2 n le_rfl)

/-- classes in `L²` -/
noncomputable def cl (T : ℝ) (f : ℝ → ℝ) : E T := by
  classical exact if h : MemLp f 2 (mu T) then h.toLp f else 0

lemma cl_ae {T : ℝ} {f : ℝ → ℝ} (h : MemLp f 2 (mu T)) : cl T f =ᵐ[mu T] f := by
  unfold cl; rw [dif_pos h]; exact MemLp.coeFn_toLp h

noncomputable def one (T : ℝ) : E T := cl T (fun _ => 1)

lemma one_ae (T : ℝ) : one T =ᵐ[mu T] fun _ => 1 := cl_ae (memLp_const 1)

lemma cl_rec {T : ℝ} (hT : 0 < T) {n : ℕ} {d : ℕ → ℝ → ℝ} (hd : Chain T n d) {i : ℕ}
    (hi : i < n) : cl T (d i) = d i 0 • one T + V hT (cl T (d (i + 1))) := by
  apply Lp.ext
  refine (cl_ae (hd.2 i hi.le)).trans ?_
  refine EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm
  filter_upwards [V_ae hT (cl T (d (i + 1))), Lp.coeFn_smul (d i 0) (one T), one_ae T,
    ae_restrict_mem measurableSet_Icc] with x h1 h2 h3 hx
  rw [Pi.add_apply, h1, h2, Pi.smul_apply, h3, prim_congr (cl_ae (hd.2 (i + 1) hi)) hx,
    hd.1 i hi x hx]
  simp

noncomputable def S (T : ℝ) (n : ℕ) (P : ℝ[X]) (d : ℕ → ℝ → ℝ) : E T :=
  ∑ i ∈ Finset.range (n + 1), P.coeff i • cl T (d i)

lemma S_formula {T : ℝ} (hT : 0 < T) {n : ℕ} {d : ℕ → ℝ → ℝ} (hd : Chain T n d) (P : ℝ[X]) :
    S T n P d = Mg (V hT) P n (cl T (d n)) + ∑ j ∈ Finset.range n, d j 0 • ev (V hT) (one T) P j :=
  sum_formula (V hT) (one T) (x := fun i => cl T (d i)) (c := fun i => d i 0)
    (fun _ hi => cl_rec hT hd hi) P

lemma M_unit {T : ℝ} (hT : 0 < T) (P : ℝ[X]) (n : ℕ) (h : P.coeff n ≠ 0) :
    IsUnit (Mg (V hT) P n) :=
  Mg_unit (V hT) (C0 T * C0 T) T (mul_self_nonneg _) hT.le (V_pow_norm hT) P n h

abbrev H (T : ℝ) := WithLp 2 (E T × E T)

noncomputable instance (T : ℝ) : NormedAddCommGroup (H T) := inferInstance
noncomputable instance (T : ℝ) : InnerProductSpace ℝ (H T) := inferInstance
noncomputable instance (T : ℝ) : AddCommGroup (H T) := inferInstance
noncomputable instance (T : ℝ) : AddCommMonoid (H T) := inferInstance
noncomputable instance (T : ℝ) : Module ℝ (H T) := inferInstance
instance (T : ℝ) : CompleteSpace (H T) := inferInstance

noncomputable abbrev KK {T : ℝ} (hT : 0 < T) (P Q : ℝ[X]) (n : ℕ) : Submodule ℝ (H T) :=
  K (V hT) (one T) P Q n

noncomputable def vec (T : ℝ) (P Q : ℝ[X]) (n : ℕ) (d : ℕ → ℝ → ℝ) : H T :=
  WithLp.toLp 2 (S T n P d, S T n Q d)

lemma vec_mem {T : ℝ} (hT : 0 < T) (P Q : ℝ[X]) {n : ℕ} {d : ℕ → ℝ → ℝ} (hd : Chain T n d) :
    vec T P Q n d ∈ KK hT P Q n := by
  rw [vec, S_formula hT hd, S_formula hT hd]
  exact pair_mem _ _ _ _ _ _ _

noncomputable def build (g : ℝ → ℝ) (c : ℕ → ℝ) (n : ℕ) : ℕ → ℝ → ℝ
  | 0 => g
  | m + 1 => fun x => c (n - 1 - m) + ∫ t in (0:ℝ)..x, build g c n m t

lemma build_memLp {T : ℝ} (hT : 0 < T) {g : ℝ → ℝ} (hg : MemLp g 2 (mu T)) (c : ℕ → ℝ) (n : ℕ)
    (m : ℕ) : MemLp (build g c n m) 2 (mu T) := by
  induction m with
  | zero => exact hg
  | succ m ih =>
    have h1 := memLp_of_cont (prim_cont hT ih)
    have h2 : MemLp (fun _ : ℝ => c (n - 1 - m)) 2 (mu T) := memLp_const _
    exact h2.add h1

lemma vec_surj {T : ℝ} (hT : 0 < T) (P Q : ℝ[X]) (n : ℕ) {k : H T} (hk : k ∈ KK hT P Q n) :
    ∃ d, Chain T n d ∧ vec T P Q n d = k := by
  obtain ⟨g, c, rfl⟩ := pair_surj _ _ _ _ _ hk
  let d : ℕ → ℝ → ℝ := fun i => build g c n (n - i)
  have hstep : ∀ i < n, ∀ x, d i x = c i + ∫ t in (0:ℝ)..x, d (i + 1) t := by
    intro i hi x
    have : n - i = (n - (i + 1)) + 1 := by omega
    simp only [d]
    rw [this]
    simp only [build]
    congr 2
    omega
  have h0 : ∀ i < n, d i 0 = c i := fun i hi => by rw [hstep i hi]; simp
  have hd : Chain T n d :=
    ⟨fun i hi x _ => by rw [h0 i hi]; exact hstep i hi x,
      fun i _ => build_memLp hT (Lp.memLp g) c n _⟩
  refine ⟨d, hd, ?_⟩
  have h1 : cl T (d n) = g := by
    apply Lp.ext
    refine (cl_ae (hd.2 n le_rfl)).trans ?_
    simp [d, build]
  have h2 : ∀ R : ℝ[X], ∑ j ∈ Finset.range n, d j 0 • ev (V hT) (one T) R j =
      ∑ j ∈ Finset.range n, c j • ev (V hT) (one T) R j := fun R =>
    Finset.sum_congr rfl fun j hj => by rw [h0 j (Finset.mem_range.1 hj)]
  rw [vec, S_formula hT hd, S_formula hT hd, h1, h2, h2]

lemma S_ae {T : ℝ} {n : ℕ} {d : ℕ → ℝ → ℝ} (hd : ∀ i ≤ n, MemLp (d i) 2 (mu T)) (P : ℝ[X]) :
    S T n P d =ᵐ[mu T] fun x => ∑ i ∈ Finset.range (n + 1), P.coeff i * d i x := by
  unfold S
  refine (Lp.coeFn_finsetSum _ _).trans ?_
  have : ∀ i ∈ Finset.range (n + 1), ∀ᵐ x ∂(mu T), (P.coeff i • cl T (d i) : E T) x =
      P.coeff i * d i x := by
    intro i hi
    filter_upwards [Lp.coeFn_smul (P.coeff i) (cl T (d i)),
      cl_ae (hd i (by have := Finset.mem_range.1 hi; omega))] with x h1 h2
    rw [h1, Pi.smul_apply, h2, smul_eq_mul]
  filter_upwards [(Finset.eventually_all _).2 this] with x hx
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl hx

lemma diffOp_ae {T : ℝ} {n : ℕ} {d : ℕ → ℝ → ℝ} (hd : ∀ i ≤ n, MemLp (d i) 2 (mu T)) (P : ℝ[X])
    (hP : P.natDegree ≤ n) {u : ℝ → ℝ}
    (hu : ∀ i ≤ n, iteratedDerivWithin i u (Icc 0 T) =ᵐ[mu T] d i) :
    diffOp P (Icc 0 T) u =ᵐ[mu T] S T n P d := by
  refine EventuallyEq.trans ?_ (S_ae hd P).symm
  have : ∀ i ∈ Finset.range (n + 1), ∀ᵐ x ∂(mu T), iteratedDerivWithin i u (Icc 0 T) x = d i x :=
    fun i hi => hu i (by have := Finset.mem_range.1 hi; omega)
  filter_upwards [(Finset.eventually_all _).2 this] with x hx
  unfold diffOp
  rw [Finset.sum_subset (Finset.range_mono (show P.natDegree + 1 ≤ n + 1 by omega))]
  · exact Finset.sum_congr rfl fun i hi => by rw [hx i hi]
  · intro i _ hi
    rw [coeff_eq_zero_of_natDegree_lt (by simpa using hi)]; simp

lemma nsq {T : ℝ} (f : E T) {g : ℝ → ℝ} (h : f =ᵐ[mu T] g) : ‖f‖ ^ 2 = ∫ x in Icc 0 T, g x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h] with x hx
  rw [hx]; simp [sq]

noncomputable def rho (T : ℝ) (r₁ r₂ : ℝ → ℝ) : H T := WithLp.toLp 2 (cl T r₁, cl T r₂)

lemma loss_eq {T : ℝ} {n : ℕ} {d : ℕ → ℝ → ℝ} (hd : ∀ i ≤ n, MemLp (d i) 2 (mu T)) (P Q : ℝ[X])
    (hP : P.natDegree ≤ n) (hQ : Q.natDegree ≤ n) {u : ℝ → ℝ}
    (hu : ∀ i ≤ n, iteratedDerivWithin i u (Icc 0 T) =ᵐ[mu T] d i) {r₁ r₂ : ℝ → ℝ}
    (h1 : MemLp r₁ 2 (mu T)) (h2 : MemLp r₂ 2 (mu T)) :
    loss P Q T r₁ r₂ u = ‖rho T r₁ r₂ - vec T P Q n d‖ ^ 2 := by
  have key : ∀ (R : ℝ[X]) (hR : R.natDegree ≤ n) (r : ℝ → ℝ) (hr : MemLp r 2 (mu T)),
      ∫ x in Icc 0 T, (diffOp R (Icc 0 T) u x - r x) ^ 2 = ‖cl T r - S T n R d‖ ^ 2 := by
    intro R hR r hr
    rw [norm_sub_rev]
    refine (nsq _ ?_).symm
    filter_upwards [Lp.coeFn_sub (S T n R d) (cl T r), diffOp_ae hd R hR hu, cl_ae hr]
      with x e1 e2 e3
    rw [e1, Pi.sub_apply, e2, e3]
  unfold loss
  rw [key P hP _ h1, key Q hQ _ h2, WithLp.prod_norm_sq_eq_of_L2]
  rfl

/-- the vector of a Sobolev function -/
noncomputable def sv (T : ℝ) (P Q : ℝ[X]) (n : ℕ) (u : ℝ → ℝ) : H T :=
  vec T P Q n (fun i => iteratedDerivWithin i u (Icc 0 T))

lemma opt {T : ℝ} (hT : 0 < T) {P Q : ℝ[X]} {n : ℕ} (hn : max P.natDegree Q.natDegree = n)
    {r₁ r₂ s : ℝ → ℝ} (h1 : MemLp r₁ 2 (mu T)) (h2 : MemLp r₂ 2 (mu T))
    (hs : IsSolution P Q T r₁ r₂ s) (k : H T) (hk : k ∈ KK hT P Q n) :
    inner ℝ (rho T r₁ r₂ - sv T P Q n s) k = 0 := by
  have hP : P.natDegree ≤ n := by omega
  have hQ : Q.natDegree ≤ n := by omega
  unfold IsSolution at hs
  rw [hn] at hs
  have hsc := sob_chain hT hs.1
  have hm : sv T P Q n s ∈ KK hT P Q n := vec_mem hT P Q hsc
  refine ((KK hT P Q n).norm_eq_iInf_iff_real_inner_eq_zero hm).1 ?_ k hk
  apply le_antisymm
  · apply le_ciInf
    rintro ⟨w, hw⟩
    obtain ⟨d, hd, rfl⟩ := vec_surj hT P Q n hw
    have := hs.2 (d 0) (chain_sob hT hd)
    rw [loss_eq hsc.2 P Q hP hQ (fun i _ => EventuallyEq.rfl) h1 h2,
      loss_eq hd.2 P Q hP hQ (chain_deriv_ae hT hd) h1 h2] at this
    exact le_of_sq_le_sq this (norm_nonneg _)
  · exact ciInf_le ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩
      (⟨sv T P Q n s, hm⟩ : KK hT P Q n)

lemma lead {P Q : ℝ[X]} (h : IsCoprime P Q) {n : ℕ} (hn : max P.natDegree Q.natDegree = n) :
    P.coeff n ≠ 0 ∨ Q.coeff n ≠ 0 := by
  by_cases hP : P = 0
  · subst hP
    have hQ : Q ≠ 0 := by rintro rfl; exact not_isCoprime_zero_zero h
    right
    have : Q.natDegree = n := by simpa using hn
    rw [← this]; exact leadingCoeff_ne_zero.2 hQ
  · by_cases hQ : Q = 0
    · subst hQ
      left
      have : P.natDegree = n := by simpa using hn
      rw [← this]; exact leadingCoeff_ne_zero.2 hP
    · rcases max_choice P.natDegree Q.natDegree with h | h
      · left; rw [← hn, h]; exact leadingCoeff_ne_zero.2 hP
      · right; rw [← hn, h]; exact leadingCoeff_ne_zero.2 hQ

lemma exists_sol {T : ℝ} {P Q : ℝ[X]} {r₁ r₂ : ℝ → ℝ} (h : Admissible P Q T r₁ r₂) :
    ∃ s, IsSolution P Q T r₁ r₂ s := by
  obtain ⟨hT, hN, -, -, h1, h2⟩ := h
  obtain ⟨n, hn⟩ : ∃ n, max P.natDegree Q.natDegree = n := ⟨_, rfl⟩
  have hP : P.natDegree ≤ n := by omega
  have hQ : Q.natDegree ≤ n := by omega
  have hcl := K_closed (V hT) (one T) P Q n
    ((lead (coprime_of hN) hn).imp (M_unit hT P n) (M_unit hT Q n))
  obtain ⟨w, hw, hmin⟩ := (KK hT P Q n).exists_norm_eq_iInf_of_complete_subspace hcl.isComplete
    (rho T r₁ r₂)
  obtain ⟨d, hd, rfl⟩ := vec_surj hT P Q n hw
  refine ⟨d 0, ?_⟩
  unfold IsSolution
  rw [hn]
  refine ⟨chain_sob hT hd, fun u hu => ?_⟩
  have hc := sob_chain hT hu
  rw [loss_eq hc.2 P Q hP hQ (fun i _ => EventuallyEq.rfl) h1 h2,
    loss_eq hd.2 P Q hP hQ (chain_deriv_ae hT hd) h1 h2, hmin]
  have : 0 ≤ ⨅ w : KK hT P Q n, ‖rho T r₁ r₂ - w‖ := Real.iInf_nonneg fun _ => norm_nonneg _
  gcongr
  exact ciInf_le ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩
    (⟨_, vec_mem hT P Q hc⟩ : KK hT P Q n)

lemma chain_sub {T : ℝ} {n : ℕ} {d e : ℕ → ℝ → ℝ} (hd : Chain T n d) (he : Chain T n e) :
    Chain T n (fun i x => d i x - e i x) := by
  refine ⟨fun i hi x hx => ?_, fun i hi => (hd.2 i hi).sub (he.2 i hi)⟩
  simp only
  rw [intervalIntegral.integral_sub (ii_of_memLp (hd.2 (i + 1) hi) hx)
    (ii_of_memLp (he.2 (i + 1) hi) hx), hd.1 i hi x hx, he.1 i hi x hx]
  ring

lemma unique_sol {T : ℝ} {P Q : ℝ[X]} {r₁ r₂ : ℝ → ℝ} (h : Admissible P Q T r₁ r₂)
    {s u : ℝ → ℝ} (hs : IsSolution P Q T r₁ r₂ s) (hu : IsSolution P Q T r₁ r₂ u) :
    u =ᵐ[volume.restrict (Icc 0 T)] s := by
  obtain ⟨hT, hN, -, -, h1, h2⟩ := h
  obtain ⟨n, hn⟩ : ∃ n, max P.natDegree Q.natDegree = n := ⟨_, rfl⟩
  have hP : P.natDegree ≤ n := by omega
  have hQ : Q.natDegree ≤ n := by omega
  have hsc := sob_chain hT (hn ▸ hs.1)
  have huc := sob_chain hT (hn ▸ hu.1)
  have hm : sv T P Q n s - sv T P Q n u ∈ KK hT P Q n :=
    Submodule.sub_mem _ (vec_mem hT P Q hsc) (vec_mem hT P Q huc)
  have e1 := opt hT hn h1 h2 hs _ hm
  have e2 := opt hT hn h1 h2 hu _ hm
  have e3 : sv T P Q n s = sv T P Q n u := by
    rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ)]
    have : sv T P Q n s - sv T P Q n u =
      (rho T r₁ r₂ - sv T P Q n u) - (rho T r₁ r₂ - sv T P Q n s) := by abel
    nth_rewrite 1 [this]
    rw [inner_sub_left, e1, e2, sub_zero]
  have e4 : S T n P (fun i => iteratedDerivWithin i s (Icc 0 T)) =
      S T n P (fun i => iteratedDerivWithin i u (Icc 0 T)) := congrArg (fun z => z.ofLp.1) e3
  have e5 : S T n Q (fun i => iteratedDerivWithin i s (Icc 0 T)) =
      S T n Q (fun i => iteratedDerivWithin i u (Icc 0 T)) := congrArg (fun z => z.ofLp.2) e3
  have key : ∀ R : ℝ[X], S T n R (fun i => iteratedDerivWithin i s (Icc 0 T)) =
      S T n R (fun i => iteratedDerivWithin i u (Icc 0 T)) →
      ∀ᵐ x ∂(volume.restrict (Icc 0 T)), ∑ i ∈ Finset.range (n + 1), R.coeff i *
        (iteratedDerivWithin i s (Icc 0 T) x - iteratedDerivWithin i u (Icc 0 T) x) = 0 := by
    intro R hR
    have a1 := S_ae hsc.2 R
    have a2 := S_ae huc.2 R
    rw [hR] at a1
    filter_upwards [a1, a2] with x b1 b2
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [← b1, ← b2, sub_self]
  have := chain_zero hT (chain_sub hsc huc) P Q hP hQ (coprime_of hN) (key P e4) (key Q e5)
  filter_upwards [this] with x hx
  simp only [iteratedDerivWithin_zero] at hx
  linarith
end OMA.P_mo_116611_c2

namespace OMA.P_mo_116611_c2

noncomputable def P0 : ℝ[X] := C 3 * X
noncomputable def Q0 : ℝ[X] := C 4 * X + C 5

lemma P0_deg : P0.natDegree = 1 := natDegree_C_mul_X 3 (by norm_num)
lemma Q0_deg : Q0.natDegree = 1 := natDegree_linear (by norm_num)
lemma P00 : P0.coeff 0 = 0 := by simp [P0]
lemma P01 : P0.coeff 1 = 3 := by simp [P0]
lemma Q00 : Q0.coeff 0 = 5 := by simp [Q0]
lemma Q01 : Q0.coeff 1 = 4 := by simp [Q0]

lemma adm : Admissible P0 Q0 (2 * Real.pi) Real.cos Real.sin := by
  refine ⟨by positivity, ?_, Real.cos_periodic, Real.sin_periodic,
    memLp_of_cont Real.continuous_cos.continuousOn, memLp_of_cont Real.continuous_sin.continuousOn⟩
  intro s _ h1 h2 x
  have h1 := h1 x
  have h2 := h2 x
  simp only [diffOp, P0_deg, Q0_deg, Finset.sum_range_succ, Finset.sum_range_zero, P00, P01, Q00,
    Q01, iteratedDerivWithin_zero] at h1 h2
  linarith

noncomputable def dd (T : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun x => Real.exp x - 9 * Real.exp (T - x)
  | _ + 1 => fun x => Real.exp x + 9 * Real.exp (T - x)

lemma dd_cont (T : ℝ) (i : ℕ) : Continuous (dd T i) := by
  rcases i with _ | i <;> · unfold dd; fun_prop

lemma exp_der (T x : ℝ) : HasDerivAt (fun x => Real.exp (T - x)) (-Real.exp (T - x)) x := by
  have := ((hasDerivAt_id x).const_sub T).exp
  simpa using this

lemma dd_chain (T : ℝ) : Chain T 1 (dd T) := by
  refine ⟨fun i hi x hx => ?_, fun i _ => memLp_of_cont (dd_cont T i).continuousOn⟩
  obtain rfl : i = 0 := by omega
  have : ∫ t in (0:ℝ)..x, dd T (0 + 1) t = dd T 0 x - dd T 0 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro t _
      have := (Real.hasDerivAt_exp t).sub ((exp_der T t).const_mul 9)
      have e : Real.exp t - 9 * -Real.exp (T - t) = dd T (0 + 1) t := by simp only [dd]; ring
      rw [← e]
      exact this
    · exact (dd_cont T _).intervalIntegrable _ _
  rw [this]; ring

lemma inner_ae {T : ℝ} (hT : 0 < T) (f g : E T) {f' g' : ℝ → ℝ} (h1 : f =ᵐ[mu T] f')
    (h2 : g =ᵐ[mu T] g') : inner ℝ f g = ∫ x in (0:ℝ)..T, f' x * g' x := by
  rw [L2.inner_def, intervalIntegral.integral_of_le hT.le, ← integral_Icc_eq_integral_Ioc]
  apply integral_congr_ae
  filter_upwards [h1, h2] with x e1 e2
  rw [e1, e2]; simp [mul_comm]

lemma explicit : ∫ x in (0:ℝ)..(2 * Real.pi),
    (Real.cos x * (3 * dd (2 * Real.pi) 1 x) +
      Real.sin x * (5 * dd (2 * Real.pi) 0 x + 4 * dd (2 * Real.pi) 1 x)) =
      6 * (Real.exp (2 * Real.pi) - 1) := by
  have h : ∀ x ∈ uIcc 0 (2 * Real.pi), HasDerivAt (fun x =>
      Real.exp x * (6 * Real.sin x - 3 * Real.cos x) +
      Real.exp (2 * Real.pi - x) * (18 * Real.sin x - 9 * Real.cos x))
      (Real.cos x * (3 * dd (2 * Real.pi) 1 x) +
      Real.sin x * (5 * dd (2 * Real.pi) 0 x + 4 * dd (2 * Real.pi) 1 x)) x := by
    intro x _
    have a := (Real.hasDerivAt_exp x).mul
      (((Real.hasDerivAt_sin x).const_mul 6).sub ((Real.hasDerivAt_cos x).const_mul 3))
    have b := (exp_der (2 * Real.pi) x).mul
      (((Real.hasDerivAt_sin x).const_mul 18).sub ((Real.hasDerivAt_cos x).const_mul 9))
    refine (a.add b).congr_deriv ?_
    simp only [dd, Pi.sub_apply]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h]
  · simp only [Real.sin_two_pi, Real.cos_two_pi, Real.sin_zero, Real.cos_zero, sub_self,
      Real.exp_zero, sub_zero]
    ring
  · have := dd_cont (2 * Real.pi) 0
    have := dd_cont (2 * Real.pi) 1
    exact Continuous.intervalIntegrable (by fun_prop) _ _

lemma not_per {s : ℝ → ℝ} (hs : IsSolution P0 Q0 (2 * Real.pi) Real.cos Real.sin s) :
    s 0 ≠ s (2 * Real.pi) := by
  intro heq
  have hT : 0 < 2 * Real.pi := by positivity
  have hn : max P0.natDegree Q0.natDegree = 1 := by rw [P0_deg, Q0_deg]; rfl
  obtain ⟨-, -, -, -, h1, h2⟩ := adm
  have hsc := sob_chain hT (hn ▸ hs.1)
  have hdc := dd_chain (2 * Real.pi)
  have key := opt hT hn h1 h2 hs _ (vec_mem hT P0 Q0 hdc)
  have hex := explicit
  have hexc : Continuous fun x => (Real.cos x * (3 * dd (2 * Real.pi) 1 x) +
      Real.sin x * (5 * dd (2 * Real.pi) 0 x + 4 * dd (2 * Real.pi) 1 x)) := by
    have := dd_cont (2 * Real.pi) 0
    have := dd_cont (2 * Real.pi) 1
    fun_prop
  have hs1 : MemLp (iteratedDerivWithin 1 s (Icc 0 (2 * Real.pi))) 2
    (volume.restrict (Icc 0 (2 * Real.pi))) := hsc.2 1 le_rfl
  have hsac : AbsolutelyContinuousOnInterval s 0 (2 * Real.pi) := by
    simpa using chain_ac hT hsc (i := 0) (by omega)
  have hder : ∀ᵐ x, x ∈ uIoc 0 (2 * Real.pi) →
      iteratedDerivWithin 1 s (Icc 0 (2 * Real.pi)) x = deriv s x := by
    filter_upwards [Measure.ae_ne volume (2 * Real.pi)] with t ht htx
    rw [uIoc_of_le hT.le] at htx
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_zero]
    exact derivWithin_of_mem_nhds (Icc_mem_nhds htx.1 (lt_of_le_of_ne htx.2 ht))
  set s1 := iteratedDerivWithin 1 s (Icc 0 (2 * Real.pi)) with hs1def
  generalize hTT : 2 * Real.pi = T at *
  have aeP := S_ae hsc.2 P0
  have aeQ := S_ae hsc.2 Q0
  have beP := S_ae hdc.2 P0
  have beQ := S_ae hdc.2 Q0
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, P00, P01, Q00, Q01,
    iteratedDerivWithin_zero, zero_mul, zero_add, ← hs1def] at aeP aeQ beP beQ
  have cP : (cl T Real.cos - S T 1 P0 (fun i => iteratedDerivWithin i s (Icc 0 T)) : E T)
      =ᵐ[mu T] fun x => Real.cos x - 3 * s1 x := by
    filter_upwards [Lp.coeFn_sub (cl T Real.cos)
      (S T 1 P0 (fun i => iteratedDerivWithin i s (Icc 0 T))), aeP, cl_ae h1] with x e1 e2 e3
    rw [e1, Pi.sub_apply, e2, e3]
  have cQ : (cl T Real.sin - S T 1 Q0 (fun i => iteratedDerivWithin i s (Icc 0 T)) : E T)
      =ᵐ[mu T] fun x => Real.sin x - (5 * s x + 4 * s1 x) := by
    filter_upwards [Lp.coeFn_sub (cl T Real.sin)
      (S T 1 Q0 (fun i => iteratedDerivWithin i s (Icc 0 T))), aeQ, cl_ae h2] with x e1 e2 e3
    rw [e1, Pi.sub_apply, e2, e3]
  have key2 : (∫ x in (0:ℝ)..T, (Real.cos x - 3 * s1 x) * (3 * dd T 1 x)) +
      ∫ x in (0:ℝ)..T, (Real.sin x - (5 * s x + 4 * s1 x)) * (5 * dd T 0 x + 4 * dd T 1 x) = 0 := by
    rw [← inner_ae hT _ _ cP beP, ← inner_ae hT _ _ cQ beQ]
    exact key
  have hc0 := dd_cont T 0
  have hc1 := dd_cont T 1
  have is1 : IntervalIntegrable s1 volume 0 T := ii' hT hs1
  have is0 : ContinuousOn s (uIcc 0 T) := hsac.continuousOn
  have is0' : IntervalIntegrable s volume 0 T := is0.intervalIntegrable
  have w : ∀ x, HasDerivAt (fun x => 45 * Real.exp x + 45 * Real.exp (T - x))
      (45 * Real.exp x - 45 * Real.exp (T - x)) x := by
    intro x
    have := ((Real.hasDerivAt_exp x).const_mul 45).add ((exp_der T x).const_mul 45)
    have e : 45 * Real.exp x + 45 * -Real.exp (T - x) =
      45 * Real.exp x - 45 * Real.exp (T - x) := by ring
    rw [← e]
    exact this
  have hwac : AbsolutelyContinuousOnInterval (fun x => 45 * Real.exp x + 45 * Real.exp (T - x)) 0 T := by
    have hcd : ContDiff ℝ 1 (fun x => 45 * Real.exp x + 45 * Real.exp (T - x)) := by fun_prop
    obtain ⟨L, hL⟩ := hcd.contDiffOn.exists_lipschitzOnWith (n := 1) (by simp) (convex_uIcc 0 T)
      isCompact_uIcc
    exact hL.absolutelyContinuousOnInterval
  have parts := hsac.integral_deriv_mul_eq_sub hwac
  rw [← intervalIntegral.integral_add
    ((Real.continuous_cos.intervalIntegrable _ _ |>.sub (is1.const_mul 3)).mul_continuousOn
      (by fun_prop))
    ((Real.continuous_sin.intervalIntegrable _ _ |>.sub
      ((is0'.const_mul 5).add (is1.const_mul 4))).mul_continuousOn (by fun_prop))] at key2
  have e4 : ∫ x in (0:ℝ)..T, ((Real.cos x - 3 * s1 x) * (3 * dd T 1 x) +
      (Real.sin x - (5 * s x + 4 * s1 x)) * (5 * dd T 0 x + 4 * dd T 1 x)) =
      ∫ x in (0:ℝ)..T, ((Real.cos x * (3 * dd T 1 x) +
        Real.sin x * (5 * dd T 0 x + 4 * dd T 1 x)) -
        (s1 x * (45 * Real.exp x + 45 * Real.exp (T - x)) +
          s x * (45 * Real.exp x - 45 * Real.exp (T - x)))) := by
    congr 1
    funext x
    simp only [dd]
    ring
  have e5 : ∫ x in (0:ℝ)..T, (s1 x * (45 * Real.exp x + 45 * Real.exp (T - x)) +
          s x * (45 * Real.exp x - 45 * Real.exp (T - x))) =
      s T * (45 * Real.exp T + 45 * Real.exp (T - T)) -
        s 0 * (45 * Real.exp 0 + 45 * Real.exp (T - 0)) := by
    rw [← parts]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hder] with x hx hx'
    rw [hx hx', (w x).deriv]
  rw [e4, intervalIntegral.integral_sub (hexc.intervalIntegrable _ _)
    ((is1.mul_continuousOn (by fun_prop)).add (is0'.mul_continuousOn (by fun_prop))),
    hex, e5, heq] at key2
  have : 1 < Real.exp T := Real.one_lt_exp_iff.2 hT
  simp at key2
  linarith
end OMA.P_mo_116611_c2

theorem OMA.solution : type_of% @OMA.S_mo_116611_c2.main := by
  refine ⟨fun P Q T r₁ r₂ h => ?_, ?_⟩
  · obtain ⟨s, hs⟩ := OMA.P_mo_116611_c2.exists_sol h
    exact ⟨s, hs, fun u hu => OMA.P_mo_116611_c2.unique_sol h hs hu⟩
  · obtain ⟨s, hs⟩ := OMA.P_mo_116611_c2.exists_sol OMA.P_mo_116611_c2.adm
    refine ⟨_, _, _, _, _, OMA.P_mo_116611_c2.adm, ?_, ?_, s, hs, ?_⟩
    · rw [OMA.P_mo_116611_c2.P0_deg]; exact one_pos
    · rw [OMA.P_mo_116611_c2.Q0_deg]; exact one_pos
    · rintro ⟨v, hv, hvs⟩
      have hT : (0:ℝ) ≤ 2 * Real.pi := by positivity
      apply OMA.P_mo_116611_c2.not_per hs
      rw [← hvs (left_mem_Icc.2 hT), ← hvs (right_mem_Icc.2 hT)]
      have := hv 0
      rw [zero_add] at this
      exact this.symm
