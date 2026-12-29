import OMAStatements.S_mo_431986_c2
namespace OMA.P_mo_431986_c2
open scoped ComplexConjugate
open OMA.S_mo_431986_c2

lemma second_nonneg (φ φ' : ℝ → ℝ) (a : ℝ) (h1 : ∀ r, HasDerivAt φ (φ' r) r)
    (h2 : HasDerivAt φ' a 0) (hmin : IsLocalMin φ 0) : 0 ≤ a := by
  by_contra hneg
  push Not at hneg
  have hd : deriv φ = φ' := funext fun r => (h1 r).deriv
  have h0 : deriv φ 0 = 0 := hmin.deriv_eq_zero
  have hmax : IsLocalMax φ 0 :=
    isLocalMax_of_deriv_deriv_neg (by rw [hd, h2.deriv]; exact hneg) h0 (h1 0).continuousAt
  have hc : φ =ᶠ[nhds 0] fun _ => φ 0 := by
    filter_upwards [hmin, hmax] with r h3 h4 using le_antisymm h4 h3
  have h5 : φ' =ᶠ[nhds 0] fun _ => 0 := by
    have := hc.deriv
    rw [hd] at this
    filter_upwards [this] with r hr
    rw [hr]; simp
  have h6 := h5.deriv_eq
  rw [h2.deriv] at h6
  simp at h6
  linarith

variable {n : ℕ}


/-- first derivative of `‖f‖²` -/
lemma hasFDerivAt_normSq {f : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    (hf : Differentiable ℂ f) (z w : EuclideanSpace ℂ (Fin n)) :
    fderiv ℝ (fun z => ‖f z‖ ^ 2) z w = 2 * (inner ℂ (f z) (fderiv ℂ f z w)).re := by
  have h : HasFDerivAt f ((fderiv ℂ f z).restrictScalars ℝ) z :=
    (hf z).hasFDerivAt.restrictScalars ℝ
  have h2 := h.inner ℂ h
  have h3 := (Complex.reCLM.hasFDerivAt (x := inner ℂ (f z) (f z))).comp z h2
  have h4 : (fun z => ‖f z‖ ^ 2) = (⇑Complex.reCLM ∘ fun t => inner ℂ (f t) (f t)) := by
    funext t
    simp [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]
  rw [h4, h3.fderiv]
  have h5 := inner_conj_symm (𝕜 := ℂ) (f z) (fderiv ℂ f z w)
  have h6 : (inner ℂ (fderiv ℂ f z w) (f z)).re = (inner ℂ (f z) (fderiv ℂ f z w)).re := by
    rw [← h5, Complex.conj_re]
  simp [h6]
  ring

lemma differentiable_normSq {f : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    (hf : Differentiable ℂ f) : Differentiable ℝ (fun z => ‖f z‖ ^ 2) := 
  (hf.restrictScalars ℝ).norm_sq ℂ

/-- second derivative of `‖f‖²` along a line -/
lemma hasDerivAt_line {f : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    (hf : ContDiff ℂ 2 f) (θ v w : EuclideanSpace ℂ (Fin n)) :
    HasDerivAt (fun r : ℝ => 2 * (inner ℂ (f (θ + r • v)) (fderiv ℂ f (θ + r • v) w)).re)
      (2 * ((inner ℂ (f θ) (fderiv ℂ (fderiv ℂ f) θ v w)).re
        + (inner ℂ (fderiv ℂ f θ v) (fderiv ℂ f θ w)).re)) 0 := by
  have hl : HasDerivAt (fun r : ℝ => θ + r • v) v 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add θ
  have hd1 : HasFDerivAt f (fderiv ℂ f θ) θ :=
    (hf.differentiable (by norm_num) θ).hasFDerivAt
  have hd2 : HasFDerivAt (fderiv ℂ f) (fderiv ℂ (fderiv ℂ f) θ) θ :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) θ).hasFDerivAt
  have e0 : θ = θ + (0:ℝ) • v := by simp
  have h1 : HasDerivAt (fun r : ℝ => f (θ + r • v)) (fderiv ℂ f θ v) 0 := by
    have := (hd1.restrictScalars ℝ).comp_hasDerivAt_of_eq (0:ℝ) hl e0
    exact this
  have h2 : HasDerivAt (fun r : ℝ => fderiv ℂ f (θ + r • v)) (fderiv ℂ (fderiv ℂ f) θ v) 0 := by
    have := (hd2.restrictScalars ℝ).comp_hasDerivAt_of_eq (0:ℝ) hl e0
    exact this
  have h3 : HasDerivAt (fun r : ℝ => fderiv ℂ f (θ + r • v) w)
      (fderiv ℂ (fderiv ℂ f) θ v w) 0 := by
    have := (((ContinuousLinearMap.apply ℂ (EuclideanSpace ℂ (Fin n)) w).restrictScalars ℝ).hasFDerivAt
      (x := fderiv ℂ f (θ + (0:ℝ) • v))).comp_hasDerivAt (0:ℝ) h2
    exact this
  have h4 := h1.inner ℂ h3
  have h5 := (Complex.reCLM.hasFDerivAt (x := inner ℂ (f (θ + (0:ℝ) • v))
    (fderiv ℂ f (θ + (0:ℝ) • v) w))).comp_hasDerivAt (0:ℝ) h4
  have h6 := h5.const_mul 2
  simpa using h6

lemma crit_inner {f : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    (hf : Differentiable ℂ f) {θ : EuclideanSpace ℂ (Fin n)}
    (hc : fderiv ℝ (fun z => ‖f z‖ ^ 2) θ = 0) (w : EuclideanSpace ℂ (Fin n)) :
    inner ℂ (f θ) (fderiv ℂ f θ w) = 0 := by
  have h1 := hasFDerivAt_normSq hf θ w
  have h2 := hasFDerivAt_normSq hf θ (Complex.I • w)
  rw [hc] at h1 h2
  simp at h1 h2
  exact Complex.ext h1 h2

/-- At a local minimum of `‖f‖²` with `f θ ≠ 0` the second derivative is degenerate. -/
lemma exists_kernel {f : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    (hf : ContDiff ℂ 2 f) {θ : EuclideanSpace ℂ (Fin n)} (h0 : f θ ≠ 0)
    (hmin : IsLocalMin (fun z => ‖f z‖ ^ 2) θ) :
    ∃ v ≠ 0, fderiv ℂ f θ v = 0 ∧ ∀ w, inner ℂ (f θ) (fderiv ℂ (fderiv ℂ f) θ v w) = 0 := by
  have hfd : Differentiable ℂ f := hf.differentiable (by norm_num)
  have hcr := crit_inner hfd hmin.fderiv_eq_zero
  have hns : ¬ Function.Injective (fderiv ℂ f θ : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)) := by
    intro hi
    obtain ⟨w, hw⟩ := (LinearMap.injective_iff_surjective.1 hi) (f θ)
    have := hcr w
    rw [show fderiv ℂ f θ w = f θ from hw] at this
    exact h0 (inner_self_eq_zero.1 this)
  obtain ⟨v, hv, hv0⟩ : ∃ v, fderiv ℂ f θ v = 0 ∧ v ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hns ((injective_iff_map_eq_zero _).2 hcon)
  -- the second derivative is nonnegative
  have hQ : ∀ x, 0 ≤ (inner ℂ (f θ) (fderiv ℂ (fderiv ℂ f) θ x x)).re
        + (inner ℂ (fderiv ℂ f θ x) (fderiv ℂ f θ x)).re := by
    intro x
    have h := second_nonneg (fun r : ℝ => ‖f (θ + r • x)‖ ^ 2) _ _ (fun r => ?_)
      (hasDerivAt_line hf θ x x) ?_
    · linarith
    · have hl : HasDerivAt (fun r : ℝ => θ + r • x) x r := by
        simpa using ((hasDerivAt_id r).smul_const x).const_add θ
      have := ((differentiable_normSq hfd) (θ + r • x)).hasFDerivAt.comp_hasDerivAt r hl
      rw [hasFDerivAt_normSq hfd] at this
      exact this
    · have hct : ContinuousAt (fun r : ℝ => θ + r • x) 0 := by fun_prop
      have h7 : Filter.Tendsto (fun r : ℝ => θ + r • x) (nhds 0) (nhds θ) := by
        simpa [ContinuousAt] using hct
      have := h7.eventually hmin
      simpa [IsLocalMin, IsMinFilter] using this
  have hsym : ∀ a b, fderiv ℂ (fderiv ℂ f) θ a b = fderiv ℂ (fderiv ℂ f) θ b a := by
    intro a b
    exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq a b
  have key : ∀ l : ℂ, ∀ w, 0 ≤ (l ^ 2 * inner ℂ (f θ) (fderiv ℂ (fderiv ℂ f) θ v v)
      + 2 * l * inner ℂ (f θ) (fderiv ℂ (fderiv ℂ f) θ v w)).re
      + ((inner ℂ (f θ) (fderiv ℂ (fderiv ℂ f) θ w w)).re
        + (inner ℂ (fderiv ℂ f θ w) (fderiv ℂ f θ w)).re) := by
    intro l w
    have h := hQ (l • v + w)
    have e : inner ℂ (f θ) (fderiv ℂ (fderiv ℂ f) θ (l • v + w) (l • v + w))
        = l ^ 2 * inner ℂ (f θ) (fderiv ℂ (fderiv ℂ f) θ v v)
      + 2 * l * inner ℂ (f θ) (fderiv ℂ (fderiv ℂ f) θ v w)
      + inner ℂ (f θ) (fderiv ℂ (fderiv ℂ f) θ w w) := by
      simp only [map_add, map_smul, add_apply, smul_apply,
        inner_add_right, inner_smul_right, hsym w v]
      ring
    rw [e] at h
    simp only [map_add, map_smul, hv, smul_zero, zero_add] at h
    rw [Complex.add_re] at h
    linarith
  have hvv : inner ℂ (f θ) (fderiv ℂ (fderiv ℂ f) θ v v) = 0 := by
    set c := inner ℂ (f θ) (fderiv ℂ (fderiv ℂ f) θ v v) with hcdef
    have a1 := key 1 0
    have a2 := key Complex.I 0
    have a3 := key (1 + Complex.I) 0
    have a4 := key (1 - Complex.I) 0
    simp [pow_two] at a1 a2 a3 a4
    apply Complex.ext <;> simp <;> linarith
  refine ⟨v, hv0, hv, fun w => ?_⟩
  set b := inner ℂ (f θ) (fderiv ℂ (fderiv ℂ f) θ v w) with hb
  set K := ((inner ℂ (f θ) (fderiv ℂ (fderiv ℂ f) θ w w)).re
        + (inner ℂ (fderiv ℂ f θ w) (fderiv ℂ f θ w)).re) with hK
  have h1 : ∀ T : ℝ, 0 ≤ -2 * T * (b.re ^ 2 + b.im ^ 2) + K := by
    intro T
    have := key (-(T:ℂ) * conj b) w
    rw [hvv, ← hb, ← hK] at this
    simp at this
    nlinarith
  by_contra hne
  have hpos : 0 < b.re ^ 2 + b.im ^ 2 := by
    have := Complex.normSq_pos.2 hne
    rw [Complex.normSq_apply] at this
    nlinarith
  have := h1 ((K + 1) / (2 * (b.re ^ 2 + b.im ^ 2)))
  have e : -2 * ((K + 1) / (2 * (b.re ^ 2 + b.im ^ 2))) * (b.re ^ 2 + b.im ^ 2) = -(K+1) := by
    field_simp
  rw [e] at this
  linarith

/-- second real derivative of `‖f‖²` -/
lemma second_fderiv {f : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    (hf : ContDiff ℂ 2 f) (θ v w : EuclideanSpace ℂ (Fin n)) :
    fderiv ℝ (fderiv ℝ (fun z => ‖f z‖ ^ 2)) θ v w =
      2 * ((inner ℂ (f θ) (fderiv ℂ (fderiv ℂ f) θ v w)).re
        + (inner ℂ (fderiv ℂ f θ v) (fderiv ℂ f θ w)).re) := by
  have hfd : Differentiable ℂ f := hf.differentiable (by norm_num)
  have hg : ContDiff ℝ 2 (fun z => ‖f z‖ ^ 2) := (hf.restrict_scalars ℝ).norm_sq ℂ
  have hd2 : HasFDerivAt (fderiv ℝ (fun z => ‖f z‖ ^ 2))
      (fderiv ℝ (fderiv ℝ (fun z => ‖f z‖ ^ 2)) θ) θ :=
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) θ).hasFDerivAt
  have hl : HasDerivAt (fun r : ℝ => θ + r • v) v 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add θ
  have h2 := hd2.comp_hasDerivAt_of_eq (0:ℝ) hl (by simp)
  have h3 := ((ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt
      (x := fderiv ℝ (fun z => ‖f z‖ ^ 2) (θ + (0:ℝ) • v))).comp_hasDerivAt (0:ℝ) h2
  have h4 := hasDerivAt_line hf θ v w
  have h5 : (fun r : ℝ => 2 * (inner ℂ (f (θ + r • v)) (fderiv ℂ f (θ + r • v) w)).re)
      = (⇑(ContinuousLinearMap.apply ℝ ℝ w) ∘ (fderiv ℝ fun z => ‖f z‖ ^ 2) ∘ fun r => θ + r • v) := by
    funext r
    simp only [Function.comp_apply, ContinuousLinearMap.apply_apply]
    rw [hasFDerivAt_normSq hfd]
  rw [h5] at h4
  exact h3.unique h4

variable {d : ℕ}

lemma contDiff_sys : ContDiff ℂ 2 (fun p : Coeff n d × EuclideanSpace ℂ (Fin n) => sys p.1 p.2) := by
  unfold sys
  rw [contDiff_piLp]
  intro i
  simp only
  refine ContDiff.sum fun m _ => ContDiff.mul (by fun_prop) (contDiff_prod fun j _ => ?_)
  fun_prop

lemma contDiff_sys_left (c : Coeff n d) : ContDiff ℂ 2 (sys c) :=
  contDiff_sys.comp (contDiff_const.prodMk contDiff_id)

lemma part_one (c : Coeff n d) (hM : IsMorse (normSqSys c)) (θ : EuclideanSpace ℂ (Fin n))
    (h0 : sys c θ ≠ 0) : ¬ IsLocalMin (normSqSys c) θ := by
  intro hmin
  have hf := contDiff_sys_left c
  obtain ⟨v, hv0, hv, hvw⟩ := exists_kernel hf h0 hmin
  refine hv0 (hM θ hmin.fderiv_eq_zero v fun w => ?_)
  have := second_fderiv hf θ v w
  change fderiv ℝ (fderiv ℝ (normSqSys c)) θ v w = _ at this
  rw [hvw w, hv] at this
  simpa using this

/-- the exponent of the constant monomial -/
def e0 (n d : ℕ) : Mon n d := ⟨fun _ => 0, by simp⟩

/-- the exponent of the `k`-th variable -/
def ek (hd : 1 ≤ d) (k : Fin n) : Mon n d :=
  ⟨fun j => if j = k then ⟨1, by omega⟩ else 0, by
    have : ∀ j : Fin n, (((if j = k then ⟨1, by omega⟩ else 0 : Fin (d+1))) : ℕ) = if j = k then 1 else 0 := by
      intro j; split_ifs <;> simp
    simp only [this]; simpa using hd⟩

lemma ek_val (hd : 1 ≤ d) (k j : Fin n) : ((ek hd k).1 j : ℕ) = if j = k then 1 else 0 := by
  unfold ek; dsimp only; split_ifs <;> simp

lemma ek_ne (hd : 1 ≤ d) (k : Fin n) : ek hd k ≠ e0 n d := by
  intro h
  have h1 := ek_val hd k k
  rw [h] at h1
  simp [e0] at h1

lemma ek_inj (hd : 1 ≤ d) {k l : Fin n} : ek hd k = ek hd l ↔ k = l := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  have h1 := ek_val hd k k
  rw [h, ek_val] at h1
  by_contra hne
  simp [hne] at h1

/-- the system whose `i`-th polynomial is `p.1 + ∑ p.2 k * z k`, the others zero -/
noncomputable def corr (hd : 1 ≤ d) (i : Fin n) : ℂ × (Fin n → ℂ) →ₗ[ℂ] Coeff n d where
  toFun p := fun j m => if j = i then (if m = e0 n d then p.1 else 0) +
    ∑ k, (if m = ek hd k then p.2 k else 0) else 0
  map_add' p q := by
    funext j m
    simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add]
    split_ifs <;> simp [ite_add_zero, Finset.sum_add_distrib] <;> ring
  map_smul' t p := by
    funext j m
    simp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp [mul_add, Finset.mul_sum]

lemma corr_e0 (hd : 1 ≤ d) (i : Fin n) (p : ℂ × (Fin n → ℂ)) : corr hd i p i (e0 n d) = p.1 := by
  simp [corr, (ek_ne hd _).symm]

lemma corr_ek (hd : 1 ≤ d) (i k : Fin n) (p : ℂ × (Fin n → ℂ)) :
    corr hd i p i (ek hd k) = p.2 k := by
  simp [corr, ek_ne hd, ek_inj hd]

lemma sys_add (c c' : Coeff n d) (z : EuclideanSpace ℂ (Fin n)) :
    sys (c + c') z = sys c z + sys c' z := by
  ext i
  simp [sys, add_mul, Finset.sum_add_distrib]

lemma sys_corr (hd : 1 ≤ d) (i : Fin n) (p : ℂ × (Fin n → ℂ)) (z : EuclideanSpace ℂ (Fin n)) :
    sys (corr hd i p) z = EuclideanSpace.single i (p.1 + ∑ k, p.2 k * z k) := by
  ext j
  by_cases hj : j = i
  · subst hj
    have h1 : ∀ k : Fin n, ∏ j, z j ^ ((ek hd k).1 j : ℕ) = z k := by
      intro k
      simp [ek_val]
    simp only [sys, corr, LinearMap.coe_mk, AddHom.coe_mk, if_true, add_mul, Finset.sum_add_distrib,
      Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    simp [h1]
    simp [e0]
  · simp [sys, corr, hj]

/-- remove the affine part of the `i`-th polynomial -/
noncomputable def base (hd : 1 ≤ d) (i : Fin n) (c : Coeff n d) : Coeff n d :=
  c - corr hd i (c i (e0 n d), fun k => c i (ek hd k))

lemma base_add_corr (hd : 1 ≤ d) (i : Fin n) (c : Coeff n d) (p : ℂ × (Fin n → ℂ)) :
    base hd i (c + corr hd i p) = base hd i c := by
  unfold base
  have : ((c + corr hd i p) i (e0 n d), fun k => (c + corr hd i p) i (ek hd k)) =
      (c i (e0 n d), fun k => c i (ek hd k)) + p := by
    ext <;> simp [corr_e0, corr_ek]
  rw [this, map_add]
  abel

lemma base_add (hd : 1 ≤ d) (i : Fin n) (c : Coeff n d) :
    base hd i c + corr hd i (c i (e0 n d), fun k => c i (ek hd k)) = c := by
  simp [base]

lemma base_e0 (hd : 1 ≤ d) (i : Fin n) (c : Coeff n d) : base hd i c i (e0 n d) = 0 := by
  simp [base, corr_e0]

lemma base_ek (hd : 1 ≤ d) (i k : Fin n) (c : Coeff n d) : base hd i c i (ek hd k) = 0 := by
  simp [base, corr_ek]

lemma differentiable_base (hd : 1 ≤ d) (i : Fin n) : Differentiable ℂ (base (n := n) hd i) := by
  unfold base
  exact differentiable_id.sub
    ((LinearMap.toContinuousLinearMap (corr hd i)).differentiable.comp (by fun_prop))

/-- the point read off from the linear coefficients of the `i`-th polynomial -/
noncomputable def th (hd : 1 ≤ d) (i : Fin n) (x : Coeff n d) : EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 (fun k => x i (ek hd k))

noncomputable def uu (hd : 1 ≤ d) (i : Fin n) (x : Coeff n d) : EuclideanSpace ℂ (Fin n) :=
  sys (base hd i x) (th hd i x) +
    (x i (e0 n d) - sys (base hd i x) (th hd i x) i) • EuclideanSpace.single i (1:ℂ)

noncomputable def aa (hd : 1 ≤ d) (i : Fin n) (x : Coeff n d) (k : Fin n) : ℂ :=
  -(inner ℂ (uu hd i x) (fderiv ℂ (sys (base hd i x)) (th hd i x) (EuclideanSpace.single k 1)))
    * (conj (x i (e0 n d)))⁻¹

noncomputable def bb (hd : 1 ≤ d) (i : Fin n) (x : Coeff n d) : ℂ :=
  x i (e0 n d) - sys (base hd i x) (th hd i x) i - ∑ k, aa hd i x k * th hd i x k

/-- parametrization of the systems with a critical point where the `i`-th polynomial is nonzero -/
noncomputable def Phi (hd : 1 ≤ d) (i : Fin n) (x : Coeff n d) : Coeff n d :=
  base hd i x + corr hd i (bb hd i x, aa hd i x)

lemma differentiable_th (hd : 1 ≤ d) (i : Fin n) : Differentiable ℂ (th (n := n) hd i) := by
  unfold th
  rw [differentiable_piLp]
  intro k
  simp only
  fun_prop

lemma differentiableAt_Phi (hd : 1 ≤ d) (i : Fin n) (x : Coeff n d) (hx : x i (e0 n d) ≠ 0) :
    DifferentiableAt ℝ (Phi hd i) x := by
  have hb := (differentiable_base (n := n) hd i).restrictScalars ℝ
  have ht := (differentiable_th (n := n) hd i).restrictScalars ℝ
  have hF : Differentiable ℝ (fun x : Coeff n d => sys (base hd i x) (th hd i x)) := by
    have h1 := ((contDiff_sys (n := n) (d := d)).differentiable (by norm_num)).comp
      ((differentiable_base (n := n) hd i).prodMk (differentiable_th (n := n) hd i))
    exact h1.restrictScalars ℝ
  have hFi : Differentiable ℝ (fun x : Coeff n d => sys (base hd i x) (th hd i x) i) :=
    fun y => (differentiableAt_piLp 2).1 (hF y) i
  have hti : ∀ k, Differentiable ℝ (fun x : Coeff n d => th hd i x k) :=
    fun k y => (differentiableAt_piLp 2).1 (ht y) k
  have he : Differentiable ℝ (fun x : Coeff n d => x i (e0 n d)) := by fun_prop
  have hD : ∀ w, Differentiable ℝ (fun x : Coeff n d =>
      fderiv ℂ (sys (base hd i x)) (th hd i x) w) := by
    intro w
    have h1 : ContDiff ℂ 1 (fun p : Coeff n d × EuclideanSpace ℂ (Fin n) =>
        fderiv ℂ (sys p.1) p.2) := by
      refine ContDiff.fderiv (m := 2) ?_ contDiff_snd (by norm_num)
      exact contDiff_sys.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
    have h2 := (h1.differentiable (by norm_num)).comp
      ((differentiable_base (n := n) hd i).prodMk (differentiable_th (n := n) hd i))
    have h3 : Differentiable ℂ (fun x : Coeff n d =>
      fderiv ℂ (sys (base hd i x)) (th hd i x) w) := 
      ((ContinuousLinearMap.apply ℂ (EuclideanSpace ℂ (Fin n)) w).differentiable).comp h2
    exact h3.restrictScalars ℝ
  have hU : Differentiable ℝ (uu (n := n) hd i) := by
    unfold uu
    exact hF.add ((he.sub hFi).smul_const _)
  have hci : DifferentiableAt ℝ (fun x : Coeff n d => (conj (x i (e0 n d)))⁻¹) x := by
    refine DifferentiableAt.inv ?_ (by simpa using hx)
    exact (Complex.conjCLE.differentiable.comp he) x
  have ha : ∀ k, DifferentiableAt ℝ (fun x => aa (n := n) hd i x k) x := by
    intro k
    unfold aa
    exact ((hU x).inner ℂ (hD _ x)).neg.mul hci
  have hb' : DifferentiableAt ℝ (bb (n := n) hd i) x := by
    unfold bb
    exact ((he x).sub (hFi x)).sub (DifferentiableAt.fun_sum fun k _ => (ha k).mul (hti k x))
  have hc := ((LinearMap.toContinuousLinearMap (corr (n := n) hd i)).differentiable.restrictScalars ℝ)
  unfold Phi
  exact (hb x).add ((hc _).comp x (hb'.prodMk (differentiableAt_pi.2 ha)))

lemma core (hd : 1 ≤ d) (i : Fin n) (c : Coeff n d) (θ v : EuclideanSpace ℂ (Fin n))
    (hs : sys c θ i ≠ 0) (hcr : ∀ w, inner ℂ (sys c θ) (fderiv ℂ (sys c) θ w) = 0)
    (hv0 : v ≠ 0) (hv : fderiv ℂ (sys c) θ v = 0)
    (hvw : ∀ w, inner ℂ (sys c θ) (fderiv ℂ (fderiv ℂ (sys c)) θ v w) = 0) :
    ∃ x, Phi hd i x = c ∧ DifferentiableAt ℝ (Phi hd i) x ∧ (fderiv ℝ (Phi hd i) x).det = 0 := by
  set s := sys c θ i with hsdef
  set f := sys (base hd i c) with hf
  set b := c i (e0 n d) with hb
  set a : Fin n → ℂ := fun k => c i (ek hd k) with ha
  set E : EuclideanSpace ℂ (Fin n) := EuclideanSpace.single i (1:ℂ) with hE
  have hf2 : ContDiff ℂ 2 f := contDiff_sys_left _
  have hfd : Differentiable ℂ f := hf2.differentiable (by norm_num)
  let L : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
    ∑ k, (a k) • ((EuclideanSpace.proj k : EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ).smulRight E)
  have hL : ∀ w, L w = (∑ k, a k * w k) • E := by
    intro w
    simp [L, Finset.sum_smul, smul_smul]
  have hEi : E i = 1 := by simp [hE]
  have hc : ∀ z, sys c z = f z + (L z + b • E) := by
    intro z
    conv_lhs => rw [← base_add hd i c, sys_add, sys_corr]
    rw [hL, ← add_smul]
    congr 1
    ext j
    by_cases hj : j = i
    · subst hj; simp [hE, add_comm]; rfl
    · simp [hE, hj]
  have hcD : ∀ z, fderiv ℂ (sys c) z = fderiv ℂ f z + L := by
    intro z
    have h1 : HasFDerivAt (fun z => f z + (L z + b • E)) (fderiv ℂ f z + L) z :=
      (hfd z).hasFDerivAt.add (L.hasFDerivAt.add_const _)
    rw [show sys c = fun z => f z + (L z + b • E) from funext hc]
    exact h1.fderiv
  have hcD2 : fderiv ℂ (fderiv ℂ (sys c)) θ = fderiv ℂ (fderiv ℂ f) θ := by
    rw [show fderiv ℂ (sys c) = fun z => fderiv ℂ f z + L from funext hcD]
    exact fderiv_add_const L
  rw [hcD2] at hvw
  have hfv : fderiv ℂ f θ v = -(∑ k, a k * v k) • E := by
    rw [hcD] at hv
    have : fderiv ℂ f θ v + L v = 0 := hv
    rw [hL] at this
    rw [neg_smul]; exact eq_neg_of_add_eq_zero_left this
  have hs' : s = f θ i + (∑ k, a k * θ k) + b := by
    rw [hsdef, hc, hL]
    simp [hEi, add_assoc]
  have hU0 : f θ + (s - f θ i) • E = sys c θ := by
    rw [hc, hL, hs', ← add_smul]; congr 2; ring
  have hcs : conj s ≠ 0 := by simpa using hs
  -- the coefficients of the linear part are determined
  have hak : ∀ k, -(inner ℂ (f θ + (s - f θ i) • E) (fderiv ℂ f θ (EuclideanSpace.single k 1)))
      * (conj s)⁻¹ = a k := by
    intro k
    have h1 := hcr (EuclideanSpace.single k 1)
    rw [hcD] at h1
    have h2 : inner ℂ (sys c θ) (fderiv ℂ f θ (EuclideanSpace.single k 1)
        + L (EuclideanSpace.single k 1)) = 0 := h1
    have h3 : L (EuclideanSpace.single k 1) = a k • E := by
      rw [hL]; congr 1; simp
    have h4 : inner ℂ (sys c θ) E = conj s := by
      simp [hE, EuclideanSpace.inner_single_right, hsdef]
    rw [h3, inner_add_right, inner_smul_right, h4] at h2
    rw [hU0]
    field_simp
    linear_combination -h2
  set x : Coeff n d := base hd i c + corr hd i (s, fun k => θ k) with hx
  set ξ : Coeff n d := corr hd i (0, fun k => v k) with hξ
  have hbb : base hd i (base hd i c) = base hd i c := by
    conv_rhs => rw [← base_add hd i c, base_add_corr]
  have xt : ∀ t : ℝ, x + t • ξ = base hd i c + corr hd i (s, fun k => θ k + t * v k) := by
    intro t
    have : t • ξ = corr hd i ((t:ℂ) • ((0:ℂ), fun k => v k)) := by
      rw [map_smul]; ext; simp [hξ]
    rw [this, hx, add_assoc, ← map_add]
    congr 2
    ext <;> simp
  have xb : ∀ t : ℝ, base hd i (x + t • ξ) = base hd i c := by
    intro t; rw [xt, base_add_corr, hbb]
  have xe : ∀ t : ℝ, (x + t • ξ) i (e0 n d) = s := by
    intro t; rw [xt]; simp [base_e0, corr_e0]
  have xth : ∀ t : ℝ, th hd i (x + t • ξ) = θ + t • v := by
    intro t; rw [xt]; ext k; simp [th, base_ek, corr_ek]
  have x0 : x + (0:ℝ) • ξ = x := by simp
  have xb0 : base hd i x = base hd i c := by rw [← x0, xb]
  have xe0 : x i (e0 n d) = s := by rw [← x0, xe]
  have xth0 : th hd i x = θ := by rw [← x0, xth]; simp
  have ha0 : aa hd i x = a := by
    funext k
    unfold aa uu
    rw [xb0, xe0, xth0]
    exact hak k
  refine ⟨x, ?_, differentiableAt_Phi hd i x (by rw [xe0]; exact hs), ?_⟩
  · unfold Phi
    have : bb hd i x = b := by
      unfold bb
      rw [ha0, xb0, xe0, xth0, ← hf, hs']; ring
    rw [this, ha0, xb0]
    exact base_add hd i c
  -- the derivative along `ξ` vanishes
  have hξ0 : ξ ≠ 0 := by
    intro h
    apply hv0
    ext k
    have := congrFun (congrFun h i) (ek hd k)
    rw [hξ, corr_ek] at this
    simpa using this
  have hl : HasDerivAt (fun r : ℝ => θ + r • v) v 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add θ
  have e0' : θ = θ + (0:ℝ) • v := by simp
  have h1 : HasDerivAt (fun r : ℝ => f (θ + r • v)) (fderiv ℂ f θ v) 0 :=
    ((hfd θ).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt_of_eq (0:ℝ) hl e0'
  have h1i : HasDerivAt (fun r : ℝ => f (θ + r • v) i) (-(∑ k, a k * v k)) 0 := by
    have h := (((EuclideanSpace.proj i : EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ).restrictScalars ℝ).hasFDerivAt
      (x := f (θ + (0:ℝ) • v))).comp_hasDerivAt (0:ℝ) h1
    have e : (EuclideanSpace.proj i : EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ) (fderiv ℂ f θ v)
        = -(∑ k, a k * v k) := by
      rw [hfv]; simp [hEi]
    rw [← e]; exact h
  have hUd : HasDerivAt (fun r : ℝ => f (θ + r • v) + (s - f (θ + r • v) i) • E) 0 0 := by
    have h := h1.add ((h1i.const_sub s).smul_const E)
    have e : fderiv ℂ f θ v + (-(-(∑ k, a k * v k))) • E = 0 := by
      rw [hfv, ← add_smul]; simp
    rw [← e]; exact h
  have hd2 : HasFDerivAt (fderiv ℂ f) (fderiv ℂ (fderiv ℂ f) θ) θ :=
    ((hf2.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) θ).hasFDerivAt
  have h2 : HasDerivAt (fun r : ℝ => fderiv ℂ f (θ + r • v)) (fderiv ℂ (fderiv ℂ f) θ v) 0 :=
    (hd2.restrictScalars ℝ).comp_hasDerivAt_of_eq (0:ℝ) hl e0'
  have h3 : ∀ w, HasDerivAt (fun r : ℝ => fderiv ℂ f (θ + r • v) w)
      (fderiv ℂ (fderiv ℂ f) θ v w) 0 := by
    intro w
    have h := (((ContinuousLinearMap.apply ℂ (EuclideanSpace ℂ (Fin n)) w).restrictScalars ℝ).hasFDerivAt
      (x := fderiv ℂ f (θ + (0:ℝ) • v))).comp_hasDerivAt (0:ℝ) h2
    exact h
  have hada : ∀ k, HasDerivAt (fun r : ℝ => aa hd i (x + r • ξ) k) 0 0 := by
    intro k
    have h := ((hUd.inner ℂ (h3 (EuclideanSpace.single k 1))).neg).mul_const (conj s)⁻¹
    have e : -(inner ℂ (f (θ + (0:ℝ) • v) + (s - f (θ + (0:ℝ) • v) i) • E)
        (fderiv ℂ (fderiv ℂ f) θ v (EuclideanSpace.single k 1)) +
        inner ℂ (0 : EuclideanSpace ℂ (Fin n)) (fderiv ℂ f (θ + (0:ℝ) • v) (EuclideanSpace.single k 1)))
        * (conj s)⁻¹ = 0 := by
      rw [← e0', hU0, hvw]; simp
    rw [e] at h
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => ?_)
    simp only [aa, uu, xb, xe, xth]
    rfl
  have hthk : ∀ k, HasDerivAt (fun r : ℝ => (θ + r • v) k) (v k) 0 := by
    intro k
    have h := (((EuclideanSpace.proj k : EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ).restrictScalars ℝ).hasFDerivAt
      (x := (θ + (0:ℝ) • v))).comp_hasDerivAt (0:ℝ) hl
    exact h
  have hbd : HasDerivAt (fun r : ℝ => bb hd i (x + r • ξ)) 0 0 := by
    have h := (h1i.const_sub s).sub (HasDerivAt.fun_sum (u := Finset.univ)
      fun k _ => (hada k).mul (hthk k))
    have e : (-(-(∑ k, a k * v k)) - ∑ k, (0 * (θ + (0:ℝ) • v) k + aa hd i (x + (0:ℝ) • ξ) k * v k))
        = 0 := by
      rw [x0, ha0]; simp
    rw [e] at h
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => ?_)
    simp only [bb, xb, xe, xth]
    rfl
  have hPd : HasDerivAt (fun r : ℝ => Phi hd i (x + r • ξ)) 0 0 := by
    have h := (((LinearMap.toContinuousLinearMap (corr (n := n) hd i)).restrictScalars ℝ).hasFDerivAt
      (x := (bb hd i (x + (0:ℝ) • ξ), aa hd i (x + (0:ℝ) • ξ)))).comp_hasDerivAt (0:ℝ)
      (hbd.prodMk (hasDerivAt_pi.2 hada))
    have h' := h.const_add (base hd i c)
    have e : ((LinearMap.toContinuousLinearMap (corr (n := n) hd i)).restrictScalars ℝ)
      ((0:ℂ), fun _ : Fin n => (0:ℂ)) = 0 := map_zero _
    rw [e] at h'
    refine h'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => ?_)
    simp only [Phi, xb]
    rfl
  have hlx : HasDerivAt (fun r : ℝ => x + r • ξ) ξ 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const ξ).const_add x
  have hdiff := differentiableAt_Phi hd i x (by rw [xe0]; exact hs)
  have hz : fderiv ℝ (Phi hd i) x ξ = 0 :=
    (hdiff.hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) hlx x0.symm).unique hPd
  by_contra hdet
  have hinj : Function.Injective (fderiv ℝ (Phi hd i) x : Coeff n d →ₗ[ℝ] Coeff n d) := by
    have hu : IsUnit (LinearMap.det (fderiv ℝ (Phi hd i) x : Coeff n d →ₗ[ℝ] Coeff n d)) :=
      isUnit_iff_ne_zero.2 hdet
    exact ((Module.End.isUnit_iff _).1 (LinearMap.isUnit_iff_isUnit_det _ |>.2 hu)).injective
  exact hξ0 (hinj (by simpa using hz))

lemma part_two (hd : 1 ≤ d) : ∀ᵐ c : Coeff n d ∂MeasureTheory.volume,
    ∀ θ, sys c θ ≠ 0 → fderiv ℝ (normSqSys c) θ = 0 → ¬ IsLocalMin (normSqSys c) θ := by
  let T : Fin n → Set (Coeff n d) := fun i =>
    {x | DifferentiableAt ℝ (Phi hd i) x ∧ (fderiv ℝ (Phi hd i) x).det = 0}
  have hvol : (MeasureTheory.volume : MeasureTheory.Measure (Coeff n d)).IsAddHaarMeasure := by
    have h : ∀ _i : Fin n,
        (MeasureTheory.volume : MeasureTheory.Measure (Mon n d → ℂ)).IsAddHaarMeasure :=
      fun _ => inferInstance
    exact MeasureTheory.Measure.pi.isAddHaarMeasure
      (fun _ : Fin n => (MeasureTheory.volume : MeasureTheory.Measure (Mon n d → ℂ)))
  have hT : ∀ i, MeasureTheory.volume (Phi hd i '' T i) = 0 := fun i =>
    MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero MeasureTheory.volume
      (f' := fun x => fderiv ℝ (Phi hd i) x)
      (fun x hx => hx.1.hasFDerivAt.hasFDerivWithinAt) (fun x hx => hx.2)
  have hU : MeasureTheory.volume (⋃ i, Phi hd i '' T i) = 0 :=
    MeasureTheory.measure_iUnion_null hT
  refine MeasureTheory.measure_mono_null ?_ hU
  intro c hc
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hc
  push Not at hc
  obtain ⟨θ, h0, hcrit, hmin⟩ := hc
  have hf := contDiff_sys_left c
  obtain ⟨v, hv0, hv, hvw⟩ := exists_kernel hf h0 hmin
  obtain ⟨i, hi⟩ : ∃ i, sys c θ i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact h0 (by ext i; simpa using hcon i)
  obtain ⟨x, hx1, hx2, hx3⟩ := core hd i c θ v hi
    (crit_inner (hf.differentiable (by norm_num)) hcrit) hv0 hv hvw
  exact Set.mem_iUnion.2 ⟨i, x, ⟨hx2, hx3⟩, hx1⟩

end OMA.P_mo_431986_c2

theorem OMA.solution : type_of% @OMA.S_mo_431986_c2.main := by
  intro n d hd
  exact ⟨fun c hM θ h0 _ => OMA.P_mo_431986_c2.part_one c hM θ h0,
    OMA.P_mo_431986_c2.part_two hd⟩
