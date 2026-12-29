import OMAStatements.S_mo_415738

namespace OMA.P415738

open OMA.S_mo_415738 Circle
open scoped Real ContDiff

open Polynomial in
/-- Laurent polynomials of modulus one on the circle are monomials. -/
lemma pol_monomial (γ : C(Circle, Circle)) (h : IsPol γ) :
    ∃ (c : Circle) (n : ℤ), ∀ z, γ z = c * z ^ n := by
  obtain ⟨s, a, hs⟩ := h
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ k ∈ s, k.natAbs ≤ N := ⟨s.sup Int.natAbs, fun _ => Finset.le_sup⟩
  have key (b : ℤ → ℂ) (g : ℤ → ℤ) (hg : ∀ k ∈ s, (g k).natAbs ≤ N) (z : Circle) :
      (∑ k ∈ s, C (b k) * X ^ (N + g k).toNat).eval (z : ℂ) = z ^ N * ∑ k ∈ s, b k * (z : ℂ) ^ g k := by
    rw [eval_finsetSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have := hg k hk
    rw [eval_C_mul, eval_X_pow, ← zpow_natCast, Int.toNat_of_nonneg (by omega),
      zpow_add₀ z.coe_ne_zero, zpow_natCast, mul_left_comm]
  let P := ∑ k ∈ s, C (a k) * X ^ (N + k).toNat
  let Q := ∑ k ∈ s, C (star (a k)) * X ^ (N + -k).toNat
  have hP (z : Circle) : P.eval (z : ℂ) = z ^ N * γ z := by
    rw [hs]
    exact key a _ hN z
  have hQ (z : Circle) : Q.eval (z : ℂ) = z ^ N * star (γ z : ℂ) := by
    refine (key _ (-·) (by simpa using hN) z).trans ?_
    simp [hs, ← coe_inv_eq_conj]
  have hPQ : P * Q = X ^ (2 * N) := by
    refine eq_of_infinite_eval_eq _ _ <| ((isPreconnected_range (show Continuous fun z : Circle => (z : ℂ) from continuous_subtype_val)).infinite_of_nontrivial
      ⟨1, ⟨1, rfl⟩, -1, ⟨exp π, by simp⟩, by norm_num⟩).mono ?_
    rintro _ ⟨z, rfl⟩
    show eval _ _ = eval _ _
    rw [eval_mul, hP, hQ, eval_X_pow, mul_mul_mul_comm, ← pow_add, two_mul]
    simp [Complex.mul_conj]
  obtain ⟨i, -, u, hu⟩ := (dvd_prime_pow prime_X _).1 ⟨Q, hPQ.symm⟩
  obtain ⟨w, -, hw⟩ := isUnit_iff.1 u.isUnit
  have h3 (z : Circle) : (z : ℂ) ^ N * γ z * w = z ^ i := by
    simpa [← hw, hP] using congrArg (eval (z : ℂ)) hu
  have h4 : (γ 1 : ℂ) * w = 1 := by simpa using h3 1
  refine ⟨γ 1, i - N, fun z => Subtype.ext ?_⟩
  show (γ z : ℂ) = γ 1 * (z : ℂ) ^ ((i : ℤ) - N)
  rw [zpow_sub₀ z.coe_ne_zero, zpow_natCast, zpow_natCast, ← h3, mul_assoc,
    mul_div_cancel_left₀ _ (pow_ne_zero N z.coe_ne_zero), mul_left_comm, h4, mul_one]

lemma monomial_pol (γ : C(Circle, Circle)) (c : Circle) (n : ℤ) (h : ∀ z, γ z = c * z ^ n) :
    IsPol γ := ⟨{n}, fun _ => c, fun z => by simp [h]⟩

/-- A jointly continuous logarithm `D` turning every loop into a monomial. -/
lemma exists_log : ∃ D : C(C(Circle, Circle) × Circle, ℝ), ∀ γ, D (γ, 1) = 0 ∧
    (∃ n : ℤ, ∀ z, γ z * exp (D (γ, z)) = γ 1 * z ^ n) ∧
    ∀ (c : Circle) (n : ℤ), (∀ z, γ z = c * z ^ n) → ∀ z, D (γ, z) = 0 := by
  let H : C(unitInterval × C(Circle, Circle) × ℝ, Circle) :=
    ⟨fun p => p.2.1 (exp (p.1 * p.2.2)) / p.2.1 1, by fun_prop⟩
  have H0 : ∀ a, H (0, a) = exp ((0 : C(C(Circle, Circle) × ℝ, ℝ)) a) := by simp [H]
  let L := isCoveringMap_exp.liftHomotopy H 0 H0
  have hL s γ t : exp (L (s, γ, t)) = γ (exp (s * t)) / γ 1 :=
    congrFun (isCoveringMap_exp.liftHomotopy_lifts H 0 H0) (s, γ, t)
  have hΦ γ t : exp (L (1, γ, t)) = γ (exp t) / γ 1 := by simpa using hL 1 γ t
  have hΦ0 γ : L (1, γ, 0) = 0 :=
    (isCoveringMap_exp.const_of_comp (g := fun s => L (s, γ, 0)) (by fun_prop) (by simp [hL]) 1 0).trans
      (isCoveringMap_exp.liftHomotopy_zero H 0 H0 _)
  let E : C(C(Circle, Circle) × ℝ, ℝ) :=
    ⟨fun p => p.2 / (2 * π) * L (1, p.1, 2 * π) - L (1, p.1, p.2), by fun_prop⟩
  have hper γ : Function.Periodic (fun t => E (γ, t)) (2 * π) := fun t => by
    have := congrFun (isCoveringMap_exp.eq_of_comp_eq (g₁ := fun t => L (1, γ, t + 2 * π))
      (g₂ := fun t => L (1, γ, t) + L (1, γ, 2 * π)) (by fun_prop) (by fun_prop)
      (by ext1 t; simp [hΦ, exp_add]) 0 (by simp [hΦ0])) t
    simp [E, this]
    field_simp
    ring
  let D : C(Circle, Circle) × Circle → ℝ := fun p => E (p.1, Complex.arg p.2)
  have hE γ t : D (γ, exp t) = E (γ, t) := by
    obtain ⟨m, hm⟩ := exp_eq_exp.1 (exp_arg (exp t))
    simp only [D, hm]
    exact (hper γ).int_mul m t
  have hq : IsOpenQuotientMap (Prod.map (id : C(Circle, Circle) → _) exp) :=
    .prodMap .id ⟨exp_surjective, exp.continuous, isCoveringMap_exp.isOpenMap⟩
  have hD : Continuous D := hq.continuous_comp_iff.1 <| E.continuous.congr fun p => (hE p.1 p.2).symm
  refine ⟨⟨D, hD⟩, fun γ => ⟨?_, ?_, fun c n h z => ?_⟩⟩
  · show D (γ, 1) = 0
    rw [← exp_zero, hE]
    simp [E, hΦ0]
  · obtain ⟨n, hn⟩ := exp_eq_one.1 (show exp (L (1, γ, 2 * π)) = 1 by simp [hΦ])
    refine ⟨n, fun z => ?_⟩
    obtain ⟨t, rfl⟩ := exp_surjective z
    have : t / (2 * π) * (n * (2 * π)) = n * t := by field_simp
    show γ _ * exp (D (γ, exp t)) = _
    simp only [hE, E, ContinuousMap.coe_mk, hn, this, exp_sub, exp_intCast_mul, hΦ]
    rw [div_div_eq_mul_div, mul_div_cancel, mul_comm]
  · have : (fun t => L (1, γ, t)) = fun t : ℝ => n * t :=
      isCoveringMap_exp.eq_of_comp_eq (by fun_prop) (by fun_prop)
        (by ext1 t; simp [hΦ, h]) 0 (by simp [hΦ0])
    obtain ⟨t, rfl⟩ := exp_surjective z
    show D (γ, exp t) = 0
    rw [hE]
    simp [E, congrFun this]
    field_simp
    ring

/-- A continuous real function with smooth exponential is smooth. -/
lemma smooth_log {F : ℝ → ℝ} (hF : Continuous F) (h : ContDiff ℝ ∞ fun t => (exp (F t) : ℂ)) :
    ContDiff ℝ ∞ F := by
  refine contDiff_iff_contDiffAt.2 fun t0 => ?_
  have h1 : ContDiffAt ℝ ∞ (fun t => (Complex.log (exp (F t - F t0))).im + F t0) t0 := by
    refine (Complex.imCLM.contDiff.contDiffAt.comp t0 <|
      ((Complex.contDiffAt_log (by simp)).restrict_scalars ℝ).comp t0 ?_).add contDiffAt_const
    simp only [exp_sub, coe_div]
    exact h.contDiffAt.div_const _
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [Metric.continuousAt_iff'.1 hF.continuousAt π Real.pi_pos] with t ht
  rw [Real.dist_eq, abs_lt] at ht
  rw [Complex.log_im, arg_exp ht.1 ht.2.le, sub_add_cancel]

lemma smooth_exp {F : ℝ → ℝ} (h : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ fun t => (exp (F t) : ℂ) :=
  ((Complex.ofRealCLM.contDiff.comp h).mul contDiff_const).cexp

/-- Loops in a product, with a condition on each factor. -/
noncomputable def prodHomeo {r : ℕ} {K : Type} [TopologicalSpace K] (P : Set C(Circle, Fin r → Circle))
    (A : Set C(Circle, K)) : prodLoops P A ≃ₜ P × A where
  toFun γ := (⟨_, γ.2.1⟩, ⟨_, γ.2.2⟩)
  invFun p := ⟨p.1.1.prodMk p.2.1, p.1.2, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := .subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ <|
    .prodMk (by fun_prop) (by fun_prop)) _

end OMA.P415738

open OMA.S_mo_415738 OMA.P415738 Circle ContDiff in
theorem OMA.solution : type_of% @OMA.S_mo_415738.main := by
  intro r
  obtain ⟨D, hD⟩ := exists_log
  let H : C(unitInterval × C(Circle, Fin r → Circle), C(Circle, Fin r → Circle)) :=
    ContinuousMap.curry ⟨fun q j => q.1.2 q.2 j * exp (q.1.1 * D (coord j q.1.2, q.2)),
      continuous_pi fun j => by
        have : Continuous (coord (r := r) j) := ContinuousMap.continuous_postcomp ⟨_, continuous_apply j⟩
        fun_prop⟩
  have hps : polLoops r ⊆ smoothLoops r := fun γ h j => by
    obtain ⟨c, n, h⟩ := pol_monomial _ (h j)
    show ContDiff ℝ ∞ fun t => (coord j γ (exp t) : ℂ)
    simp only [h, coe_mul, ← exp_intCast_mul]
    exact contDiff_const.mul (smooth_exp (contDiff_const.mul contDiff_id))
  have H0 γ : H (0, γ) = γ := by
    ext z j : 2
    simp [H]
  have H1 γ : H (1, γ) ∈ polLoops r := fun j => by
    obtain ⟨n, h⟩ := (hD (coord j γ)).2.1
    exact monomial_pol _ (coord j γ 1) n fun z => by simpa [coord, H] using h z
  have Hfix t γ (h : γ ∈ polLoops r) : H (t, γ) = γ := by
    ext z j : 2
    obtain ⟨c, n, h⟩ := pol_monomial _ (h j)
    simp [H, (hD _).2.2 c n h]
  have Hs t γ (h : γ ∈ smoothLoops r) : H (t, γ) ∈ smoothLoops r := fun j => by
    obtain ⟨n, hn⟩ := (hD (coord j γ)).2.1
    have hg : ContDiff ℝ ∞ fun u => (coord j γ (exp u) : ℂ) := h j
    have h1 : ContDiff ℝ ∞ fun u => D (coord j γ, exp u) := by
      refine smooth_log (by fun_prop) ?_
      have h2 : (fun u => (exp (D (coord j γ, exp u)) : ℂ)) =
          fun u => coord j γ 1 * (exp (n * u) : ℂ) * (coord j γ (exp u) : ℂ)⁻¹ := by
        funext u
        rw [← div_eq_mul_inv, ← coe_mul, ← coe_div, exp_intCast_mul, ← hn, mul_div_cancel_left]
      rw [h2]
      exact (contDiff_const.mul (smooth_exp (contDiff_const.mul contDiff_id))).mul (hg.inv fun _ => coe_ne_zero _)
    show ContDiff ℝ ∞ fun u => ((coord j γ (exp u) * exp (t * D (coord j γ, exp u)) : Circle) : ℂ)
    simp only [coe_mul]
    exact hg.mul (smooth_exp (contDiff_const.mul h1))
  refine ⟨fun γ => ⟨fun h => ?_, fun ⟨c, n, h⟩ j => monomial_pol (coord j γ) (c j) (n j) fun z => h z j⟩,
    ⟨H, H0, H1, Hfix, Hs⟩, fun K _ A B ⟨e, he⟩ => ?_⟩
  · choose c n h using fun j => pol_monomial _ (h j)
    exact ⟨c, n, fun z j => h j z⟩
  · let T : ContinuousMap.HomotopyEquiv (polLoops r) (smoothLoops r) :=
      { toFun := .inclusion hps
        invFun := ⟨fun γ => ⟨H (1, γ.1), H1 _⟩, by fun_prop⟩
        left_inv := ⟨⟨⟨Prod.snd, continuous_snd⟩, fun γ => (Subtype.ext (Hfix 1 _ γ.2)).symm, fun _ => rfl⟩⟩
        right_inv := .symm ⟨⟨⟨fun p => ⟨H (p.1, p.2.1), Hs _ _ p.2.2⟩, by fun_prop⟩,
          fun _ => Subtype.ext (H0 _), fun _ => rfl⟩⟩ }
    exact ⟨((prodHomeo _ A).toHomotopyEquiv.trans (T.prodCongr e)).trans (prodHomeo _ B).symm.toHomotopyEquiv,
      fun _ => ContinuousMap.ext fun z => Prod.ext rfl (DFunLike.congr_fun (he _) z)⟩
