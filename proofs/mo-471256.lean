import OMAStatements.S_mo_471256
import Mathlib

namespace OMA_Helpers
open MvPolynomial MeasureTheory ProbabilityTheory OMA.S_mo_471256
variable {ι : Type} [Fintype ι]

noncomputable def D (G : Matrix ι ι ℝ) (i : ι) :
    Derivation ℝ (MvPolynomial ι ℝ) (MvPolynomial ι ℝ) := ∑ j, G i j • pderiv j

lemma D_apply (G : Matrix ι ι ℝ) (i : ι) (p : MvPolynomial ι ℝ) :
    D G i p = ∑ j, G i j • pderiv j p := by
  rw [D, ← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
  rfl

lemma lap_apply (G : Matrix ι ι ℝ) (p : MvPolynomial ι ℝ) :
    laplace G p = ∑ i, ∑ j, G i j • pderiv i (pderiv j p) := by
  simp [laplace, LinearMap.sum_apply]

lemma pd_comm (i j : ι) (p : MvPolynomial ι ℝ) :
    pderiv i (pderiv j p) = pderiv j (pderiv i p) := by
  classical
  have h : ⁅(pderiv i : Derivation ℝ (MvPolynomial ι ℝ) (MvPolynomial ι ℝ)),
      (pderiv j : Derivation ℝ (MvPolynomial ι ℝ) (MvPolynomial ι ℝ))⁆ = 0 := by
    apply MvPolynomial.derivation_ext
    intro k
    simp only [Derivation.commutator_apply, pderiv_X, Pi.single_apply]
    split_ifs <;> simp
  have := congrArg (fun d => d p) h
  simpa [Derivation.commutator_apply, sub_eq_zero] using this

lemma pd_lap (G : Matrix ι ι ℝ) (k : ι) (p : MvPolynomial ι ℝ) :
    pderiv k (laplace G p) = laplace G (pderiv k p) := by
  simp only [lap_apply, map_sum, Derivation.map_smul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [pd_comm k i, pd_comm k j]

lemma D_lap (G H : Matrix ι ι ℝ) (k : ι) (p : MvPolynomial ι ℝ) :
    D H k (laplace G p) = laplace G (D H k p) := by
  simp only [D_apply, map_sum, map_smul, pd_lap]

lemma pd_pd_X [DecidableEq ι] (i j k : ι) (p : MvPolynomial ι ℝ) :
    pderiv i (pderiv j (X k * p)) = X k * pderiv i (pderiv j p)
      + (if k = i then pderiv j p else 0) + (if k = j then pderiv i p else 0) := by
  simp only [Derivation.leibniz, pderiv_X, Pi.single_apply, smul_eq_mul, map_add]
  split_ifs <;> simp only [map_zero, mul_zero, mul_one, zero_add, add_zero,
    Derivation.map_one_eq_zero] <;> ring

lemma lap_X (G : Matrix ι ι ℝ) (hG : G.IsSymm) (k : ι) (p : MvPolynomial ι ℝ) :
    laplace G (X k * p) = X k * laplace G p + (2 : ℝ) • D G k p := by
  classical
  have h : ∀ i j, G i j • pderiv i (pderiv j (X k * p)) =
      X k * (G i j • pderiv i (pderiv j p)) + (if k = i then G i j • pderiv j p else 0)
       + (if k = j then G i j • pderiv i p else 0) := by
    intro i j
    rw [pd_pd_X, smul_add, smul_add, mul_smul_comm, smul_ite, smul_ite, smul_zero]
  simp only [lap_apply, h, Finset.sum_add_distrib, Finset.mul_sum, D_apply]
  rw [Finset.sum_comm (f := fun i j => if k = i then G i j • pderiv j p else 0)]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [add_assoc, two_smul]
  congr 2
  exact Finset.sum_congr rfl fun i _ => by rw [hG.apply]

lemma pow_X (G : Matrix ι ι ℝ) (hG : G.IsSymm) (k : ι) (p : MvPolynomial ι ℝ) (n : ℕ) :
    (laplace G ^ (n+1)) (X k * p) =
      X k * (laplace G ^ (n+1)) p + (2 * (n+1) : ℝ) • D G k ((laplace G ^ n) p) := by
  induction n with
  | zero => simp [lap_X G hG]
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih, map_add, lap_X G hG, map_smul, ← D_lap,
      ← Module.End.mul_apply, ← Module.End.mul_apply, ← pow_succ', ← pow_succ', add_assoc, ← add_smul]
    congr 2
    push_cast; ring

lemma pow_C (G : Matrix ι ι ℝ) (a : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    (laplace G ^ n) (C a) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [pow_succ, Module.End.mul_apply]
  simp [lap_apply]

lemma nil (G : Matrix ι ι ℝ) (hG : G.IsSymm) (p : MvPolynomial ι ℝ) :
    ∃ N, ∀ n ≥ N, (laplace G ^ n) p = 0 := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨1, fun n hn => pow_C G a n hn⟩
  | add p q hp hq =>
    obtain ⟨N, hN⟩ := hp
    obtain ⟨M, hM⟩ := hq
    exact ⟨max N M, fun n hn => by
      rw [map_add, hN n (le_trans (le_max_left _ _) hn), hM n (le_trans (le_max_right _ _) hn), add_zero]⟩
  | mul_X p k hp =>
    obtain ⟨N, hN⟩ := hp
    refine ⟨N+1, fun n hn => ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
    rw [mul_comm, pow_X G hG, hN _ (by omega), hN m (by omega)]
    simp

lemma heat_eq (s : ℝ) (G : Matrix ι ι ℝ) (p : MvPolynomial ι ℝ) (N : ℕ)
    (hN : ∀ n ≥ N, (laplace G ^ n) p = 0) :
    heat s G p = ∑ n ∈ Finset.range N, (s ^ n / n.factorial) • (laplace G ^ n) p := by
  rw [heat]
  apply finsum_eq_sum_of_support_subset
  intro n hn
  by_contra h
  simp only [Finset.coe_range, Set.mem_Iio, not_lt] at h
  exact hn (by simp [hN n h])

lemma heat_C (s : ℝ) (G : Matrix ι ι ℝ) (a : ℝ) : heat s G (C a) = C a := by
  rw [heat_eq s G _ 1 (fun n hn => pow_C G a n hn)]
  simp

lemma heat_add (s : ℝ) (G : Matrix ι ι ℝ) (hG : G.IsSymm) (p q : MvPolynomial ι ℝ) :
    heat s G (p + q) = heat s G p + heat s G q := by
  obtain ⟨N, hN⟩ := nil G hG p
  obtain ⟨M, hM⟩ := nil G hG q
  have h1 : ∀ n ≥ max N M, (laplace G ^ n) p = 0 := fun n hn => hN n (le_trans (le_max_left _ _) hn)
  have h2 : ∀ n ≥ max N M, (laplace G ^ n) q = 0 := fun n hn => hM n (le_trans (le_max_right _ _) hn)
  rw [heat_eq s G p _ h1, heat_eq s G q _ h2, heat_eq s G (p+q) (max N M)
    (fun n hn => by rw [map_add, h1 n hn, h2 n hn, add_zero]), ← Finset.sum_add_distrib]
  simp only [map_add, smul_add]

lemma heat_smul (s : ℝ) (G : Matrix ι ι ℝ) (hG : G.IsSymm) (c : ℝ) (p : MvPolynomial ι ℝ) :
    heat s G (c • p) = c • heat s G p := by
  obtain ⟨N, h1⟩ := nil G hG p
  rw [heat_eq s G p _ h1, heat_eq s G (c • p) N
    (fun n hn => by rw [map_smul, h1 n hn, smul_zero]), Finset.smul_sum]
  simp only [map_smul, smul_comm c]

noncomputable def heatL (s : ℝ) (G : Matrix ι ι ℝ) (hG : G.IsSymm) :
    MvPolynomial ι ℝ →ₗ[ℝ] MvPolynomial ι ℝ :=
  { toFun := heat s G, map_add' := heat_add s G hG, map_smul' := heat_smul s G hG }

lemma heatL_apply (s : ℝ) (G : Matrix ι ι ℝ) (hG : G.IsSymm) (p : MvPolynomial ι ℝ) :
    heatL s G hG p = heat s G p := rfl

lemma heat_zero (G : Matrix ι ι ℝ) (hG : G.IsSymm) (p : MvPolynomial ι ℝ) :
    heat 0 G p = p := by
  obtain ⟨N, h1⟩ := nil G hG p
  rw [heat_eq 0 G p (N+1) (fun n hn => h1 n (by omega)), Finset.sum_range_succ']
  simp

lemma heat_X (s : ℝ) (G : Matrix ι ι ℝ) (hG : G.IsSymm) (k : ι) (p : MvPolynomial ι ℝ) :
    heat s G (X k * p) = X k * heat s G p + (2 * s) • D G k (heat s G p) := by
  obtain ⟨N, hN⟩ := nil G hG p
  have h2 : ∀ n ≥ N + 1, (laplace G ^ n) (X k * p) = 0 := by
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
    rw [pow_X G hG, hN _ (by omega), hN m (by omega)]
    simp
  have e1 := heat_eq s G p (N+1) (fun n hn => hN n (by omega))
  have e2 : D G k (heat s G p) =
      D G k (∑ n ∈ Finset.range N, (s ^ n / n.factorial) • (laplace G ^ n) p) := by
    rw [heat_eq s G p N hN]
  rw [e2, e1, heat_eq s G _ _ h2, Finset.sum_range_succ', Finset.sum_range_succ', mul_add,
    Finset.mul_sum, map_sum, Finset.smul_sum]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul, Module.End.one_apply]
  rw [add_right_comm, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [pow_X G hG, smul_add, mul_smul_comm, Derivation.map_smul, smul_smul, smul_smul]
  congr 2
  rw [Nat.factorial_succ]
  have := Nat.factorial_ne_zero n
  push_cast
  field_simp
  ring

lemma pd_heat (s : ℝ) (G : Matrix ι ι ℝ) (hG : G.IsSymm) (j : ι) (r : MvPolynomial ι ℝ) :
    pderiv j (heat s G r) = heat s G (pderiv j r) := by
  obtain ⟨N, hN⟩ := nil G hG r
  have hc : ∀ n, pderiv j ((laplace G ^ n) r) = (laplace G ^ n) (pderiv j r) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', Module.End.mul_apply, pd_lap, ih, Module.End.mul_apply]
  rw [heat_eq s G r N hN, heat_eq s G (pderiv j r) N (fun n hn => by rw [← hc, hN n hn, map_zero])]
  simp only [map_sum, Derivation.map_smul, hc]

lemma heat_heat (s t u : ℝ) (G G' H : Matrix ι ι ℝ) (hG : G.IsSymm) (hG' : G'.IsSymm)
    (hH : H.IsSymm) (h : s • G + t • G' = u • H) (p : MvPolynomial ι ℝ) :
    heat s G (heat t G' p) = heat u H p := by
  have hD : ∀ k r, heat s G (D G' k r) = D G' k (heat s G r) := by
    intro k r
    rw [← heatL_apply s G hG]
    simp only [D_apply, map_sum, map_smul, heatL_apply, pd_heat s G hG]
  induction p using MvPolynomial.induction_on with
  | C a => simp [heat_C]
  | add p q hp hq => rw [heat_add _ _ hG', heat_add _ _ hG, hp, hq, heat_add _ _ hH]
  | mul_X p k hp =>
    rw [mul_comm, heat_X _ _ hG', heat_add _ _ hG, heat_X _ _ hG, heat_smul _ _ hG, hD, hp,
      heat_X _ _ hH, add_assoc]
    congr 1
    simp only [D_apply, Finset.smul_sum, smul_smul, ← Finset.sum_add_distrib, ← add_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    have := congrFun (congrFun h k) j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at this
    linear_combination 2 * this

lemma heat_inv (s t : ℝ) (h : s + t = 0) (G : Matrix ι ι ℝ) (hG : G.IsSymm)
    (p : MvPolynomial ι ℝ) : heat s G (heat t G p) = p := by
  rw [heat_heat s t 0 G G G hG hG hG (by rw [← add_smul, h]), heat_zero G hG]

lemma inv1 (G : Matrix ι ι ℝ) (hG : G.IsSymm) (p : MvPolynomial ι ℝ) :
    heat (1/2) G (heat (-1/2) G p) = p := heat_inv _ _ (by norm_num) G hG p

lemma inv2 (G : Matrix ι ι ℝ) (hG : G.IsSymm) (p : MvPolynomial ι ℝ) :
    heat (-1/2) G (heat (1/2) G p) = p := heat_inv _ _ (by norm_num) G hG p

lemma exists_vec (q : MvPolynomial ι ℝ) :
    ∃ U : ι → MvPolynomial ι ℝ, q = C (constantCoeff q) + ∑ i, X i * U i := by
  classical
  induction q using MvPolynomial.induction_on with
  | C a => exact ⟨0, by simp⟩
  | add p q hp hq =>
    obtain ⟨U, hU⟩ := hp
    obtain ⟨V, hV⟩ := hq
    refine ⟨U + V, ?_⟩
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, map_add]
    linear_combination hU + hV
  | mul_X p k hp =>
    refine ⟨Pi.single k p, ?_⟩
    simp [Pi.single_apply, mul_comm]

lemma wick_bv (G : Matrix ι ι ℝ) (hG : G.IsSymm) (V : ι → MvPolynomial ι ℝ) :
    wick G (∑ i, X i * V i) = bv G fun i => wick G (V i) := by
  unfold wick bv
  rw [← heatL_apply _ G hG, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [heatL_apply, heat_X _ _ hG, D_apply]
  norm_num [sub_eq_add_neg]

lemma class_iff (G : Matrix ι ι ℝ) (hG : G.IsSymm) (p : MvPolynomial ι ℝ) (c : ℝ) :
    (∃ V, p = C c + bv G V) ↔ c = classOf G p := by
  constructor
  · rintro ⟨V, rfl⟩
    have h1 : bv G V = wick G (∑ i, X i * heat (1/2) G (V i)) := by
      rw [wick_bv G hG]
      congr 1
      funext i
      exact (inv2 G hG _).symm
    rw [classOf, heat_add _ _ hG, heat_C, h1, wick, inv1 G hG]
    simp
  · rintro rfl
    obtain ⟨U, hU⟩ := exists_vec (heat (1/2) G p)
    refine ⟨fun i => wick G (U i), ?_⟩
    rw [← wick_bv G hG]
    have h2 : p = wick G (heat (1/2) G p) := (inv2 G hG _).symm
    conv_lhs => rw [h2, hU]
    rw [wick, heat_add _ _ hG, heat_C]
    rfl

lemma moment_int (n : ℕ) : Integrable (fun x : ℝ => x ^ n) (gaussianReal 0 1) := by
  have := (memLp_id_gaussianReal (μ := 0) (v := 1) (n : NNReal)).integrable_norm_pow'
  refine (integrable_norm_iff (by fun_prop)).1 ?_
  simpa using this

lemma moment_vol (n : ℕ) : Integrable (fun x : ℝ => x ^ n * gaussianPDFReal 0 1 x) := by
  have := moment_int n
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero, integrable_withDensity_iff_integrable_smul'
    (measurable_gaussianPDF 0 1) (by simp [gaussianPDF_lt_top])] at this
  simpa [mul_comm] using this

lemma pdf_deriv (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-x * gaussianPDFReal 0 1 x) x := by
  have e : gaussianPDFReal 0 1 =
      fun x : ℝ => (√(2 * Real.pi * ((1 : NNReal) : ℝ)))⁻¹ * Real.exp (-(x ^ 2 / 2)) := by
    funext y
    simp [gaussianPDFReal, neg_div]
  have h1 : HasDerivAt (fun x : ℝ => -(x ^ 2 / 2)) (-x) x :=
    ((hasDerivAt_pow 2 x).div_const 2).fun_neg.congr_deriv (by norm_num)
  rw [e]
  refine (h1.exp.const_mul _).congr_deriv ?_
  beta_reduce
  ring

lemma moment_rec (n : ℕ) : ∫ x, x ^ (n+1) ∂(gaussianReal 0 1) =
    n * ∫ x, x ^ (n-1) ∂(gaussianReal 0 1) := by
  have key := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := fun x : ℝ => x ^ n) (u' := fun x => n * x ^ (n-1))
    (v := gaussianPDFReal 0 1) (v' := fun x => -x * gaussianPDFReal 0 1 x)
    (fun x _ => hasDerivAt_pow n x) (fun x _ => pdf_deriv x)
    ((moment_vol (n+1)).neg.congr (Filter.Eventually.of_forall fun x => by
      simp only [Pi.neg_apply, Pi.mul_apply]; ring))
    (((moment_vol (n-1)).const_mul (n:ℝ)).congr (Filter.Eventually.of_forall fun x => by
      simp only [Pi.mul_apply]; ring))
    (moment_vol n)
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero,
    integral_gaussianReal_eq_integral_smul one_ne_zero, ← integral_const_mul]
  have a1 : ∀ x : ℝ, x ^ n * (-x * gaussianPDFReal 0 1 x) = -(gaussianPDFReal 0 1 x • x ^ (n+1)) := by
    intro x; simp only [smul_eq_mul]; ring
  have a2 : ∀ x : ℝ, n * x ^ (n-1) * gaussianPDFReal 0 1 x = n * (gaussianPDFReal 0 1 x • x ^ (n-1)) := by
    intro x; simp only [smul_eq_mul]; ring
  simp only [a1, a2, integral_neg, neg_inj] at key
  exact key

variable {κ : Type} [Fintype κ]

lemma eval_mono (m : κ →₀ ℕ) (a : ℝ) (ξ : κ → ℝ) :
    eval ξ (monomial m a) = a * ∏ k, ξ k ^ m k := by
  rw [eval_monomial, Finsupp.prod_fintype _ _ (by simp)]

lemma poly_int (q : MvPolynomial κ ℝ) :
    Integrable (fun ξ : κ → ℝ => eval ξ q) (Measure.pi fun _ => gaussianReal 0 1) := by
  induction q using MvPolynomial.induction_on' with
  | monomial m a =>
    simp only [eval_mono]
    exact (Integrable.fintype_prod (f := fun k (x : ℝ) => x ^ m k) fun k => moment_int _).const_mul a
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq

noncomputable def E : MvPolynomial κ ℝ →ₗ[ℝ] ℝ :=
  { toFun := fun q => ∫ ξ : κ → ℝ, eval ξ q ∂(Measure.pi fun _ => gaussianReal 0 1)
    map_add' := fun p q => by
      simp only [map_add]
      exact integral_add (poly_int p) (poly_int q)
    map_smul' := fun c p => by
      simp only [smul_eval, RingHom.id_apply, smul_eq_mul]
      exact integral_const_mul _ _ }

lemma E_apply (q : MvPolynomial κ ℝ) :
    E q = ∫ ξ : κ → ℝ, eval ξ q ∂(Measure.pi fun _ => gaussianReal 0 1) := rfl

lemma E_mono (m : κ →₀ ℕ) (a : ℝ) :
    E (monomial m a) = a * ∏ k, ∫ x, x ^ m k ∂(gaussianReal 0 1) := by
  rw [E_apply]
  simp only [eval_mono]
  rw [integral_const_mul, integral_fintype_prod_eq_prod (fun k (x : ℝ) => x ^ m k)]

lemma stein (k : κ) (q : MvPolynomial κ ℝ) : E (X k * q) = E (pderiv k q) := by
  classical
  induction q using MvPolynomial.induction_on' with
  | monomial m a =>
    rw [pderiv_monomial, X, monomial_mul, E_mono, E_mono, one_mul, mul_assoc,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
    congr 1
    rw [← mul_assoc]
    congr 1
    · simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
      rw [add_comm 1, moment_rec]
    · refine Finset.prod_congr rfl fun j hj => ?_
      have : j ≠ k := Finset.ne_of_mem_erase hj
      simp [Finsupp.single_apply, this.symm]
  | add p q hp hq => rw [mul_add, map_add, map_add, map_add, hp, hq]

noncomputable def T (A : Matrix ι κ ℝ) : MvPolynomial ι ℝ →ₐ[ℝ] MvPolynomial κ ℝ :=
  aeval fun i => ∑ k, A i k • X k

lemma eval_T (A : Matrix ι κ ℝ) (ξ : κ → ℝ) (p : MvPolynomial ι ℝ) :
    eval ξ (T A p) = eval (A.mulVec ξ) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [T]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp]
    simp [T, Matrix.mulVec, dotProduct]

lemma pd_T (A : Matrix ι κ ℝ) (k : κ) (p : MvPolynomial ι ℝ) :
    pderiv k (T A p) = ∑ j, A j k • T A (pderiv j p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp [T]
  | add p q hp hq => simp only [map_add, hp, hq, smul_add, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have h1 : pderiv k (T A (X i)) = C (A i k) := by
      simp [T, pderiv_X, Pi.single_apply, smul_eq_C_mul]
    simp only [map_mul, Derivation.leibniz, hp, h1, map_add, smul_eq_mul, smul_add,
      Finset.sum_add_distrib, pderiv_X, Finset.mul_sum, mul_smul_comm]
    congr 1
    simp [Pi.single_apply, apply_ite, smul_eq_C_mul, mul_comm]

lemma E_bv (A : Matrix ι κ ℝ) (V : ι → MvPolynomial ι ℝ) :
    E (T A (bv (A * A.transpose) V)) = 0 := by
  have hX : ∀ i, T A (X i) = ∑ k, A i k • X k := fun i => by simp [T]
  simp only [bv, map_sum, map_sub, map_mul, map_smul, hX, Finset.sum_mul, smul_mul_assoc, stein,
    pd_T]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [sub_eq_zero]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
  exact Finset.sum_comm

lemma part3 (A : Matrix ι κ ℝ) (hG : (A * A.transpose).IsSymm) (p : MvPolynomial ι ℝ) :
    ∫ ξ : κ → ℝ, eval (A.mulVec ξ) p ∂(Measure.pi fun _ => gaussianReal 0 1)
      = classOf (A * A.transpose) p := by
  obtain ⟨V, hV⟩ := (class_iff _ hG p _).2 rfl
  have h : E (T A p) = classOf (A * A.transpose) p := by
    generalize classOf (A * A.transpose) p = c at hV
    rw [hV, map_add, map_add, E_bv, add_zero, E_apply]
    simp [eval_T]
  rw [← h, E_apply]
  simp only [eval_T]

lemma q4 (t : ℝ) (G : Matrix ι ι ℝ) (hG : G.IsSymm) (a : ι → ℝ) (q : MvPolynomial ι ℝ) (s : ℝ)
    (hq : q = ∑ i, a i • X i) (hs : s = ∑ i, ∑ j, a i * G i j * a j) :
    heat t G (q ^ 4) = q ^ 4 + (12 * t * s) • q ^ 2 + C (12 * t ^ 2 * s ^ 2) := by
  classical
  let F : Derivation ℝ (MvPolynomial ι ℝ) (MvPolynomial ι ℝ) := ∑ i, a i • D G i
  have hF : ∀ p, F p = ∑ i, a i • D G i p := by
    intro p
    change (∑ i, a i • D G i) p = _
    rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
    rfl
  have hFq : F q = C s := by
    rw [hF, hs, hq]
    simp only [D_apply, map_sum, Derivation.map_smul, pderiv_X, Pi.single_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [smul_eq_C_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      if_true, Finset.sum_ite_eq', C_mul]
    ring
  have hm : ∀ p, heat t G (q * p) = q * heat t G p + C (2 * t) * F (heat t G p) := by
    intro p
    have : q * p = ∑ i, a i • (X i * p) := by
      rw [hq, Finset.sum_mul]; simp only [smul_mul_assoc]
    rw [this, ← heatL_apply t G hG, map_sum, hF, ← smul_eq_C_mul, Finset.smul_sum]
    conv_rhs => rw [hq, Finset.sum_mul]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, heatL_apply, heat_X _ _ hG, smul_add, smul_mul_assoc, smul_comm (a i)]
  have hFC : ∀ c, F (C c) = 0 := fun c => F.map_algebraMap c
  have h0 : heat t G 1 = 1 := by simpa using heat_C t G 1
  have h1 : heat t G q = q := by
    have := hm 1
    rw [h0, F.map_one_eq_zero] at this
    simpa using this
  have h2 : heat t G (q * q) = q * q + C (2 * t) * C s := by rw [hm, h1, hFq]
  have h3 : heat t G (q * (q * q)) = q * (q * q) + C (6 * t * s) * q := by
    rw [hm, h2]
    simp only [map_add, Derivation.leibniz, hFq, hFC, smul_eq_mul, C_mul]
    simp only [map_ofNat]
    ring
  have h4 : q ^ 4 = q * (q * (q * q)) := by ring
  rw [h4, hm, h3, smul_eq_C_mul]
  simp only [map_add, Derivation.leibniz, hFq, hFC, smul_eq_mul, C_mul, C_pow]
  simp only [map_ofNat]
  ring

end OMA_Helpers

open MvPolynomial OMA.S_mo_471256 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_471256.main := by
  intro ι _ G hG
  refine ⟨⟨LinearEquiv.ofLinear (heatL (-1/2) G hG) (heatL (1/2) G hG) ?_ ?_, fun p => rfl,
    fun p => rfl, wick_bv G hG⟩, class_iff G hG, ?_, ⟨?_, ?_⟩, ?_⟩
  · exact LinearMap.ext fun p => inv2 G hG p
  · exact LinearMap.ext fun p => inv1 G hG p
  · intro κ _ A hA p
    subst hA
    exact part3 A hG p
  · intro p
    rw [classOf, wick, inv1 G hG]
  · intro a q s hq hs
    have h0 : constantCoeff q = 0 := by rw [hq]; simp
    refine ⟨?_, ?_, ?_⟩
    · rw [wick, q4 _ G hG a q s hq hs, sub_eq_add_neg, ← neg_smul]
      congr 3 <;> ring
    · rw [classOf, wick, inv1 G hG]
      simp [h0]
    · rw [classOf, q4 _ G hG a q s hq hs, smul_eq_C_mul]
      simp only [map_add, map_mul, map_pow, h0, constantCoeff_C]
      ring
  · intro G' hG' p
    exact (heat_heat _ _ _ G G' (G + G') hG hG' (hG.add hG') (smul_add _ _ _).symm p).symm
