import OMAReductions.R_mo_225299_R1

/-!
# Large deviations for exponential weights on a unary rooted tree

Credit: @Interne52105110.
A rooted subtree is necessarily an initial segment. For its weight sum the
cumulant generating function is minus n times log(1 - t). Chernoff bounds
give the upper estimates. Tilting at t = 1 - 1/y gives mean n*y and variance
n*y^2, so every fixed neighborhood of y captures at least half the tilted
mass for sufficiently large n. Undoing the tilt gives the matching lower estimates.
-/

section

open OMA.S_mo_225299 Filter MeasureTheory ProbabilityTheory Real Finset Topology

def edge (i : ℕ) : Edge 1 := ⟨List.replicate (i+1) 0, by simp⟩

theorem edge_injective : Function.Injective edge := fun i j h => by
  simpa [edge] using congrArg (·.1.length) h

theorem minAvg_eq {Ω : Type*} (w : Edge 1 → Ω → ℝ) :
    minAverage w = fun (n : ℕ) x => (∑ i ∈ range n, w (edge i)) x / n := by
  funext n x
  rw [Finset.sum_apply]
  let E : ℕ ↪ Edge 1 := ⟨edge, edge_injective⟩
  have surj : Function.Surjective edge := fun e => ⟨e.1.length - 1, Subtype.ext (List.ext_getElem
    (by have := List.length_pos_iff.2 e.2; simp [edge]; omega) fun _ _ _ => Subsingleton.elim _ _)⟩
  have dl i : (edge (i+1)).1.dropLast = (edge i).1 := List.dropLast_replicate ..
  have key k h : (⟨(edge (k+1)).1.dropLast, h⟩ : Edge 1) = edge k := Subtype.ext (dl k)
  refine IsLeast.csInf_eq ⟨⟨(range n).map E, by simp, fun e he h => ?_, by simp [E]⟩, ?_⟩
  · obtain ⟨i, hi, rfl⟩ := mem_map.1 he
    cases i with
    | zero => exact absurd rfl h
    | succ i => exact mem_map.2 ⟨i, mem_range.2 (by simp at hi; omega), (key i h).symm⟩
  · rintro _ ⟨T, rfl, hT, rfl⟩
    have sub : T ⊆ (range T.card).map E := fun e he => by
      obtain ⟨m, rfl⟩ := surj e
      have all j (hj : j ≤ m) : edge j ∈ T := by
        induction hj using Nat.decreasingInduction with
        | self => exact he
        | of_succ k _ ih =>
          have := hT _ ih (dl k ▸ (edge k).2)
          rwa [key] at this
      have := card_le_card_of_injOn edge (s := range (m+1)) (t := T)
        (fun j hj => all j (by simp at hj; omega)) edge_injective.injOn
      rw [card_range] at this
      exact mem_map.2 ⟨m, mem_range.2 this, rfl⟩
    rw [show T = (range T.card).map E from eq_of_subset_of_card_le sub (by simp)]
    simp [E]

theorem OMA.solution : OMA.R_mo_225299_R1.H3 := by
  intro Ω _ μ _ w hi hw
  rw [minAvg_eq]
  dsimp only
  let S (n : ℕ) := ∑ i ∈ range n, w (edge i)
  have hS n : Measurable (S n) :=
    Finset.sum_induction _ Measurable (fun _ _ => Measurable.add) measurable_zero fun i _ => (hw _).1
  have hm n t (ht : t < 1) : mgf (S n) μ t = ((1-t)⁻¹)^n := by
    have one i : mgf (w (edge i)) μ t = (1-t)⁻¹ := by
      rw [← mgf_id_map (hw _).1.aemeasurable, (hw _).2]
      change ∫ x, exp (t*x) ∂volume.withDensity (exponentialPDF 1) = _
      rw [integral_withDensity_eq_integral_toReal_smul (f := exponentialPDF 1)
          (measurable_exponentialPDFReal 1).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
        show (fun x => (exponentialPDF 1 x).toReal • exp (t*x)) = (Set.Ici 0).indicator fun x => exp ((t-1)*x) from ?_,
        integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi, integral_exp_mul_Ioi (by linarith)]
      · rw [mul_zero, exp_zero, neg_div, ← div_neg, neg_sub, one_div]
      ext x
      by_cases h : 0 ≤ x <;> simp [exponentialPDF_eq, h, exp_nonneg, ← exp_add]
      ring_nf
    simp [S, (hi.precomp edge_injective).mgf_sum fun i => (hw _).1, one]
  have hI n t (ht : t < 1) : Integrable (fun x => exp (t * S n x)) μ :=
    mgf_pos_iff.1 (hm n t ht ▸ pow_pos (inv_pos.2 (sub_pos.2 ht)) _)
  have hc n t (ht : t < 1) : cgf (S n) μ t = -n * log (1-t) := by
    rw [cgf, hm n t ht, log_pow, log_inv]; ring
  have up (x a : ℝ) (hx : 0 < x) (ha : a < x-1-log x) (n : ℕ) :
      exp (-(1-x⁻¹)*(n*x) + cgf (S n) μ (1-x⁻¹)) ≤ exp (-n*a) := by
    rw [hc n _ (sub_lt_self _ (inv_pos.2 hx)), sub_sub_cancel, log_inv, exp_le_exp]
    have : (1-x⁻¹)*x = x-1 := by simp [sub_mul, hx.ne']
    linear_combination (n:ℝ)*ha.le - (n:ℝ)*this
  have lo (x b s : ℝ) (hx : 0 < x) (hb : x-1-log x < b) (A : ℕ → Set Ω)
      (hA : ∀ d n z, |S n z / n - (x+s*d)| < d → z ∈ A n) :
      ∀ᶠ n : ℕ in atTop, exp (-n*b) ≤ μ.real (A n) := by
    have hg : ContinuousAt (fun d => (x+s*d)-1-log (x+s*d) + |1-(x+s*d)⁻¹| * d) 0 := by
      fun_prop (disch := simp [hx.ne'])
    have hp : ContinuousAt (fun d => x+s*d) 0 := by fun_prop
    obtain ⟨d, hd, hy, hJ⟩ := ((hp.eventually_const_lt (u := 0) (by simpa)).and
      (hg.eventually_lt_const (u := b) (by simpa))).exists_gt
    replace hA := hA d
    generalize x+s*d = y at hy hJ hA
    set t := 1-y⁻¹ with ht
    have ht1 : t < 1 := sub_lt_self _ (inv_pos.2 hy)
    have h1t : 1-t = y⁻¹ := sub_sub_cancel ..
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop
      (max (2*y^2/d^2) (log 2/(b-(y-1-log y+|t| *d))))), eventually_gt_atTop 0] with n hn hn0
    rw [max_le_iff, div_le_iff₀ (by positivity), div_le_iff₀ (sub_pos.2 hJ)] at hn
    have hN : (0:ℝ) < n := Nat.cast_pos.2 hn0
    have htI : t ∈ interior (integrableExpSet (S n) μ) := interior_maximal (hI n) isOpen_Iio ht1
    have := isProbabilityMeasure_tilted (hI n t ht1)
    have hm := integral_tilted_mul_self htI
    have hv := variance_tilted_mul htI
    have d1 : ∀ v < 1, deriv (cgf (S n) μ) v = n/(1-v) := fun v hv => by
      rw [((((hasDerivAt_id v).const_sub 1).log (sub_ne_zero.2 hv.ne')).const_mul
        (-(n:ℝ)) |>.congr_of_eventuallyEq ((gt_mem_nhds hv).mono (hc n))).deriv]
      simp [div_eq_mul_inv]
    have d2 := (((hasDerivAt_const t (n:ℝ)).div ((hasDerivAt_id t).const_sub 1)
      (sub_ne_zero.2 ht1.ne')).congr_of_eventuallyEq ((gt_mem_nhds ht1).mono d1)).deriv
    rw [d1 t ht1, h1t, div_inv_eq_mul] at hm
    rw [iteratedDeriv_succ, iteratedDeriv_one, d2] at hv
    simp [h1t, inv_pow, div_inv_eq_mul] at hv
    have ch := meas_ge_le_variance_div_sq (memLp_tilted_mul htI 2) (mul_pos hN hd)
    rw [hm, hv] at ch
    set B := {z | n*d ≤ |S n z - n*y|} with hB
    have mB : MeasurableSet B := measurableSet_le measurable_const ((hS n).sub_const _).abs
    have bad : (μ.tilted (t * S n ·)).real B ≤ 1/2 := by
      refine ENNReal.toReal_le_of_le_ofReal (by norm_num) (ch.trans (ENNReal.ofReal_le_ofReal ?_))
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hn.1 hN.le]
    have half : 1/2 ≤ (μ.tilted (t * S n ·)).real Bᶜ := by
      rw [probReal_compl_eq_one_sub mB]; linarith
    have ub : (μ.tilted (t * S n ·)).real Bᶜ ≤ exp (n*(y-1-log y+|t| *d)) * μ.real Bᶜ := by
      refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
      rw [tilted_mul_apply_cgf _ (hI n t ht1), ENNReal.ofReal_mul (exp_nonneg _), ofReal_measureReal,
        ← setLIntegral_const]
      refine setLIntegral_mono measurable_const fun z hz => ENNReal.ofReal_le_ofReal (exp_le_exp.2 ?_)
      rw [hc n t ht1, h1t, log_inv]
      have h := (le_abs_self (t*(S n z - n*y))).trans
        (abs_mul t _ ▸ mul_le_mul_of_nonneg_left ((not_le (α := ℝ)).1 hz).le (abs_nonneg t))
      have e : t*y = y-1 := by simp [t, sub_mul, hy.ne']
      linear_combination h + (n:ℝ)*e
    have sub : Bᶜ ⊆ A n := fun z hz => hA n z (by
      rw [div_sub' hN.ne', abs_div, abs_of_pos hN, div_lt_iff₀' hN]
      exact not_le.1 hz)
    refine le_of_mul_le_mul_right (le_trans ?_ (half.trans (ub.trans
      ((mul_le_mul_of_nonneg_left (measureReal_mono sub) (exp_nonneg _)).trans_eq (mul_comm ..))))) (exp_pos _)
    rw [← exp_add, ← le_log_iff_exp_le (by norm_num), one_div, log_inv]
    linarith [hn.2]
  refine ⟨fun x hx => ⟨fun a ha => ?_, fun b hb => lo x b (-1) hx.1 hb _ fun d n z h => ?_⟩,
    fun x (hx : 1 < x) => ⟨fun a ha => ?_, fun b hb => lo x b 1 (one_pos.trans hx) hb _ fun d n z h => ?_⟩⟩
  · filter_upwards [eventually_gt_atTop 0] with n hn
    refine (measureReal_mono ?_).trans ((measure_le_le_exp_cgf (n*x)
      (sub_nonpos.2 (one_le_inv_iff₀.2 ⟨hx.1, hx.2.le⟩))
      (hI n _ (sub_lt_self _ (inv_pos.2 hx.1)))).trans (up x a hx.1 ha n))
    exact fun z (h : S n z / n ≤ x) => (div_le_iff₀' (Nat.cast_pos.2 hn)).1 h
  · show S n z / n ≤ x
    linarith [(abs_lt.1 h).2]
  · have h0 := one_pos.trans hx
    filter_upwards [eventually_gt_atTop 0] with n hn
    refine (measureReal_mono ?_).trans ((measure_ge_le_exp_cgf (n*x)
      (sub_nonneg.2 (inv_le_one_of_one_le₀ hx.le))
      (hI n _ (sub_lt_self _ (inv_pos.2 h0)))).trans (up x a h0 ha n))
    exact fun z (h : x ≤ S n z / n) => (le_div_iff₀' (Nat.cast_pos.2 hn)).1 h
  · show x ≤ S n z / n
    linarith [(abs_lt.1 h).1]

end
