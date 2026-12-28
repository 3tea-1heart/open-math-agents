import OMAReductions.R_mo_359854_R1_H2_R1

-- Reduction mo-359854.R1.H2.R1.H2.R1 of step mo-359854.R1.H2.R1.H2
-- Credit: @PythonProgrammer77
/-
The order of the two averages matters. Absolute convolutions at every point
and scale need not by themselves give an integrable function of the scale.
H1 asks only for the part due to outward rises of the kernel, for f⁻ only.
The single residual step H2 uses an expanding compact box and a decreasing
derivative length. H3 tests the resulting signed estimates against smooth
dilation averages of the kernel, away from zero.

A written argument for the analytic steps and a more general criterion is at
https://gist.github.com/PythonProgrammer77/41181dfaa4f8238ccfe4eabf414910a2
H1 in full generality is open. See also @rongou on averaging in the scale
variable, and @alinamuliak on long plateaus.
-/
namespace OMA.R_mo_359854_R1_H2_R1_H2_R1

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

/-- Mean excess of the kernel along the outward ray, weighted by f⁻.
The factor λ of the normalized kernel is omitted on purpose. -/
def H1 : Prop :=
  ∀ K f g : ℝ → ℝ, Measurable K → (∀ x, 0 < K x) → Integrable K →
    (∫ x, K x) = 1 → Measurable f → LocallyIntegrable f volume →
    (∀ l : ℝ, 0 < l → ∀ x, Integrable (fun t => l * K (l * (x - t)) * f t)) →
    MemLp g 2 volume →
    Tendsto (fun l : ℝ => ∫⁻ x, ENNReal.ofReal
      (((∫ t, l * K (l * (x - t)) * f t) - g x) ^ 2)) atTop (𝓝 0) →
    ∃ r A : ℝ, 1 ≤ r ∧ 0 ≤ A ∧ ∀ᶠ N : ℝ in atTop,
      (∫⁻ l in Icc N (2*N), ∫⁻ t in {t : ℝ | r ≤ |t|},
        ENNReal.ofReal ((K (l * (-t)) - K (-t)) * max (-f t) 0)) ≤
        ENNReal.ofReal (A*N)

/-- One local inversion step. On the j-th box compare a unit test with
1/16 times a unit test on the next box. The cost may grow as 8^j. -/
def H2 : Prop :=
  ∀ K f : ℝ → ℝ, Measurable K → (∀ x, 0 < K x) → Integrable K →
    (∫ x, K x) = 1 → Measurable f → LocallyIntegrable f volume →
    (∀ l : ℝ, 0 < l → ∀ x, Integrable (fun t => l * K (l * (x - t)) * f t)) →
    (∃ r A : ℝ, 1 ≤ r ∧ 0 ≤ A ∧ ∀ᶠ N : ℝ in atTop,
      (∫⁻ l in Icc N (2*N), ∫⁻ t in {t : ℝ | r ≤ |t|},
        ENNReal.ofReal (K (l * (-t)) * max (-f t) 0)) ≤ ENNReal.ofReal (A*N)) →
    (∃ B : ℝ, ∀ᶠ l : ℝ in atTop, ∀ R : ℝ, 1 ≤ R →
      let u := fun x : ℝ => ∫ t, l * K (l * (x - t)) * f t
      IntegrableOn u (Icc (-R) R) ∧ (∫ x in Icc (-R) R, |u x|) ≤ B*R) →
    ∃ (m : ℕ) (d C : ℝ), 0 < d ∧ 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R →
      let test := fun (j : ℕ) (p : ℝ → ℝ) =>
        ContDiff ℝ ∞ p ∧ (∀ t, R*(2 - 1/2^j) < |t| → p t = 0) ∧
        (∀ n ≤ m, ∀ t, |iteratedDeriv n p t| * (d*R/2^j)^n ≤ 1)
      ∀ (j : ℕ) (p : ℝ → ℝ), test j p → ∃ q : ℝ → ℝ, test (j+1) q ∧
        |(∫ t, f t * p t) - (∫ t, f t * q t)/16| ≤ C*R*8^j

/-- Transfer an eventual integral upper bound on any bounded measurable
set through the dilation averages. No L² limit is assumed in this step. -/
def H3 : Prop :=
  ∀ K f : ℝ → ℝ, Measurable K → (∀ x, 0 < K x) → Integrable K →
    (∫ x, K x) = 1 → Measurable f → LocallyIntegrable f volume →
    (∀ l : ℝ, 0 < l → ∀ x, Integrable (fun t => l * K (l * (x - t)) * f t)) →
    (∃ r A : ℝ, 1 ≤ r ∧ 0 ≤ A ∧ ∀ᶠ N : ℝ in atTop,
      (∫⁻ l in Icc N (2*N), ∫⁻ t in {t : ℝ | r ≤ |t|},
        ENNReal.ofReal (K (l * (-t)) * max (-f t) 0)) ≤ ENNReal.ofReal (A*N)) →
    (∃ (m : ℕ) (d C : ℝ), 0 < d ∧ ∀ R : ℝ, 1 ≤ R → ∀ p : ℝ → ℝ,
      ContDiff ℝ ∞ p → (∀ t, R < |t| → p t = 0) →
      (∀ n ≤ m, ∀ t, |iteratedDeriv n p t| * (d*R)^n ≤ 1) →
      |∫ t, f t * p t| ≤ C*R) →
    ∀ (R B : ℝ) (E : Set ℝ), MeasurableSet E → E ⊆ Icc (-R) R →
      (∀ᶠ l : ℝ in atTop,
        let u := fun x : ℝ => ∫ t, l * K (l * (x - t)) * f t
        IntegrableOn u E ∧ (∫ x in E, u x) ≤ B) → (∫ t in E, f t) ≤ B

/-- H1 is unconditional if K decreases outwards past some radius.
The two tails may be unrelated. -/
theorem decreasing_excess (K f : ℝ → ℝ) (r : ℝ) (hr : 1 ≤ r)
    (hd : ∀ y : ℝ, r ≤ |y| → ∀ l : ℝ, 1 ≤ l → K (l*y) ≤ K y) :
    ∃ r A : ℝ, 1 ≤ r ∧ 0 ≤ A ∧ ∀ᶠ N : ℝ in atTop,
      (∫⁻ l in Icc N (2*N), ∫⁻ t in {t : ℝ | r ≤ |t|},
        ENNReal.ofReal ((K (l * (-t)) - K (-t)) * max (-f t) 0)) ≤
        ENNReal.ofReal (A*N) := by
  refine ⟨r, 0, hr, le_rfl, ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ)] with N hN
  have hs : MeasurableSet {t : ℝ | r ≤ |t|} :=
    measurableSet_le measurable_const continuous_abs.measurable
  have z : (∫⁻ _l in Icc N (2*N), ∫⁻ _t in {t : ℝ | r ≤ |t|}, (0:ℝ≥0∞)) = 0 := by simp
  rw [zero_mul, ENNReal.ofReal_zero, ← z]
  apply setLIntegral_mono' measurableSet_Icc
  intro l hl
  apply setLIntegral_mono' hs
  intro t ht
  exact le_of_eq (ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (hd (-t) (by rw [abs_neg]; exact ht) l (hN.trans hl.1))) (le_max_right _ _)))

/-- Separate the base-scale contribution, paid just once using absolute
convergence at scale 1 and center 0. -/
theorem band_estimate (K f : ℝ → ℝ) (km : Measurable K) (kp : ∀ x, 0 < K x)
    (fm : Measurable f) (hi : Integrable (fun t => K (-t) * f t))
    (he : ∃ r A : ℝ, 1 ≤ r ∧ 0 ≤ A ∧ ∀ᶠ N : ℝ in atTop,
      (∫⁻ l in Icc N (2*N), ∫⁻ t in {t : ℝ | r ≤ |t|},
        ENNReal.ofReal ((K (l * (-t)) - K (-t)) * max (-f t) 0)) ≤
        ENNReal.ofReal (A*N)) :
    ∃ r A : ℝ, 1 ≤ r ∧ 0 ≤ A ∧ ∀ᶠ N : ℝ in atTop,
      (∫⁻ l in Icc N (2*N), ∫⁻ t in {t : ℝ | r ≤ |t|},
        ENNReal.ofReal (K (l * (-t)) * max (-f t) 0)) ≤ ENNReal.ofReal (A*N) := by
  obtain ⟨r,A,hr,hA,he⟩ := he
  let J := fun t : ℝ => |K (-t) * f t|
  let S := {t : ℝ | r ≤ |t|}
  have jn : 0 ≤ᵐ[volume] J := Eventually.of_forall fun t => abs_nonneg _
  have jm : Measurable (fun t => ENNReal.ofReal (J t)) := by unfold J; fun_prop
  let M := ∫ t, J t
  have hm : 0 ≤ M := integral_nonneg_of_ae jn
  refine ⟨r,A+M,hr,add_nonneg hA hm,?_⟩
  filter_upwards [he, eventually_ge_atTop (0:ℝ)] with N hN np
  let W := fun l t : ℝ => ENNReal.ofReal ((K (l * (-t)) - K (-t)) * max (-f t) 0)
  have dom (l t : ℝ) : ENNReal.ofReal (K (l * (-t)) * max (-f t) 0) ≤
      W l t + ENNReal.ofReal (J t) := by
    have h : K (-t) * max (-f t) 0 ≤ J t := by
      unfold J
      rw [abs_mul, abs_of_pos (kp _)]
      exact mul_le_mul_of_nonneg_left (max_le (neg_le_abs _) (abs_nonneg _)) (kp _).le
    apply le_trans _ ENNReal.ofReal_add_le
    apply ENNReal.ofReal_le_ofReal
    linarith
  calc
    _ ≤ ∫⁻ l in Icc N (2*N), (∫⁻ t in S, W l t) + ENNReal.ofReal M := by
      apply lintegral_mono
      intro l
      apply (lintegral_mono (μ:=volume.restrict S) (dom l)).trans
      rw [lintegral_add_right _ jm]
      apply add_le_add le_rfl
      rw [show ENNReal.ofReal M = ∫⁻ t, ENNReal.ofReal (J t) from
        ofReal_integral_eq_lintegral_ofReal hi.abs jn]
      exact lintegral_mono' Measure.restrict_le_self (le_refl _)
    _ ≤ ENNReal.ofReal (A*N) + ENNReal.ofReal M * ENNReal.ofReal N := by
      rw [lintegral_add_right _ measurable_const, setLIntegral_const, Real.volume_Icc,
        show 2*N-N = N by ring]
      exact add_le_add hN le_rfl
    _ = _ := by
      rw [add_mul, ENNReal.ofReal_add (mul_nonneg hA np) (mul_nonneg hm np),
        ENNReal.ofReal_mul hm]

/-- The errors grow less rapidly than the reciprocal residual weights.
Only a bound on the original compact interval is needed to take the limit. -/
theorem iterate_tests (P : ℕ → (ℝ → ℝ) → Prop) (J : (ℝ → ℝ) → ℝ)
    (B C : ℝ) (hc : 0 ≤ C)
    (hb : ∀ j p, P j p → |J p| ≤ B)
    (h : ∀ j p, P j p → ∃ q, P (j+1) q ∧ |J p - J q/16| ≤ C*8^j)
    (p : ℝ → ℝ) (hp : P 0 p) : |J p| ≤ 2*C := by
  have aux (n j : ℕ) (u : ℝ → ℝ) (hu : P j u) :
      |J u| ≤ 2*C*8^j + (1/16)^n*B := by
    induction n generalizing j u with
    | zero =>
      rw [pow_zero, one_mul]
      exact (hb j u hu).trans (le_add_of_nonneg_left (by positivity))
    | succ n ih =>
      obtain ⟨q,hq,he⟩ := h j u hu
      have v := ih (j+1) q hq
      rw [pow_succ] at v ⊢
      obtain ⟨e₁,e₂⟩ := abs_le.mp he
      obtain ⟨v₁,v₂⟩ := abs_le.mp v
      apply abs_le.mpr
      constructor <;> linarith only [e₁,e₂,v₁,v₂]
  have t : Tendsto (fun n : ℕ => 2*C + ((1:ℝ)/16)^n*B) atTop (𝓝 (2*C)) := by
    simpa using (tendsto_const_nhds (x:=2*C) (f:=atTop (α:=ℕ))).add
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (r:=(1:ℝ)/16)
        (by norm_num) (by norm_num)).mul_const B)
  exact ge_of_tendsto t (Eventually.of_forall fun n => by simpa using aux n 0 p hp)

/-- On every fixed compact interval the pairing has a bound independent
of the step index. The iteration makes the final constant independent of R. -/
theorem signed_tests (f : ℝ → ℝ) (fl : LocallyIntegrable f volume)
    (m : ℕ) (d C : ℝ) (hc : 0 ≤ C)
    (step : ∀ R : ℝ, 1 ≤ R →
      let test := fun (j : ℕ) (p : ℝ → ℝ) =>
        ContDiff ℝ ∞ p ∧ (∀ t, R*(2 - 1/2^j) < |t| → p t = 0) ∧
        (∀ n ≤ m, ∀ t, |iteratedDeriv n p t| * (d*R/2^j)^n ≤ 1)
      ∀ (j : ℕ) (p : ℝ → ℝ), test j p → ∃ q : ℝ → ℝ, test (j+1) q ∧
        |(∫ t, f t * p t) - (∫ t, f t * q t)/16| ≤ C*R*8^j) :
    ∀ R : ℝ, 1 ≤ R → ∀ p : ℝ → ℝ, ContDiff ℝ ∞ p → (∀ t, R < |t| → p t = 0) →
      (∀ n ≤ m, ∀ t, |iteratedDeriv n p t| * (d*R)^n ≤ 1) →
      |∫ t, f t * p t| ≤ 2*C*R := by
  intro R hr p hp hs hn
  let P := fun (j : ℕ) (u : ℝ → ℝ) =>
    ContDiff ℝ ∞ u ∧ (∀ t, R*(2 - 1/2^j) < |t| → u t = 0) ∧
    (∀ n ≤ m, ∀ t, |iteratedDeriv n u t| * (d*R/2^j)^n ≤ 1)
  let J := fun u : ℝ → ℝ => ∫ t, f t * u t
  let S := Icc (-(2*R)) (2*R)
  have hi : IntegrableOn f S := fl.integrableOn_isCompact isCompact_Icc
  have hb (j : ℕ) (u : ℝ → ℝ) (hu : P j u) :
      |J u| ≤ ∫ t in S, |f t| := by
    have hsupport (t : ℝ) (ht : t ∉ S) : f t * u t = 0 := by
      have hlt : 2*R < |t| := lt_of_not_ge fun h => ht (abs_le.mp h)
      have hwidth : R*(2 - 1/2^j) ≤ 2*R := by
        have : 0 ≤ R := by linarith
        nlinarith only [show 0 ≤ R * (1 / (2:ℝ)^j) by positivity]
      rw [hu.2.1 t (hwidth.trans_lt hlt), mul_zero]
    unfold J
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupport]
    apply abs_integral_le_integral_abs.trans
    apply integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) hi.abs
    filter_upwards with t
    have ut : |u t| ≤ 1 := by simpa using hu.2.2 0 (Nat.zero_le m) t
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) ut
  have hp0 : P 0 p := by
    refine ⟨hp,?_,?_⟩
    · simpa [show (2:ℝ) - 1 = 1 by norm_num] using hs
    · simpa using hn
  rw [mul_assoc 2 C R]
  exact iterate_tests P J _ (C*R) (mul_nonneg hc (by linarith)) hb (step R hr) p hp0

/-- Uniform signed-transform control as an absolute L¹ bound on boxes.
A pointwise quadratic majorant avoids any change of order of integration. -/
theorem transform_budget (U : ℝ → ℝ → ℝ) (g : ℝ → ℝ)
    (hm : ∀ l, AEStronglyMeasurable (U l) volume) (hg : MemLp g 2 volume)
    (hl : Tendsto (fun l : ℝ => ∫⁻ x, ENNReal.ofReal
      ((U l x - g x)^2)) atTop (𝓝 0)) :
    ∃ B : ℝ, ∀ᶠ l : ℝ in atTop, ∀ R : ℝ, 1 ≤ R →
      IntegrableOn (U l) (Icc (-R) R) ∧ (∫ x in Icc (-R) R, |U l x|) ≤ B*R := by
  let W := ∫ x, (g x)^2
  have wn : 0 ≤ W := integral_nonneg (fun _ => sq_nonneg _)
  refine ⟨3+W, ?_⟩
  filter_upwards [ENNReal.tendsto_nhds_zero.mp hl 1 one_pos] with l hv
  let v := fun x => (U l x - g x)^2
  have vn : 0 ≤ᵐ[volume] v := Eventually.of_forall fun _ => sq_nonneg _
  have vi : Integrable v := by
    refine ⟨(((hm l).sub hg.1).aemeasurable.pow_const 2).aestronglyMeasurable, ?_⟩
    exact (hasFiniteIntegral_iff_ofReal vn).mpr (lt_of_le_of_lt hv ENNReal.one_lt_top)
  have vb : (∫ x, v x) ≤ 1 := by
    apply (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp
    rw [ofReal_integral_eq_lintegral_ofReal vi vn, ENNReal.ofReal_one]
    exact hv
  intro R hr
  let X := Icc (-R) R
  let H := fun x => 1 + v x + (g x)^2
  have ci : IntegrableOn (fun _ : ℝ => (1:ℝ)) X :=
    integrableOn_const measure_Icc_lt_top.ne
  have hi : IntegrableOn H X := (ci.add vi.integrableOn).add hg.integrable_sq.integrableOn
  have cap (x : ℝ) : |U l x| ≤ H x := by
    dsimp only [H,v]
    apply abs_le.mpr
    constructor <;> nlinarith only [sq_nonneg (U l x - 2 * g x),
      sq_nonneg (U l x + 1),sq_nonneg (U l x - 1)]
  have ui : IntegrableOn (U l) X := by
    apply hi.mono' (hm l).restrict
    filter_upwards with x
    rw [Real.norm_eq_abs]
    exact cap x
  refine ⟨ui, ?_⟩
  calc
    _ ≤ ∫ x in X, H x := integral_mono ui.abs hi cap
    _ = 2*R + (∫ x in X, v x) + (∫ x in X, (g x)^2) := by
      dsimp only [H]
      rw [integral_add (f:=fun x => 1 + v x) (ci.add vi.integrableOn) hg.integrable_sq.integrableOn,
        integral_add ci vi.integrableOn, setIntegral_const, smul_eq_mul, mul_one]
      rw [show volume.real X = 2*R by
        unfold X
        rw [Real.volume_real_Icc_of_le (by linarith : -R ≤ R)]
        ring]
    _ ≤ 2*R + 1 + W := by
      have a := setIntegral_le_integral (s:=X) vi vn
      have b := setIntegral_le_integral (s:=X) hg.integrable_sq
        (Eventually.of_forall fun _ => sq_nonneg _)
      exact add_le_add (add_le_add le_rfl (a.trans vb)) b
    _ ≤ (3+W)*R := by nlinarith only [hr, mul_nonneg wn (sub_nonneg.mpr hr)]

/-- Transfer only on the set where f is nonnegative. This suffices for
the requested affine word of length zero. -/
theorem transfer_positive (f : ℝ → ℝ) (fm : Measurable f) (U : ℝ → ℝ → ℝ)
    (B : ℝ)
    (hb : ∀ᶠ l : ℝ in atTop, ∀ R : ℝ, 1 ≤ R →
      IntegrableOn (U l) (Icc (-R) R) ∧ (∫ x in Icc (-R) R, |U l x|) ≤ B*R)
    (lift : ∀ (R D : ℝ) (E : Set ℝ), MeasurableSet E → E ⊆ Icc (-R) R →
      (∀ᶠ l : ℝ in atTop, IntegrableOn (U l) E ∧ (∫ x in E, U l x) ≤ D) →
      (∫ t in E, f t) ≤ D)
    (R : ℝ) (hr : 1 ≤ R) : (∫ t in Icc (-R) R, max (f t) 0) ≤ B*R := by
  let S := {t : ℝ | 0 ≤ f t}
  let X := Icc (-R) R
  have sm : MeasurableSet S := measurableSet_le measurable_const fm
  have eq : (fun t => max (f t) 0) = S.indicator f := by
    funext t
    by_cases ht : t ∈ S
    · exact (max_eq_left (show 0 ≤ f t from ht)).trans (indicator_of_mem ht f).symm
    · have h : f t ≤ 0 := le_of_not_ge ht
      exact (max_eq_right h).trans (indicator_of_notMem ht f).symm
  rw [eq, setIntegral_indicator sm]
  apply lift R (B*R) (X ∩ S) (measurableSet_Icc.inter sm) inter_subset_left
  filter_upwards [hb] with l hl
  obtain ⟨ui,ub⟩ := hl R hr
  have v : IntegrableOn (U l) (X ∩ S) := ui.mono_set inter_subset_left
  refine ⟨v, ?_⟩
  calc
    _ ≤ ∫ x in X ∩ S, |U l x| := integral_mono v v.abs (fun _ => le_abs_self _)
    _ ≤ ∫ x in X, |U l x| :=
      integral_mono_measure (Measure.restrict_mono inter_subset_left le_rfl)
        (Eventually.of_forall fun _ => abs_nonneg _) ui.abs
    _ ≤ B*R := ub

theorem main : H1 → H2 → H3 → OMA.R_mo_359854_R1_H2_R1.H2 := by
  intro h₁ h₂ h₃ K f g km kp ki k1 fm fl ci g2 lim
  have he := h₁ K f g km kp ki k1 fm fl ci g2 lim
  have base : Integrable (fun t => K (-t) * f t) := by
    simpa using ci 1 one_pos 0
  have band := band_estimate K f km kp fm base he
  let U := fun l x : ℝ => ∫ t, l * K (l * (x - t)) * f t
  have um (l : ℝ) : AEStronglyMeasurable (U l) volume := by
    have m : Measurable (fun p : ℝ × ℝ => l * K (l * (p.1 - p.2)) * f p.2) := by fun_prop
    exact m.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  obtain ⟨B,hB⟩ := transform_budget U g um g2 lim
  obtain ⟨m,d,C,hd,hc,step⟩ := h₂ K f km kp ki k1 fm fl ci band ⟨B,hB⟩
  have tests := signed_tests f fl m d C hc step
  have lift := h₃ K f km kp ki k1 fm fl ci band ⟨m,d,2*C,hd,tests⟩
  refine ⟨[], by simp, 1, Or.inl rfl, B, ?_⟩
  intro R hr
  simpa using transfer_positive f fm U B hB lift R hr

end OMA.R_mo_359854_R1_H2_R1_H2_R1
