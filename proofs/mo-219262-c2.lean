import OMAStatements.S_mo_219262_c2
import Mathlib

open MeasureTheory ProbabilityTheory Filter Topology OMA.S_mo_219262_c2

namespace OMA.P_mo_219262_c2

lemma integral_unif {Ω : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (T : Finset Ω)
    (g : Ω → ℂ) : ∫ x, g x ∂(uniformOn (T : Set Ω)) = (T.card : ℂ)⁻¹ * ∑ x ∈ T, g x := by
  have hT : MeasurableSet (T : Set Ω) := T.measurableSet
  rw [uniformOn, ProbabilityTheory.cond, integral_smul_measure]
  have hi : IntegrableOn g (T : Set Ω) Measure.count := by
    have e : (T : Set Ω) = ⋃ x ∈ T, {x} := by ext; simp
    rw [e, integrableOn_finset_iUnion]
    intro x _
    exact integrableOn_singleton (hx := by rw [Measure.count_singleton]; exact ENNReal.one_lt_top)
  rw [setIntegral_finset T hi]
  simp [Measure.real]

lemma cube_eq (N : ℕ) : (Set.univ.pi fun _ : Fin N => ({-1, 1} : Set ℝ)) =
    ((Fintype.piFinset fun _ : Fin N => ({-1, 1} : Finset ℝ) : Finset (Fin N → ℝ)) : Set (Fin N → ℝ)) := by
  ext x; simp [Set.mem_pi]

instance (N : ℕ) : IsProbabilityMeasure (signLaw N) := by
  unfold signLaw
  apply isProbabilityMeasure_uniformOn
  · rw [cube_eq]; exact Finset.finite_toSet _
  · exact ⟨fun _ => 1, by simp [Set.mem_pi]⟩

lemma integral_sign (N : ℕ) (c : Fin N → ℝ) :
    ∫ s, Complex.exp (((∑ k, c k * s k : ℝ) : ℂ) * Complex.I) ∂(signLaw N) =
      ((∏ k, Real.cos (c k) : ℝ) : ℂ) := by
  unfold signLaw
  rw [cube_eq, integral_unif]
  have h1 : ∀ s : Fin N → ℝ, Complex.exp (((∑ k, c k * s k : ℝ) : ℂ) * Complex.I) =
      ∏ k, Complex.exp (((c k * s k : ℝ) : ℂ) * Complex.I) := by
    intro s
    rw [← Complex.exp_sum, Complex.ofReal_sum, Finset.sum_mul]
  simp_rw [h1]
  rw [← Finset.prod_univ_sum (fun _ : Fin N => ({-1, 1} : Finset ℝ))
    (fun k x => Complex.exp (((c k * x : ℝ) : ℂ) * Complex.I))]
  have h2 : ∀ k, ∑ x ∈ ({-1, 1} : Finset ℝ), Complex.exp (((c k * x : ℝ) : ℂ) * Complex.I) =
      2 * Complex.cos (c k) := by
    intro k
    rw [Finset.sum_pair (by norm_num), Complex.cos]
    push_cast
    ring_nf
  simp_rw [h2]
  rw [Finset.prod_mul_distrib, Fintype.card_piFinset]
  have h3 : ({-1, 1} : Finset ℝ).card = 2 := Finset.card_pair (by norm_num)
  simp [h3]

lemma cos_sub_exp {x : ℝ} (hx : |x| ≤ 1) : |Real.cos x - Real.exp (-(x ^ 2 / 2))| ≤ x ^ 4 := by
  have h1 := Real.cos_bound hx
  have hx2 : x ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
  have h2 := Real.abs_exp_sub_one_sub_id_le (x := -(x ^ 2 / 2)) (by
    rw [abs_neg, abs_of_nonneg (by positivity)]; linarith)
  have h4 : |x| ^ 4 = x ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
  rw [h4] at h1
  rw [abs_le] at *
  constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2, sq_nonneg (x ^ 2)]

lemma prod_sub {ι : Type*} (T : Finset ι) (a b : ι → ℝ) (ha : ∀ i, |a i| ≤ 1) (hb : ∀ i, |b i| ≤ 1) :
    |∏ i ∈ T, a i - ∏ i ∈ T, b i| ≤ ∑ i ∈ T, |a i - b i| := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert i T hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    have e : a i * ∏ i ∈ T, a i - b i * ∏ i ∈ T, b i =
        (a i - b i) * ∏ i ∈ T, a i + b i * (∏ i ∈ T, a i - ∏ i ∈ T, b i) := by ring
    have hp : |∏ i ∈ T, a i| ≤ 1 := by
      rw [Finset.abs_prod]
      exact Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun i _ => ha i)
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hp
    · rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (hb i)).trans ih

lemma prod_cos {ι : Type*} (T : Finset ι) (x : ι → ℝ) (hx : ∀ i, |x i| ≤ 1) :
    |∏ i ∈ T, Real.cos (x i) - Real.exp (-((∑ i ∈ T, x i ^ 2) / 2))| ≤ ∑ i ∈ T, x i ^ 4 := by
  have : Real.exp (-((∑ i ∈ T, x i ^ 2) / 2)) = ∏ i ∈ T, Real.exp (-(x i ^ 2 / 2)) := by
    rw [← Real.exp_sum, Finset.sum_neg_distrib, Finset.sum_div]
  rw [this]
  refine (prod_sub T _ _ (fun i => Real.abs_cos_le_one _) (fun i => ?_)).trans
    (Finset.sum_le_sum fun i _ => cos_sub_exp (hx i))
  rw [abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg (x i)])

noncomputable def ze (N : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / N)

lemma ze_norm (N : ℕ) : ‖ze N‖ = 1 := by
  unfold ze
  rw [show (2 * Real.pi * Complex.I / N : ℂ) = ((2 * Real.pi / N : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma ze_conj (N : ℕ) (hN : N ≠ 0) (j : ℕ) (hj : j ≤ N) (k : ℕ) :
    (starRingEnd ℂ) (ze N ^ (j * k)) = ze N ^ ((N - j) * k) := by
  have h1 : ze N ^ N = 1 := (Complex.isPrimitiveRoot_exp N hN).pow_eq_one
  have h2 : ze N ^ (j * k) * ze N ^ ((N - j) * k) = 1 := by
    rw [← pow_add, ← add_mul, Nat.add_sub_cancel' hj, pow_mul, h1, one_pow]
  have h3 : ‖ze N ^ (j * k)‖ = 1 := by rw [norm_pow, ze_norm, one_pow]
  rw [← Complex.inv_eq_conj h3]
  exact inv_eq_of_mul_eq_one_right h2

lemma ze_sum (N d : ℕ) (hN : N ≠ 0) (hd : ¬ N ∣ d) : ∑ k : Fin N, ze N ^ (d * (k : ℕ)) = 0 := by
  have hp : IsPrimitiveRoot (ze N) N := Complex.isPrimitiveRoot_exp N hN
  rw [Fin.sum_univ_eq_sum_range (fun k => ze N ^ (d * k)) N]
  simp_rw [pow_mul]
  have h1 : ze N ^ d ≠ 1 := fun h => hd ((hp.pow_eq_one_iff_dvd d).1 h)
  rw [geom_sum_eq h1, ← pow_mul, mul_comm, pow_mul, hp.pow_eq_one, one_pow, sub_self, zero_div]

/-- The coefficient of `s k`, before normalisation. -/
noncomputable def co (N q q' : ℕ) (u v : ℂ) (k : Fin N) : ℝ :=
  (ze N ^ (q * (k : ℕ)) * (starRingEnd ℂ) u + ze N ^ (q' * (k : ℕ)) * (starRingEnd ℂ) v).re

lemma co_abs (N q q' : ℕ) (u v : ℂ) (k : Fin N) : |co N q q' u v k| ≤ ‖u‖ + ‖v‖ := by
  refine (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans ?_)
  simp [ze_norm]

lemma co_sq (N q q' : ℕ) (u v : ℂ) (hq : q ∈ Finset.Icc 1 ((N - 1) / 2))
    (hq' : q' ∈ Finset.Icc 1 ((N - 1) / 2)) (hne : q ≠ q') :
    ∑ k, co N q q' u v k ^ 2 = N * (‖u‖ ^ 2 + ‖v‖ ^ 2) / 2 := by
  rw [Finset.mem_Icc] at hq hq'
  have hN : N ≠ 0 := by omega
  have nd : ∀ d, 0 < d → d < N → ¬ N ∣ d := fun d h1 h2 h => by
    have := Nat.le_of_dvd h1 h; omega
  have s1 := ze_sum N (2 * q) hN (nd _ (by omega) (by omega))
  have s2 := ze_sum N (q + q') hN (nd _ (by omega) (by omega))
  have s3 := ze_sum N (2 * q') hN (nd _ (by omega) (by omega))
  have s4 : ∑ k : Fin N, ze N ^ (q * (k : ℕ)) * (starRingEnd ℂ) (ze N ^ (q' * (k : ℕ))) = 0 := by
    simp_rw [ze_conj N hN q' (by omega), ← pow_add, ← add_mul]
    apply ze_sum N _ hN
    rcases lt_or_gt_of_ne hne with h | h
    · exact nd _ (by omega) (by omega)
    · intro hd
      have : q + (N - q') = N + (q - q') := by omega
      rw [this, Nat.dvd_add_right (dvd_refl N)] at hd
      exact nd _ (by omega) (by omega) hd
  have key : ∀ k : Fin N, co N q q' u v k ^ 2 = (‖u‖ ^ 2 + ‖v‖ ^ 2) / 2 +
      ((ze N ^ (2 * q * (k : ℕ)) * (starRingEnd ℂ) u ^ 2 +
        2 * (ze N ^ ((q + q') * (k : ℕ)) * ((starRingEnd ℂ) u * (starRingEnd ℂ) v)) +
        ze N ^ (2 * q' * (k : ℕ)) * (starRingEnd ℂ) v ^ 2) / 2 +
        ze N ^ (q * (k : ℕ)) * (starRingEnd ℂ) (ze N ^ (q' * (k : ℕ))) *
          ((starRingEnd ℂ) u * v)).re := by
    intro k
    have na : ‖ze N ^ (q * (k : ℕ))‖ ^ 2 = 1 := by rw [norm_pow, ze_norm]; simp
    have nb : ‖ze N ^ (q' * (k : ℕ))‖ ^ 2 = 1 := by rw [norm_pow, ze_norm]; simp
    have e1 : ze N ^ (2 * q * (k : ℕ)) = (ze N ^ (q * (k : ℕ))) ^ 2 := by
      rw [← pow_mul]; congr 1; ring
    have e2 : ze N ^ (2 * q' * (k : ℕ)) = (ze N ^ (q' * (k : ℕ))) ^ 2 := by
      rw [← pow_mul]; congr 1; ring
    have e3 : ze N ^ ((q + q') * (k : ℕ)) = ze N ^ (q * (k : ℕ)) * ze N ^ (q' * (k : ℕ)) := by
      rw [← pow_add]; congr 1; ring
    unfold co
    rw [e1, e2, e3]
    generalize ze N ^ (q * (k : ℕ)) = a at *
    generalize ze N ^ (q' * (k : ℕ)) = b at *
    obtain ⟨a1, a2⟩ := a
    obtain ⟨b1, b2⟩ := b
    obtain ⟨u1, u2⟩ := u
    obtain ⟨v1, v2⟩ := v
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_mk] at na nb
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_mk, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_mk]
    simp [pow_two]
    linear_combination ((u1 * u1 + u2 * u2) / 2) * na + ((v1 * v1 + v2 * v2) / 2) * nb
  simp_rw [key]
  rw [Finset.sum_add_distrib, ← Complex.re_sum]
  have : ∑ k : Fin N, ((ze N ^ (2 * q * (k : ℕ)) * (starRingEnd ℂ) u ^ 2 +
        2 * (ze N ^ ((q + q') * (k : ℕ)) * ((starRingEnd ℂ) u * (starRingEnd ℂ) v)) +
        ze N ^ (2 * q' * (k : ℕ)) * (starRingEnd ℂ) v ^ 2) / 2 +
        ze N ^ (q * (k : ℕ)) * (starRingEnd ℂ) (ze N ^ (q' * (k : ℕ))) *
          ((starRingEnd ℂ) u * v)) = 0 := by
    rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul,
      s1, s2, s3, s4]
    simp
  rw [this]
  simp
  ring

/-! The Gaussian limit. -/

noncomputable def gam : Measure ℂ :=
  ((gaussianReal 0 (1 / 2)).prod (gaussianReal 0 (1 / 2))).map Complex.measurableEquivRealProd.symm

instance : IsProbabilityMeasure gam := by
  unfold gam
  exact Measure.isProbabilityMeasure_map Complex.measurableEquivRealProd.symm.measurable.aemeasurable

lemma gam_ac : gam ≪ volume := by
  have h1 : gaussianReal 0 (1 / 2) ≪ volume := gaussianReal_absolutelyContinuous 0 (by norm_num)
  have h2 := (h1.prod h1).map Complex.measurableEquivRealProd.symm.measurable
  have h3 := (Complex.volume_preserving_equiv_real_prod.symm).map_eq
  unfold gam
  rw [← h3]
  exact h2

lemma gam_charFun (t : ℂ) : charFun gam t = Complex.exp (-(‖t‖ ^ 2 / 4 : ℝ)) := by
  rw [charFun_apply, gam, integral_map_equiv]
  have h : ∀ p : ℝ × ℝ, Complex.exp ((inner ℝ (Complex.measurableEquivRealProd.symm p) t : ℝ) * Complex.I) =
      Complex.exp (t.re * p.1 * Complex.I) * Complex.exp (t.im * p.2 * Complex.I) := by
    intro p
    rw [← Complex.exp_add]
    congr 1
    simp [Complex.inner, Complex.measurableEquivRealProd]
    ring
  simp_rw [h]
  rw [integral_prod_mul (fun x : ℝ => Complex.exp (t.re * x * Complex.I))
    (fun x : ℝ => Complex.exp (t.im * x * Complex.I)), ← charFun_apply_real, ← charFun_apply_real,
    charFun_gaussianReal, charFun_gaussianReal, ← Complex.exp_add]
  congr 1
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  push_cast
  ring

abbrev E2 := WithLp 2 (ℂ × ℂ)

noncomputable def Gam : ProbabilityMeasure E2 :=
  ⟨(gam.prod gam).map (WithLp.toLp 2), Measure.isProbabilityMeasure_map (by fun_prop)⟩

noncomputable def pr (N q q' : ℕ) (s : Fin N → ℝ) : E2 := WithLp.toLp 2 (sHat N q s, sHat N q' s)

lemma pr_meas (N q q' : ℕ) : Measurable (pr N q q') := by
  unfold pr sHat; fun_prop

noncomputable def lw (N q q' : ℕ) : ProbabilityMeasure E2 :=
  ⟨(signLaw N).map (pr N q q'), Measure.isProbabilityMeasure_map (pr_meas N q q').aemeasurable⟩

lemma inner_sHat (N q : ℕ) (s : Fin N → ℝ) (u : ℂ) : inner ℝ (sHat N q s) u =
    ∑ k : Fin N, (ze N ^ (q * (k : ℕ)) * (starRingEnd ℂ) u).re / Real.sqrt N * s k := by
  have h1 : inner ℝ (sHat N q s) u = (sHat N q s * (starRingEnd ℂ) u).re := by
    simp [Complex.inner]
    ring
  have h2 : sHat N q s * (starRingEnd ℂ) u = ∑ k : Fin N,
      ((s k / Real.sqrt N : ℝ) : ℂ) * (ze N ^ (q * (k : ℕ)) * (starRingEnd ℂ) u) := by
    unfold sHat
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← ze]
    push_cast
    ring
  rw [h1, h2, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Complex.re_ofReal_mul]
  ring

lemma lw_charFun (N q q' : ℕ) (t : E2) : charFun (lw N q q' : Measure E2) t =
    ((∏ k, Real.cos (co N q q' t.ofLp.1 t.ofLp.2 k / Real.sqrt N) : ℝ) : ℂ) := by
  rw [← integral_sign, charFun_apply]
  change ∫ x, _ ∂((signLaw N).map (pr N q q')) = _
  rw [integral_map (pr_meas N q q').aemeasurable (by fun_prop)]
  congr 1
  ext s
  congr 3
  rw [WithLp.prod_inner_apply]
  change inner ℝ (sHat N q s) t.ofLp.1 + inner ℝ (sHat N q' s) t.ofLp.2 = _
  rw [inner_sHat, inner_sHat, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [co, Complex.add_re]
  ring

lemma lw_tendsto (φ q q' : ℕ → ℕ) (hφ : Tendsto φ atTop atTop)
    (hq : ∀ n, q n ∈ Finset.Icc 1 ((φ n - 1) / 2)) (hq' : ∀ n, q' n ∈ Finset.Icc 1 ((φ n - 1) / 2))
    (hne : ∀ n, q n ≠ q' n) : Tendsto (fun n => lw (φ n) (q n) (q' n)) atTop (𝓝 Gam) := by
  apply ProbabilityMeasure.tendsto_of_tendsto_charFun
  intro t
  set u := t.ofLp.1
  set v := t.ofLp.2
  have hG : charFun (Gam : Measure E2) t =
      ((Real.exp (-(((‖u‖ ^ 2 + ‖v‖ ^ 2) / 2) / 2)) : ℝ) : ℂ) := by
    change charFun ((gam.prod gam).map (WithLp.toLp 2)) t = _
    rw [charFun_prod, gam_charFun, gam_charFun, ← Complex.exp_add]
    push_cast
    congr 1
    ring
  rw [hG]
  simp_rw [lw_charFun]
  refine (Complex.continuous_ofReal.tendsto _).comp ?_
  set C := ‖u‖ + ‖v‖
  have hC : 0 ≤ C := by positivity
  have hφr : Tendsto (fun n => (φ n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hφ
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
    (hφr.const_div_atTop (C ^ 4))
  filter_upwards [hφr.eventually_ge_atTop (C ^ 2), hφr.eventually_gt_atTop 0] with n hn hn0
  have hs : 0 < Real.sqrt (φ n) := Real.sqrt_pos.2 hn0
  have hss : Real.sqrt (φ n) ^ 2 = φ n := Real.sq_sqrt hn0.le
  have hb : ∀ k, |co (φ n) (q n) (q' n) u v k / Real.sqrt (φ n)| ≤ C / Real.sqrt (φ n) := by
    intro k
    rw [abs_div, abs_of_pos hs]
    gcongr
    exact co_abs _ _ _ _ _ _
  have hb1 : C / Real.sqrt (φ n) ≤ 1 := by
    rw [div_le_one hs]; exact Real.le_sqrt_of_sq_le hn
  have h1 := prod_cos Finset.univ (fun k => co (φ n) (q n) (q' n) u v k / Real.sqrt (φ n))
    (fun k => (hb k).trans hb1)
  have h2 : ∑ k, (co (φ n) (q n) (q' n) u v k / Real.sqrt (φ n)) ^ 2 = (‖u‖ ^ 2 + ‖v‖ ^ 2) / 2 := by
    simp_rw [div_pow]
    rw [← Finset.sum_div, co_sq _ _ _ _ _ (hq n) (hq' n) (hne n), hss]
    field_simp
  rw [h2] at h1
  rw [Real.dist_eq]
  refine h1.trans ?_
  calc ∑ k, (co (φ n) (q n) (q' n) u v k / Real.sqrt (φ n)) ^ 4
      ≤ ∑ k : Fin (φ n), C ^ 4 / (φ n : ℝ) ^ 2 := by
        refine Finset.sum_le_sum fun k _ => ?_
        have e : C ^ 4 / (φ n : ℝ) ^ 2 = (C / Real.sqrt (φ n)) ^ 4 := by
          rw [div_pow, show Real.sqrt (φ n) ^ 4 = (Real.sqrt (φ n) ^ 2) ^ 2 by ring, hss]
        rw [e, ← Even.pow_abs (by decide : Even 4)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hb k) 4
    _ = C ^ 4 / φ n := by
        simp
        field_simp

/-- Every set is null-measurable for a law of finite support. -/
lemma lw_apply (N q q' : ℕ) (E : Set E2) :
    (lw N q q' : Measure E2) E = signLaw N (pr N q q' ⁻¹' E) := by
  change ((signLaw N).map (pr N q q')) E = _
  set Q : Set (Fin N → ℝ) := Set.univ.pi fun _ => {-1, 1}
  have hQ : Q.Finite := by simp only [Q]; rw [cube_eq]; exact Finset.finite_toSet _
  have hQ1 : signLaw N Qᶜ = 0 := by
    unfold signLaw
    rw [uniformOn_eq_zero_iff hQ]
    simp [Q]
  refine Measure.map_apply₀ (pr_meas N q q').aemeasurable ?_
  have hF : (pr N q q' '' Q).Finite := hQ.image _
  refine NullMeasurableSet.congr (s := E ∩ pr N q q' '' Q)
    (hF.subset Set.inter_subset_right).measurableSet.nullMeasurableSet ?_
  have : ∀ᵐ x ∂((signLaw N).map (pr N q q')), x ∈ pr N q q' '' Q := by
    rw [ae_map_iff (p := fun x => x ∈ pr N q q' '' Q) (pr_meas N q q').aemeasurable hF.measurableSet]
    refine measure_mono_null ?_ hQ1
    intro s hs hsQ
    exact hs ⟨s, hsQ, rfl⟩
  filter_upwards [this] with x hx
  exact propext ⟨fun h => h.1, fun h => ⟨h, hx⟩⟩

lemma Gam_apply (E : Set (ℂ × ℂ)) :
    (Gam : Measure E2) (WithLp.ofLp ⁻¹' E) = (gam.prod gam) E := by
  change ((gam.prod gam).map (MeasurableEquiv.toLp 2 (ℂ × ℂ))) _ = _
  rw [MeasurableEquiv.map_apply]
  rfl

lemma box_tendsto (φ q q' : ℕ → ℕ)
    (h : Tendsto (fun n => lw (φ n) (q n) (q' n)) atTop (𝓝 Gam)) (A B : Set ℂ)
    (hA : volume (frontier A) = 0) (hB : volume (frontier B) = 0) :
    Tendsto (fun n => (signLaw (φ n)).real {s | sHat (φ n) (q n) s ∈ A ∧ sHat (φ n) (q' n) s ∈ B})
      atTop (𝓝 (gam.real A * gam.real B)) := by
  have hE : (Gam : Measure E2) (frontier (WithLp.ofLp ⁻¹' (A ×ˢ B))) = 0 := by
    have : frontier (WithLp.ofLp ⁻¹' (A ×ˢ B) : Set E2) = WithLp.ofLp ⁻¹' (frontier (A ×ˢ B)) :=
      ((WithLp.homeomorphProd 2 ℂ ℂ).preimage_frontier (A ×ˢ B)).symm
    rw [this, Gam_apply, frontier_prod_eq]
    refine measure_union_null ?_ ?_
    · rw [Measure.prod_prod, gam_ac hB, mul_zero]
    · rw [Measure.prod_prod, gam_ac hA, zero_mul]
  have h1 := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h hE
  rw [Gam_apply, Measure.prod_prod] at h1
  have h2 := (ENNReal.tendsto_toReal (by finiteness)).comp h1
  rw [ENNReal.toReal_mul] at h2
  refine h2.congr fun n => ?_
  simp only [Function.comp, lw_apply]
  rfl

lemma core (A B : Set ℂ) (hA : volume (frontier A) = 0) (hB : volume (frontier B) = 0)
    (ε : ℝ) (hε : 0 < ε) : ∀ᶠ N : ℕ in atTop,
      ∀ q ∈ Finset.Icc 1 ((N - 1) / 2), ∀ q' ∈ Finset.Icc 1 ((N - 1) / 2), q ≠ q' →
          |(signLaw N).real {s | sHat N q s ∈ A ∧ sHat N q' s ∈ B} -
            (signLaw N).real {s | sHat N q s ∈ A} * (signLaw N).real {s | sHat N q' s ∈ B}| < ε := by
  by_contra hcon
  rw [not_eventually] at hcon
  obtain ⟨φ, hφ, hbad⟩ := extraction_of_frequently_atTop hcon
  push Not at hbad
  choose q hq q' hq' hne hbad using hbad
  have h := lw_tendsto φ q q' hφ.tendsto_atTop hq hq' hne
  have h1 := box_tendsto φ q q' h A B hA hB
  have h2 := box_tendsto φ q q' h A Set.univ hA (by simp)
  have h3 := box_tendsto φ q q' h Set.univ B (by simp) hB
  simp only [Set.mem_univ, and_true, true_and, probReal_univ, mul_one, one_mul] at h2 h3
  have h4 := (h1.sub (h2.mul h3)).abs
  rw [sub_self, abs_zero] at h4
  exact absurd (ge_of_tendsto' h4 hbad) (not_le.2 hε)

end OMA.P_mo_219262_c2

theorem OMA.solution : type_of% @OMA.S_mo_219262_c2.main := by
  intro α _ f hf ε hε
  have h : ∀ᶠ N : ℕ in atTop, ∀ a b : α,
      ∀ q ∈ Finset.Icc 1 ((N - 1) / 2), ∀ q' ∈ Finset.Icc 1 ((N - 1) / 2), q ≠ q' →
          |(signLaw N).real {s | sHat N q s ∈ f ⁻¹' {a} ∧ sHat N q' s ∈ f ⁻¹' {b}} -
            (signLaw N).real {s | sHat N q s ∈ f ⁻¹' {a}} *
              (signLaw N).real {s | sHat N q' s ∈ f ⁻¹' {b}}| < ε :=
    eventually_all.2 fun a => eventually_all.2 fun b =>
      OMA.P_mo_219262_c2.core _ _ (hf a) (hf b) ε hε
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 h
  exact ⟨N₀, fun N _ hN q hq q' hq' hne a b => hN₀ N hN a b q hq q' hq' hne⟩
