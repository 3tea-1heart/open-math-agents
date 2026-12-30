import OMAStatements.S_mo_262560_c2

open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace OMA.P_mo_262560_c2

open OMA.S_mo_262560_c2

variable {n : ℕ}

lemma contOn (U : Mat n) (f : ℂ → ℂ) : ContinuousOn f (spectrum ℂ U) :=
  (Matrix.finite_spectrum U).continuousOn f

lemma split_half (k : ℂ) (hk : ‖k‖ ≤ 1) :
    ∃ u v : ℂ, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ k = (1 / 2 : ℂ) * (u + v) := by
  set b := Real.arccos ‖k‖ with hb
  refine ⟨Complex.exp ((Complex.arg k + b : ℝ) * Complex.I),
    Complex.exp ((Complex.arg k - b : ℝ) * Complex.I),
    Complex.norm_exp_ofReal_mul_I _, Complex.norm_exp_ofReal_mul_I _, ?_⟩
  have hc : Real.cos b = ‖k‖ := Real.cos_arccos (by linarith [norm_nonneg k]) hk
  have h1 : (‖k‖ : ℂ) = (Complex.exp (b * Complex.I) + Complex.exp (-b * Complex.I)) / 2 := by
    rw [← hc, Complex.ofReal_cos, Complex.cos]
  conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I k, h1]
  push_cast
  rw [add_mul, sub_mul, sub_eq_add_neg, Complex.exp_add, Complex.exp_add, neg_mul]
  ring

lemma cfc_unitary (U : Mat n) [IsStarNormal U] (g : ℂ → ℂ)
    (hg : ∀ z ∈ spectrum ℂ U, ‖g z‖ = 1) : cfc g U ∈ unitary (Mat n) := by
  rw [cfc_unitary_iff g U (hf := contOn U g)]
  intro z hz
  have := hg z hz
  rw [Complex.star_def, Complex.conj_mul', this]
  norm_num

lemma dom (N : Seminorm ℂ (Mat n)) (hN : IsUnitarilyInvariant N) (U : Mat n) [IsStarNormal U]
    (g h : ℂ → ℂ) (hgh : ∀ z ∈ spectrum ℂ U, ‖g z‖ ≤ ‖h z‖) :
    N (cfc g U) ≤ N (cfc h U) := by
  have key : ∀ z : ℂ, ∃ u v : ℂ, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧
      (‖g z‖ ≤ ‖h z‖ → g z = (1 / 2 : ℂ) * (u * h z + v * h z)) := by
    intro z
    by_cases hz : ‖g z‖ ≤ ‖h z‖
    · by_cases h0 : h z = 0
      · refine ⟨1, 1, by simp, by simp, fun _ => ?_⟩
        have : g z = 0 := by simpa [h0] using hz
        simp [this, h0]
      · obtain ⟨u, v, hu, hv, huv⟩ := split_half (g z / h z) (by
          rw [norm_div]; exact div_le_one_of_le₀ hz (norm_nonneg _))
        refine ⟨u, v, hu, hv, fun _ => ?_⟩
        rw [div_eq_iff h0] at huv
        rw [huv]; ring
    · exact ⟨1, 1, by simp, by simp, fun h => absurd h hz⟩
  choose u v hu hv huv using key
  have e : cfc g U = (1 / 2 : ℂ) • (cfc u U * cfc h U * 1 + cfc v U * cfc h U * 1) := by
    rw [mul_one, mul_one, ← cfc_mul u h U (contOn U _) (contOn U _),
      ← cfc_mul v h U (contOn U _) (contOn U _),
      ← cfc_add U (fun z => u z * h z) (fun z => v z * h z) (contOn U _) (contOn U _),
      ← cfc_const_mul (1 / 2 : ℂ) (fun z => u z * h z + v z * h z) U (contOn U _)]
    exact cfc_congr fun z hz => huv z (hgh z hz)
  rw [e, map_smul_eq_mul]
  have h1 := map_add_le_add N (cfc u U * cfc h U * 1) (cfc v U * cfc h U * 1)
  rw [hN _ (cfc_unitary U u fun z _ => hu z) 1 (one_mem _),
    hN _ (cfc_unitary U v fun z _ => hv z) 1 (one_mem _)] at h1
  have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [h2]; linarith

lemma normal_of_unitary {U : Mat n} (hU : U ∈ unitary (Mat n)) : IsStarNormal U :=
  ⟨by rw [Commute, SemiconjBy, Unitary.star_mul_self_of_mem hU, Unitary.mul_star_self_of_mem hU]⟩

lemma spec_norm {U : Mat n} (hU : U ∈ unitary (Mat n)) {z : ℂ} (hz : z ∈ spectrum ℂ U) :
    ‖z‖ = 1 := by
  simpa using spectrum.subset_circle_of_unitary hU hz

lemma core {A B : Mat n} (hA : A ∈ unitary (Mat n)) (hB : B ∈ unitary (Mat n)) (g : ℂ → ℂ)
    (hg : ∀ z ∈ spectrum ℂ (star A * B), ‖g z‖ = 1 ∧ ‖1 - g z‖ ≤ ‖1 - z‖ ∧ ‖z - g z‖ ≤ ‖1 - z‖) :
    A * cfc g (star A * B) ∈ unitary (Mat n) ∧
    ∀ N : Seminorm ℂ (Mat n), IsUnitarilyInvariant N →
      N (A - A * cfc g (star A * B)) ≤ N (A - B) ∧ N (B - A * cfc g (star A * B)) ≤ N (A - B) := by
  have hU : star A * B ∈ unitary (Mat n) := mul_mem (Unitary.star_mem hA) hB
  have : IsStarNormal (star A * B) := normal_of_unitary hU
  have hAB : A * (star A * B) = B := by
    rw [← mul_assoc, Unitary.mul_star_self_of_mem hA, one_mul]
  set U := star A * B with hUdef
  refine ⟨mul_mem hA (cfc_unitary U g fun z hz => (hg z hz).1), fun N hN => ?_⟩
  have e1 : cfc (fun z => 1 - g z) U = 1 - cfc g U := by
    rw [cfc_sub (fun _ => 1) g U (contOn U _) (contOn U _), cfc_const_one ℂ U]
  have e2 : cfc (fun z : ℂ => 1 - z) U = 1 - U := by
    rw [cfc_sub (fun _ : ℂ => (1 : ℂ)) (fun z => z) U (contOn U _) (contOn U _), cfc_const_one ℂ U,
      cfc_id' ℂ U]
  have e3 : cfc (fun z => z - g z) U = U - cfc g U := by
    rw [cfc_sub (fun z => z) g U (contOn U _) (contOn U _), cfc_id' ℂ U]
  have i : ∀ X : Mat n, N (A * X) = N X := fun X => by
    simpa using hN A hA 1 (one_mem _) X
  have f0 : A - B = A * (1 - U) := by rw [mul_sub, mul_one, hAB]
  have f1 : A - A * cfc g U = A * (1 - cfc g U) := by rw [mul_sub, mul_one]
  have f2 : B - A * cfc g U = A * (U - cfc g U) := by rw [mul_sub, hAB]
  rw [f0, f1, f2, i, i, i, ← e1, ← e2, ← e3]
  exact ⟨dom N hN U _ _ fun z hz => (hg z hz).2.1, dom N hN U _ _ fun z hz => (hg z hz).2.2⟩

lemma inv_eq {A : Mat n} (hA : A ∈ unitary (Mat n)) : A⁻¹ = star A :=
  Matrix.inv_eq_right_inv (Unitary.mul_star_self_of_mem hA)

/-! scalar facts -/

lemma norm_one_sub_exp (a : ℝ) : ‖1 - Complex.exp (a * Complex.I)‖ ^ 2 = 2 * (1 - Real.cos a) := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  nlinarith [Real.sin_sq_add_cos_sq a]

lemma geo_scalar {z : ℂ} (hz : ‖z‖ = 1) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    ‖Complex.exp ((t : ℂ) * Complex.log z)‖ = 1 ∧
    ‖1 - Complex.exp ((t : ℂ) * Complex.log z)‖ ≤ ‖1 - z‖ ∧
    ‖z - Complex.exp ((t : ℂ) * Complex.log z)‖ ≤ ‖1 - z‖ := by
  set a := Complex.arg z with ha
  have hl : Complex.log z = a * Complex.I := by
    apply Complex.ext <;> simp [Complex.log_re, Complex.log_im, hz, ha]
  have hz' : z = Complex.exp (a * Complex.I) := by
    have := Complex.norm_mul_exp_arg_mul_I z
    rw [hz] at this; simpa using this.symm
  have hpi : |a| ≤ Real.pi := Complex.abs_arg_le_pi z
  have mono : ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      ‖1 - Complex.exp ((s * a : ℝ) * Complex.I)‖ ≤ ‖1 - z‖ := by
    intro s hs hs1
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [hz', norm_one_sub_exp, norm_one_sub_exp, ← Real.cos_abs a, ← Real.cos_abs (s * a)]
    have : Real.cos |a| ≤ Real.cos |s * a| := by
      apply Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hpi
      rw [abs_mul, abs_of_nonneg hs]
      nlinarith [abs_nonneg a]
    linarith
  have e : (t : ℂ) * Complex.log z = (t * a : ℝ) * Complex.I := by rw [hl]; push_cast; ring
  rw [e]
  refine ⟨Complex.norm_exp_ofReal_mul_I _, mono t h0 h1, ?_⟩
  have e2 : z - Complex.exp ((t * a : ℝ) * Complex.I)
      = -(Complex.exp ((t * a : ℝ) * Complex.I) *
        (1 - Complex.exp (((1 - t) * a : ℝ) * Complex.I))) := by
    rw [mul_sub, ← Complex.exp_add]
    have : ((t * a : ℝ) : ℂ) * Complex.I + (((1 - t) * a : ℝ) : ℂ) * Complex.I
        = a * Complex.I := by push_cast; ring
    rw [this, ← hz']; ring
  rw [e2, norm_neg, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact mono (1 - t) (by linarith) (by linarith)

/-- the segment from 1 to z -/
noncomputable def w (t : ℝ) (z : ℂ) : ℂ := (1 - (t : ℂ)) + (t : ℂ) * z

lemma w_ne {z : ℂ} (hz : ‖z‖ = 1) (hz2 : ‖1 - z‖ < 2) (t : ℝ) : w t z ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [w, Complex.add_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re, Complex.mul_re,
    Complex.ofReal_im, Complex.zero_re, Complex.add_im, Complex.sub_im, Complex.one_im,
    Complex.mul_im, Complex.zero_im] at hre him
  have h1 : z.re * z.re + z.im * z.im = 1 := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm, hz]; norm_num
  have h2 : (1 - z.re) * (1 - z.re) + z.im * z.im < 4 := by
    have : ‖1 - z‖ ^ 2 < 4 := by nlinarith [norm_nonneg (1 - z)]
    rw [Complex.sq_norm, Complex.normSq_apply] at this
    simpa using this
  have h3 : t * z.im = 0 := by linarith
  rcases mul_eq_zero.1 h3 with h4 | h4
  · subst h4; norm_num at hre
  · rw [h4] at h1 h2
    have : (z.re - 1) * (z.re + 1) = 0 := by linarith
    rcases mul_eq_zero.1 this with h5 | h5
    · have : z.re = 1 := by linarith
      rw [this] at hre; linarith
    · have : z.re = -1 := by linarith
      rw [this] at h2; norm_num at h2

lemma real_ineq (c t m : ℝ) (hc : -1 ≤ c) (hc1 : c ≤ 1) (h0 : 0 ≤ t) (h1 : t ≤ 1) (hm : 0 < m)
    (hm2 : m ^ 2 = (1 - t) ^ 2 + 2 * t * (1 - t) * c + t ^ 2) : c * m ≤ (1 - t) + t * c := by
  have hm1 : m ≤ 1 := by
    have : 0 ≤ t * (1 - t) * (1 - c) := by
      apply mul_nonneg (mul_nonneg h0 (by linarith)); linarith
    nlinarith
  by_cases hc0 : 0 ≤ c
  · nlinarith [mul_nonneg hc0 (sub_nonneg.2 hm1), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hc1)]
  · push Not at hc0
    by_contra hcon
    push Not at hcon
    have hneg : (1 - t) + t * c < 0 := by nlinarith
    have hcm : c * m < 0 := mul_neg_of_neg_of_pos hc0 hm
    have h3 : (c * m) ^ 2 < ((1 - t) + t * c) ^ 2 := by
      nlinarith [mul_pos (sub_pos.2 hcon) (neg_pos.2 (add_neg hneg hcm))]
    have h4 : (c * m) ^ 2 - ((1 - t) + t * c) ^ 2 = (1 - c ^ 2) * (1 - t) * (-(1 - t) - 2 * t * c) := by
      rw [mul_pow, hm2]; ring
    have h5 : 0 ≤ (1 - c ^ 2) * (1 - t) * (-(1 - t) - 2 * t * c) := by
      apply mul_nonneg (mul_nonneg (by nlinarith) (by linarith))
      nlinarith
    linarith

lemma polar_scalar {z : ℂ} (hz : ‖z‖ = 1) (hz2 : ‖1 - z‖ < 2) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    ‖w t z * ((‖w t z‖⁻¹ : ℝ) : ℂ)‖ = 1 ∧
    ‖1 - w t z * ((‖w t z‖⁻¹ : ℝ) : ℂ)‖ ≤ ‖1 - z‖ ∧
    ‖z - w t z * ((‖w t z‖⁻¹ : ℝ) : ℂ)‖ ≤ ‖1 - z‖ := by
  have hw := w_ne hz hz2 t
  have hm : 0 < ‖w t z‖ := norm_pos_iff.2 hw
  have hzz : z.re * z.re + z.im * z.im = 1 := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm, hz]; norm_num
  have hwre : (w t z).re = (1 - t) + t * z.re := by simp [w]
  have hwim : (w t z).im = t * z.im := by simp [w]
  have hm2 : ‖w t z‖ ^ 2 = (1 - t) ^ 2 + 2 * t * (1 - t) * z.re + t ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hwre, hwim]
    linear_combination t ^ 2 * hzz
  have hc : -1 ≤ z.re := by nlinarith [mul_self_nonneg z.im]
  have hc1 : z.re ≤ 1 := by nlinarith [mul_self_nonneg z.im]
  have key1 := real_ineq z.re t _ hc hc1 h0 h1 hm hm2
  have key2 := real_ineq z.re (1 - t) ‖w t z‖ hc hc1 (by linarith) (by linarith) hm
    (by rw [hm2]; ring)
  set m := ‖w t z‖ with hmdef
  have hmm : m * m⁻¹ = 1 := mul_inv_cancel₀ hm.ne'
  have hmi : 0 < m⁻¹ := inv_pos.2 hm
  have n1 : ‖w t z * ((m⁻¹ : ℝ) : ℂ)‖ = 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hmi.le, ← hmdef, hmm]
  have nq : ((w t z).re * m⁻¹) * ((w t z).re * m⁻¹) + ((w t z).im * m⁻¹) * ((w t z).im * m⁻¹) = 1 := by
    have : ‖w t z * ((m⁻¹ : ℝ) : ℂ)‖ ^ 2 = 1 := by rw [n1]; norm_num
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.re_mul_ofReal, Complex.im_mul_ofReal] at this
    exact this
  refine ⟨n1, ?_, ?_⟩
  · refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      Complex.re_mul_ofReal, Complex.im_mul_ofReal]
    have : z.re ≤ (w t z).re * m⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hm, hwre]; exact key1
    nlinarith
  · refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      Complex.re_mul_ofReal, Complex.im_mul_ofReal]
    have h5 : z.re * (w t z).re + z.im * (w t z).im = (1 - (1 - t)) + (1 - t) * z.re := by
      rw [hwre, hwim]; linear_combination t * hzz
    have : z.re ≤ (z.re * (w t z).re + z.im * (w t z).im) * m⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hm, h5]; exact key2
    nlinarith

/-! the two paths as functions of `star A * B` -/

lemma geodesic_eq {A B : Mat n} (hA : A ∈ unitary (Mat n)) (hB : B ∈ unitary (Mat n)) (t : ℝ) :
    geodesic A B t = A * cfc (fun z => Complex.exp ((t : ℂ) * Complex.log z)) (star A * B) := by
  have hU : star A * B ∈ unitary (Mat n) := mul_mem (Unitary.star_mem hA) hB
  have : IsStarNormal (star A * B) := normal_of_unitary hU
  rw [geodesic, inv_eq hA, ← cfc_const_mul (t : ℂ) Complex.log _ (contOn _ _),
    ← CFC.complex_exp_eq_normedSpace_exp (cfc_predicate _ _),
    ← cfc_comp' Complex.exp (fun z => (t : ℂ) * Complex.log z) (star A * B)
      Complex.continuous_exp.continuousOn (contOn _ _)]

lemma near_spec {A B : Mat n} (hA : A ∈ unitary (Mat n)) (hAB : ‖A - B‖ < 2) {z : ℂ}
    (hz : z ∈ spectrum ℂ (star A * B)) : ‖1 - z‖ < 2 := by
  have h1 : (1 : ℂ) - z ∈ spectrum ℂ (algebraMap ℂ (Mat n) 1 - star A * B) := by
    rw [← spectrum.singleton_sub_eq]
    exact Set.sub_mem_sub rfl hz
  have hnt : Nontrivial (Mat n) := by
    by_contra hcon
    rw [not_nontrivial_iff_subsingleton] at hcon
    exact absurd hz (by rw [spectrum.of_subsingleton]; exact Set.notMem_empty _)
  have h2 := spectrum.norm_le_norm_of_mem h1
  have h3 : A - B = A * (algebraMap ℂ (Mat n) 1 - star A * B) := by
    rw [map_one, mul_sub, mul_one, ← mul_assoc, Unitary.mul_star_self_of_mem hA, one_mul]
  rw [h3, CStarRing.norm_mem_unitary_mul _ hA] at hAB
  exact h2.trans_lt hAB

lemma seg_eq {A B : Mat n} (hA : A ∈ unitary (Mat n)) (hB : B ∈ unitary (Mat n)) (t : ℝ) :
    (1 - (t : ℂ)) • A + (t : ℂ) • B = A * cfc (w t) (star A * B) := by
  have hU : star A * B ∈ unitary (Mat n) := mul_mem (Unitary.star_mem hA) hB
  have : IsStarNormal (star A * B) := normal_of_unitary hU
  have e : cfc (w t) (star A * B) = (1 - (t : ℂ)) • (1 : Mat n) + (t : ℂ) • (star A * B) := by
    unfold w
    rw [cfc_add _ (fun _ => 1 - (t : ℂ)) (fun z => (t : ℂ) * z) (contOn _ _) (contOn _ _),
      cfc_const _ _, cfc_const_mul_id _ _, Algebra.algebraMap_eq_smul_one]
  rw [e, mul_add, mul_smul_comm, mul_smul_comm, mul_one, ← mul_assoc,
    Unitary.mul_star_self_of_mem hA, one_mul]

lemma sqrt_seg {A B : Mat n} (hA : A ∈ unitary (Mat n)) (hB : B ∈ unitary (Mat n)) (t : ℝ) :
    CFC.sqrt (star (A * cfc (w t) (star A * B)) * (A * cfc (w t) (star A * B)))
      = cfc (fun z => ((‖w t z‖ : ℝ) : ℂ)) (star A * B) := by
  have hU : star A * B ∈ unitary (Mat n) := mul_mem (Unitary.star_mem hA) hB
  have : IsStarNormal (star A * B) := normal_of_unitary hU
  set U := star A * B with hUdef
  have e : star (A * cfc (w t) U) * (A * cfc (w t) U) = star (cfc (w t) U) * cfc (w t) U := by
    rw [star_mul, mul_assoc, ← mul_assoc (star A), Unitary.star_mul_self_of_mem hA, one_mul]
  apply CFC.sqrt_unique
  · rw [e, ← cfc_star, ← cfc_mul _ _ U (contOn U _) (contOn U _),
      ← cfc_mul _ _ U (contOn U _) (contOn U _)]
    refine cfc_congr fun z _ => ?_
    simp only [Complex.star_def, Complex.conj_mul']
    ring
  · exact cfc_nonneg fun z _ => by simp

lemma polar_eq {A B : Mat n} (hA : A ∈ unitary (Mat n)) (hB : B ∈ unitary (Mat n))
    (hAB : ‖A - B‖ < 2) (t : ℝ) :
    polarPath A B t = A * cfc (fun z => w t z * ((‖w t z‖⁻¹ : ℝ) : ℂ)) (star A * B) ∧
    IsUnit (CFC.sqrt (star ((1 - (t : ℂ)) • A + (t : ℂ) • B) * ((1 - (t : ℂ)) • A + (t : ℂ) • B)))
    := by
  have hU : star A * B ∈ unitary (Mat n) := mul_mem (Unitary.star_mem hA) hB
  have : IsStarNormal (star A * B) := normal_of_unitary hU
  have hinv : cfc (fun z => ((‖w t z‖ : ℝ) : ℂ)) (star A * B) *
      cfc (fun z => ((‖w t z‖⁻¹ : ℝ) : ℂ)) (star A * B) = 1 := by
    rw [← cfc_mul _ _ _ (contOn _ _) (contOn _ _), ← cfc_const_one ℂ (star A * B)]
    refine cfc_congr fun z hz => ?_
    have : ‖w t z‖ ≠ 0 := norm_ne_zero_iff.2 (w_ne (spec_norm hU hz) (near_spec hA hAB hz) t)
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ this, Complex.ofReal_one]
  constructor
  · rw [polarPath, polarUnitary, seg_eq hA hB, sqrt_seg hA hB, Matrix.inv_eq_right_inv hinv,
      mul_assoc, ← cfc_mul _ _ _ (contOn _ _) (contOn _ _)]
  · rw [seg_eq hA hB, sqrt_seg hA hB]
    exact (Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_det_of_right_inverse hinv)

lemma interp_geodesic {A B : Mat n} (hA : A ∈ unitary (Mat n)) (hB : B ∈ unitary (Mat n)) :
    Interpolates A B (geodesic A B) := by
  have hU : star A * B ∈ unitary (Mat n) := mul_mem (Unitary.star_mem hA) hB
  have : IsStarNormal (star A * B) := normal_of_unitary hU
  have hc : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → _ := fun t h0 h1 =>
    core hA hB (fun z => Complex.exp ((t : ℂ) * Complex.log z)) fun z hz =>
      geo_scalar (spec_norm hU hz) h0 h1
  refine ⟨?_, ?_, ?_, fun t ht => ?_, fun N hN ε hε t h0 h1 => ?_⟩
  · simp [geodesic]
  · rw [geodesic_eq hA hB]
    have : cfc (fun z => Complex.exp (((1 : ℝ) : ℂ) * Complex.log z)) (star A * B) = star A * B := by
      conv_rhs => rw [← cfc_id' ℂ (star A * B)]
      refine cfc_congr fun z hz => ?_
      have hz0 : z ≠ 0 := by
        rintro rfl; simpa using spec_norm hU hz
      simp [Complex.exp_log hz0]
    rw [this, ← mul_assoc, Unitary.mul_star_self_of_mem hA, one_mul]
  · apply Continuous.continuousOn
    unfold geodesic
    let _ : NormedAlgebra ℚ (Mat n) := NormedAlgebra.restrictScalars ℚ ℂ (Mat n)
    refine continuous_const.mul ((NormedSpace.exp_continuous).comp ?_)
    exact Continuous.smul Complex.continuous_ofReal continuous_const
  · rw [geodesic_eq hA hB]; exact (hc t ht.1 ht.2).1
  · rw [geodesic_eq hA hB]
    have := (hc t h0.le h1.le).2 N hN
    exact ⟨this.1.trans_lt hε, this.2.trans_lt hε⟩

lemma cont_polar : ContinuousOn (fun p : Mat n × Mat n × ℝ => polarPath p.1 p.2.1 p.2.2)
    (nearTriples n) := by
  have hM : Continuous (fun p : Mat n × Mat n × ℝ =>
      (1 - (p.2.2 : ℂ)) • p.1 + (p.2.2 : ℂ) • p.2.1) := by fun_prop
  have hs : ContinuousOn (fun p : Mat n × Mat n × ℝ =>
      CFC.sqrt (star ((1 - (p.2.2 : ℂ)) • p.1 + (p.2.2 : ℂ) • p.2.1) *
        ((1 - (p.2.2 : ℂ)) • p.1 + (p.2.2 : ℂ) • p.2.1))) (nearTriples n) :=
    CFC.continuousOn_sqrt.comp ((hM.star).mul hM).continuousOn
      fun p _ => star_mul_self_nonneg ((1 - (p.2.2 : ℂ)) • p.1 + (p.2.2 : ℂ) • p.2.1)
  unfold polarPath polarUnitary
  refine hM.continuousOn.mul fun p hp => ?_
  obtain ⟨u, hu⟩ := (polar_eq hp.1 hp.2.1 hp.2.2.1 p.2.2).2
  simp only [Matrix.nonsing_inv_eq_ringInverse]
  refine ContinuousAt.comp_continuousWithinAt (g := Ring.inverse) ?_ (hs p hp)
  simp only [← hu]
  exact NormedRing.inverse_continuousAt u

lemma cont_geodesic : ContinuousOn (fun p : Mat n × Mat n × ℝ => geodesic p.1 p.2.1 p.2.2)
    (nearTriples n) := by
  have hl : ContinuousOn (fun p : Mat n × Mat n × ℝ => cfc Complex.log (star p.1 * p.2.1))
      (nearTriples n) := by
    refine ContinuousOn.cfc_of_mem_nhdsSet (s := Complex.slitPlane) Complex.log
      ?_ ?_ ?_ ?_
    · exact Complex.isOpen_slitPlane.mem_nhdsSet.2 (Set.iUnion₂_subset fun p hp z hz => by
        have hU : star p.1 * p.2.1 ∈ unitary (Mat n) :=
          mul_mem (Unitary.star_mem hp.1) hp.2.1
        rw [Complex.mem_slitPlane_iff_arg]
        have hn := spec_norm hU hz
        have h2 := near_spec hp.1 hp.2.2.1 hz
        constructor
        · intro harg
          have := Complex.norm_mul_exp_arg_mul_I z
          rw [hn, harg, Complex.exp_pi_mul_I] at this
          rw [← this] at h2
          norm_num at h2
        · rintro rfl
          simp at hn)
    · exact Continuous.continuousOn (by fun_prop)
    · exact fun p hp => normal_of_unitary (mul_mem (Unitary.star_mem hp.1) hp.2.1)
    · exact fun z hz => (_root_.continuousAt_clog hz).continuousWithinAt
  have h2 : ContinuousOn (fun p : Mat n × Mat n × ℝ =>
      p.1 * NormedSpace.exp ((p.2.2 : ℂ) • cfc Complex.log (star p.1 * p.2.1))) (nearTriples n) := by
    let _ : NormedAlgebra ℚ (Mat n) := NormedAlgebra.restrictScalars ℚ ℂ (Mat n)
    refine continuousOn_fst.mul (NormedSpace.exp_continuous.comp_continuousOn ?_)
    exact (Complex.continuous_ofReal.comp (continuous_snd.comp continuous_snd)).continuousOn.smul hl
  refine h2.congr fun p hp => ?_
  simp only [geodesic, inv_eq hp.1]

lemma interp_polar {A B : Mat n} (hA : A ∈ unitary (Mat n)) (hB : B ∈ unitary (Mat n))
    (hAB : ‖A - B‖ < 2) : Interpolates A B (polarPath A B) := by
  have hU : star A * B ∈ unitary (Mat n) := mul_mem (Unitary.star_mem hA) hB
  have : IsStarNormal (star A * B) := normal_of_unitary hU
  have hc : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → _ := fun t h0 h1 =>
    core hA hB (fun z => w t z * ((‖w t z‖⁻¹ : ℝ) : ℂ)) fun z hz =>
      polar_scalar (spec_norm hU hz) (near_spec hA hAB hz) h0 h1
  refine ⟨?_, ?_, ?_, fun t ht => ?_, fun N hN ε hε t h0 h1 => ?_⟩
  · rw [(polar_eq hA hB hAB 0).1]
    have : cfc (fun z => w 0 z * ((‖w 0 z‖⁻¹ : ℝ) : ℂ)) (star A * B) = 1 := by
      rw [← cfc_const_one ℂ (star A * B)]
      exact cfc_congr fun z hz => by simp [w]
    rw [this, mul_one]
  · rw [(polar_eq hA hB hAB 1).1]
    have : cfc (fun z => w 1 z * ((‖w 1 z‖⁻¹ : ℝ) : ℂ)) (star A * B) = star A * B := by
      conv_rhs => rw [← cfc_id' ℂ (star A * B)]
      exact cfc_congr fun z hz => by simp [w, spec_norm hU hz]
    rw [this, ← mul_assoc, Unitary.mul_star_self_of_mem hA, one_mul]
  · exact cont_polar.comp (f := fun t : ℝ => (A, B, t)) (by fun_prop) fun t ht => ⟨hA, hB, hAB, ht⟩
  · rw [(polar_eq hA hB hAB t).1]; exact (hc t ht.1 ht.2).1
  · rw [(polar_eq hA hB hAB t).1]
    have := (hc t h0.le h1.le).2 N hN
    exact ⟨this.1.trans_lt hε, this.2.trans_lt hε⟩

end OMA.P_mo_262560_c2

theorem OMA.solution : type_of% @OMA.S_mo_262560_c2.main := by
  intro n
  exact ⟨fun A hA B hB => OMA.P_mo_262560_c2.interp_geodesic hA hB,
    fun A hA B hB hAB => OMA.P_mo_262560_c2.interp_polar hA hB hAB,
    OMA.P_mo_262560_c2.cont_geodesic, OMA.P_mo_262560_c2.cont_polar⟩
