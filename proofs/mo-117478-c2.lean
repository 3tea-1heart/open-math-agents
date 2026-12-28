import OMAStatements.S_mo_117478_c2
import Mathlib

namespace OMA.P_mo_117478_c2

open MeasureTheory Filter Topology OMA.S_mo_117478_c2
open scoped NNReal ENNReal ContDiff

variable {N : ℕ}

lemma norm_grad (φ : Space N → ℝ) (x : Space N) : ‖gradient φ x‖ = ‖fderiv ℝ φ x‖ := by
  simp [gradient]

lemma supp_grad (φ : Space N → ℝ) : Function.support (gradient φ) ⊆ tsupport φ := by
  intro x hx
  apply support_fderiv_subset ℝ
  intro h
  apply hx
  simp [gradient, h]

lemma cont_grad {φ : Space N → ℝ} (h : ContDiff ℝ ∞ φ) : Continuous (gradient φ) := by
  unfold gradient
  exact (LinearIsometryEquiv.continuous _).comp (h.continuous_fderiv (by simp))

lemma cs_grad {φ : Space N → ℝ} (h : HasCompactSupport φ) : HasCompactSupport (gradient φ) :=
  HasCompactSupport.of_support_subset_isCompact h (supp_grad φ)

/-- Admissibility tested on smooth compactly supported functions. -/
def adm (Ω : Set (Space N)) : Set ℝ≥0 :=
  {C | ∀ φ, IsTest Ω φ →
    eLpNorm φ 4 volume ^ 4 ≤ C * eLpNorm φ 2 volume * eLpNorm (gradient φ) 2 volume ^ 3}

lemma restr {Ω : Set (Space N)} {φ : Space N → ℝ} (h : IsTest Ω φ) (p : ℝ≥0∞) :
    eLpNorm φ p (volume.restrict Ω) = eLpNorm φ p volume :=
  eLpNorm_restrict_eq_of_support_subset ((subset_tsupport φ).trans h.2.2)

lemma restr_grad {Ω : Set (Space N)} {φ : Space N → ℝ} (h : IsTest Ω φ) (p : ℝ≥0∞) :
    eLpNorm (gradient φ) p (volume.restrict Ω) = eLpNorm (gradient φ) p volume :=
  eLpNorm_restrict_eq_of_support_subset ((supp_grad φ).trans h.2.2)

lemma memφ {Ω : Set (Space N)} {φ : Space N → ℝ} (h : IsTest Ω φ) (p : ℝ≥0∞) :
    MemLp φ p volume := h.1.continuous.memLp_of_hasCompactSupport h.2.1

lemma memg {Ω : Set (Space N)} {φ : Space N → ℝ} (h : IsTest Ω φ) (p : ℝ≥0∞) :
    MemLp (gradient φ) p volume := (cont_grad h.1).memLp_of_hasCompactSupport (cs_grad h.2.1)

lemma tendsto_norm {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F] {μ : Measure α}
    {f : ℕ → α → F} {g : α → F} (hf : ∀ n, MemLp (f n) 2 μ) (hg : MemLp g 2 μ)
    (h : Tendsto (fun n => eLpNorm (f n - g) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (f n) 2 μ) atTop (𝓝 (eLpNorm g 2 μ)) := by
  have h1 : ∀ n, eLpNorm (f n) 2 μ ≤ eLpNorm g 2 μ + eLpNorm (f n - g) 2 μ := fun n => by
    have := eLpNorm_add_le hg.1 ((hf n).1.sub hg.1) (p := 2) (by norm_num)
    simpa using this
  have h2 : ∀ n, eLpNorm g 2 μ - eLpNorm (f n - g) 2 μ ≤ eLpNorm (f n) 2 μ := fun n => by
    rw [tsub_le_iff_right]
    have := eLpNorm_sub_le (hf n).1 ((hf n).1.sub hg.1) (p := 2) (by norm_num)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ ?_ h2 h1
  · simpa using ENNReal.Tendsto.sub (tendsto_const_nhds (x := eLpNorm g 2 μ)) h
      (Or.inl hg.2.ne)
  · simpa using (tendsto_const_nhds (x := eLpNorm g 2 μ)).add h

lemma pow4 (a b : ℝ≥0∞) : a ^ 4 ≤ b ↔ a ≤ b ^ (1/4 : ℝ) := by
  rw [one_div, ENNReal.le_rpow_inv_iff (by norm_num)]
  rw [← ENNReal.rpow_natCast]
  norm_num

lemma adm_eq (Ω : Set (Space N)) : admissible Ω = adm Ω := by
  ext C
  constructor
  · intro h φ hφ
    have := h φ (gradient φ) ⟨(memφ hφ 2).restrict _, (memg hφ 2).restrict _, fun _ => φ,
      fun _ => hφ, by simp, by simp⟩
    rwa [restr hφ, restr hφ, restr_grad hφ] at this
  · rintro h u g ⟨hu, hg, φ, hφ, h1, h2⟩
    have m1 := tendsto_norm (fun n => (memφ (hφ n) 2).restrict Ω) hu h1
    have m2 := tendsto_norm (fun n => (memg (hφ n) 2).restrict Ω) hg h2
    obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num)
      (fun n => ((memφ (hφ n) 2).restrict Ω).1) hu.1 h1).exists_seq_tendsto_ae
    have key : ∀ n, eLpNorm (φ n) 4 (volume.restrict Ω) ≤
        (C * eLpNorm (φ n) 2 (volume.restrict Ω) *
          eLpNorm (gradient (φ n)) 2 (volume.restrict Ω) ^ 3) ^ (1/4 : ℝ) := fun n => by
      have := h (φ n) (hφ n)
      rw [restr (hφ n), restr (hφ n), restr_grad (hφ n)]
      exact (pow4 _ _).1 this
    have lim : Tendsto (fun n => (C * eLpNorm (φ n) 2 (volume.restrict Ω) *
          eLpNorm (gradient (φ n)) 2 (volume.restrict Ω) ^ 3) ^ (1/4 : ℝ)) atTop
        (𝓝 ((C * eLpNorm u 2 (volume.restrict Ω) *
          eLpNorm g 2 (volume.restrict Ω) ^ 3) ^ (1/4 : ℝ))) := by
      apply Tendsto.ennrpow_const
      apply ENNReal.Tendsto.mul
      · exact ENNReal.Tendsto.const_mul m1 (Or.inr ENNReal.coe_ne_top)
      · exact Or.inr (ENNReal.pow_ne_top hg.2.ne)
      · exact ENNReal.Tendsto.pow m2
      · exact Or.inr (ENNReal.mul_ne_top ENNReal.coe_ne_top hu.2.ne)
    have fat := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := 4)
      (fun n => ((memφ (hφ (ns n)) 2).restrict Ω).1) u hae
    have : eLpNorm u 4 (volume.restrict Ω) ≤ (C * eLpNorm u 2 (volume.restrict Ω) *
          eLpNorm g 2 (volume.restrict Ω) ^ 3) ^ (1/4 : ℝ) := by
      refine fat.trans ?_
      rw [← (lim.comp hns.tendsto_atTop).liminf_eq]
      exact liminf_le_liminf (Eventually.of_forall fun n => key (ns n))
    exact (pow4 _ _).2 this

lemma adm_ext (hN : 1 ≤ N) : adm (exterior N) = adm (Set.univ : Set (Space N)) := by
  ext C
  constructor
  · intro h φ hφ
    obtain ⟨K, hK⟩ := hφ.2.1.isBounded.exists_norm_le
    set a : Space N := EuclideanSpace.single ⟨0, hN⟩ (|K| + 2) with ha
    have hna : ‖a‖ = |K| + 2 := by
      rw [ha, PiLp.norm_single, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have mp : MeasurePreserving (fun x : Space N => x - a) volume volume :=
      measurePreserving_sub_right volume a
    set ψ : Space N → ℝ := fun x => φ (x - a) with hψ
    have ts : tsupport ψ ⊆ (fun x => x - a) ⁻¹' tsupport φ := by
      apply closure_minimal
      · intro x hx
        exact subset_tsupport φ hx
      · exact (isClosed_tsupport φ).preimage (by fun_prop)
    have hgr : gradient ψ = fun x => gradient φ (x - a) := by
      ext1 x
      simp only [gradient, hψ]
      simp_rw [sub_eq_add_neg]
      rw [fderiv_comp_add_right]
    have ht : IsTest (exterior N) ψ := by
      refine ⟨hφ.1.comp (by fun_prop), ?_, ?_⟩
      · exact hφ.2.1.comp_homeomorph (Homeomorph.subRight a)
      · intro x hx
        have h1 := hK _ (ts hx)
        have h2 : ‖a‖ ≤ ‖x‖ + ‖x - a‖ := by
          have := norm_sub_le x (x - a)
          simpa using this
        have := le_abs_self K
        change 1 < ‖x‖
        linarith
    have := h ψ ht
    rw [hgr] at this
    have e1 : ∀ p, eLpNorm ψ p volume = eLpNorm φ p volume := fun p =>
      eLpNorm_comp_measurePreserving (memφ hφ p).1 mp
    have e2 : eLpNorm (fun x => gradient φ (x - a)) 2 volume = eLpNorm (gradient φ) 2 volume :=
      eLpNorm_comp_measurePreserving (memg hφ 2).1 mp
    rwa [e1, e1, e2] at this
  · intro h φ hφ
    exact h φ ⟨hφ.1, hφ.2.1, Set.subset_univ _⟩

lemma interp {f : Space 3 → ℝ} (hf : AEStronglyMeasurable f volume) :
    eLpNorm f 4 volume ^ 4 ≤ eLpNorm f 2 volume * eLpNorm f 6 volume ^ 3 := by
  have e4 := eLpNorm_nnreal_pow_eq_lintegral (μ := volume) (f := f) (p := 4) (by norm_num)
  have e2 := eLpNorm_nnreal_pow_eq_lintegral (μ := volume) (f := f) (p := 2) (by norm_num)
  have e6 := eLpNorm_nnreal_pow_eq_lintegral (μ := volume) (f := f) (p := 6) (by norm_num)
  have H := ENNReal.lintegral_mul_le_Lp_mul_Lq volume (p := 2) (q := 2)
    (Real.HolderConjugate.two_two) (f := fun x => ‖f x‖ₑ) (g := fun x => ‖f x‖ₑ ^ 3)
    hf.enorm (hf.enorm.pow_const 3)
  have a1 : ∫⁻ x, ((fun x => ‖f x‖ₑ) * (fun x => ‖f x‖ₑ ^ 3)) x = eLpNorm f 4 volume ^ 4 := by
    have : eLpNorm f 4 volume ^ 4 = ∫⁻ x, ‖f x‖ₑ ^ 4 := by
      rw [← ENNReal.rpow_natCast]; simpa using e4
    rw [this]
    refine lintegral_congr fun x => ?_
    simp only [Pi.mul_apply]; ring
  have a2 : ∫⁻ x, ‖f x‖ₑ ^ (2:ℝ) = eLpNorm f 2 volume ^ (2:ℝ) := by
    simpa using e2.symm
  have a3 : ∫⁻ x, (‖f x‖ₑ ^ 3) ^ (2:ℝ) = (eLpNorm f 6 volume ^ 3) ^ (2:ℝ) := by
    have : eLpNorm f 6 volume ^ 6 = ∫⁻ x, ‖f x‖ₑ ^ 6 := by
      rw [← ENNReal.rpow_natCast]; simpa using e6
    rw [ENNReal.rpow_two, ← pow_mul, this]
    refine lintegral_congr fun x => ?_
    rw [ENNReal.rpow_two, ← pow_mul]
  rw [a1, a2, a3, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at H
  norm_num at H
  exact H

lemma adm_nonempty : (adm (Set.univ : Set (Space 3))).Nonempty := by
  refine ⟨SNormLESNormFDerivOfEqConst ℝ (volume : Measure (Space 3)) 2 ^ 3, fun φ hφ => ?_⟩
  have h6 := eLpNorm_le_eLpNorm_fderiv_of_eq (volume : Measure (Space 3)) (p := 2) (p' := 6)
    (hφ.1.of_le (by simp)) hφ.2.1 (by norm_num) (by simp) (by simp; norm_num)
  have e : eLpNorm (fderiv ℝ φ) 2 volume = eLpNorm (gradient φ) 2 volume :=
    eLpNorm_congr_norm_ae (Eventually.of_forall fun x => (norm_grad φ x).symm)
  have h6' : eLpNorm φ 6 volume ≤ SNormLESNormFDerivOfEqConst ℝ (volume : Measure (Space 3)) 2 *
      eLpNorm (gradient φ) 2 volume := by
    rw [← e]; exact_mod_cast h6
  refine (interp (memφ hφ 2).1).trans ?_
  calc _ ≤ eLpNorm φ 2 volume * (SNormLESNormFDerivOfEqConst ℝ (volume : Measure (Space 3)) 2 *
      eLpNorm (gradient φ) 2 volume) ^ 3 := by gcongr
    _ = _ := by push_cast; ring

lemma exists_test : ∃ φ : Space 3 → ℝ, IsTest Set.univ φ ∧ eLpNorm φ 4 volume ≠ 0 := by
  let f : ContDiffBump (0 : Space 3) := ⟨1, 2, by norm_num, by norm_num⟩
  refine ⟨f, ⟨f.contDiff, f.hasCompactSupport, Set.subset_univ _⟩, ?_⟩
  intro h
  rw [eLpNorm_eq_zero_iff f.continuous.aestronglyMeasurable (by norm_num)] at h
  have := (f.continuous.ae_eq_iff_eq volume continuous_const).1 h
  have h1 := f.one_of_mem_closedBall (x := 0) (by simp [f])
  have h2 : f 0 = 0 := congrFun this 0
  rw [h2] at h1
  exact zero_ne_one h1

lemma adm_closed : IsClosed (adm (Set.univ : Set (Space 3))) := by
  have : adm (Set.univ : Set (Space 3)) = ⋂ φ : Space 3 → ℝ, ⋂ _ : IsTest Set.univ φ,
      {C : ℝ≥0 | eLpNorm φ 4 volume ^ 4 ≤
        C * eLpNorm φ 2 volume * eLpNorm (gradient φ) 2 volume ^ 3} := by
    ext C; simp [adm]
  rw [this]
  refine isClosed_iInter fun φ => isClosed_iInter fun hφ => isClosed_le continuous_const ?_
  simp_rw [mul_assoc]
  exact (ENNReal.continuous_mul_const (ENNReal.mul_ne_top (memφ hφ 2).2.ne
    (ENNReal.pow_ne_top (memg hφ 2).2.ne))).comp ENNReal.continuous_coe

lemma least : ∃ C : ℝ≥0, 0 < C ∧ IsLeast (adm (Set.univ : Set (Space 3))) C := by
  have hm := adm_closed.csInf_mem adm_nonempty (OrderBot.bddBelow _)
  refine ⟨_, ?_, hm, fun C hC => csInf_le (OrderBot.bddBelow _) hC⟩
  rw [pos_iff_ne_zero]
  intro h0
  rw [h0] at hm
  obtain ⟨φ, hφ, hne⟩ := exists_test
  have := hm φ hφ
  simp at this
  exact hne this

end OMA.P_mo_117478_c2

open OMA.S_mo_117478_c2 OMA.P_mo_117478_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_117478_c2.main := by
  refine ⟨fun N hN => by rw [adm_eq, adm_eq, adm_ext hN], ?_⟩
  obtain ⟨C, h0, hC⟩ := least
  refine ⟨C, h0, by rwa [adm_eq], ?_⟩
  rw [adm_eq, adm_ext (by norm_num)]
  exact hC
