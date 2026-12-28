import FormalConjectures.OEIS.«212496»
import Mathlib

/-!
# A212496 的平方根下界不成立

对负部分和做 Mellin 变换会得到
`(1 + 2^(1-s)) ζ(2s) / (s ζ(s))`。扣掉实极点的贡献后，若题设成立，
Ingham 不等式给出 Fejér 加权留数和的实部至多为 0.66。
下面给出一个相位，严格验证该实部大于 0.66。

数学背景见 Mossinghoff 与 Trudgian, Oscillations in weighted arithmetic sums
(https://arxiv.org/abs/2007.14537)。这里独立验证了一个有限频段的振荡界。

解析框架、区间算术及粗分区数据改编自 Michael R. Eaton 的 mertens-disproof，
https://github.com/michaelreaton/lean-proofs/tree/8d54df696e88ac859d821111e95122620ecef7fd/mertens-disproof
(Apache-2.0，许可文本附后)。本文件修改了变换、实极点的处理和所有留数权重，
重新计算了相位、精细区间与误差证书，并将各项证明合并为单文件。
-/
namespace Sun212496
open Complex Filter Topology Set
noncomputable def zeta1 : ℂ → ℂ := Function.update (fun s => (s - 1) * riemannZeta s) 1 1
theorem zeta1_of_ne {s : ℂ} (hs : s ≠ 1) : zeta1 s = (s - 1) * riemannZeta s := by
  simp [zeta1, Function.update_of_ne hs]
theorem zeta1_differentiable : Differentiable ℂ zeta1 := by
  intro s
  rcases ne_or_eq s 1 with hs | rfl
  · have h1 : DifferentiableAt ℂ (fun s => (s - 1) * riemannZeta s) s :=
      (differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta hs)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hs] with t ht
    exact zeta1_of_ne ht
  · refine (analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_).differentiableAt
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have h1 : DifferentiableAt ℂ (fun s => (s - 1) * riemannZeta s) t :=
        (differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta ht)
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ne.mem_nhds ht] with u hu
      exact zeta1_of_ne hu
    · simpa only [zeta1, continuousAt_update_same] using riemannZeta_residue_one

/- 分离实极点，并把其余极点的贡献表示为留数。 -/
noncomputable def tw (s : ℂ) := 1 + 2 * cexp (-(s * (Real.log 2 : ℂ)))
noncomputable def wt (s : ℂ) := tw s * riemannZeta (2*s)
noncomputable def reg (s : ℂ) := tw s * zeta1 (2*s) / 2
theorem reg_d : Differentiable ℂ reg := by
  have d := zeta1_differentiable
  unfold reg tw
  fun_prop
theorem reg_eq {s : ℂ} (hs : s ≠ 1/2) : reg s = wt s * (s-1/2) := by
  have h : 2*s ≠ 1 := fun e => hs (by linear_combination e / 2)
  rw [reg, wt, zeta1_of_ne h]
  ring
theorem wt_d {z : ℂ} (h : 1/2 < z.re) : DifferentiableAt ℂ wt z := by
  have hn : 2*z ≠ 1 := by
    intro e
    have := congrArg Complex.re e
    norm_num at this
    linarith
  exact (show DifferentiableAt ℂ tw z by unfold tw; fun_prop).mul
    ((differentiableAt_riemannZeta hn).comp z (show DifferentiableAt ℂ (fun z : ℂ => 2*z) z by fun_prop))
noncomputable def bias := (reg (1/2) / ((1/2 : ℂ) * riemannZeta (1/2))).re
theorem bias_eq : (bias : ℂ) = reg (1/2) / ((1/2 : ℂ) * riemannZeta (1/2)) := by
  have h : reg (1/2) = tw (1/2) / 2 := by norm_num [reg, zeta1]
  unfold bias
  rw [h]
  apply Complex.conj_eq_iff_re.mp
  simp only [tw, map_div₀, map_mul, map_one, map_ofNat, map_add, ← Complex.exp_conj,
    map_neg, Complex.conj_ofReal, ← riemannZeta_conj]
noncomputable def auxN (s : ℂ) := reg s - bias * (s * riemannZeta s)
noncomputable def num := dslope auxN (1/2)
theorem num_d {z : ℂ} (hz : z ≠ 1) : DifferentiableAt ℂ num z := by
  have ho : IsOpen ({1}ᶜ : Set ℂ) := isOpen_compl_singleton
  have hd : DifferentiableOn ℂ auxN ({1}ᶜ : Set ℂ) := fun x hx =>
    ((reg_d x).sub ((differentiableAt_id.mul (differentiableAt_riemannZeta hx)).const_mul
      (bias : ℂ))).differentiableWithinAt
  exact ((differentiableOn_dslope (ho.mem_nhds (by norm_num : (1/2 : ℂ) ∈ ({1}ᶜ : Set ℂ)))).mpr
    hd).differentiableAt (ho.mem_nhds hz)
theorem num_eq {z : ℂ} (hz : z ≠ 1/2) (hh : riemannZeta (1/2) ≠ 0) :
    num z = wt z - bias * (z * riemannZeta z) / (z-1/2) := by
  have h : auxN (1/2) = 0 := by
    rw [auxN, bias_eq, div_mul_cancel₀ _ (mul_ne_zero (by norm_num) hh), sub_self]
  have he := sub_smul_dslope auxN (1/2) z
  rw [smul_eq_mul, h, sub_zero, auxN, reg_eq hz] at he
  unfold num
  apply mul_left_cancel₀ (sub_ne_zero.mpr hz)
  rw [he, mul_sub (z-1/2), mul_div_cancel₀ _ (sub_ne_zero.mpr hz), mul_comm _ (wt z)]
theorem bdd_near_simple_zero {g : ℂ → ℂ} {p : ℂ} (hg : AnalyticAt ℂ g p) (h0 : g p = 0)
    (h1 : deriv g p ≠ 0) :
    ∃ C : ℝ, ∀ᶠ s in 𝓝[≠] p, ‖1 / g s - 1 / (deriv g p * (s - p))‖ ≤ C := by
  obtain ⟨U, hUp, hUo, hUd⟩ : ∃ U : Set ℂ, p ∈ U ∧ IsOpen U ∧ DifferentiableOn ℂ g U := by
    obtain ⟨U, hU, hUo, hpU⟩ := eventually_nhds_iff.mp hg.eventually_analyticAt
    exact ⟨U, hpU, hUo, fun z hz => (hU z hz).differentiableAt.differentiableWithinAt⟩
  have hUn : U ∈ 𝓝 p := hUo.mem_nhds hUp
  set q : ℂ → ℂ := dslope g p with hq
  have hqd : DifferentiableOn ℂ q U := (differentiableOn_dslope hUn).mpr hUd
  have hqdp : DifferentiableAt ℂ q p := hqd.differentiableAt hUn
  have hqp : q p = deriv g p := dslope_same g p
  have hqp0 : q p ≠ 0 := hqp ▸ h1
  have hcont : ContinuousAt (dslope q p) p := continuousAt_dslope_same.mpr hqdp
  have hqc : ContinuousAt q p := hqdp.continuousAt
  have hpos : 0 < ‖q p‖ := norm_pos_iff.mpr hqp0
  have ev1 : ∀ᶠ s in 𝓝 p, ‖dslope q p s‖ ≤ ‖dslope q p p‖ + 1 := by
    have := hcont.norm.eventually (ge_mem_nhds (lt_add_one ‖dslope q p p‖))
    exact this
  have ev2 : ∀ᶠ s in 𝓝 p, ‖q p‖ / 2 ≤ ‖q s‖ := by
    have := hqc.norm.eventually (le_mem_nhds (half_lt_self hpos))
    exact this
  refine ⟨(‖dslope q p p‖ + 1) / (‖q p‖ / 2 * ‖q p‖), ?_⟩
  have ev1' := nhdsWithin_le_nhds (s := ({p}ᶜ : Set ℂ)) ev1
  have ev2' := nhdsWithin_le_nhds (s := ({p}ᶜ : Set ℂ)) ev2
  filter_upwards [ev1', ev2', self_mem_nhdsWithin] with s hs1 hs2 hsp
  have hsp' : s - p ≠ 0 := sub_ne_zero.mpr hsp
  have hqs0 : q s ≠ 0 := by
    intro h; rw [h, norm_zero] at hs2; linarith [half_pos hpos]
  have hgs : g s = (s - p) * q s := by
    have := sub_smul_dslope g p s
    rw [h0, sub_zero, smul_eq_mul] at this
    exact this.symm
  have hqs : q s - q p = (s - p) * dslope q p s := by
    have := sub_smul_dslope q p s
    rw [smul_eq_mul] at this
    exact this.symm
  have hform : 1 / g s - 1 / (deriv g p * (s - p)) = -(dslope q p s) / (q s * q p) := by
    rw [hgs, ← hqp]
    field_simp
    linear_combination -hqs
  rw [hform, norm_div, norm_neg, norm_mul]
  have hden : 0 < ‖q p‖ / 2 * ‖q p‖ := mul_pos (half_pos hpos) hpos
  calc ‖dslope q p s‖ / (‖q s‖ * ‖q p‖) ≤ (‖dslope q p p‖ + 1) / (‖q s‖ * ‖q p‖) := by
        exact div_le_div_of_nonneg_right hs1 (by positivity)
    _ ≤ (‖dslope q p p‖ + 1) / (‖q p‖ / 2 * ‖q p‖) := by
        refine div_le_div_of_nonneg_left (by positivity) hden ?_
        exact mul_le_mul_of_nonneg_right hs2 hpos.le
noncomputable def rho (γ : ℝ) : ℂ := 1 / 2 + I * γ
noncomputable def res (γ : ℝ) : ℂ := wt (rho γ) / (rho γ * deriv riemannZeta (rho γ))
noncomputable def polePart (Q : Finset ℝ) (s : ℂ) : ℂ := ∑ γ ∈ Q, res γ / (s - rho γ)
noncomputable def Phi (Q : Finset ℝ) (s : ℂ) : ℂ := num s / (s * riemannZeta s) - polePart Q s
structure ZeroSet (T : ℝ) (Q : Finset ℝ) : Prop where
  off : 0 ∉ Q
  lt : ∀ γ ∈ Q, |γ| < T
  zero : ∀ γ ∈ Q, riemannZeta (rho γ) = 0
  simple : ∀ γ ∈ Q, deriv riemannZeta (rho γ) ≠ 0
  complete : ∀ t : ℝ, |t| ≤ T → riemannZeta (rho t) = 0 → t ∈ Q
theorem rho_re (γ : ℝ) : (rho γ).re = 1 / 2 := by simp [rho]
theorem rho_im (γ : ℝ) : (rho γ).im = γ := by simp [rho]
theorem rho_ne_zero (γ : ℝ) : rho γ ≠ 0 := by
  intro h; have := congrArg Complex.re h; rw [rho_re] at this; simp at this
theorem rho_ne_one (γ : ℝ) : rho γ ≠ 1 := by
  intro h; have := congrArg Complex.re h; rw [rho_re] at this; norm_num at this
theorem rho_injective : Function.Injective rho := by
  intro a b h; have := congrArg Complex.im h; rwa [rho_im, rho_im] at this
theorem eq_rho_of_re {p : ℂ} (h : p.re = 1 / 2) : p = rho p.im := by
  apply Complex.ext
  · rw [rho_re, h]
  · rw [rho_im]
theorem continuousAt_sum_div (Q : Finset ℝ) (a b : ℝ → ℂ) {p : ℂ} (h : ∀ γ ∈ Q, p ≠ b γ) :
    ContinuousAt (fun s : ℂ => ∑ γ ∈ Q, a γ / (s - b γ)) p := by
  have h1 : ∀ γ ∈ Q, Tendsto (fun s : ℂ => a γ / (s - b γ)) (𝓝 p) (𝓝 (a γ / (p - b γ))) := by
    intro γ hγ
    have hsub : Tendsto (fun s : ℂ => s - b γ) (𝓝 p) (𝓝 (p - b γ)) :=
      tendsto_id.sub tendsto_const_nhds
    have hinv : Tendsto (fun s : ℂ => (s - b γ)⁻¹) (𝓝 p) (𝓝 (p - b γ)⁻¹) :=
      hsub.inv₀ (sub_ne_zero.mpr (h γ hγ))
    have hmul : Tendsto (fun s : ℂ => a γ * (s - b γ)⁻¹) (𝓝 p) (𝓝 (a γ * (p - b γ)⁻¹)) :=
      hinv.const_mul (a γ)
    simpa only [div_eq_mul_inv] using hmul
  exact tendsto_finsetSum Q h1
theorem continuousAt_polePart {Q : Finset ℝ} {p : ℂ} (h : ∀ γ ∈ Q, p ≠ rho γ) :
    ContinuousAt (fun s : ℂ => ∑ γ ∈ Q, res γ / (s - rho γ)) p :=
  continuousAt_sum_div Q res rho h
theorem continuousAt_one_div_mul_zeta {p : ℂ} (hp1 : p ≠ 1) (hp0 : p ≠ 0)
    (hζ0 : riemannZeta p ≠ 0) : ContinuousAt (fun s : ℂ => 1 / (s * riemannZeta s)) p := by
  have h1 : ContinuousAt (fun s : ℂ => s * riemannZeta s) p :=
    continuousAt_id.mul (differentiableAt_riemannZeta hp1).continuousAt
  have h2 : ContinuousAt (fun s : ℂ => (s * riemannZeta s)⁻¹) p :=
    h1.inv₀ (mul_ne_zero hp0 hζ0)
  simpa only [one_div] using h2
theorem Phi_continuousAt {Q : Finset ℝ} {p : ℂ} (hp1 : p ≠ 1) (hp0 : p ≠ 0)
    (hζ0 : riemannZeta p ≠ 0) (h : ∀ γ ∈ Q, p ≠ rho γ) : ContinuousAt (Phi Q) p :=
  (ContinuousAt.div (num_d hp1).continuousAt
    (continuousAt_id.mul (differentiableAt_riemannZeta hp1).continuousAt)
    (mul_ne_zero hp0 hζ0)).sub (continuousAt_polePart h)
theorem Phi_locally_bounded {T : ℝ} {Q : Finset ℝ} (hQ : ZeroSet T Q)
    (hRH : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0)
    {p : ℂ} (hp1 : 1 / 2 ≤ p.re) (hp2 : p.re ≤ 3 / 4) (hp3 : |p.im| ≤ T) :
    ∃ C : ℝ, ∀ᶠ s in 𝓝 p, 1 / 2 < s.re → ‖Phi Q s‖ ≤ C := by
  classical
  have hp_ne1 : p ≠ 1 := by
    intro h; rw [h] at hp2; norm_num at hp2
  have hp_ne0 : p ≠ 0 := by
    intro h; rw [h] at hp1; norm_num at hp1
  have hζd : DifferentiableAt ℂ riemannZeta p := differentiableAt_riemannZeta hp_ne1
  by_cases hpQ : ∃ γ0 ∈ Q, p = rho γ0
  ·
    obtain ⟨γ0, hγ0, rfl⟩ := hpQ
    set g : ℂ → ℂ := fun s => s * riemannZeta s with hg
    have hga : AnalyticAt ℂ g (rho γ0) := by
      have hopen : IsOpen ({1}ᶜ : Set ℂ) := isOpen_compl_singleton
      have hd : DifferentiableOn ℂ g ({1}ᶜ : Set ℂ) := fun z hz =>
        (differentiableAt_id.mul (differentiableAt_riemannZeta hz)).differentiableWithinAt
      exact (hd.analyticOnNhd hopen) _ hp_ne1
    have hg0 : g (rho γ0) = 0 := by simp [hg, hQ.zero γ0 hγ0]
    have hgd : deriv g (rho γ0) = rho γ0 * deriv riemannZeta (rho γ0) := by
      have h : HasDerivAt g (1 * riemannZeta (rho γ0) + rho γ0 * deriv riemannZeta (rho γ0))
          (rho γ0) := (hasDerivAt_id' (rho γ0)).mul hζd.hasDerivAt
      rw [h.deriv, hQ.zero γ0 hγ0]
      ring
    have hgd0 : deriv g (rho γ0) ≠ 0 := by
      rw [hgd]; exact mul_ne_zero (rho_ne_zero γ0) (hQ.simple γ0 hγ0)
    obtain ⟨C1, hC1⟩ := bdd_near_simple_zero hga hg0 hgd0
    set others : ℂ → ℂ := fun s => ∑ γ ∈ Q.erase γ0, res γ / (s - rho γ) with hothers
    have hoc : ContinuousAt others (rho γ0) :=
      continuousAt_polePart fun γ hγ h => (Finset.ne_of_mem_erase hγ) (rho_injective h).symm
    have ev2 : ∀ᶠ s in 𝓝 (rho γ0), ‖others s‖ ≤ ‖others (rho γ0)‖ + 1 :=
      hoc.norm.eventually (ge_mem_nhds (lt_add_one _))
    have hph : rho γ0 ≠ 1/2 := by
      intro he
      apply hQ.off
      rwa [show (0:ℝ) = γ0 by simpa [rho_im] using (congrArg Complex.im he).symm]
    have hh : riemannZeta (1/2) ≠ 0 := by
      intro he
      have ht := hQ.lt _ hγ0
      exact hQ.off (hQ.complete 0 (by rw [abs_zero]; exact (abs_nonneg _).trans ht.le)
        (by simpa [rho] using he))
    have hpN : num (rho γ0) = wt (rho γ0) := by
      rw [num_eq hph hh, hQ.zero _ hγ0]; simp
    have hcn := (num_d hp_ne1).continuousAt
    have hcd := continuousAt_dslope_same.mpr (num_d hp_ne1)
    have hct : ContinuousAt (fun s => dslope num (rho γ0) s / deriv g (rho γ0)) (rho γ0) :=
      hcd.div_const _
    refine ⟨(‖num (rho γ0)‖ + 1) * C1 +
      (‖dslope num (rho γ0) (rho γ0) / deriv g (rho γ0)‖ + 1) +
      (‖others (rho γ0)‖ + 1), ?_⟩
    filter_upwards [eventually_nhdsWithin_iff.mp hC1, ev2,
      hcn.norm.eventually (ge_mem_nhds (lt_add_one _)),
      hct.norm.eventually (ge_mem_nhds (lt_add_one _))] with s hs1 hs2 hs3 hs4 hsre
    have hsne : s ≠ rho γ0 := by
      intro h; rw [h, rho_re] at hsre; exact lt_irrefl _ hsre
    have hsplit : Phi Q s = num s * (1 / g s - 1 / (deriv g (rho γ0) * (s - rho γ0))) +
        dslope num (rho γ0) s / deriv g (rho γ0) - others s := by
      have he := sub_smul_dslope num (rho γ0) s
      rw [smul_eq_mul, hpN] at he
      unfold Phi polePart
      rw [← Finset.add_sum_erase Q _ hγ0, res, ← hgd, show wt (rho γ0) = num s - (s - rho γ0) * dslope num (rho γ0) s by linear_combination he]
      change num s / g s - (_ + others s) = _
      have hs : s - rho γ0 ≠ 0 := sub_ne_zero.mpr hsne
      simp only [div_eq_mul_inv, mul_inv_rev]
      linear_combination (dslope num (rho γ0) s * (deriv g (rho γ0))⁻¹) * inv_mul_cancel₀ hs
    rw [hsplit]
    refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add ?_ hs4)) hs2)
    rw [norm_mul]
    exact mul_le_mul hs3 (hs1 hsne) (norm_nonneg _) (by positivity)
  ·
    rw [not_exists] at hpQ
    have hζ0 : riemannZeta p ≠ 0 := by
      rcases hp1.lt_or_eq with h | h
      · exact hRH p h hp_ne1
      · intro h0
        have hpe := eq_rho_of_re h.symm
        rw [hpe] at h0
        exact hpQ p.im ⟨hQ.complete p.im hp3 h0, hpe⟩
    have hc : ContinuousAt (Phi Q) p :=
      Phi_continuousAt hp_ne1 hp_ne0 hζ0 fun γ hγ h => hpQ γ ⟨hγ, h⟩
    refine ⟨‖Phi Q p‖ + 1, ?_⟩
    filter_upwards [hc.norm.eventually (ge_mem_nhds (lt_add_one _))] with s hs _
    exact hs
theorem Phi_bounded {T : ℝ} {Q : Finset ℝ} (hQ : ZeroSet T Q)
    (hRH : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0) :
    ∃ C : ℝ, ∀ s : ℂ, 1 / 2 < s.re → s.re ≤ 3 / 4 → |s.im| ≤ T → ‖Phi Q s‖ ≤ C := by
  classical
  set R : Set ℂ := Icc (1 / 2 : ℝ) (3 / 4) ×ℂ Icc (-T) T with hR
  have hRc : IsCompact R := isCompact_Icc.reProdIm isCompact_Icc
  have hmem : ∀ p : ℂ, p ∈ R ↔ (1 / 2 ≤ p.re ∧ p.re ≤ 3 / 4) ∧ (-T ≤ p.im ∧ p.im ≤ T) := by
    intro p; simp [hR, Complex.mem_reProdIm]
  have hloc : ∀ p ∈ R, ∃ C : ℝ, ∀ᶠ s in 𝓝 p, 1 / 2 < s.re → ‖Phi Q s‖ ≤ C := by
    intro p hp
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := (hmem p).mp hp
    exact Phi_locally_bounded hQ hRH h1 h2 (abs_le.mpr ⟨h3, h4⟩)
  choose! C hC using hloc
  obtain ⟨t, htR, hcover⟩ := hRc.elim_nhds_subcover
    (fun p => {s : ℂ | 1 / 2 < s.re → ‖Phi Q s‖ ≤ C p}) (fun p hp => hC p hp)
  refine ⟨∑ p ∈ t, |C p|, fun s hs1 hs2 hs3 => ?_⟩
  have hsR : s ∈ R := (hmem s).mpr ⟨⟨hs1.le, hs2⟩, abs_le.mp hs3⟩
  obtain ⟨p, hp, hsp⟩ := mem_iUnion₂.mp (hcover hsR)
  have h1 : ‖Phi Q s‖ ≤ C p := hsp hs1
  have h2 : |C p| ≤ ∑ p ∈ t, |C p| :=
    Finset.single_le_sum (f := fun p => |C p|) (fun _ _ => abs_nonneg _) hp
  exact h1.trans ((le_abs_self _).trans h2)
theorem Phi_tendsto {T : ℝ} {Q : Finset ℝ} (hQ : ZeroSet T Q) {t : ℝ} (ht : |t| ≤ T)
    (htQ : -t ∉ Q) :
    Tendsto (fun ε : ℝ => Phi Q (1 / 2 + ε - I * t)) (𝓝[>] 0) (𝓝 (Phi Q (1 / 2 - I * t))) := by
  set p : ℂ := 1 / 2 - I * t with hp
  have hpr : p = rho (-t) := by simp [hp, rho]; ring
  have hp_ne1 : p ≠ 1 := hpr ▸ rho_ne_one _
  have hp_ne0 : p ≠ 0 := hpr ▸ rho_ne_zero _
  have hζd : DifferentiableAt ℂ riemannZeta p := differentiableAt_riemannZeta hp_ne1
  have hζ0 : riemannZeta p ≠ 0 := by
    intro h0
    rw [hpr] at h0
    exact htQ (hQ.complete (-t) (by rwa [abs_neg]) h0)
  have hc : ContinuousAt (Phi Q) p :=
    Phi_continuousAt hp_ne1 hp_ne0 hζ0 fun γ hγ h =>
      htQ ((rho_injective (hpr.symm.trans h)) ▸ hγ)
  have hlin : Tendsto (fun ε : ℝ => (1 / 2 : ℂ) + ε - I * t) (𝓝[>] 0) (𝓝 p) := by
    have : Tendsto (fun ε : ℝ => (1 / 2 : ℂ) + ε - I * t) (𝓝 0) (𝓝 ((1 / 2 : ℂ) + (0 : ℝ) - I * t)) := by
      refine Tendsto.sub (Tendsto.add tendsto_const_nhds ?_) tendsto_const_nhds
      exact (Complex.continuous_ofReal.tendsto 0)
    have h0 : (1 / 2 : ℂ) + (0 : ℝ) - I * t = p := by simp [hp]
    rw [h0] at this
    exact this.mono_left nhdsWithin_le_nhds
  exact hc.tendsto.comp hlin
end Sun212496

namespace Sun212496
open Real Complex MeasureTheory Filter Topology Set
open scoped FourierTransform

/- 带限核与 Fejér 权重。 -/
structure BandKernel (T : ℝ) (k K : ℝ → ℝ) : Prop where
  T_pos : 0 < T
  k_cont : Continuous k
  k_supp : ∀ t, T ≤ |t| → k t = 0
  K_nonneg : ∀ u, 0 ≤ K u
  K_cont : Continuous K
  K_int : Integrable K
  K_atBot : Tendsto K atBot (𝓝 0)
  K_eq : ∀ u : ℝ, (K u : ℂ) = (1 / (2 * π)) * ∫ t in Icc (-T) T, (k t : ℂ) * cexp (I * t * u)
  K_inv : ∀ γ : ℝ, ∫ u, (K u : ℂ) * cexp (I * γ * u) = k γ
noncomputable def tri (T t : ℝ) : ℝ := max 0 (1 - |t| / T)
noncomputable def fejer (T u : ℝ) : ℝ := (1 / (2 * π)) * ∫ t, tri T t * Real.cos (t * u)
theorem tri_continuous (T : ℝ) : Continuous (tri T) := by
  unfold tri; fun_prop
theorem tri_nonneg (T t : ℝ) : 0 ≤ tri T t := le_max_left _ _
theorem tri_le_one {T : ℝ} (hT : 0 < T) (t : ℝ) : tri T t ≤ 1 := by
  unfold tri
  have : 0 ≤ |t| / T := div_nonneg (abs_nonneg t) hT.le
  exact max_le zero_le_one (by linarith)
theorem tri_supp {T : ℝ} (hT : 0 < T) (t : ℝ) (ht : T ≤ |t|) : tri T t = 0 := by
  unfold tri
  have : 1 ≤ |t| / T := by rw [le_div_iff₀ hT]; linarith
  exact max_eq_left (by linarith)
theorem tri_neg (T t : ℝ) : tri T (-t) = tri T t := by simp [tri]
theorem tri_of_mem {T : ℝ} (hT : 0 < T) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ T) :
    tri T t = 1 - t / T := by
  unfold tri
  rw [abs_of_nonneg h0]
  have : t / T ≤ 1 := by rw [div_le_one hT]; exact h1
  exact max_eq_right (by linarith)
theorem tri_integrable {T : ℝ} (hT : 0 < T) : Integrable (tri T) := by
  have hc : HasCompactSupport (tri T) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -T) (b := T)) ?_
    intro t ht
    by_contra h
    apply ht
    apply tri_supp hT
    rw [mem_Icc, not_and_or, not_le, not_le] at h
    rcases h with h | h
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  exact (tri_continuous T).integrable_of_hasCompactSupport hc
theorem tri_cos_integrable {T : ℝ} (hT : 0 < T) (u : ℝ) :
    Integrable fun t => tri T t * Real.cos (t * u) := by
  refine (tri_integrable hT).mul_bdd (c := 1) (by fun_prop) ?_
  exact Eventually.of_forall fun t => by simpa using Real.abs_cos_le_one (t * u)
theorem tri_sin_integrable {T : ℝ} (hT : 0 < T) (u : ℝ) :
    Integrable fun t => tri T t * Real.sin (t * u) := by
  refine (tri_integrable hT).mul_bdd (c := 1) (by fun_prop) ?_
  exact Eventually.of_forall fun t => by simpa using Real.abs_sin_le_one (t * u)
theorem integral_tri_sin (T u : ℝ) : ∫ t, tri T t * Real.sin (t * u) = 0 := by
  have h := integral_neg_eq_self (fun t => tri T t * Real.sin (t * u)) volume
  have h2 : (fun t : ℝ => tri T (-t) * Real.sin (-t * u)) = fun t => -(tri T t * Real.sin (t * u)) := by
    funext t; rw [tri_neg, neg_mul, Real.sin_neg]; ring
  rw [h2, integral_neg] at h
  linarith
theorem integral_tri_cexp {T : ℝ} (hT : 0 < T) (u : ℝ) :
    ∫ t, (tri T t : ℂ) * cexp (I * t * u) = ((2 * π * fejer T u : ℝ) : ℂ) := by
  have hfun : (fun t : ℝ => (tri T t : ℂ) * cexp (I * t * u)) =
      fun t : ℝ => ((tri T t * Real.cos (t * u) : ℝ) : ℂ) + ((tri T t * Real.sin (t * u) : ℝ) : ℂ) * I := by
    funext t
    have : I * (t : ℂ) * (u : ℂ) = ((t * u : ℝ) : ℂ) * I := by push_cast; ring
    rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast; ring
  rw [hfun, integral_add, integral_mul_const, integral_complex_ofReal, integral_complex_ofReal,
    integral_tri_sin]
  · unfold fejer
    have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
    have h2 : 2 * π * (1 / (2 * π) * ∫ t, tri T t * Real.cos (t * u)) =
        ∫ t, tri T t * Real.cos (t * u) := by
      rw [← mul_assoc, mul_one_div_cancel (by positivity), one_mul]
    rw [h2]
    simp
  · exact (tri_cos_integrable hT u).ofReal
  · exact ((tri_sin_integrable hT u).ofReal).mul_const I
theorem fejer_continuous {T : ℝ} (hT : 0 < T) : Continuous (fejer T) := by
  unfold fejer
  refine continuous_const.mul ?_
  refine continuous_of_dominated (bound := fun t => tri T t) ?_ ?_ (tri_integrable hT) ?_
  · intro u; exact ((tri_continuous T).mul (by fun_prop)).aestronglyMeasurable
  · intro u
    refine Eventually.of_forall fun t => ?_
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (tri_nonneg T t)]
    exact mul_le_of_le_one_right (tri_nonneg T t) (Real.abs_cos_le_one _)
  · exact Eventually.of_forall fun t => by fun_prop
theorem fejer_abs_le {T : ℝ} (hT : 0 < T) (u : ℝ) : |fejer T u| ≤ (1 / (2 * π)) * ∫ t, tri T t := by
  unfold fejer
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * π))]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine integral_mono (tri_cos_integrable hT u).norm (tri_integrable hT) fun t => ?_
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (tri_nonneg T t)]
  exact mul_le_of_le_one_right (tri_nonneg T t) (Real.abs_cos_le_one _)
theorem fejer_closed {T : ℝ} (hT : 0 < T) {u : ℝ} (hu : u ≠ 0) :
    fejer T u = (1 - Real.cos (T * u)) / (π * T * u ^ 2) := by
  have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  have hT0 : T ≠ 0 := hT.ne'
  have hG : ∀ t : ℝ, tri T t * Real.cos (t * u) =
      (fun a : ℝ => max 0 (1 - a / T) * Real.cos (a * u)) |t| := by
    intro t
    unfold tri
    rcases abs_cases t with ⟨h, _⟩ | ⟨h, _⟩
    · simp [h]
    · simp only [h]; rw [neg_mul, Real.cos_neg]
  have h1 : ∫ t, tri T t * Real.cos (t * u) =
      2 * ∫ a in Ioi (0 : ℝ), max 0 (1 - a / T) * Real.cos (a * u) := by
    rw [← integral_comp_abs (f := fun a : ℝ => max 0 (1 - a / T) * Real.cos (a * u))]
    exact integral_congr_ae (Eventually.of_forall hG)
  have h2 : ∫ a in Ioi (0 : ℝ), max 0 (1 - a / T) * Real.cos (a * u) =
      ∫ a in (0 : ℝ)..T, (1 - a / T) * Real.cos (a * u) := by
    rw [intervalIntegral.integral_of_le hT.le]
    have hsplit : Ioi (0 : ℝ) = Ioc 0 T ∪ Ioi T := (Ioc_union_Ioi_eq_Ioi hT.le).symm
    rw [hsplit, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi]
    · have hz : ∫ a in Ioi T, max 0 (1 - a / T) * Real.cos (a * u) = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun a ha => ?_
        have : 1 ≤ a / T := by rw [le_div_iff₀ hT]; linarith [mem_Ioi.mp ha]
        rw [max_eq_left (by linarith), zero_mul]
      rw [hz, add_zero]
      refine setIntegral_congr_fun measurableSet_Ioc fun a ha => ?_
      have : a / T ≤ 1 := by rw [div_le_one hT]; exact ha.2
      show max 0 (1 - a / T) * Real.cos (a * u) = (1 - a / T) * Real.cos (a * u)
      rw [max_eq_right (by linarith)]
    · exact (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioc_subset_Icc_self
    · refine (integrableOn_zero : IntegrableOn (fun _ : ℝ => (0 : ℝ)) (Ioi T) volume).congr_fun
        (fun a ha => ?_)
        measurableSet_Ioi
      have : 1 ≤ a / T := by rw [le_div_iff₀ hT]; linarith [mem_Ioi.mp ha]
      show (0 : ℝ) = max 0 (1 - a / T) * Real.cos (a * u)
      rw [max_eq_left (by linarith), zero_mul]
  have h3 : ∫ a in (0 : ℝ)..T, (1 - a / T) * Real.cos (a * u) = (1 - Real.cos (T * u)) / (T * u ^ 2) := by
    have hderiv : ∀ a ∈ uIcc (0 : ℝ) T, HasDerivAt
        (fun a : ℝ => (1 - a / T) * Real.sin (a * u) / u - Real.cos (a * u) / (T * u ^ 2))
        ((1 - a / T) * Real.cos (a * u)) a := by
      intro a _
      have hs : HasDerivAt (fun a : ℝ => Real.sin (a * u)) (Real.cos (a * u) * u) a := by
        simpa using ((hasDerivAt_id a).mul_const u).sin
      have hc : HasDerivAt (fun a : ℝ => Real.cos (a * u)) (-Real.sin (a * u) * u) a := by
        simpa using ((hasDerivAt_id a).mul_const u).cos
      have hl : HasDerivAt (fun a : ℝ => 1 - a / T) (-(1 / T)) a := by
        simpa using ((hasDerivAt_id a).div_const T).const_sub 1
      have := ((hl.mul hs).div_const u).sub (hc.div_const (T * u ^ 2))
      convert! this using 1
      field_simp
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv]
    · simp only [zero_mul, Real.sin_zero, Real.cos_zero, zero_div, sub_zero, mul_zero]
      field_simp
      ring
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
  unfold fejer
  rw [h1, h2, h3]
  field_simp
theorem fejer_nonneg {T : ℝ} (hT : 0 < T) (u : ℝ) : 0 ≤ fejer T u := by
  by_cases hu : u = 0
  · subst hu
    unfold fejer
    refine mul_nonneg (by positivity) (integral_nonneg fun t => ?_)
    simpa using tri_nonneg T t
  · rw [fejer_closed hT hu]
    have h1 : 0 ≤ 1 - Real.cos (T * u) := by linarith [Real.cos_le_one (T * u)]
    have h2 : 0 < π * T * u ^ 2 := by positivity
    exact div_nonneg h1 h2.le
theorem fejer_le_inv_sq {T : ℝ} (hT : 0 < T) {u : ℝ} (hu : u ≠ 0) :
    fejer T u ≤ 2 / (π * T) / u ^ 2 := by
  rw [fejer_closed hT hu]
  have h1 : 1 - Real.cos (T * u) ≤ 2 := by linarith [Real.neg_one_le_cos (T * u)]
  have h2 : 0 < π * T := by positivity
  have h3 : 0 < u ^ 2 := by positivity
  rw [div_div]
  exact div_le_div_of_nonneg_right h1 (by positivity)
theorem fejer_integrable {T : ℝ} (hT : 0 < T) : Integrable (fejer T) := by
  set C0 := (1 / (2 * π)) * ∫ t, tri T t with hC0
  have hC0n : 0 ≤ C0 := (abs_nonneg _).trans (fejer_abs_le hT 0)
  set C := 2 * C0 + 2 * (2 / (π * T)) with hC
  have hb : ∀ u, ‖fejer T u‖ ≤ C * (1 + u ^ 2)⁻¹ := by
    intro u
    rw [Real.norm_eq_abs, abs_of_nonneg (fejer_nonneg hT u)]
    have hpos : 0 < 1 + u ^ 2 := by positivity
    rw [← div_eq_mul_inv, le_div_iff₀ hpos]
    have hpt : 0 < 2 / (π * T) := by positivity
    by_cases h1 : |u| ≤ 1
    · have hu2 : u ^ 2 ≤ 1 := by
        have := sq_le_sq' (neg_le_of_abs_le h1) (le_of_abs_le h1); simpa using this
      have hf := (le_abs_self _).trans (fejer_abs_le hT u)
      calc fejer T u * (1 + u ^ 2) ≤ C0 * 2 := by
            refine mul_le_mul hf (by linarith) hpos.le hC0n
        _ ≤ C := by rw [hC]; nlinarith
    · have hu : u ≠ 0 := by rintro rfl; simp at h1
      rw [not_le] at h1
      have hu2 : 1 ≤ u ^ 2 := by
        have := sq_le_sq' (by linarith [abs_nonneg u] : -|u| ≤ 1) h1.le
        rw [sq_abs] at this; simpa using this
      have hf := fejer_le_inv_sq hT hu
      calc fejer T u * (1 + u ^ 2) ≤ 2 / (π * T) / u ^ 2 * (1 + u ^ 2) :=
            mul_le_mul_of_nonneg_right hf hpos.le
        _ = 2 / (π * T) * ((1 + u ^ 2) / u ^ 2) := by ring
        _ ≤ 2 / (π * T) * 2 := by
            refine mul_le_mul_of_nonneg_left ?_ hpt.le
            rw [div_le_iff₀ (by positivity)]; linarith
        _ ≤ C := by rw [hC]; nlinarith
  exact Integrable.mono' (integrable_inv_one_add_sq.const_mul C)
    (fejer_continuous hT).aestronglyMeasurable (Eventually.of_forall hb)
theorem fejer_tendsto_atBot {T : ℝ} (hT : 0 < T) : Tendsto (fejer T) atBot (𝓝 0) := by
  have hpt : 0 < 2 / (π * T) := by positivity
  have hlim : Tendsto (fun u : ℝ => 2 / (π * T) / u ^ 2) atBot (𝓝 0) := by
    have : Tendsto (fun u : ℝ => u ^ 2) atBot atTop :=
      (tendsto_pow_atTop (two_ne_zero)).comp tendsto_abs_atBot_atTop |>.congr fun u => by simp
    exact tendsto_const_nhds.div_atTop this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · exact Eventually.of_forall fun u => fejer_nonneg hT u
  · filter_upwards [eventually_lt_atBot (0 : ℝ)] with u hu
    exact fejer_le_inv_sq hT hu.ne
theorem fejer_neg (T u : ℝ) : fejer T (-u) = fejer T u := by
  unfold fejer
  have : (fun t : ℝ => tri T t * Real.cos (t * -u)) = fun t => tri T t * Real.cos (t * u) := by
    funext t; rw [mul_neg, Real.cos_neg]
  rw [this]
theorem fejer_inv {T : ℝ} (hT : 0 < T) (γ : ℝ) :
    ∫ u, (fejer T u : ℂ) * cexp (I * γ * u) = tri T γ := by
  have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  set f : ℝ → ℂ := fun t => (tri T t : ℂ) with hf
  have hfc : Continuous f := continuous_ofReal.comp (tri_continuous T)
  have hfi : Integrable f := (tri_integrable hT).ofReal
  have hF : ∀ w : ℝ, 𝓕 f w = ((2 * π * fejer T (2 * π * w) : ℝ) : ℂ) := by
    intro w
    rw [Real.fourier_real_eq_integral_exp_smul,
      show fejer T (2 * π * w) = fejer T (-(2 * π * w)) from (fejer_neg T _).symm,
      ← integral_tri_cexp hT (-(2 * π * w))]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    show cexp (↑(-2 * π * t * w) * I) • f t =
      (tri T t : ℂ) * cexp (I * t * ((-(2 * π * w) : ℝ) : ℂ))
    rw [smul_eq_mul, mul_comm]
    congr 2
    push_cast
    ring
  have hFi : Integrable (𝓕 f) := by
    have h1 : Integrable fun w : ℝ => fejer T (2 * π * w) :=
      (fejer_integrable hT).comp_mul_left' (by positivity : (2 * π : ℝ) ≠ 0)
    have h2 : Integrable fun w : ℝ => ((2 * π * fejer T (2 * π * w) : ℝ) : ℂ) :=
      (h1.const_mul (2 * π)).ofReal
    exact h2.congr (Eventually.of_forall fun w => (hF w).symm)
  have hinv := congrFun (hfc.fourierInv_fourier_eq hfi hFi) γ
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul] at hinv
  have hsub := Measure.integral_comp_mul_left
    (fun u : ℝ => (fejer T u : ℂ) * cexp (I * γ * u)) (2 * π)
  have hpos : (0 : ℝ) < 2 * π := by positivity
  rw [abs_of_pos (inv_pos.mpr hpos)] at hsub
  have key : ∀ v : ℝ, cexp (↑(-2 * π * v * -γ) * I) • 𝓕 f v =
      ((2 * π : ℝ) : ℂ) * ((fejer T (2 * π * v) : ℂ) * cexp (I * γ * ((2 * π * v : ℝ) : ℂ))) := by
    intro v
    rw [hF v, smul_eq_mul]
    have h1 : (↑(-2 * π * v * -γ) : ℂ) * I = I * γ * ((2 * π * v : ℝ) : ℂ) := by
      push_cast; ring
    rw [h1]
    push_cast
    ring
  have hint : (∫ v : ℝ, cexp (↑(-2 * π * v * -γ) * I) • 𝓕 f v) =
      ((2 * π : ℝ) : ℂ) *
        ∫ v : ℝ, (fejer T (2 * π * v) : ℂ) * cexp (I * γ * ((2 * π * v : ℝ) : ℂ)) := by
    rw [← MeasureTheory.integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall key)
  rw [hint, hsub] at hinv
  rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hpos.ne',
    Complex.ofReal_one, one_mul] at hinv
  exact hinv
theorem fejer_bandKernel {T : ℝ} (hT : 0 < T) : BandKernel T (tri T) (fejer T) where
  T_pos := hT
  k_cont := tri_continuous T
  k_supp := tri_supp hT
  K_nonneg := fejer_nonneg hT
  K_cont := fejer_continuous hT
  K_int := fejer_integrable hT
  K_atBot := fejer_tendsto_atBot hT
  K_eq := by
    intro u
    have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
    have h := integral_tri_cexp hT u
    have hres : ∫ t in Icc (-T) T, (tri T t : ℂ) * cexp (I * t * u) =
        ∫ t, (tri T t : ℂ) * cexp (I * t * u) := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_
      have : tri T t = 0 := by
        apply tri_supp hT
        rw [mem_Icc, not_and_or, not_le, not_le] at ht
        rcases ht with h | h
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      rw [this]; simp
    rw [hres, h]
    push_cast
    field_simp
  K_inv := fejer_inv hT
end Sun212496

namespace Sun212496
open Complex Filter Topology
theorem norm_cexp_I_mul_real (x : ℝ) : ‖cexp (I * x)‖ = 1 := by
  rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I x
theorem exists_almost_period (Q : Finset ℝ) {η : ℝ} (hη : 0 < η) (N0 : ℕ) :
    ∃ n : ℕ, N0 ≤ n ∧ ∀ γ ∈ Q, ‖cexp (I * γ * n) - 1‖ < η := by
  classical
  set M : ℕ := N0 + 1 with hM
  let v : ℕ → (Q → ℂ) := fun m γ => cexp (I * ((γ : ℝ) * (m * M : ℕ) : ℝ))
  have hv : ∀ m, v m ∈ Metric.closedBall (0 : Q → ℂ) 1 := by
    intro m
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro γ
    exact (norm_cexp_I_mul_real _).le
  obtain ⟨a, -, φ, hφ, hlim⟩ :=
    tendsto_subseq_of_bounded (Metric.isBounded_closedBall (x := (0 : Q → ℂ)) (r := 1)) hv
  have hc : CauchySeq (v ∘ φ) := hlim.cauchySeq
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hc η hη
  have hd := hN (N + 1) (by omega) N le_rfl
  have hlt : φ N < φ (N + 1) := hφ (Nat.lt_succ_self N)
  refine ⟨(φ (N + 1) - φ N) * M, ?_, ?_⟩
  · have : 1 ≤ φ (N + 1) - φ N := by omega
    calc N0 ≤ M := by omega
      _ = 1 * M := (one_mul M).symm
      _ ≤ (φ (N + 1) - φ N) * M := Nat.mul_le_mul_right M this
  · intro γ hγ
    have hcomp := (dist_pi_lt_iff hη).mp hd ⟨γ, hγ⟩
    simp only [Function.comp_apply, v] at hcomp
    rw [Complex.dist_eq] at hcomp
    have hsplit : cexp (I * ((γ * (φ (N + 1) * M : ℕ) : ℝ) : ℂ)) =
        cexp (I * γ * ((φ (N + 1) - φ N) * M : ℕ)) * cexp (I * ((γ * (φ N * M : ℕ) : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      have h1 : ((φ (N + 1) * M : ℕ) : ℂ) = (((φ (N + 1) - φ N) * M : ℕ) : ℂ) + ((φ N * M : ℕ) : ℂ) := by
        rw [← Nat.cast_add, ← Nat.add_mul, Nat.sub_add_cancel hlt.le]
      push_cast at h1 ⊢
      linear_combination (I * γ) * h1
    rw [hsplit] at hcomp
    have hfac : cexp (I * γ * ((φ (N + 1) - φ N) * M : ℕ)) * cexp (I * ((γ * (φ N * M : ℕ) : ℝ) : ℂ)) -
        cexp (I * ((γ * (φ N * M : ℕ) : ℝ) : ℂ)) =
        (cexp (I * γ * ((φ (N + 1) - φ N) * M : ℕ)) - 1) * cexp (I * ((γ * (φ N * M : ℕ) : ℝ) : ℂ)) := by
      ring
    rw [hfac, norm_mul, norm_cexp_I_mul_real, mul_one] at hcomp
    exact hcomp
end Sun212496

namespace Sun212496
open Complex MeasureTheory Filter Topology Set
noncomputable def lap (a : ℝ → ℂ) (w : ℂ) : ℂ := ∫ u in Ioi (0 : ℝ), a u * cexp (-(w * u))
theorem lap_exp (γ : ℝ) {w : ℂ} (hw : 0 < w.re) :
    lap (fun u : ℝ => cexp (I * γ * u)) w = 1 / (w - I * γ) := by
  have ha : (I * γ - w).re < 0 := by simpa using hw
  have h := integral_exp_mul_complex_Ioi ha 0
  have e : ∀ u : ℝ, cexp (I * γ * u) * cexp (-(w * u)) = cexp ((I * γ - w) * u) := by
    intro u; rw [← Complex.exp_add]; congr 1; ring
  unfold lap
  simp only [e]
  rw [h, Complex.ofReal_zero, mul_zero, Complex.exp_zero, ← neg_sub w, neg_div_neg_eq]
theorem norm_cexp_I_mul_mul (t u : ℝ) : ‖cexp (I * t * u)‖ = 1 := by
  have : I * (t : ℂ) * (u : ℂ) = I * ((t * u : ℝ) : ℂ) := by push_cast; ring
  rw [this, norm_cexp_I_mul_real]
theorem BandKernel.K_le {T : ℝ} {k K : ℝ → ℝ} (hK : BandKernel T k K) : ∃ B : ℝ, ∀ u, K u ≤ B := by
  refine ⟨(1 / (2 * Real.pi)) * ∫ t in Icc (-T) T, |k t|, fun u => ?_⟩
  have h1 : K u = ‖(K u : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (hK.K_nonneg u)]
  have h2 : ‖(1 / (2 * (Real.pi : ℂ)))‖ = 1 / (2 * Real.pi) := by
    have : (1 / (2 * (Real.pi : ℂ))) = ((1 / (2 * Real.pi) : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [h1, hK.K_eq u, norm_mul, h2]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  show ‖(k t : ℂ) * cexp (I * t * u)‖ = |k t|
  rw [norm_mul, norm_cexp_I_mul_mul, mul_one, Complex.norm_real, Real.norm_eq_abs]
theorem fubini_kernel {T : ℝ} {k K : ℝ → ℝ} (hK : BandKernel T k K) {a : ℝ → ℂ} {ε : ℝ}
    (hint : IntegrableOn (fun u : ℝ => a u * (Real.exp (-(ε * u)) : ℂ)) (Ioi 0)) (y0 : ℝ) :
    ∫ u in Ioi (0 : ℝ), a u * (Real.exp (-(ε * u)) : ℂ) * (K (u - y0) : ℂ) =
      (1 / (2 * Real.pi)) *
        ∫ t in Icc (-T) T, (k t : ℂ) * cexp (-(I * t * y0)) * lap a (ε - I * t) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero hpi
  set b : ℝ → ℂ := fun u => a u * (Real.exp (-(ε * u)) : ℂ) with hb
  set f : ℝ → ℝ → ℂ := fun t u => cexp (I * t * ((u - y0 : ℝ) : ℂ)) * ((k t : ℂ) * b u) with hf
  have h1 : ∀ t : ℝ, (k t : ℂ) * cexp (-(I * t * y0)) * lap a (ε - I * t) =
      ∫ u in Ioi (0 : ℝ), f t u := by
    intro t
    unfold lap
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    have e : cexp (-(I * t * y0)) * cexp (-((ε - I * t) * u)) =
        cexp (I * t * ((u - y0 : ℝ) : ℂ)) * cexp ((-(ε * u) : ℝ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    simp only [hf, hb, Complex.ofReal_exp]
    linear_combination ((k t : ℂ) * a u) * e
  have h2 : ∀ u : ℝ, ∫ t in Icc (-T) T, f t u = b u * (2 * Real.pi * (K (u - y0) : ℂ)) := by
    intro u
    have hk := hK.K_eq (u - y0)
    have e : ∀ t : ℝ, f t u = b u * ((k t : ℂ) * cexp (I * t * ((u - y0 : ℝ) : ℂ))) := by
      intro t; simp only [hf]; ring
    simp only [e]
    rw [integral_const_mul, hk, ← mul_assoc (2 * (Real.pi : ℂ)), mul_one_div_cancel h2pi, one_mul]
  have hkint : Integrable (fun t : ℝ => (k t : ℂ)) (volume.restrict (Icc (-T) T)) :=
    (Complex.continuous_ofReal.comp hK.k_cont).integrableOn_Icc
  have hprod : Integrable (fun z : ℝ × ℝ => (k z.1 : ℂ) * b z.2)
      ((volume.restrict (Icc (-T) T)).prod (volume.restrict (Ioi (0 : ℝ)))) :=
    hkint.mul_prod hint
  have hfint : Integrable (Function.uncurry f)
      ((volume.restrict (Icc (-T) T)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have hc : Continuous fun z : ℝ × ℝ => cexp (I * z.1 * ((z.2 - y0 : ℝ) : ℂ)) := by fun_prop
    have := hprod.bdd_mul (c := 1) hc.aestronglyMeasurable
      (Eventually.of_forall fun z => le_of_eq (norm_cexp_I_mul_mul z.1 (z.2 - y0)))
    exact this
  calc ∫ u in Ioi (0 : ℝ), b u * (K (u - y0) : ℂ)
      = (1 / (2 * Real.pi)) * ∫ u in Ioi (0 : ℝ), b u * (2 * Real.pi * (K (u - y0) : ℂ)) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun u => ?_)
        show b u * (K (u - y0) : ℂ) = 1 / (2 * Real.pi) * (b u * (2 * Real.pi * (K (u - y0) : ℂ)))
        field_simp
    _ = (1 / (2 * Real.pi)) * ∫ u in Ioi (0 : ℝ), ∫ t in Icc (-T) T, f t u := by
        simp only [h2]
    _ = (1 / (2 * Real.pi)) * ∫ t in Icc (-T) T, ∫ u in Ioi (0 : ℝ), f t u := by
        rw [integral_integral_swap hfint]
    _ = _ := by simp only [h1]
noncomputable def tailK (K : ℝ → ℝ) (y0 : ℝ) : ℝ := ∫ v in Iic (-y0), K v
theorem tailK_eq (K : ℝ → ℝ) (y0 : ℝ) : ∫ u in Iic (0 : ℝ), K (u - y0) = tailK K y0 := by
  unfold tailK
  rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Iic,
    ← integral_sub_right_eq_self (fun v => (Iic (-y0)).indicator K v) y0]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  show (Iic (0 : ℝ)).indicator (fun u => K (u - y0)) u = (Iic (-y0)).indicator K (u - y0)
  by_cases hu : u ≤ 0
  · rw [indicator_of_mem (mem_Iic.mpr hu), indicator_of_mem (mem_Iic.mpr (by linarith))]
  · rw [indicator_of_notMem (by simpa using hu), indicator_of_notMem]
    simp only [mem_Iic, not_le]; linarith [not_le.mp hu]
theorem tailK_tendsto {T : ℝ} {k K : ℝ → ℝ} (hK : BandKernel T k K) :
    Tendsto (tailK K) atTop (𝓝 0) := by
  have h : tailK K = fun y0 => ∫ v, (Iic (-y0)).indicator K v := funext fun y0 =>
    (integral_indicator measurableSet_Iic).symm
  rw [h]
  have := tendsto_integral_filter_of_dominated_convergence (μ := (volume : Measure ℝ))
    (l := atTop) (F := fun y0 v => (Iic (-y0)).indicator K v) (f := fun _ => (0 : ℝ)) K
    (Eventually.of_forall fun y0 =>
      (hK.K_cont.aestronglyMeasurable.indicator measurableSet_Iic))
    (Eventually.of_forall fun y0 => Eventually.of_forall fun v => by
      rw [Real.norm_eq_abs, abs_of_nonneg (indicator_nonneg (fun x _ => hK.K_nonneg x) v)]
      exact indicator_le_self' (fun x _ => hK.K_nonneg x) v)
    hK.K_int
    (Eventually.of_forall fun v => by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (-v)] with y0 hy0
      rw [indicator_of_notMem]
      simp only [mem_Iic, not_le]; linarith)
  simpa using this
theorem exp_kernel_tendsto {T : ℝ} {k K : ℝ → ℝ} (hK : BandKernel T k K) (γ y0 : ℝ) :
    Tendsto (fun ε : ℝ => ∫ u in Ioi (0 : ℝ),
        cexp (I * γ * u) * (Real.exp (-(ε * u)) : ℂ) * (K (u - y0) : ℂ)) (𝓝[>] 0)
      (𝓝 (∫ u in Ioi (0 : ℝ), cexp (I * γ * u) * (K (u - y0) : ℂ))) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun u => K (u - y0)) ?_ ?_ ?_ ?_
  · refine Eventually.of_forall fun ε => Continuous.aestronglyMeasurable ?_
    have := hK.K_cont
    fun_prop
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu => ?_)
    have hε' : (0 : ℝ) < ε := hε
    have hu' : (0 : ℝ) < u := hu
    rw [norm_mul, norm_mul, norm_cexp_I_mul_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (hK.K_nonneg _), one_mul]
    have : Real.exp (-(ε * u)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    exact mul_le_of_le_one_left (hK.K_nonneg _) this
  · exact (hK.K_int.comp_sub_right y0).integrableOn
  · refine Eventually.of_forall fun u => ?_
    have hc : Continuous fun ε : ℝ =>
        cexp (I * γ * u) * (Real.exp (-(ε * u)) : ℂ) * (K (u - y0) : ℂ) := by fun_prop
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using this
theorem exp_kernel_limit {T : ℝ} {k K : ℝ → ℝ} (hK : BandKernel T k K) (γ y0 : ℝ) :
    ‖(∫ u in Ioi (0 : ℝ), cexp (I * γ * u) * (K (u - y0) : ℂ)) - cexp (I * γ * y0) * k γ‖
      ≤ tailK K y0 := by
  set g : ℝ → ℂ := fun u => cexp (I * γ * u) * (K (u - y0) : ℂ) with hg
  have hgn : ∀ u, ‖g u‖ = K (u - y0) := by
    intro u
    rw [hg, norm_mul, norm_cexp_I_mul_mul, Complex.norm_real,
      Real.norm_of_nonneg (hK.K_nonneg _), one_mul]
  have hgint : Integrable g := by
    have h1 : Integrable (fun u : ℝ => ((K (u - y0) : ℝ) : ℂ)) :=
      (hK.K_int.comp_sub_right y0).ofReal
    have hc : Continuous fun u : ℝ => cexp (I * γ * u) := by fun_prop
    exact h1.bdd_mul (c := 1) hc.aestronglyMeasurable
      (Eventually.of_forall fun u => le_of_eq (norm_cexp_I_mul_mul γ u))
  have htot : ∫ u, g u = cexp (I * γ * y0) * k γ := by
    have hsh := integral_sub_right_eq_self (μ := (volume : Measure ℝ))
      (fun v : ℝ => (K v : ℂ) * cexp (I * γ * v)) y0
    rw [hK.K_inv γ] at hsh
    rw [← hsh, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    show cexp (I * γ * u) * (K (u - y0) : ℂ) =
      cexp (I * γ * y0) * ((K (u - y0) : ℂ) * cexp (I * γ * ((u - y0 : ℝ) : ℂ)))
    have e : cexp (I * γ * u) = cexp (I * γ * y0) * cexp (I * γ * ((u - y0 : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [e]; ring
  have hsplit := integral_add_compl (μ := (volume : Measure ℝ)) (measurableSet_Iic (a := (0 : ℝ)))
    hgint
  rw [compl_Iic, htot] at hsplit
  have : (∫ u in Ioi (0 : ℝ), g u) - cexp (I * γ * y0) * k γ = -∫ u in Iic (0 : ℝ), g u := by
    rw [← hsplit]; ring
  rw [this, norm_neg, ← tailK_eq]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  simp only [hgn]
noncomputable def E0 (a K : ℝ → ℝ) (u0 y0 : ℝ) : ℝ := ∫ u in Ioc 0 u0, |a u| * K (u - y0)
theorem abs_integrableOn_Ioc {a : ℝ → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hint : IntegrableOn (fun u => a u * Real.exp (-(ε * u))) (Ioi 0)) (u0 : ℝ) :
    IntegrableOn (fun u => |a u|) (Ioc 0 u0) := by
  have h1 : IntegrableOn (fun u => a u * Real.exp (-(ε * u))) (Ioc 0 u0) :=
    hint.mono_set Ioc_subset_Ioi_self
  have hc : Continuous fun u : ℝ => Real.exp (ε * u) := by fun_prop
  have h2 : IntegrableOn (fun u => a u * Real.exp (-(ε * u)) * Real.exp (ε * u)) (Ioc 0 u0) := by
    refine Integrable.mul_bdd (c := Real.exp (ε * u0)) h1 hc.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun u hu => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu.2 hε)
  have h3 : (fun u => a u * Real.exp (-(ε * u)) * Real.exp (ε * u)) = a := by
    funext u; rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  rw [h3] at h2
  exact h2.abs
theorem kernel_lower_bound {T : ℝ} {k K : ℝ → ℝ} (hK : BandKernel T k K) {a : ℝ → ℝ} {u0 : ℝ}
    (hu0 : 0 ≤ u0) (hpos : ∀ u, u0 ≤ u → 0 ≤ a u) {ε : ℝ} (hε : 0 < ε)
    (hint : IntegrableOn (fun u => a u * Real.exp (-(ε * u))) (Ioi 0)) (y0 : ℝ) :
    -E0 a K u0 y0 ≤ ∫ u in Ioi (0 : ℝ), a u * Real.exp (-(ε * u)) * K (u - y0) := by
  obtain ⟨B, hB⟩ := hK.K_le
  have hKc : Continuous fun u : ℝ => K (u - y0) := hK.K_cont.comp (continuous_id.sub continuous_const)
  have hKb : ∀ u : ℝ, ‖K (u - y0)‖ ≤ B := fun u => by
    rw [Real.norm_of_nonneg (hK.K_nonneg _)]; exact hB _
  have hi1 : IntegrableOn (fun u => a u * Real.exp (-(ε * u)) * K (u - y0)) (Ioi 0) :=
    Integrable.mul_bdd (c := B) hint hKc.aestronglyMeasurable (Eventually.of_forall hKb)
  have hi2 : IntegrableOn (fun u => |a u| * K (u - y0)) (Ioc 0 u0) :=
    Integrable.mul_bdd (c := B) (abs_integrableOn_Ioc hε.le hint u0) hKc.aestronglyMeasurable
      (Eventually.of_forall hKb)
  have hsplit := setIntegral_union (Ioc_disjoint_Ioi (le_refl u0)) measurableSet_Ioi
    (hi1.mono_set Ioc_subset_Ioi_self) (hi1.mono_set (Ioi_subset_Ioi hu0))
  rw [Ioc_union_Ioi_eq_Ioi hu0] at hsplit
  rw [hsplit]
  have hA : -E0 a K u0 y0 ≤ ∫ u in Ioc 0 u0, a u * Real.exp (-(ε * u)) * K (u - y0) := by
    unfold E0
    rw [← integral_neg]
    refine setIntegral_mono_on hi2.neg (hi1.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc
      fun u hu => ?_
    have he1 : Real.exp (-(ε * u)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hu.1])
    have he0 : 0 < Real.exp (-(ε * u)) := Real.exp_pos _
    have h1 : -|a u| ≤ a u * Real.exp (-(ε * u)) := by
      nlinarith [neg_abs_le (a u), abs_nonneg (a u),
        mul_nonneg (by linarith [neg_abs_le (a u)] : 0 ≤ a u + |a u|) he0.le,
        mul_nonneg (abs_nonneg (a u)) (by linarith : 0 ≤ 1 - Real.exp (-(ε * u)))]
    have := mul_le_mul_of_nonneg_right h1 (hK.K_nonneg (u - y0))
    simpa [neg_mul] using this
  have hBn : 0 ≤ ∫ u in Ioi u0, a u * Real.exp (-(ε * u)) * K (u - y0) :=
    setIntegral_nonneg measurableSet_Ioi fun u hu =>
      mul_nonneg (mul_nonneg (hpos u (le_of_lt hu)) (Real.exp_pos _).le) (hK.K_nonneg _)
  linarith
theorem E0_tendsto {T : ℝ} {k K : ℝ → ℝ} (hK : BandKernel T k K) {a : ℝ → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hint : IntegrableOn (fun u => a u * Real.exp (-(ε * u))) (Ioi 0)) (u0 : ℝ) :
    Tendsto (E0 a K u0) atTop (𝓝 0) := by
  obtain ⟨B, hB⟩ := hK.K_le
  have hab := abs_integrableOn_Ioc hε hint u0
  have := tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict (Ioc 0 u0))
    (l := atTop) (F := fun y0 u => |a u| * K (u - y0)) (f := fun _ => (0 : ℝ))
    (fun u => |a u| * B)
    (Eventually.of_forall fun y0 => hab.aestronglyMeasurable.mul
      (hK.K_cont.comp (continuous_id.sub continuous_const)).aestronglyMeasurable)
    (Eventually.of_forall fun y0 => Eventually.of_forall fun u => by
      rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (hK.K_nonneg _))]
      exact mul_le_mul_of_nonneg_left (hB _) (abs_nonneg _))
    (hab.mul_const B)
    (Eventually.of_forall fun u => by
      have hsub : Tendsto (fun y0 : ℝ => u - y0) atTop atBot :=
        tendsto_atBot.mpr fun b => (eventually_ge_atTop (u - b)).mono fun y0 h => by linarith
      have hK0 : Tendsto (fun y0 : ℝ => K (u - y0)) atTop (𝓝 0) := hK.K_atBot.comp hsub
      simpa using hK0.const_mul |a u|)
  have h0 : (∫ _u in Ioc 0 u0, (0 : ℝ)) = 0 := integral_zero _ _
  rw [h0] at this
  exact this
theorem line_re (ε t : ℝ) : ((1 / 2 : ℂ) + ε - I * t).re = 1 / 2 + ε := by simp
theorem line_im (ε t : ℝ) : ((1 / 2 : ℂ) + ε - I * t).im = -t := by simp
theorem norm_cexp_neg_I_mul_mul (t u : ℝ) : ‖cexp (-(I * t * u))‖ = 1 := by
  rw [Complex.norm_exp]; simp
theorem measurable_Phi (Q : Finset ℝ) : Measurable (Phi Q) := by
  have hζ : Measurable riemannZeta := measurable_of_continuousOn_compl_singleton 1
    (fun z hz => (differentiableAt_riemannZeta hz).continuousAt.continuousWithinAt)
  have h1 : Measurable fun s : ℂ => (s * riemannZeta s)⁻¹ := (measurable_id.mul hζ).inv
  have h2 : Measurable fun s : ℂ => ∑ γ ∈ Q, res γ * (s - rho γ)⁻¹ :=
    Finset.measurable_fun_sum Q fun γ _ => (measurable_id.sub measurable_const).inv.const_mul _
  have hm : Measurable num := measurable_of_continuousOn_compl_singleton 1
    (fun z hz => (num_d hz).continuousAt.continuousWithinAt)
  have h3 := (hm.mul h1).sub h2
  have e : Phi Q = (fun s : ℂ => num s * (s * riemannZeta s)⁻¹) -
      fun s => ∑ γ ∈ Q, res γ * (s - rho γ)⁻¹ := by
    funext s; simp only [Phi, polePart, Pi.sub_apply, div_eq_mul_inv]
  rw [e]; exact h3
theorem Phi_segment_tendsto {T : ℝ} {k K : ℝ → ℝ} (hK : BandKernel T k K) {Q : Finset ℝ}
    (hQ : ZeroSet T Q) (hRH : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0) (y0 : ℝ) :
    Tendsto (fun ε : ℝ => ∫ t in Icc (-T) T,
        (k t : ℂ) * cexp (-(I * t * y0)) * Phi Q (1 / 2 + ε - I * t)) (𝓝[>] 0)
      (𝓝 (∫ t in Icc (-T) T, (k t : ℂ) * cexp (-(I * t * y0)) * Phi Q (1 / 2 - I * t))) := by
  obtain ⟨C, hC⟩ := Phi_bounded hQ hRH
  have hΦ := measurable_Phi Q
  have hkm : Measurable fun t : ℝ => (k t : ℂ) * cexp (-(I * t * y0)) := by
    have := hK.k_cont
    exact Continuous.measurable (by fun_prop)
  refine tendsto_integral_filter_of_dominated_convergence (fun t => |k t| * C) ?_ ?_ ?_ ?_
  · refine Eventually.of_forall fun ε => Measurable.aestronglyMeasurable ?_
    have hl : Measurable fun t : ℝ => (1 / 2 : ℂ) + ε - I * t := Continuous.measurable (by fun_prop)
    exact hkm.mul (hΦ.comp hl)
  · filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with ε hε hε4
    have hε' : (0 : ℝ) < ε := hε
    have hε4' : ε ≤ 1 / 4 := hε4
    refine (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun t ht => ?_)
    have hb := hC (1 / 2 + ε - I * t) (by rw [line_re]; linarith) (by rw [line_re]; linarith)
      (by rw [line_im, abs_neg]; exact abs_le.mpr ht)
    rw [norm_mul, norm_mul, norm_cexp_neg_I_mul_mul, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)
  · exact (hK.k_cont.abs.mul continuous_const).integrableOn_Icc
  · have hnull : ∀ᵐ t ∂(volume : Measure ℝ), t ∉ (↑(Q.image fun x : ℝ => -x) : Set ℝ) :=
      (Finset.countable_toSet _).ae_notMem volume
    refine (ae_restrict_iff' measurableSet_Icc).mpr (hnull.mono fun t ht htI => ?_)
    have htQ : -t ∉ Q := fun h => ht (by
      rw [Finset.mem_coe, Finset.mem_image]; exact ⟨-t, h, neg_neg t⟩)
    exact (Phi_tendsto hQ (abs_le.mpr htI) htQ).const_mul _
theorem Phi_segment_RL {T : ℝ} (k : ℝ → ℝ) (Q : Finset ℝ) :
    Tendsto (fun y0 : ℝ => ∫ t in Icc (-T) T,
        (k t : ℂ) * cexp (-(I * t * y0)) * Phi Q (1 / 2 - I * t)) atTop (𝓝 0) := by
  set f : ℝ → ℂ := (Icc (-T) T).indicator (fun t => (k t : ℂ) * Phi Q (1 / 2 - I * t)) with hf
  have hRL := Real.tendsto_integral_exp_smul_cocompact f
  have hdiv : Tendsto (fun y0 : ℝ => y0 / (2 * Real.pi)) atTop (cocompact ℝ) :=
    (tendsto_id.atTop_div_const (by positivity)).mono_right atTop_le_cocompact
  refine (hRL.comp hdiv).congr fun y0 => ?_
  rw [← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp only [Circle.smul_def, Real.fourierChar_apply, hf]
  by_cases hv : v ∈ Icc (-T) T
  · rw [indicator_of_mem hv, indicator_of_mem hv]
    have e : ((2 * Real.pi * -(v * (y0 / (2 * Real.pi))) : ℝ) : ℂ) * I = -(I * v * y0) := by
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      push_cast; field_simp
    rw [e, smul_eq_mul]; ring
  · rw [indicator_of_notMem hv, indicator_of_notMem hv, smul_zero]
end Sun212496

namespace Sun212496
open Complex MeasureTheory Filter Topology Set
noncomputable abbrev eexp (γ u : ℝ) : ℂ := cexp (I * γ * u)
noncomputable abbrev damp (ε u : ℝ) : ℂ := (Real.exp (-(ε * u)) : ℂ)
theorem lap_eexp (γ : ℝ) {w : ℂ} (hw : 0 < w.re) : lap (eexp γ) w = 1 / (w - I * γ) :=
  lap_exp γ hw
theorem norm_eexp (γ u : ℝ) : ‖eexp γ u‖ = 1 := norm_cexp_I_mul_mul γ u
theorem eexp_zero (u : ℝ) : eexp 0 u = 1 := by simp [eexp]
theorem norm_one_div_two_pi : ‖(1 / (2 * (Real.pi : ℂ)))‖ = 1 / (2 * Real.pi) := by
  have : (1 / (2 * (Real.pi : ℂ))) = ((1 / (2 * Real.pi) : ℝ) : ℂ) := by push_cast; rfl
  rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
noncomputable def Pint (K : ℝ → ℝ) (γ ε y0 : ℝ) : ℂ :=
  ∫ u in Ioi (0 : ℝ), eexp γ u * damp ε u * (K (u - y0) : ℂ)
noncomputable def Pint0 (K : ℝ → ℝ) (γ y0 : ℝ) : ℂ :=
  ∫ u in Ioi (0 : ℝ), eexp γ u * (K (u - y0) : ℂ)
noncomputable def RPhiε (T : ℝ) (k : ℝ → ℝ) (Q : Finset ℝ) (ε y0 : ℝ) : ℂ :=
  ∫ t in Icc (-T) T, (k t : ℂ) * cexp (-(I * t * y0)) * Phi Q (1 / 2 + ε - I * t)
noncomputable def RPhi (T : ℝ) (k : ℝ → ℝ) (Q : Finset ℝ) (y0 : ℝ) : ℂ :=
  ∫ t in Icc (-T) T, (k t : ℂ) * cexp (-(I * t * y0)) * Phi Q (1 / 2 - I * t)
noncomputable def Ssum (k : ℝ → ℝ) (Q : Finset ℝ) (y0 : ℝ) : ℂ :=
  ∑ γ ∈ Q, (k γ : ℂ) * (res γ * eexp γ y0)
noncomputable def errB (a K k : ℝ → ℝ) (Q : Finset ℝ) (T u0 c σ y0 : ℝ) : ℝ :=
  E0 a K u0 y0 + (|c| + |σ| * ∑ γ ∈ Q, ‖res γ‖) * tailK K y0 +
    |σ| * (1 / (2 * Real.pi)) * ‖RPhi T k Q y0‖
noncomputable def atot (a : ℝ → ℝ) (Q : Finset ℝ) (c σ : ℝ) (u : ℝ) : ℂ :=
  (a u : ℂ) - c * eexp 0 u + σ * ∑ γ ∈ Q, res γ * eexp γ u
theorem lin_integral {μ : Measure ℝ} (Q : Finset ℝ) {Fa : ℝ → ℂ} {F : ℝ → ℝ → ℂ} (c σ : ℂ)
    (r : ℝ → ℂ) (hFa : Integrable Fa μ) (hF : ∀ γ, Integrable (F γ) μ) :
    ∫ u, (Fa u - c * F 0 u + σ * ∑ γ ∈ Q, r γ * F γ u) ∂μ =
      (∫ u, Fa u ∂μ) - c * (∫ u, F 0 u ∂μ) + σ * ∑ γ ∈ Q, r γ * ∫ u, F γ u ∂μ := by
  have h1 : Integrable (fun u => c * F 0 u) μ := (hF 0).const_mul c
  have h2 : Integrable (fun u => ∑ γ ∈ Q, r γ * F γ u) μ :=
    integrable_finsetSum Q fun γ _ => (hF γ).const_mul (r γ)
  have e1 : ∫ u, (Fa u - c * F 0 u + σ * ∑ γ ∈ Q, r γ * F γ u) ∂μ =
      ∫ u, (Fa u - c * F 0 u) ∂μ + ∫ u, σ * ∑ γ ∈ Q, r γ * F γ u ∂μ :=
    integral_add (hFa.sub h1) (h2.const_mul σ)
  have e2 : ∫ u, (Fa u - c * F 0 u) ∂μ = ∫ u, Fa u ∂μ - ∫ u, c * F 0 u ∂μ := integral_sub hFa h1
  have e3 : ∫ u, ∑ γ ∈ Q, r γ * F γ u ∂μ = ∑ γ ∈ Q, ∫ u, r γ * F γ u ∂μ :=
    integral_finsetSum Q fun γ _ => (hF γ).const_mul (r γ)
  rw [e1, e2, integral_const_mul, integral_const_mul, e3]
  simp only [integral_const_mul]
theorem integrableOn_a_damp {a : ℝ → ℝ} {ε : ℝ}
    (hint : IntegrableOn (fun u => a u * Real.exp (-(ε * u))) (Ioi 0)) :
    IntegrableOn (fun u => (a u : ℂ) * damp ε u) (Ioi 0) := by
  have h : Integrable (fun u => ((a u * Real.exp (-(ε * u)) : ℝ) : ℂ))
      (volume.restrict (Ioi (0 : ℝ))) := Integrable.ofReal hint
  refine h.congr (Eventually.of_forall fun u => ?_)
  show ((a u * Real.exp (-(ε * u)) : ℝ) : ℂ) = (a u : ℂ) * damp ε u
  push_cast; rfl
theorem integrableOn_eexp_damp {ε : ℝ} (hε : 0 < ε) (γ : ℝ) :
    IntegrableOn (fun u => eexp γ u * damp ε u) (Ioi 0) := by
  have hre : (I * γ - ε : ℂ).re < 0 := by simpa using hε
  refine (integrableOn_exp_mul_complex_Ioi hre 0).congr_fun (fun u _ => ?_) measurableSet_Ioi
  show cexp ((I * γ - ε) * u) = eexp γ u * damp ε u
  simp only [eexp, damp, Complex.ofReal_exp]
  rw [← Complex.exp_add]; congr 1; push_cast; ring
theorem weighted_lin {a : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hint : IntegrableOn (fun u => a u * Real.exp (-(ε * u))) (Ioi 0)) (Q : Finset ℝ) (c σ : ℝ)
    (W : ℝ → ℂ) (B : ℝ) (hWm : AEStronglyMeasurable W (volume.restrict (Ioi (0 : ℝ))))
    (hWb : ∀ u, ‖W u‖ ≤ B) :
    ∫ u in Ioi (0 : ℝ), atot a Q c σ u * damp ε u * W u =
      (∫ u in Ioi (0 : ℝ), (a u : ℂ) * damp ε u * W u) -
        c * (∫ u in Ioi (0 : ℝ), eexp 0 u * damp ε u * W u) +
        σ * ∑ γ ∈ Q, res γ * ∫ u in Ioi (0 : ℝ), eexp γ u * damp ε u * W u := by
  have h1 : Integrable (fun u => (a u : ℂ) * damp ε u * W u) (volume.restrict (Ioi (0 : ℝ))) :=
    Integrable.mul_bdd (c := B) (integrableOn_a_damp hint) hWm (Eventually.of_forall hWb)
  have h2 : ∀ γ : ℝ, Integrable (fun u => eexp γ u * damp ε u * W u)
      (volume.restrict (Ioi (0 : ℝ))) := fun γ =>
    Integrable.mul_bdd (c := B) (integrableOn_eexp_damp hε γ) hWm (Eventually.of_forall hWb)
  rw [← lin_integral Q (c : ℂ) (σ : ℂ) res h1 h2]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  show atot a Q c σ u * damp ε u * W u = (a u : ℂ) * damp ε u * W u -
    c * (eexp 0 u * damp ε u * W u) + σ * ∑ γ ∈ Q, res γ * (eexp γ u * damp ε u * W u)
  have hs : (∑ γ ∈ Q, res γ * (eexp γ u * damp ε u * W u)) =
      (∑ γ ∈ Q, res γ * eexp γ u) * damp ε u * W u := by
    rw [Finset.sum_mul, Finset.sum_mul]; exact Finset.sum_congr rfl fun γ _ => by ring
  rw [hs, atot]; ring
theorem integrableOn_atot_damp {a : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hint : IntegrableOn (fun u => a u * Real.exp (-(ε * u))) (Ioi 0)) (Q : Finset ℝ) (c σ : ℝ) :
    IntegrableOn (fun u => atot a Q c σ u * damp ε u) (Ioi 0) := by
  have h1 := integrableOn_a_damp hint
  have h2 := integrableOn_eexp_damp hε
  have h3 : Integrable (fun u => ∑ γ ∈ Q, res γ * (eexp γ u * damp ε u))
      (volume.restrict (Ioi (0 : ℝ))) :=
    integrable_finsetSum Q fun γ _ => (h2 γ).const_mul (res γ)
  have h4 := (h1.sub ((h2 0).const_mul (c : ℂ))).add (h3.const_mul (σ : ℂ))
  refine h4.congr (Eventually.of_forall fun u => ?_)
  show (a u : ℂ) * damp ε u - c * (eexp 0 u * damp ε u) +
    σ * ∑ γ ∈ Q, res γ * (eexp γ u * damp ε u) = atot a Q c σ u * damp ε u
  have hs : (∑ γ ∈ Q, res γ * (eexp γ u * damp ε u)) =
      (∑ γ ∈ Q, res γ * eexp γ u) * damp ε u := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun γ _ => by ring
  rw [hs, atot]; ring
theorem lap_eq_weighted (b : ℝ → ℂ) (ε t : ℝ) :
    lap b (ε - I * t) = ∫ u in Ioi (0 : ℝ), b u * damp ε u * cexp (I * t * u) := by
  unfold lap
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  show b u * cexp (-((ε - I * t) * u)) = b u * damp ε u * cexp (I * t * u)
  simp only [damp, Complex.ofReal_exp]
  rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
theorem lap_atot {a : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hint : IntegrableOn (fun u => a u * Real.exp (-(ε * u))) (Ioi 0)) (Q : Finset ℝ) {c σ : ℝ}
    {t : ℝ}
    (hG : lap (fun u => (a u : ℂ)) (ε - I * t) = c / (ε - I * t) -
      σ * num (1 / 2 + ε - I * t) / ((1 / 2 + ε - I * t) * riemannZeta (1 / 2 + ε - I * t))) :
    lap (atot a Q c σ) (ε - I * t) = -(σ * Phi Q (1 / 2 + ε - I * t)) := by
  have hw : 0 < ((ε : ℂ) - I * t).re := by simpa using hε
  have hc : Continuous fun u : ℝ => cexp (I * t * u) := by fun_prop
  have hlin := weighted_lin hε hint Q c σ (fun u : ℝ => cexp (I * t * u)) 1
    hc.aestronglyMeasurable (fun u => (norm_cexp_I_mul_mul t u).le)
  have hsum : (∑ γ ∈ Q, res γ * ∫ u in Ioi (0 : ℝ), eexp γ u * damp ε u * cexp (I * t * u)) =
      polePart Q (1 / 2 + ε - I * t) := by
    unfold polePart
    refine Finset.sum_congr rfl fun γ _ => ?_
    have hs : (1 / 2 + ε - I * t : ℂ) - rho γ = ε - I * t - I * γ := by
      simp only [rho]; ring
    rw [← lap_eq_weighted (eexp γ) ε t, lap_eexp γ hw, hs, mul_one_div]
  rw [lap_eq_weighted, hlin, ← lap_eq_weighted (fun u => (a u : ℂ)) ε t,
    ← lap_eq_weighted (eexp 0) ε t, hsum, hG, lap_eexp 0 hw, Phi]
  simp only [Complex.ofReal_zero, mul_zero, sub_zero]
  ring
theorem kernel_identity {T : ℝ} {k K : ℝ → ℝ} (hK : BandKernel T k K) {Q : Finset ℝ}
    {a : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hint : IntegrableOn (fun u => a u * Real.exp (-(ε * u))) (Ioi 0)) {c σ : ℝ}
    (hG : ∀ t : ℝ, |t| ≤ T → lap (fun u => (a u : ℂ)) (ε - I * t) = c / (ε - I * t) -
      σ * num (1 / 2 + ε - I * t) / ((1 / 2 + ε - I * t) * riemannZeta (1 / 2 + ε - I * t))) (y0 : ℝ) :
    ((∫ u in Ioi (0 : ℝ), a u * Real.exp (-(ε * u)) * K (u - y0) : ℝ) : ℂ) =
      c * Pint K 0 ε y0 - σ * ∑ γ ∈ Q, res γ * Pint K γ ε y0 -
        σ * ((1 / (2 * Real.pi)) * RPhiε T k Q ε y0) := by
  obtain ⟨B, hB⟩ := hK.K_le
  have hKc : Continuous fun u : ℝ => ((K (u - y0) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (hK.K_cont.comp (continuous_id.sub continuous_const))
  have hlin := weighted_lin hε hint Q c σ (fun u : ℝ => ((K (u - y0) : ℝ) : ℂ)) B
    hKc.aestronglyMeasurable (fun u => by
      rw [Complex.norm_real, Real.norm_of_nonneg (hK.K_nonneg _)]; exact hB _)
  have hfub := fubini_kernel hK (integrableOn_atot_damp hε hint Q c σ) y0
  have hrhs : ∫ t in Icc (-T) T,
      (k t : ℂ) * cexp (-(I * t * y0)) * lap (atot a Q c σ) (ε - I * t) =
      -(σ * RPhiε T k Q ε y0) := by
    unfold RPhiε
    rw [← integral_const_mul, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
    show (k t : ℂ) * cexp (-(I * t * y0)) * lap (atot a Q c σ) (ε - I * t) =
      -(σ * ((k t : ℂ) * cexp (-(I * t * y0)) * Phi Q (1 / 2 + ε - I * t)))
    rw [lap_atot hε hint Q (hG t (abs_le.mpr ht))]; ring
  have hla : ∫ u in Ioi (0 : ℝ), (a u : ℂ) * damp ε u * ((K (u - y0) : ℝ) : ℂ) =
      ((∫ u in Ioi (0 : ℝ), a u * Real.exp (-(ε * u)) * K (u - y0) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    show (a u : ℂ) * damp ε u * ((K (u - y0) : ℝ) : ℂ) =
      ((a u * Real.exp (-(ε * u)) * K (u - y0) : ℝ) : ℂ)
    push_cast; rfl
  have hcomb : ((∫ u in Ioi (0 : ℝ), a u * Real.exp (-(ε * u)) * K (u - y0) : ℝ) : ℂ) -
      c * Pint K 0 ε y0 + σ * ∑ γ ∈ Q, res γ * Pint K γ ε y0 =
      (1 / (2 * Real.pi)) * -(σ * RPhiε T k Q ε y0) := by
    rw [← hla, ← hrhs, ← hfub]
    exact hlin.symm
  linear_combination hcomb
theorem Pint_tendsto {T : ℝ} {k K : ℝ → ℝ} (hK : BandKernel T k K) (γ y0 : ℝ) :
    Tendsto (fun ε : ℝ => Pint K γ ε y0) (𝓝[>] 0) (𝓝 (Pint0 K γ y0)) :=
  exp_kernel_tendsto hK γ y0
theorem Pint0_bound {T : ℝ} {k K : ℝ → ℝ} (hK : BandKernel T k K) (γ y0 : ℝ) :
    ‖Pint0 K γ y0 - eexp γ y0 * k γ‖ ≤ tailK K y0 :=
  exp_kernel_limit hK γ y0
theorem limit_bound {T : ℝ} {k K : ℝ → ℝ} (hK : BandKernel T k K) {Q : Finset ℝ}
    (hQ : ZeroSet T Q) (hRH : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0)
    {a : ℝ → ℝ} {u0 : ℝ} (hu0 : 0 ≤ u0) (hpos : ∀ u, u0 ≤ u → 0 ≤ a u)
    (hint : ∀ ε : ℝ, 0 < ε → IntegrableOn (fun u => a u * Real.exp (-(ε * u))) (Ioi 0))
    {c σ : ℝ}
    (hG : ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 4 → ∀ t : ℝ, |t| ≤ T →
      lap (fun u => (a u : ℂ)) (ε - I * t) = c / (ε - I * t) -
        σ * num (1 / 2 + ε - I * t) / ((1 / 2 + ε - I * t) * riemannZeta (1 / 2 + ε - I * t))) (y0 : ℝ) :
    σ * (Ssum k Q y0).re - c * k 0 ≤ errB a K k Q T u0 c σ y0 := by
  obtain ⟨Lim, hLimdef⟩ : ∃ L : ℂ, L = c * Pint0 K 0 y0 - σ * ∑ γ ∈ Q, res γ * Pint0 K γ y0 -
      σ * ((1 / (2 * Real.pi)) * RPhi T k Q y0) := ⟨_, rfl⟩
  have hlim : Tendsto (fun ε : ℝ => (c : ℂ) * Pint K 0 ε y0 -
      σ * ∑ γ ∈ Q, res γ * Pint K γ ε y0 - σ * ((1 / (2 * Real.pi)) * RPhiε T k Q ε y0))
      (𝓝[>] 0) (𝓝 Lim) := by
    rw [hLimdef]
    exact (((Pint_tendsto hK 0 y0).const_mul (c : ℂ)).sub
      ((tendsto_finsetSum Q fun γ _ => (Pint_tendsto hK γ y0).const_mul (res γ)).const_mul
        (σ : ℂ))).sub
      (((Phi_segment_tendsto hK hQ hRH y0).const_mul (1 / (2 * (Real.pi : ℂ)))).const_mul (σ : ℂ))
  have hre := (Complex.continuous_re.tendsto Lim).comp hlim
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), -E0 a K u0 y0 ≤ ((c : ℂ) * Pint K 0 ε y0 -
      σ * ∑ γ ∈ Q, res γ * Pint K γ ε y0 - σ * ((1 / (2 * Real.pi)) * RPhiε T k Q ε y0)).re := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with ε hε hε4
    have hε' : (0 : ℝ) < ε := hε
    have hε4' : ε ≤ 1 / 4 := hε4
    rw [← kernel_identity hK hε' (hint ε hε') (hG ε hε' hε4') y0, Complex.ofReal_re]
    exact kernel_lower_bound hK hu0 hpos hε' (hint ε hε') y0
  have h1 : -E0 a K u0 y0 ≤ Lim.re := ge_of_tendsto hre hev
  have hD : ∀ γ, ‖Pint0 K γ y0 - eexp γ y0 * k γ‖ ≤ tailK K y0 := fun γ => Pint0_bound hK γ y0
  obtain ⟨Err, hErrdef⟩ : ∃ E : ℂ, E = c * (Pint0 K 0 y0 - eexp 0 y0 * k 0) -
      σ * ∑ γ ∈ Q, res γ * (Pint0 K γ y0 - eexp γ y0 * k γ) -
      σ * ((1 / (2 * Real.pi)) * RPhi T k Q y0) := ⟨_, rfl⟩
  have hLim : Lim = ((c * k 0 : ℝ) : ℂ) - σ * Ssum k Q y0 + Err := by
    have hs : (∑ γ ∈ Q, res γ * (Pint0 K γ y0 - eexp γ y0 * k γ)) =
        (∑ γ ∈ Q, res γ * Pint0 K γ y0) - Ssum k Q y0 := by
      rw [Ssum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun γ _ => by ring
    rw [hLimdef, hErrdef, hs, eexp_zero]; push_cast; ring
  have t0 : 0 ≤ tailK K y0 := (norm_nonneg _).trans (hD 0)
  have hErr : ‖Err‖ ≤ (|c| + |σ| * ∑ γ ∈ Q, ‖res γ‖) * tailK K y0 +
      |σ| * (1 / (2 * Real.pi)) * ‖RPhi T k Q y0‖ := by
    have e1 : ‖(c : ℂ) * (Pint0 K 0 y0 - eexp 0 y0 * k 0)‖ ≤ |c| * tailK K y0 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hD 0) (abs_nonneg _)
    have e2 : ‖(σ : ℂ) * ∑ γ ∈ Q, res γ * (Pint0 K γ y0 - eexp γ y0 * k γ)‖ ≤
        |σ| * ((∑ γ ∈ Q, ‖res γ‖) * tailK K y0) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun γ _ => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hD γ) (norm_nonneg _)
    have e3 : ‖(σ : ℂ) * ((1 / (2 * Real.pi)) * RPhi T k Q y0)‖ =
        |σ| * (1 / (2 * Real.pi)) * ‖RPhi T k Q y0‖ := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_one_div_two_pi, mul_assoc]
    rw [hErrdef]
    calc _ ≤ ‖(c : ℂ) * (Pint0 K 0 y0 - eexp 0 y0 * k 0)‖ +
          ‖(σ : ℂ) * ∑ γ ∈ Q, res γ * (Pint0 K γ y0 - eexp γ y0 * k γ)‖ +
          ‖(σ : ℂ) * ((1 / (2 * Real.pi)) * RPhi T k Q y0)‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ |c| * tailK K y0 + |σ| * ((∑ γ ∈ Q, ‖res γ‖) * tailK K y0) +
          |σ| * (1 / (2 * Real.pi)) * ‖RPhi T k Q y0‖ := add_le_add (add_le_add e1 e2) e3.le
      _ = _ := by ring
  have hre2 : Lim.re = c * k 0 - σ * (Ssum k Q y0).re + Err.re := by
    rw [hLim]
    simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.re_ofReal_mul]
  have hErr' : Err.re ≤ ‖Err‖ := Complex.re_le_norm _
  unfold errB
  linarith
theorem ingham_core {T : ℝ} {k K : ℝ → ℝ} (hK : BandKernel T k K) {Q : Finset ℝ}
    (hQ : ZeroSet T Q) (hRH : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0)
    {a : ℝ → ℝ} {u0 : ℝ} (hu0 : 0 ≤ u0) (hpos : ∀ u, u0 ≤ u → 0 ≤ a u)
    (hint : ∀ ε : ℝ, 0 < ε → IntegrableOn (fun u => a u * Real.exp (-(ε * u))) (Ioi 0))
    {c σ : ℝ}
    (hG : ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 4 → ∀ t : ℝ, |t| ≤ T →
      lap (fun u => (a u : ℂ)) (ε - I * t) = c / (ε - I * t) -
        σ * num (1 / 2 + ε - I * t) / ((1 / 2 + ε - I * t) * riemannZeta (1 / 2 + ε - I * t))) (y : ℝ) :
    σ * (Ssum k Q y).re ≤ c * k 0 := by
  by_contra hcon
  rw [not_le] at hcon
  obtain ⟨gap, hgapdef⟩ : ∃ g : ℝ, g = σ * (Ssum k Q y).re - c * k 0 := ⟨_, rfl⟩
  have hgap : 0 < gap := by rw [hgapdef]; linarith
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = ∑ γ ∈ Q, |k γ| * ‖res γ‖ := ⟨_, rfl⟩
  have hM : 0 ≤ M := by
    rw [hMdef]; exact Finset.sum_nonneg fun γ _ => mul_nonneg (abs_nonneg _) (norm_nonneg _)
  have hd : 0 < |σ| * M + 1 := by positivity
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = gap / (2 * (|σ| * M + 1)) := ⟨_, rfl⟩
  have hη : 0 < η := by rw [hηdef]; positivity
  have hδ : Tendsto (errB a K k Q T u0 c σ) atTop (𝓝 0) := by
    have h1 := E0_tendsto hK zero_le_one (hint 1 one_pos) u0
    have h2 := (tailK_tendsto hK).const_mul (|c| + |σ| * ∑ γ ∈ Q, ‖res γ‖)
    have h3 := ((Phi_segment_RL (T := T) k Q).norm).const_mul (|σ| * (1 / (2 * Real.pi)))
    have h4 := (h1.add h2).add h3
    simp only [norm_zero, mul_zero, add_zero] at h4
    exact h4
  have hshift : Tendsto (fun n : ℕ => y + (n : ℝ)) atTop atTop :=
    tendsto_atTop.mpr fun b => (eventually_ge_atTop ⌈b - y⌉₊).mono fun n hn => by
      have := Nat.ceil_le.mp hn; linarith
  have hev := (tendsto_order.1 (hδ.comp hshift)).2 (gap / 2) (by positivity)
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp hev
  obtain ⟨n, hn, hper⟩ := exists_almost_period Q hη N0
  have hb := limit_bound hK hQ hRH hu0 hpos hint hG (y + n)
  have hδn : errB a K k Q T u0 c σ (y + n) < gap / 2 := hN0 n hn
  have hSdiff : ‖Ssum k Q (y + n) - Ssum k Q y‖ ≤ M * η := by
    rw [Ssum, Ssum, ← Finset.sum_sub_distrib, hMdef, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun γ hγ => ?_)
    have e : eexp γ (y + n) - eexp γ y = eexp γ y * (cexp (I * γ * n) - 1) := by
      simp only [eexp]
      rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; push_cast; ring
    have e' : (k γ : ℂ) * (res γ * eexp γ (y + n)) - k γ * (res γ * eexp γ y) =
        k γ * (res γ * (eexp γ (y + n) - eexp γ y)) := by ring
    rw [e', e, norm_mul, norm_mul, norm_mul, norm_eexp, one_mul, Complex.norm_real,
      Real.norm_eq_abs, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (hper γ hγ).le (by positivity)
  have hre : σ * (Ssum k Q y).re - σ * (Ssum k Q (y + n)).re ≤ |σ| * (M * η) := by
    have h1 : |(Ssum k Q (y + n) - Ssum k Q y).re| ≤ ‖Ssum k Q (y + n) - Ssum k Q y‖ :=
      Complex.abs_re_le_norm _
    rw [Complex.sub_re] at h1
    have e : σ * (Ssum k Q y).re - σ * (Ssum k Q (y + n)).re =
        σ * -((Ssum k Q (y + n)).re - (Ssum k Q y).re) := by ring
    rw [e]
    calc σ * -((Ssum k Q (y + n)).re - (Ssum k Q y).re)
        ≤ |σ * -((Ssum k Q (y + n)).re - (Ssum k Q y).re)| := le_abs_self _
      _ = |σ| * |(Ssum k Q (y + n)).re - (Ssum k Q y).re| := by rw [abs_mul, abs_neg]
      _ ≤ |σ| * (M * η) := mul_le_mul_of_nonneg_left (h1.trans hSdiff) (abs_nonneg _)
  have hηb : |σ| * (M * η) < gap / 2 := by
    have e : |σ| * (M * η) = (|σ| * M) / (|σ| * M + 1) * (gap / 2) := by
      rw [hηdef]; field_simp
    have h1 : (|σ| * M) / (|σ| * M + 1) < 1 := (div_lt_one hd).mpr (by linarith)
    rw [e]
    nlinarith
  have hcast : ((y + n : ℝ)) = y + (n : ℝ) := rfl
  linarith
end Sun212496

namespace Sun212496
open Complex MeasureTheory Filter Topology Set
open ArithmeticFunction

/- 负部分和的系数、Euler 乘积及 Mellin 变换。 -/
def coeff (n : ℕ) : ℤ :=
  -(if (n + cardFactors n) % 2 = 0 then 1 else -1)
theorem coeff_bdd (n : ℕ) : |coeff n| ≤ 1 := by
  unfold coeff
  split <;> norm_num
theorem coeff_eq {n : ℕ} (hn : n ≠ 0) :
    coeff n = liouville n - 2 * (if n % 2 = 0 then liouville n else 0) := by
  rw [coeff, liouville_apply hn]
  rcases Nat.even_or_odd (cardFactors n) with h|h
  · rw [h.neg_one_pow]
    obtain ⟨k,hk⟩ := h
    split_ifs <;> omega
  · rw [h.neg_one_pow]
    obtain ⟨k,hk⟩ := h
    split_ifs <;> omega
noncomputable def lf {s : ℂ} (hs : s ≠ 0) : ℕ →*₀ ℂ where
  toFun n := (liouville n : ℂ) * riemannZetaSummandHom hs n
  map_zero' := by simp
  map_one' := by simp [liouville_apply_one]
  map_mul' m n := by rw [liouville_apply_mul, Int.cast_mul, map_mul]; ring
theorem series_id {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => (coeff n : ℂ)) s * riemannZeta s = wt s := by
  have hn : s ≠ 0 := by rintro rfl; norm_num at hs
  have hs2 : 1 < (2*s).re := by norm_num; linarith
  have hf : Summable (fun n => ‖lf hn n‖) := by
    refine (summable_riemannZetaSummand hs).of_nonneg_of_le (fun n => norm_nonneg _) ?_
    intro n
    change ‖(liouville n : ℂ) * riemannZetaSummandHom hn n‖ ≤ _
    by_cases h : n = 0
    · subst n; simp
    rw [norm_mul, liouville_apply h, Int.cast_pow, norm_pow]
    simp
  have hprod := (EulerProduct.eulerProduct_completely_multiplicative_hasProd hf).mul
    (riemannZeta_eulerProduct_hasProd hs)
  have he : (∑' n, lf hn n) * riemannZeta s = riemannZeta (2*s) := by
    apply hprod.unique
    convert riemannZeta_eulerProduct_hasProd hs2 using 1
    ext p
    change (1 - (liouville p : ℂ) * (p : ℂ)^(-s))⁻¹ * (1 - (p : ℂ)^(-s))⁻¹ =
      (1 - (p : ℂ)^(-(2*s)))⁻¹
    rw [liouville_apply p.prop.ne_zero, cardFactors_apply_prime p.prop,
      show -(2*s) = -s + -s by ring, Complex.cpow_add _ _ (by exact_mod_cast p.prop.ne_zero),
      ← mul_inv, pow_one]
    push_cast
    congr 1
    ring
  let ev := fun n : ℕ => if n % 2 = 0 then lf hn n else 0
  have hk : HasSum ev (lf hn 2 * ∑' n, lf hn n) := by
    have hi : Function.Injective (fun n : ℕ => 2*n) := by intro i j h; dsimp at h; omega
    apply (hi.hasSum_iff (f := ev) ?_).mp
    · simpa [Function.comp_def, ev, map_mul] using hf.of_norm.hasSum.mul_left (lf hn 2)
    · intro x hx
      have : x % 2 ≠ 0 := by
        intro e
        exact hx ⟨x/2, by dsimp; omega⟩
      simp [ev, this]
  have hh := hf.of_norm.hasSum.sub (hk.mul_left 2)
  have eq : LSeries (fun n => (coeff n : ℂ)) s = (∑' n, lf hn n) - 2 * (lf hn 2 * ∑' n, lf hn n) := by
    rw [← hh.tsum_eq]
    apply tsum_congr
    intro n
    by_cases h : n = 0
    · subst n; simp [LSeries.term_def, ev]
    rw [LSeries.term_def, if_neg h, coeff_eq h]
    change _ = lf hn n - 2 * ev n
    simp only [ev, lf, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk, riemannZetaSummandHom,
      Complex.cpow_neg, div_eq_mul_inv]
    split <;> push_cast <;> ring
  have htwo : lf hn 2 = -cexp (-(s * (Real.log 2 : ℂ))) := by
    change (liouville 2 : ℂ) * ((2:ℕ) : ℂ)^(-s) = _
    rw [liouville_apply (by decide), cardFactors_apply_prime Nat.prime_two,
      Complex.ofReal_log (by norm_num), Complex.cpow_def]
    norm_num
    rw [mul_comm (Complex.log 2)]
  rw [eq, htwo, wt, tw, ← he]
  ring
def negSumNat (n : ℕ) : ℤ := ∑ k ∈ Finset.Icc 1 n, coeff k
noncomputable def negSum (x : ℝ) : ℤ := ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, coeff n
theorem abs_negSumNat_le (n : ℕ) : |(negSumNat n : ℝ)| ≤ n := by
  unfold negSumNat
  push_cast
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h : ∀ k ∈ Finset.Icc 1 n, |((coeff k : ℤ) : ℝ)| ≤ 1 := fun k _ => by
    exact_mod_cast coeff_bdd k
  refine (Finset.sum_le_sum h).trans ?_
  simp
theorem abs_negSum_le {x : ℝ} (hx : 0 ≤ x) : |(negSum x : ℝ)| ≤ x :=
  (abs_negSumNat_le ⌊x⌋₊).trans (Nat.floor_le hx)
theorem measurable_negSum : Measurable fun t : ℝ => (negSum t : ℝ) :=
  (measurable_from_nat (f := fun n : ℕ => (negSumNat n : ℝ))).comp Nat.measurable_floor
noncomputable def FM (s : ℂ) : ℂ := ∫ t in Ioi (1 : ℝ), (negSum t : ℂ) * (t : ℂ) ^ (-(s + 1))
theorem FM_of_one_lt {s : ℂ} (hs : 1 < s.re) : FM s = wt s / (s * riemannZeta s) := by
  have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, ‖((coeff k : ℤ) : ℂ)‖)
      =O[atTop] fun n => (n : ℝ) ^ (1 : ℝ) := by
    refine Asymptotics.isBigO_of_le _ fun n => ?_
    rw [Real.rpow_one, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _),
      Real.norm_of_nonneg (Nat.cast_nonneg n)]
    have h : ∀ k ∈ Finset.Icc 1 n, ‖((coeff k : ℤ) : ℂ)‖ ≤ 1 := fun k _ => by
      rw [Complex.norm_intCast]; exact_mod_cast coeff_bdd k
    refine (Finset.sum_le_sum h).trans ?_
    simp
  have h1 := LSeries_eq_mul_integral' (fun n => ((coeff n : ℤ) : ℂ))
    zero_le_one hs hO
  have h2 := series_id hs
  have h3 : (∫ t in Ioi (1 : ℝ), (∑ k ∈ Finset.Icc 1 ⌊t⌋₊,
      ((coeff k : ℤ) : ℂ)) * (t : ℂ) ^ (-(s + 1))) = FM s := by
    unfold FM negSum; simp only [Int.cast_sum]
  rw [h3] at h1
  rw [h1] at h2
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  rw [eq_div_iff (mul_ne_zero hs0 (riemannZeta_ne_zero_of_one_lt_re hs)), ← h2]
  ring
noncomputable def mfun (u : ℝ) : ℝ := (negSum (Real.exp u) : ℝ) * Real.exp (-(u / 2))
theorem measurable_mfun : Measurable mfun :=
  (measurable_negSum.comp Real.measurable_exp).mul
    (Real.measurable_exp.comp (measurable_id.div_const 2).neg)
theorem lap_mfun (w : ℂ) : lap (fun u => (mfun u : ℂ)) w = FM (1 / 2 + w) := by
  unfold lap FM
  have h := integral_comp_exp_Ioi
    (fun y : ℝ => (negSum y : ℂ) * (y : ℂ) ^ (-(1 / 2 + w + 1))) 0
  rw [Real.exp_zero] at h
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
  show (mfun u : ℂ) * cexp (-(w * u)) = Real.exp u •
    ((negSum (Real.exp u) : ℂ) * ((Real.exp u : ℝ) : ℂ) ^ (-(1 / 2 + w + 1)))
  have hpow : ((Real.exp u : ℝ) : ℂ) ^ (-(1 / 2 + w + 1)) = cexp (u * (-(1 / 2 + w + 1))) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos u).ne'),
      ← Complex.ofReal_log (Real.exp_pos u).le, Real.log_exp]
  rw [hpow, Complex.real_smul, mfun]
  push_cast
  rw [mul_assoc, ← Complex.exp_add, mul_left_comm, ← Complex.exp_add]
  congr 2
  ring
theorem integrableOn_rexp_neg {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun u : ℝ => Real.exp (-(ε * u))) (Ioi 0) := by
  have h := (integrableOn_exp_mul_complex_Ioi (a := -(ε : ℂ)) (by simpa using hε) 0).norm
  refine h.congr (Eventually.of_forall fun u => ?_)
  show ‖cexp (-(ε : ℂ) * u)‖ = Real.exp (-(ε * u))
  rw [Complex.norm_exp]; simp
theorem tri_zero (T : ℝ) : tri T 0 = 1 := by
  simp [tri]
end Sun212496

namespace Sun212496
open Complex MeasureTheory Filter Topology Set
theorem pow_mul_exp_neg_le {δ : ℝ} (hδ : 0 < δ) (n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    u ^ n * Real.exp (-(δ * u)) ≤ n.factorial / δ ^ n := by
  have h := Real.pow_div_factorial_le_exp (x := δ * u) (by positivity) n
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have hδn : 0 < δ ^ n := pow_pos hδ n
  rw [div_le_iff₀ hf] at h
  rw [le_div_iff₀ hδn, Real.exp_neg, ← div_eq_mul_inv, div_mul_eq_mul_div,
    div_le_iff₀ (Real.exp_pos _)]
  calc u ^ n * δ ^ n = (δ * u) ^ n := by rw [mul_pow]; ring
    _ ≤ Real.exp (δ * u) * n.factorial := h
    _ = n.factorial * Real.exp (δ * u) := mul_comm _ _
noncomputable def lapn (g : ℝ → ℝ) (n : ℕ) (w : ℂ) : ℂ :=
  ∫ u in Ioi (0 : ℝ), (g u : ℂ) * (-(u : ℂ)) ^ n * cexp (-(w * u))
theorem lapn_zero (g : ℝ → ℝ) (w : ℂ) : lapn g 0 w = lap (fun u => (g u : ℂ)) w := by
  simp [lapn, lap]
theorem norm_lapn_integrand_le {g : ℝ → ℝ} {ε δ : ℝ} (hδ : 0 < δ) (n : ℕ) {z : ℂ}
    (hz : ε + δ ≤ z.re) {u : ℝ} (hu : 0 < u) :
    ‖(g u : ℂ) * (-(u : ℂ)) ^ n * cexp (-(z * u))‖ ≤
      n.factorial / δ ^ n * |g u * Real.exp (-(ε * u))| := by
  have hre : (-(z * (u : ℂ))).re = -(z.re * u) := by simp
  rw [norm_mul, norm_mul, norm_pow, norm_neg, Complex.norm_real, Complex.norm_real,
    Complex.norm_exp, hre, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hu, abs_mul,
    abs_of_pos (Real.exp_pos _)]
  have h1 := pow_mul_exp_neg_le hδ n hu.le
  have h2 : Real.exp (-(z.re * u)) ≤ Real.exp (-(ε * u)) * Real.exp (-(δ * u)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith
  calc |g u| * u ^ n * Real.exp (-(z.re * u))
      ≤ |g u| * u ^ n * (Real.exp (-(ε * u)) * Real.exp (-(δ * u))) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (u ^ n * Real.exp (-(δ * u))) * (|g u| * Real.exp (-(ε * u))) := by ring
    _ ≤ n.factorial / δ ^ n * (|g u| * Real.exp (-(ε * u))) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
theorem lapn_integrand_measurable {g : ℝ → ℝ} (hg : Measurable g) (n : ℕ) (w : ℂ) :
    Measurable fun u : ℝ => (g u : ℂ) * (-(u : ℂ)) ^ n * cexp (-(w * u)) := by
  have h1 : Measurable fun u : ℝ => (g u : ℂ) := Complex.measurable_ofReal.comp hg
  have h2 : Continuous fun u : ℝ => (-(u : ℂ)) ^ n * cexp (-(w * u)) := by fun_prop
  have e : (fun u : ℝ => (g u : ℂ) * (-(u : ℂ)) ^ n * cexp (-(w * u))) =
      (fun u : ℝ => (g u : ℂ)) * fun u : ℝ => (-(u : ℂ)) ^ n * cexp (-(w * u)) := by
    funext u; simp [mul_assoc]
  rw [e]
  exact h1.mul h2.measurable
theorem lapn_integrable {g : ℝ → ℝ} (hg : Measurable g) {ε₁ : ℝ}
    (hint : ∀ ε, ε₁ < ε → IntegrableOn (fun u => g u * Real.exp (-(ε * u))) (Ioi 0)) (n : ℕ)
    {w : ℂ} (hw : ε₁ < w.re) :
    IntegrableOn (fun u : ℝ => (g u : ℂ) * (-(u : ℂ)) ^ n * cexp (-(w * u))) (Ioi 0) := by
  obtain ⟨ε, h1, h2⟩ := exists_between hw
  have hb := ((hint ε h1).abs.const_mul ((n.factorial : ℝ) / (w.re - ε) ^ n))
  refine Integrable.mono' hb (lapn_integrand_measurable hg n w).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu => ?_)
  exact norm_lapn_integrand_le (sub_pos.mpr h2) n (by linarith) hu
theorem lapn_hasDerivAt {g : ℝ → ℝ} (hg : Measurable g) {ε₁ : ℝ}
    (hint : ∀ ε, ε₁ < ε → IntegrableOn (fun u => g u * Real.exp (-(ε * u))) (Ioi 0)) (n : ℕ)
    {w : ℂ} (hw : ε₁ < w.re) : HasDerivAt (lapn g n) (lapn g (n + 1) w) w := by
  set δ : ℝ := (w.re - ε₁) / 3 with hδdef
  have hδ : 0 < δ := by rw [hδdef]; linarith
  have hball : ∀ z ∈ Metric.ball w δ, ε₁ + δ + δ ≤ z.re := by
    intro z hz
    have h1 : |z.re - w.re| < δ := by
      have := (Complex.abs_re_le_norm (z - w)).trans_lt (by simpa [dist_eq_norm] using hz)
      simpa using this
    have := (abs_lt.mp h1).1
    rw [hδdef] at this ⊢
    linarith
  have hb := ((hint (ε₁ + δ) (by linarith)).abs.const_mul (((n + 1).factorial : ℝ) / δ ^ (n + 1)))
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun (z : ℂ) (u : ℝ) => (g u : ℂ) * (-(u : ℂ)) ^ n * cexp (-(z * u)))
    (F' := fun (z : ℂ) (u : ℝ) => (g u : ℂ) * (-(u : ℂ)) ^ (n + 1) * cexp (-(z * u)))
    (x₀ := w) (s := Metric.ball w δ)
    (bound := fun u => ((n + 1).factorial : ℝ) / δ ^ (n + 1) *
      |g u * Real.exp (-((ε₁ + δ) * u))|)
    (Metric.ball_mem_nhds w hδ)
    (Eventually.of_forall fun z => (lapn_integrand_measurable hg n z).aestronglyMeasurable)
    (lapn_integrable hg hint n hw)
    (lapn_integrand_measurable hg (n + 1) w).aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu z hz =>
      norm_lapn_integrand_le hδ (n + 1) (hball z hz) hu))
    hb
    (Eventually.of_forall fun u z _ => by
      have h1 : HasDerivAt (fun z : ℂ => cexp (-(z * u))) (cexp (-(z * u)) * (-(u : ℂ))) z := by
        have h0 : HasDerivAt (fun z : ℂ => -(z * (u : ℂ))) (-(u : ℂ)) z := by
          have := ((hasDerivAt_id z).mul_const (u : ℂ)).neg
          rw [one_mul] at this
          exact this
        exact h0.cexp
      have h2 := h1.const_mul ((g u : ℂ) * (-(u : ℂ)) ^ n)
      have e : (g u : ℂ) * (-(u : ℂ)) ^ n * (cexp (-(z * u)) * (-(u : ℂ))) =
          (g u : ℂ) * (-(u : ℂ)) ^ (n + 1) * cexp (-(z * u)) := by ring
      rw [e] at h2
      exact h2)
  exact key.2
theorem iteratedDeriv_lapn {g : ℝ → ℝ} (hg : Measurable g) {ε₁ : ℝ}
    (hint : ∀ ε, ε₁ < ε → IntegrableOn (fun u => g u * Real.exp (-(ε * u))) (Ioi 0)) (n : ℕ) :
    ∀ w : ℂ, ε₁ < w.re → iteratedDeriv n (lapn g 0) w = lapn g n w := by
  induction n with
  | zero => intro w _; rw [iteratedDeriv_zero]
  | succ n ih =>
    intro w hw
    have ho : IsOpen {z : ℂ | ε₁ < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hev : iteratedDeriv n (lapn g 0) =ᶠ[𝓝 w] lapn g n := by
      filter_upwards [ho.mem_nhds hw] with z hz using ih z hz
    rw [iteratedDeriv_succ, hev.deriv_eq]
    exact (lapn_hasDerivAt hg hint n hw).deriv
theorem integrableOn_exp_mono {g : ℝ → ℝ} (hg : Measurable g) (hpos : ∀ u, 0 < u → 0 ≤ g u)
    {b ε : ℝ} (hbε : b ≤ ε)
    (hb : IntegrableOn (fun u => g u * Real.exp (-(b * u))) (Ioi 0)) :
    IntegrableOn (fun u => g u * Real.exp (-(ε * u))) (Ioi 0) := by
  have hm : Measurable fun u : ℝ => g u * Real.exp (-(ε * u)) :=
    hg.mul (by fun_prop : Continuous fun u : ℝ => Real.exp (-(ε * u))).measurable
  refine Integrable.mono' hb hm.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu => ?_)
  have hu' : (0 : ℝ) < u := hu
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hpos u hu'), abs_of_pos (Real.exp_pos _)]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hpos u hu')
  nlinarith
theorem landau_step {g : ℝ → ℝ} (hg : Measurable g) (hpos : ∀ u, 0 < u → 0 ≤ g u) {ε₁ : ℝ}
    (hint : ∀ ε, ε₁ < ε → IntegrableOn (fun u => g u * Real.exp (-(ε * u))) (Ioi 0))
    {p ρ b : ℝ} (hp : ε₁ < p) (hb1 : b < p) (hb2 : p - b < ρ) {Ψ : ℂ → ℂ}
    (hΨ : DifferentiableOn ℂ Ψ (Metric.ball (p : ℂ) ρ)) (hev : Ψ =ᶠ[𝓝 (p : ℂ)] lapn g 0) :
    IntegrableOn (fun u => g u * Real.exp (-(b * u))) (Ioi 0) := by
  have hpre : ε₁ < ((p : ℝ) : ℂ).re := by simpa using hp
  have hbmem : (b : ℂ) ∈ Metric.ball (p : ℂ) ρ := by
    rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_sub_comm, abs_of_pos (sub_pos.mpr hb1)]
    exact hb2
  have hT := Complex.hasSum_taylorSeries_on_ball hΨ hbmem
  set h : ℕ → ℝ → ℝ := fun n u =>
    g u * Real.exp (-(p * u)) * (((p - b) * u) ^ n / n.factorial) with hh
  have hfun : ∀ n u, ((h n u : ℝ) : ℂ) = ((n.factorial : ℂ))⁻¹ * (((b : ℂ) - p) ^ n *
      ((g u : ℂ) * (-(u : ℂ)) ^ n * cexp (-((p : ℂ) * u)))) := by
    intro n u
    have e : (((p : ℂ) - b) * u) ^ n = ((b : ℂ) - p) ^ n * (-(u : ℂ)) ^ n := by
      rw [← mul_pow]; congr 1; ring
    simp only [hh]
    push_cast
    rw [e]
    ring
  have hci : ∀ n, IntegrableOn (fun u : ℝ => ((h n u : ℝ) : ℂ)) (Ioi 0) := by
    intro n
    have := ((lapn_integrable hg hint n hpre).const_mul (((b : ℂ) - p) ^ n)).const_mul
      ((n.factorial : ℂ))⁻¹
    exact this.congr (Eventually.of_forall fun u => (hfun n u).symm)
  have hri : ∀ n, IntegrableOn (h n) (Ioi 0) := by
    intro n
    have := (hci n).re
    simpa [IntegrableOn] using this
  have hnn : ∀ n u, 0 < u → 0 ≤ h n u := by
    intro n u hu
    have := hpos u hu
    have hpb : 0 ≤ (p - b) * u := mul_nonneg (sub_pos.mpr hb1).le hu.le
    simp only [hh]
    positivity
  set t : ℕ → ℝ := fun n => ∫ u in Ioi (0 : ℝ), h n u with ht
  have htn : ∀ n, 0 ≤ t n := fun n =>
    setIntegral_nonneg measurableSet_Ioi fun u hu => hnn n u hu
  have hterm : ∀ n, ((n.factorial : ℂ))⁻¹ • ((b : ℂ) - p) ^ n • iteratedDeriv n Ψ (p : ℂ) =
      ((t n : ℝ) : ℂ) := by
    intro n
    rw [hev.iteratedDeriv_eq n, iteratedDeriv_lapn hg hint n _ hpre, smul_eq_mul, smul_eq_mul,
      lapn, ← integral_const_mul, ← integral_const_mul, ht]
    simp only
    rw [show ((∫ u in Ioi (0 : ℝ), h n u : ℝ) : ℂ) = ∫ u in Ioi (0 : ℝ), ((h n u : ℝ) : ℂ) from
      integral_ofReal.symm]
    exact integral_congr_ae (Eventually.of_forall fun u => (hfun n u).symm)
  have hsum : Summable t := by
    have h1 : Summable fun n => ((t n : ℝ) : ℂ) := by
      have := hT.summable
      simpa only [hterm] using this
    exact Complex.summable_ofReal.mp h1
  have hpt : ∀ u ∈ Ioi (0 : ℝ), ENNReal.ofReal (g u * Real.exp (-(b * u))) =
      ∑' n, ENNReal.ofReal (h n u) := by
    intro u hu
    have hs : HasSum (fun n : ℕ => ((p - b) * u) ^ n / n.factorial) (Real.exp ((p - b) * u)) := by
      have := NormedSpace.expSeries_div_hasSum_exp ((p - b) * u)
      rwa [← Real.exp_eq_exp_ℝ] at this
    have hs2 := hs.mul_left (g u * Real.exp (-(p * u)))
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => hnn n u hu) hs2.summable, hs2.tsum_eq,
      mul_assoc, ← Real.exp_add]
    congr 3
    ring
  have hmeas : ∀ n, Measurable (h n) := by
    intro n
    have hc : Continuous fun u : ℝ => Real.exp (-(p * u)) * (((p - b) * u) ^ n / n.factorial) := by
      fun_prop
    have e : h n = g * fun u : ℝ =>
        Real.exp (-(p * u)) * (((p - b) * u) ^ n / n.factorial) := by
      funext u; simp [hh, mul_assoc]
    rw [e]
    exact hg.mul hc.measurable
  have key : ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (g u * Real.exp (-(b * u))) =
      ENNReal.ofReal (∑' n, t n) := by
    rw [setLIntegral_congr_fun measurableSet_Ioi hpt,
      lintegral_tsum fun n => (hmeas n).ennreal_ofReal.aemeasurable,
      ENNReal.ofReal_tsum_of_nonneg htn hsum]
    refine tsum_congr fun n => ?_
    rw [ht]
    exact (ofReal_integral_eq_lintegral_ofReal (hri n)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu => hnn n u hu))).symm
  have hm : Measurable fun u : ℝ => g u * Real.exp (-(b * u)) :=
    hg.mul (by fun_prop : Continuous fun u : ℝ => Real.exp (-(b * u))).measurable
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal ((ae_restrict_iff' measurableSet_Ioi).mpr
    (Eventually.of_forall fun u hu => mul_nonneg (hpos u (mem_Ioi.mp hu)) (Real.exp_pos _).le)), key]
  exact ENNReal.ofReal_lt_top

/- 非负函数的 Laplace 变换延拓。 -/
theorem landau {g : ℝ → ℝ} (hg : Measurable g) (hpos : ∀ u, 0 < u → 0 ≤ g u) {ε₀ : ℝ}
    (hε₀ : 0 ≤ ε₀)
    (h0 : ∀ ε, ε₀ < ε → IntegrableOn (fun u => g u * Real.exp (-(ε * u))) (Ioi 0))
    (hstep : ∀ ε₁, 0 < ε₁ →
      (∀ ε, ε₁ < ε → IntegrableOn (fun u => g u * Real.exp (-(ε * u))) (Ioi 0)) →
      ∃ b, b < ε₁ ∧ IntegrableOn (fun u => g u * Real.exp (-(b * u))) (Ioi 0)) :
    ∀ ε, 0 < ε → IntegrableOn (fun u => g u * Real.exp (-(ε * u))) (Ioi 0) := by
  set S : Set ℝ := {e | 0 ≤ e ∧
    ∀ ε, e < ε → IntegrableOn (fun u => g u * Real.exp (-(ε * u))) (Ioi 0)} with hS
  have hne : S.Nonempty := ⟨ε₀, hε₀, h0⟩
  have hbdd : BddBelow S := ⟨0, fun e he => he.1⟩
  have hm0 : 0 ≤ sInf S := le_csInf hne fun e he => he.1
  have hall : ∀ ε, sInf S < ε → IntegrableOn (fun u => g u * Real.exp (-(ε * u))) (Ioi 0) := by
    intro ε hε
    obtain ⟨e, he, heε⟩ := exists_lt_of_csInf_lt hne hε
    exact he.2 ε heε
  rcases hm0.lt_or_eq with hpos' | hz
  · obtain ⟨b, hb, hbi⟩ := hstep (sInf S) hpos' hall
    have hmem : max b 0 ∈ S :=
      ⟨le_max_right _ _, fun ε hε =>
        integrableOn_exp_mono hg hpos ((le_max_left b 0).trans hε.le) hbi⟩
    have := csInf_le hbdd hmem
    have : max b 0 < sInf S := max_lt hb hpos'
    linarith
  · intro ε hε
    exact hall ε (by rw [← hz]; exact hε)
end Sun212496

namespace Sun212496
open Complex MeasureTheory Filter Topology Set

/- Euler–Maclaurin 展开及余项界。 -/
noncomputable def Bt (m : ℕ) (x : ℝ) : ℝ := bernoulliFun m (Int.fract x)
noncomputable def betaB (m : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (m + 1), |(bernoulli i : ℝ)| * (m.choose i)
theorem betaB_nonneg (m : ℕ) : 0 ≤ betaB m :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _)
theorem abs_bernoulliFun_le (m : ℕ) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    |bernoulliFun m x| ≤ betaB m := by
  unfold bernoulliFun betaB
  rw [Polynomial.bernoulli, Polynomial.map_sum, Polynomial.eval_finsetSum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Polynomial.map_monomial, Polynomial.eval_monomial, abs_mul]
  have hx : |x ^ (m - i)| ≤ 1 := by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg x) (by rw [abs_of_nonneg h0]; exact h1)
  have hc : |(algebraMap ℚ ℝ) (bernoulli i * (m.choose i))| = |(bernoulli i : ℝ)| * m.choose i := by
    simp [abs_mul]
  rw [hc]
  calc |(bernoulli i : ℝ)| * (m.choose i) * |x ^ (m - i)|
      ≤ |(bernoulli i : ℝ)| * (m.choose i) * 1 := mul_le_mul_of_nonneg_left hx (by positivity)
    _ = _ := mul_one _
theorem abs_Bt_le (m : ℕ) (x : ℝ) : |Bt m x| ≤ betaB m :=
  abs_bernoulliFun_le m (Int.fract_nonneg x) (Int.fract_lt_one x).le
theorem measurable_Bt (m : ℕ) : Measurable (Bt m) :=
  (continuous_bernoulliFun (k := m)).measurable.comp measurable_fract
noncomputable def Rem (N m : ℕ) (s : ℂ) : ℂ :=
  ∫ x in Ioi (N : ℝ), (Bt m x : ℂ) * (x : ℂ) ^ (-s - m)
theorem Rem_integrable {N m : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 1 < s.re + m) :
    IntegrableOn (fun x : ℝ => (Bt m x : ℂ) * (x : ℂ) ^ (-s - m)) (Ioi (N : ℝ)) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hre : (-s - (m : ℂ)).re < -1 := by simp; linarith
  have h1 := integrableOn_Ioi_cpow_of_lt hre hN0
  exact Integrable.bdd_mul (c := betaB m) h1
    (Complex.measurable_ofReal.comp (measurable_Bt m)).aestronglyMeasurable
    (Eventually.of_forall fun x => by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_Bt_le m x)
theorem norm_Rem_le {N m : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 1 < s.re + m) :
    ‖Rem N m s‖ ≤ betaB m * ((N : ℝ) ^ (1 - s.re - m) / (s.re + m - 1)) := by
  unfold Rem
  refine (norm_integral_le_integral_norm _).trans ?_
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have ha : (-s.re - m) < -1 := by linarith
  have hint := integral_Ioi_rpow_of_lt ha hN0
  have hI : IntegrableOn (fun t : ℝ => t ^ (-s.re - m)) (Ioi (N : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt ha hN0
  calc ∫ x in Ioi (N : ℝ), ‖(Bt m x : ℂ) * (x : ℂ) ^ (-s - m)‖
      ≤ ∫ x in Ioi (N : ℝ), betaB m * x ^ (-s.re - m) := by
        refine setIntegral_mono_on (Rem_integrable hN hs).norm (hI.const_mul _) measurableSet_Ioi
          fun x hx => ?_
        have hx0 : 0 < x := hN0.trans hx
        have hre : (-s - (m : ℂ)).re = -s.re - m := by simp
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_cpow_eq_rpow_re_of_pos hx0, hre]
        exact mul_le_mul_of_nonneg_right (abs_Bt_le m x) (Real.rpow_nonneg hx0.le _)
    _ = betaB m * ((N : ℝ) ^ (1 - s.re - m) / (s.re + m - 1)) := by
        rw [integral_const_mul, hint]
        congr 1
        rw [show (-s.re - (m : ℝ) + 1) = 1 - s.re - m by ring, neg_div, ← div_neg]
        congr 1; ring
theorem Rem_differentiableAt {N m : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 1 < s.re + m) :
    DifferentiableAt ℂ (Rem N m) s := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  set g : ℝ → ℂ := (Ioi (N : ℝ)).indicator (fun x => (Bt m x : ℂ)) with hg
  have hR : Rem N m = fun z => mellin g (-z - m + 1) := by
    funext z
    unfold Rem mellin
    have e : ∀ x : ℝ, (x : ℂ) ^ (-z - m + 1 - 1) • g x =
        (Ioi (N : ℝ)).indicator (fun x : ℝ => (Bt m x : ℂ) * (x : ℂ) ^ (-z - m)) x := by
      intro x
      by_cases hx : x ∈ Ioi (N : ℝ)
      · rw [hg, indicator_of_mem hx, indicator_of_mem hx, smul_eq_mul, mul_comm,
          add_sub_cancel_right]
      · rw [hg, indicator_of_notMem hx, indicator_of_notMem hx, smul_zero]
    simp only [e]
    rw [setIntegral_indicator measurableSet_Ioi,
      show Ioi (0 : ℝ) ∩ Ioi (N : ℝ) = Ioi (N : ℝ) from
        inter_eq_right.mpr (Ioi_subset_Ioi (Nat.cast_nonneg N))]
  have hgm : Measurable g :=
    (Complex.measurable_ofReal.comp (measurable_Bt m)).indicator measurableSet_Ioi
  have hgb : ∀ x : ℝ, ‖g x‖ ≤ betaB m := by
    intro x
    by_cases hx : x ∈ Ioi (N : ℝ)
    · rw [hg, indicator_of_mem hx, Complex.norm_real, Real.norm_eq_abs]; exact abs_Bt_le m x
    · rw [hg, indicator_of_notMem hx, norm_zero]; exact betaB_nonneg m
  have hloc : LocallyIntegrableOn g (Ioi 0) :=
    (((continuous_const (y := betaB m)).locallyIntegrable (μ := volume)).mono
      hgm.aestronglyMeasurable (Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (betaB_nonneg m)]; exact hgb x)).locallyIntegrableOn _
  have htop : g =O[atTop] (fun x : ℝ => x ^ (-(0 : ℝ))) := by
    refine Asymptotics.IsBigO.of_bound (betaB m) (Eventually.of_forall fun x => ?_)
    simpa using hgb x
  have hbot : g =O[𝓝[>] 0] (fun x : ℝ => x ^ (-((-s - m + 1).re - 1))) := by
    refine Asymptotics.IsBigO.of_bound 0 ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hN0)] with x hx
    have hx' : x ∉ Ioi (N : ℝ) := by
      simp only [mem_Ioi, not_lt]; exact le_of_lt hx
    rw [hg, indicator_of_notMem hx', norm_zero, zero_mul]
  have hd := mellin_differentiableAt_of_isBigO_rpow (s := -s - m + 1) hloc htop
    (by simp; linarith) hbot (by linarith)
  rw [hR]
  have hlin : DifferentiableAt ℂ (fun z : ℂ => -z - m + 1) s := by fun_prop
  exact DifferentiableAt.comp (g := mellin g) (f := fun z : ℂ => -z - m + 1) s hd hlin
theorem continuous_Bt {m : ℕ} (hm : m ≠ 1) : Continuous (Bt m) :=
  ((continuous_bernoulliFun (k := m)).continuousOn (s := Icc 0 1)).comp_fract''
    (bernoulliFun_endpoints_eq_of_ne_one hm).symm
theorem hasDerivAt_Bt (m : ℕ) {x : ℝ} (hx : x ∉ range (Int.cast : ℤ → ℝ)) :
    HasDerivAt (Bt (m + 1)) ((m + 1 : ℝ) * Bt m x) x := by
  have hlt : (⌊x⌋ : ℝ) < x := lt_of_le_of_ne (Int.floor_le x) fun h => hx ⟨⌊x⌋, h⟩
  have hev : ∀ᶠ y in 𝓝 x, Bt (m + 1) y = bernoulliFun (m + 1) (y - ⌊x⌋) := by
    filter_upwards [Ioo_mem_nhds hlt (Int.lt_floor_add_one x)] with y hy
    have hfl : ⌊y⌋ = ⌊x⌋ := Int.floor_eq_iff.mpr ⟨hy.1.le, hy.2⟩
    rw [Bt, ← Int.self_sub_floor, hfl]
  have h1 := (hasDerivAt_bernoulliFun (m + 1) (x - ⌊x⌋)).comp x ((hasDerivAt_id x).sub_const _)
  have h2 : HasDerivAt (fun y : ℝ => bernoulliFun (m + 1) (y - ⌊x⌋)) ((m + 1 : ℝ) * Bt m x) x := by
    have e : ((m + 1 : ℕ) : ℝ) * bernoulliFun (m + 1 - 1) (x - ⌊x⌋) * 1 = (m + 1 : ℝ) * Bt m x := by
      rw [mul_one, Nat.add_sub_cancel, Bt, Int.self_sub_floor]; push_cast; ring
    rw [← e]; exact h1
  exact h2.congr_of_eventuallyEq hev
theorem hasDerivAt_ofReal_cpow {c : ℂ} (hc : c ≠ 0) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => (y : ℂ) ^ c) (c * (x : ℂ) ^ (c - 1)) x := by
  have h := (hasDerivAt_ofReal_cpow_const' (r := c - 1) hx.ne'
    (by intro h; apply hc; linear_combination h)).mul_const c
  have e : (fun y : ℝ => (y : ℂ) ^ (c - 1 + 1) / (c - 1 + 1) * c) = fun y : ℝ => (y : ℂ) ^ c := by
    funext y; rw [sub_add_cancel, div_mul_cancel₀ _ hc]
  rw [e] at h
  rw [mul_comm]; exact h
theorem Rem_succ {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) {s : ℂ} (hs : 1 < s.re + m) :
    Rem N m s = -((bernoulli (m + 1) : ℚ) : ℂ) * ((N : ℂ) ^ (-s - m)) / (m + 1) +
      (s + m) / (m + 1) * Rem N (m + 1) s := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hm1 : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  have hc0 : (-s - (m : ℂ)) ≠ 0 := by
    intro h
    have h' := congrArg Complex.re h
    simp at h'; linarith
  have hs' : 1 < s.re + ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
  set G : ℝ → ℂ := fun x => (Bt (m + 1) x : ℂ) * (x : ℂ) ^ (-s - m) / (m + 1) with hG
  set G' : ℝ → ℂ := fun x => (Bt m x : ℂ) * (x : ℂ) ^ (-s - m) -
    (s + m) / (m + 1) * ((Bt (m + 1) x : ℂ) * (x : ℂ) ^ (-s - ((m + 1 : ℕ) : ℂ))) with hG'
  have hderiv : ∀ x : ℝ, 0 < x → x ∉ range (Int.cast : ℤ → ℝ) → HasDerivAt G (G' x) x := by
    intro x hx0 hx
    have hB : HasDerivAt (fun y : ℝ => (Bt (m + 1) y : ℂ)) (((m + 1 : ℝ) * Bt m x : ℝ) : ℂ) x :=
      (hasDerivAt_Bt m hx).ofReal_comp
    have hP := hasDerivAt_ofReal_cpow hc0 hx0
    have h := (hB.mul hP).div_const ((m : ℂ) + 1)
    convert! h using 1
    simp only [hG']
    have e : (-s - ((m + 1 : ℕ) : ℂ)) = -s - m - 1 := by push_cast; ring
    rw [e]
    push_cast
    field_simp
    ring
  have hcontB : Continuous fun x : ℝ => (Bt (m + 1) x : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_Bt (by omega))
  have hcont : ∀ b : ℝ, ContinuousOn G (Icc (N : ℝ) b) := by
    intro b x hx
    have hx0 : 0 < x := lt_of_lt_of_le hN0 hx.1
    have h1 : ContinuousAt (fun y : ℝ => (y : ℂ) ^ (-s - (m : ℂ))) x :=
      Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr hx0.ne')
    exact ((hcontB.continuousAt.mul h1).div_const _).continuousWithinAt
  have hint : IntegrableOn G' (Ioi (N : ℝ)) :=
    (Rem_integrable hN hs).sub ((Rem_integrable hN hs').const_mul _)
  have hftc : ∀ b : ℝ, (N : ℝ) ≤ b → ∫ x in (N : ℝ)..b, G' x = G b - G N := by
    intro b hb
    refine integral_eq_of_hasDerivAt_off_countable_of_le G G' hb
      (countable_range _) (hcont b) (fun x hx => hderiv x (hN0.trans hx.1.1) hx.2) ?_
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mpr
      (hint.mono_set Ioc_subset_Ioi_self)
  have hlim1 := intervalIntegral_tendsto_integral_Ioi (N : ℝ) hint tendsto_id
  have hG0 : Tendsto G atTop (𝓝 0) := by
    have hpos : 0 < s.re + m := by linarith
    have ht : Tendsto (fun b : ℝ => betaB (m + 1) / (m + 1) * b ^ (-(s.re + m))) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop hpos).const_mul (betaB (m + 1) / (m + 1))
    refine squeeze_zero_norm' ?_ ht
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with b hb
    have hre : (-s - (m : ℂ)).re = -(s.re + m) := by simp; ring
    have hn : ‖((m : ℂ) + 1)‖ = (m : ℝ) + 1 := by
      have : ((m : ℂ) + 1) = ((m + 1 : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [hG, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos hb, hre, hn, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (abs_Bt_le (m + 1) b) (Real.rpow_nonneg hb.le _)) (by positivity)
  have hlim2 : Tendsto (fun b : ℝ => G b - G N) atTop (𝓝 (0 - G N)) := hG0.sub_const _
  have heq : ∫ x in Ioi (N : ℝ), G' x = 0 - G N :=
    tendsto_nhds_unique (hlim1.congr' ((eventually_ge_atTop (N : ℝ)).mono hftc)) hlim2
  have hsplit : ∫ x in Ioi (N : ℝ), G' x = Rem N m s - (s + m) / (m + 1) * Rem N (m + 1) s := by
    rw [hG', integral_sub (Rem_integrable hN hs) ((Rem_integrable hN hs').const_mul _),
      integral_const_mul]
    rfl
  have hGN : G N = ((bernoulli (m + 1) : ℚ) : ℂ) * ((N : ℂ) ^ (-s - m)) / (m + 1) := by
    have hB : Bt (m + 1) (N : ℝ) = ((bernoulli (m + 1) : ℚ) : ℝ) := by
      rw [Bt, Int.fract_natCast, bernoulliFun_eval_zero]
    simp only [hG, hB]
    push_cast
    rfl
  rw [hsplit, hGN] at heq
  linear_combination heq
theorem tail_formula {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = ∑ n ∈ Finset.Ico 1 N, (n : ℂ) ^ (-s) + N * (N : ℂ) ^ (-s) / (s - 1) +
      (N : ℂ) ^ (-s) / 2 - s * Rem N 1 s := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have hs1 : s - 1 ≠ 0 := by
    intro h
    have h' := congrArg Complex.re h
    simp at h'; linarith
  have hs1' : -s + 1 ≠ 0 := by
    intro h; apply hs1; linear_combination -h
  set f : ℕ → ℂ := fun n => if N ≤ n then 1 else 0 with hf
  set g : ℕ → ℂ := fun n => if N ≤ n then 0 else 1 with hg
  have hfb : ∀ n, ‖f n‖ ≤ 1 := fun n => by simp only [hf]; split_ifs <;> simp
  have hgb : ∀ n, ‖g n‖ ≤ 1 := fun n => by simp only [hg]; split_ifs <;> simp
  have hfS : LSeriesSummable f s := LSeriesSummable_of_bounded_of_one_lt_re (fun n _ => hfb n) hs
  have hgS : LSeriesSummable g s := LSeriesSummable_of_bounded_of_one_lt_re (fun n _ => hgb n) hs
  have hsum : riemannZeta s = LSeries g s + LSeries f s := by
    rw [← LSeries_one_eq_riemannZeta hs, ← LSeries_add hgS hfS]
    refine LSeries_congr (fun {n} _ => ?_) s
    simp only [Pi.one_apply, Pi.add_apply, hf, hg]; split_ifs <;> simp
  have hLg : LSeries g s = ∑ n ∈ Finset.Ico 1 N, (n : ℂ) ^ (-s) := by
    unfold LSeries
    rw [tsum_eq_sum (s := Finset.range N) (fun n hn => by
      have hNn : N ≤ n := by simpa using hn
      simp [LSeries.term, hg, hNn])]
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < N)]
    simp only [LSeries.term_zero, zero_add]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn' := Finset.mem_Ico.mp hn
    rw [LSeries.term_of_ne_zero (by omega), hg]
    have hnN : ¬ N ≤ n := by omega
    simp only [hnN, ↓reduceIte]
    rw [one_div, Complex.cpow_neg]
  have hpart : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, f k = ((n + 1 - N : ℕ) : ℂ) := by
    intro n
    simp only [hf]
    rw [Finset.sum_boole]
    congr 1
    have hfil : (Finset.Icc 1 n).filter (fun k => N ≤ k) = Finset.Icc N n := by
      ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [hfil, Nat.card_Icc]
  have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, f k) =O[atTop] fun n => (n : ℝ) ^ (1 : ℝ) := by
    refine Asymptotics.isBigO_of_le _ fun n => ?_
    rw [hpart, Real.rpow_one, Complex.norm_natCast, Real.norm_of_nonneg (Nat.cast_nonneg n)]
    exact_mod_cast (by omega : n + 1 - N ≤ n)
  have hL := LSeries_eq_mul_integral f zero_le_one hs hfS hO
  have hI : ∫ t in Ioi (1 : ℝ), (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, f k) * (t : ℂ) ^ (-(s + 1)) =
      N * (N : ℂ) ^ (-s) / (s - 1) - (N - 1 / 2) * ((N : ℂ) ^ (-s) / s) - Rem N 1 s := by
    set h' : ℝ → ℂ := fun t => ((t : ℂ) - N + 1 / 2 - (Bt 1 t : ℂ)) * (t : ℂ) ^ (-(s + 1)) with hh'
    have hae : ∀ᵐ t : ℝ ∂((volume : Measure ℝ).restrict (Ioi (1 : ℝ))),
        (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, f k) * (t : ℂ) ^ (-(s + 1)) = (Ioi (N : ℝ)).indicator h' t := by
      have hne : ∀ᵐ t ∂(volume : Measure ℝ), t ∉ ({(N : ℝ)} : Set ℝ) :=
        (countable_singleton (N : ℝ)).ae_notMem volume
      refine (ae_restrict_iff' measurableSet_Ioi).mpr (hne.mono fun t htN ht1 => ?_)
      have htN' : t ≠ (N : ℝ) := by simpa using htN
      have ht1' : (1 : ℝ) < t := ht1
      rw [hpart]
      rcases lt_or_gt_of_ne htN' with hlt | hgt
      · have hfl : ⌊t⌋₊ < N := (Nat.floor_lt (by linarith)).mpr hlt
        have hz : ⌊t⌋₊ + 1 - N = 0 := by omega
        rw [indicator_of_notMem (by simp only [mem_Ioi, not_lt]; exact hlt.le), hz]
        simp
      · have ht0 : (0 : ℝ) ≤ t := by linarith
        have hfl : N ≤ ⌊t⌋₊ := Nat.le_floor hgt.le
        rw [indicator_of_mem (mem_Ioi.mpr hgt), hh']
        congr 1
        have h1 : ((⌊t⌋₊ + 1 - N : ℕ) : ℝ) = (⌊t⌋₊ : ℝ) + 1 - N := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        have h2 : (⌊t⌋₊ : ℝ) = t - Int.fract t := by
          have h3 : ((⌊t⌋₊ : ℤ) : ℝ) = ((⌊t⌋ : ℤ) : ℝ) := by rw [Int.natCast_floor_eq_floor ht0]
          rw [Int.cast_natCast] at h3
          rw [h3, ← Int.self_sub_floor]; ring
        have h4 : Bt 1 t = Int.fract t - 1 / 2 := by rw [Bt, bernoulliFun_one]
        have hR : ((⌊t⌋₊ + 1 - N : ℕ) : ℝ) = t - N + 1 / 2 - Bt 1 t := by
          rw [h1, h2, h4]; ring
        rw [show ((⌊t⌋₊ + 1 - N : ℕ) : ℂ) = (((⌊t⌋₊ + 1 - N : ℕ) : ℝ) : ℂ) from
          (Complex.ofReal_natCast _).symm, hR]
        push_cast; ring
    rw [integral_congr_ae hae, setIntegral_indicator measurableSet_Ioi,
      inter_eq_right.mpr (Ioi_subset_Ioi (by exact_mod_cast hN : (1 : ℝ) ≤ N))]
    have e1 : ∀ t ∈ Ioi (N : ℝ), h' t = (t : ℂ) ^ (-s) - ((N : ℂ) - 1 / 2) * (t : ℂ) ^ (-(s + 1)) -
        (Bt 1 t : ℂ) * (t : ℂ) ^ (-s - ((1 : ℕ) : ℂ)) := by
      intro t ht
      have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hN0.trans ht).ne'
      have hp : (t : ℂ) ^ (-s) = t * (t : ℂ) ^ (-(s + 1)) := by
        have : (-s : ℂ) = 1 + -(s + 1) := by ring
        rw [this, Complex.cpow_add _ _ ht0, Complex.cpow_one]
      have he : (-s - ((1 : ℕ) : ℂ)) = -(s + 1) := by push_cast; ring
      rw [hh', he, hp]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi e1]
    have hi1 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-s)) (Ioi (N : ℝ)) :=
      integrableOn_Ioi_cpow_of_lt (by simp; linarith) hN0
    have hi2 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-(s + 1))) (Ioi (N : ℝ)) :=
      integrableOn_Ioi_cpow_of_lt (by simp; linarith) hN0
    have hi3 := Rem_integrable (m := 1) hN (s := s) (by push_cast; linarith)
    have hR : ∫ t in Ioi (N : ℝ), (Bt 1 t : ℂ) * (t : ℂ) ^ (-s - ((1 : ℕ) : ℂ)) = Rem N 1 s := rfl
    have hi12 : IntegrableOn (fun x : ℝ => (x : ℂ) ^ (-s) -
        ((N : ℂ) - 1 / 2) * (x : ℂ) ^ (-(s + 1))) (Ioi (N : ℝ)) := hi1.sub (hi2.const_mul _)
    have a1 : ∫ x in Ioi (N : ℝ), ((x : ℂ) ^ (-s) - ((N : ℂ) - 1 / 2) * (x : ℂ) ^ (-(s + 1)) -
        (Bt 1 x : ℂ) * (x : ℂ) ^ (-s - ((1 : ℕ) : ℂ))) =
        (∫ x in Ioi (N : ℝ), ((x : ℂ) ^ (-s) - ((N : ℂ) - 1 / 2) * (x : ℂ) ^ (-(s + 1)))) -
          ∫ x in Ioi (N : ℝ), (Bt 1 x : ℂ) * (x : ℂ) ^ (-s - ((1 : ℕ) : ℂ)) :=
      integral_sub hi12 hi3
    have a2 : ∫ x in Ioi (N : ℝ), ((x : ℂ) ^ (-s) - ((N : ℂ) - 1 / 2) * (x : ℂ) ^ (-(s + 1))) =
        (∫ x in Ioi (N : ℝ), (x : ℂ) ^ (-s)) -
          ∫ x in Ioi (N : ℝ), ((N : ℂ) - 1 / 2) * (x : ℂ) ^ (-(s + 1)) :=
      integral_sub hi1 (hi2.const_mul _)
    rw [a1, a2, integral_const_mul, integral_Ioi_cpow_of_lt (by simp; linarith) hN0,
      integral_Ioi_cpow_of_lt (by simp; linarith) hN0, hR]
    have hx1 : (N : ℂ) ^ (-s + 1) = N * (N : ℂ) ^ (-s) := by
      rw [Complex.cpow_add _ _ hNc, Complex.cpow_one, mul_comm]
    have hx2 : (-(s + 1) + 1 : ℂ) = -s := by ring
    simp only [Complex.ofReal_natCast]
    rw [hx2, hx1]
    field_simp
    ring
  rw [hsum, hLg, hL, hI]
  field_simp
  ring
noncomputable def Ppoly (M : ℕ) (s : ℂ) : ℂ := ∏ j ∈ Finset.range M, (s + j)
noncomputable def Tterm (N m : ℕ) (s : ℂ) : ℂ :=
  ((bernoulli m : ℚ) : ℂ) / (m.factorial : ℂ) * Ppoly (m - 1) s *
    ((N : ℂ) ^ (-s) / (N : ℂ) ^ (m - 1))
noncomputable def EMmain (N M : ℕ) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.Ico 1 N, (n : ℂ) ^ (-s) + N * (N : ℂ) ^ (-s) / (s - 1) + (N : ℂ) ^ (-s) / 2 +
    ∑ m ∈ Finset.Ico 2 (M + 1), Tterm N m s
theorem EM_of_one_lt {N : ℕ} (hN : 1 ≤ N) {M : ℕ} (hM : 1 ≤ M) {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = EMmain N M s - Ppoly M s / (M.factorial : ℂ) * Rem N M s := by
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  induction M, hM using Nat.le_induction with
  | base =>
    unfold EMmain Ppoly
    rw [tail_formula hN hs]
    simp only [Finset.Ico_self, Finset.sum_empty, Finset.range_one, Finset.prod_singleton,
      Nat.cast_zero, add_zero, Nat.factorial_one, Nat.cast_one, div_one]
  | succ M hM ih =>
    have hrec := Rem_succ hN hM (s := s) (by
      have : (0 : ℝ) ≤ M := Nat.cast_nonneg M
      linarith)
    have hpow : (N : ℂ) ^ (-s - (M : ℂ)) = (N : ℂ) ^ (-s) / (N : ℂ) ^ M := by
      rw [Complex.cpow_sub _ _ hNc, Complex.cpow_natCast]
    have hE : EMmain N (M + 1) s = EMmain N M s + Tterm N (M + 1) s := by
      unfold EMmain
      rw [Finset.sum_Ico_succ_top (by omega : 2 ≤ M + 1)]; ring
    have hP : Ppoly (M + 1) s = Ppoly M s * (s + M) := by
      unfold Ppoly; rw [Finset.prod_range_succ]
    have hT : Tterm N (M + 1) s = ((bernoulli (M + 1) : ℚ) : ℂ) / ((M + 1).factorial : ℂ) *
        Ppoly M s * ((N : ℂ) ^ (-s) / (N : ℂ) ^ M) := by
      unfold Tterm; rw [Nat.add_sub_cancel]
    have hfac : (((M + 1).factorial : ℕ) : ℂ) = ((M : ℂ) + 1) * (M.factorial : ℂ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hM1 : ((M : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero M
    have hMf : ((M.factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero M
    have hNM : (N : ℂ) ^ M ≠ 0 := pow_ne_zero _ hNc
    rw [ih, hE, hP, hT, hfac, hrec, hpow]
    field_simp
    ring
theorem Ppoly_differentiable (M : ℕ) : Differentiable ℂ (Ppoly M) := by
  induction M with
  | zero =>
    have h : Ppoly 0 = fun _ => 1 := by funext s; simp [Ppoly]
    rw [h]; exact differentiable_const 1
  | succ M ih =>
    have h : Ppoly (M + 1) = fun s => Ppoly M s * (s + M) := by
      funext s; unfold Ppoly; rw [Finset.prod_range_succ]
    rw [h]; exact ih.mul (differentiable_id.add_const _)
theorem cpow_neg_differentiable {n : ℕ} (hn : n ≠ 0) :
    Differentiable ℂ (fun s : ℂ => (n : ℂ) ^ (-s)) :=
  differentiable_id.neg.const_cpow (Or.inl (Nat.cast_ne_zero.mpr hn))
theorem Tterm_differentiable {N : ℕ} (hN : 1 ≤ N) (m : ℕ) : Differentiable ℂ (Tterm N m) := by
  have h : Tterm N m = fun s => ((bernoulli m : ℚ) : ℂ) / (m.factorial : ℂ) * Ppoly (m - 1) s *
      ((N : ℂ) ^ (-s) / (N : ℂ) ^ (m - 1)) := rfl
  rw [h]
  exact ((differentiable_const _).mul (Ppoly_differentiable _)).mul
    ((cpow_neg_differentiable (by omega)).div_const _)
noncomputable def EMR (N M : ℕ) (z : ℂ) : ℂ :=
  (z - 1) * (∑ n ∈ Finset.Ico 1 N, (n : ℂ) ^ (-z) + (N : ℂ) ^ (-z) / 2 +
    ∑ m ∈ Finset.Ico 2 (M + 1), Tterm N m z - Ppoly M z / (M.factorial : ℂ) * Rem N M z) +
    N * (N : ℂ) ^ (-z)
theorem EMR_differentiableAt {N M : ℕ} (hN : 1 ≤ N) {z : ℂ} (hz : 1 < z.re + M) :
    DifferentiableAt ℂ (EMR N M) z := by
  have hw : DifferentiableAt ℂ (fun z : ℂ => (N : ℂ) ^ (-z)) z :=
    (cpow_neg_differentiable (by omega)) z
  have h1 : DifferentiableAt ℂ (fun z : ℂ => ∑ n ∈ Finset.Ico 1 N, (n : ℂ) ^ (-z)) z :=
    DifferentiableAt.fun_sum fun n hn =>
      (cpow_neg_differentiable (by have := Finset.mem_Ico.mp hn; omega)) z
  have h2 : DifferentiableAt ℂ (fun z : ℂ => ∑ m ∈ Finset.Ico 2 (M + 1), Tterm N m z) z :=
    DifferentiableAt.fun_sum fun m _ => (Tterm_differentiable hN m) z
  have h3 : DifferentiableAt ℂ (fun z : ℂ => Ppoly M z / (M.factorial : ℂ) * Rem N M z) z :=
    ((Ppoly_differentiable M z).div_const _).mul (Rem_differentiableAt hN hz)
  have h4 : DifferentiableAt ℂ (fun z : ℂ => z - 1) z := differentiableAt_id.sub_const 1
  exact (h4.mul (((h1.add (hw.div_const 2)).add h2).sub h3)).add ((differentiableAt_const _).mul hw)
theorem EM_formula {N : ℕ} (hN : 1 ≤ N) {M : ℕ} (hM : 1 ≤ M) {s : ℂ} (hs : 1 - (M : ℝ) < s.re)
    (hs1 : s ≠ 1) :
    riemannZeta s = EMmain N M s - Ppoly M s / (M.factorial : ℂ) * Rem N M s := by
  set Ω : Set ℂ := {z : ℂ | 1 - (M : ℝ) < z.re} with hΩ
  have hΩo : IsOpen Ω := isOpen_lt continuous_const Complex.continuous_re
  have hΩc : IsPreconnected Ω := (convex_halfSpace_re_gt (1 - (M : ℝ))).isPreconnected
  have hRd : DifferentiableOn ℂ (EMR N M) Ω := fun z hz =>
    (EMR_differentiableAt hN (by have : 1 - (M : ℝ) < z.re := hz; linarith)).differentiableWithinAt
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have h2 : (2 : ℂ) ∈ Ω := by
    show 1 - (M : ℝ) < (2 : ℂ).re
    simp; linarith
  have hev : zeta1 =ᶠ[𝓝 (2 : ℂ)] EMR N M := by
    have ho : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [ho.mem_nhds (by simp : (1 : ℝ) < (2 : ℂ).re)] with z hz
    have hz' : (1 : ℝ) < z.re := hz
    have hz1 : z ≠ 1 := by rintro rfl; simp at hz'
    have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    rw [zeta1_of_ne hz1, EM_of_one_lt hN hM hz', EMR, EMmain]
    field_simp
    ring
  have heq := (zeta1_differentiable.differentiableOn.analyticOnNhd hΩo).eqOn_of_preconnected_of_eventuallyEq
    (hRd.analyticOnNhd hΩo) hΩc h2 hev
  have hsΩ : s ∈ Ω := hs
  have h := heq hsΩ
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have key : (s - 1) * riemannZeta s =
      (s - 1) * (EMmain N M s - Ppoly M s / (M.factorial : ℂ) * Rem N M s) := by
    rw [← zeta1_of_ne hs1, h, EMR, EMmain]
    field_simp
    ring
  exact mul_left_cancel₀ hs1' key
theorem zeta_EM_bound {N : ℕ} (hN : 1 ≤ N) {M : ℕ} (hM : 1 ≤ M) {s : ℂ}
    (hs : 1 - (M : ℝ) < s.re) (hs1 : s ≠ 1) :
    ‖riemannZeta s - EMmain N M s‖ ≤ (∏ j ∈ Finset.range M, ‖s + j‖) / (M.factorial : ℝ) *
      (betaB M * ((N : ℝ) ^ (1 - s.re - M) / (s.re + M - 1))) := by
  rw [EM_formula hN hM hs hs1, sub_sub_cancel_left, norm_neg, norm_mul, norm_div, Ppoly,
    norm_prod, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (norm_Rem_le hN (by linarith))
    (div_nonneg (Finset.prod_nonneg fun _ _ => norm_nonneg _) (Nat.cast_nonneg _))
end Sun212496

namespace Sun212496
open Complex MeasureTheory Filter Topology Set
theorem betaB_one : betaB 1 = 3 / 2 := by
  unfold betaB
  rw [Finset.sum_range_succ, Finset.sum_range_one, bernoulli_zero, bernoulli_one]
  norm_num [abs_of_pos]
theorem zeta_real_ne_zero {x : ℝ} (h1 : 1 / 2 < x) (h2 : x < 1) : riemannZeta (x : ℂ) ≠ 0 := by
  intro h0
  have hx0 : 0 < x := by linarith
  have hs1 : (x : ℂ) ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    rw [Complex.ofReal_re, Complex.one_re] at this
    linarith
  have hb := zeta_EM_bound (N := 1) (M := 1) le_rfl le_rfl (s := (x : ℂ))
    (by rw [Complex.ofReal_re]; norm_num; linarith) hs1
  have hL : riemannZeta (x : ℂ) - EMmain 1 1 (x : ℂ) = ((-(1 / (x - 1) + 1 / 2) : ℝ) : ℂ) := by
    rw [h0]
    simp [EMmain]
  rw [hL, Complex.norm_real, Real.norm_eq_abs, abs_neg, betaB_one, Finset.prod_range_one] at hb
  simp only [Nat.cast_zero, add_zero, Complex.norm_real, Real.norm_eq_abs, Nat.factorial_one,
    Nat.cast_one, div_one, Real.one_rpow, Complex.ofReal_re, add_sub_cancel_right,
    abs_of_pos hx0] at hb
  have hx3 : x * (3 / 2 * (1 / x)) = 3 / 2 := by field_simp
  rw [hx3] at hb
  have hlt : 1 / (x - 1) < -2 := by
    rw [div_lt_iff_of_neg (by linarith)]
    linarith
  have := (abs_le.mp hb).1
  linarith
theorem zeta1_real_ne_zero {x : ℝ} (hx : 1 / 2 < x) : zeta1 (x : ℂ) ≠ 0 := by
  rcases lt_trichotomy x 1 with h | rfl | h
  · have h1 : (x : ℂ) ≠ 1 := by
      intro h'
      have := congrArg Complex.re h'
      rw [Complex.ofReal_re, Complex.one_re] at this
      linarith
    rw [zeta1_of_ne h1]
    exact mul_ne_zero (sub_ne_zero.mpr h1) (zeta_real_ne_zero hx h)
  · simp [zeta1]
  · have h1 : (x : ℂ) ≠ 1 := by
      intro h'
      have := congrArg Complex.re h'
      rw [Complex.ofReal_re, Complex.one_re] at this
      linarith
    rw [zeta1_of_ne h1]
    exact mul_ne_zero (sub_ne_zero.mpr h1)
      (riemannZeta_ne_zero_of_one_lt_re (by rw [Complex.ofReal_re]; exact h))
theorem product_identity_halfplane {α : ℝ} {F : ℂ → ℂ}
    (hFd : DifferentiableOn ℂ F {s : ℂ | α < s.re}) {c σ : ℂ}
    (hid : ∀ s : ℂ, 1 < s.re → α < s.re → F s = c / (s - 1 / 2) - σ * wt s / (s * riemannZeta s))
    {s : ℂ} (hs : α < s.re) :
    s * zeta1 s * (c - (s - 1 / 2) * F s) = σ * (s - 1) * reg s := by
  set Ω : Set ℂ := {s : ℂ | α < s.re} with hΩ
  have hΩo : IsOpen Ω := isOpen_lt continuous_const Complex.continuous_re
  have hΩc : IsPreconnected Ω := (convex_halfSpace_re_gt α).isPreconnected
  set L : ℂ → ℂ := fun z => z * zeta1 z * (c - (z - 1 / 2) * F z) with hL
  set R : ℂ → ℂ := fun z => σ * (z - 1) * reg z with hR
  have hLd : DifferentiableOn ℂ L Ω := by
    refine ((differentiableOn_id.mul zeta1_differentiable.differentiableOn).mul ?_)
    exact (differentiableOn_const c).sub (((differentiableOn_id.sub_const (1 / 2))).mul hFd)
  have hRd : DifferentiableOn ℂ R Ω := by
    have hreg := reg_d
    simp only [hR]; fun_prop
  set z0 : ℂ := ((max α 1 + 1 : ℝ) : ℂ) with hz0
  have hz0Ω : z0 ∈ Ω := by
    show α < z0.re
    rw [hz0, Complex.ofReal_re]
    linarith [le_max_left α 1]
  have hev : L =ᶠ[𝓝 z0] R := by
    have ho : IsOpen {z : ℂ | max α 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hmem : z0 ∈ {z : ℂ | max α 1 < z.re} := by
      show max α 1 < z0.re
      rw [hz0, Complex.ofReal_re]
      linarith
    filter_upwards [ho.mem_nhds hmem] with z hz
    have hzm : max α 1 < z.re := hz
    have hz' : (1 : ℝ) < z.re := lt_of_le_of_lt (le_max_right α 1) hzm
    have hzα : α < z.re := lt_of_le_of_lt (le_max_left α 1) hzm
    have hz1 : z ≠ 1 := by
      rintro rfl
      rw [Complex.one_re] at hz'
      exact lt_irrefl _ hz'
    have hζ : riemannZeta z ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hz'
    have hz0' : z ≠ 0 := by
      rintro rfl
      rw [Complex.zero_re] at hz'
      linarith
    have hzh : z - 1 / 2 ≠ 0 := by
      intro h
      have : z.re = 1 / 2 := by
        have := congrArg Complex.re (sub_eq_zero.mp h); simpa using this
      linarith
    have e1 : (z - 1 / 2) * (c / (z - 1 / 2)) = c := mul_div_cancel₀ _ hzh
    have e2 : z * riemannZeta z * (σ * wt z / (z * riemannZeta z)) = σ * wt z :=
      mul_div_cancel₀ _ (mul_ne_zero hz0' hζ)
    simp only [hL, hR, zeta1_of_ne hz1, hid z hz' hzα, reg_eq (sub_ne_zero.mp hzh)]
    linear_combination (-(z * (z - 1) * riemannZeta z)) * e1 + (z - 1) * (z - 1 / 2) * e2
  have heq := (hLd.analyticOnNhd hΩo).eqOn_of_preconnected_of_eventuallyEq
    (hRd.analyticOnNhd hΩo) hΩc hz0Ω hev
  exact heq hs
noncomputable def afun (c σ B : ℝ) (u : ℝ) : ℝ := c - σ * mfun u + B * Real.exp (-u)
theorem measurable_afun (c σ B : ℝ) : Measurable (afun c σ B) :=
  (measurable_const.sub (measurable_mfun.const_mul σ)).add
    ((Real.continuous_exp.measurable.comp measurable_neg).const_mul B)
theorem abs_mfun_le_exp {u : ℝ} (hu : 0 ≤ u) : |mfun u| ≤ Real.exp (u / 2) := by
  unfold mfun
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  have h1 := abs_negSum_le (x := Real.exp u) (Real.exp_pos u).le
  have _ := hu
  calc |(negSum (Real.exp u) : ℝ)| * Real.exp (-(u / 2))
      ≤ Real.exp u * Real.exp (-(u / 2)) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = Real.exp (u / 2) := by rw [← Real.exp_add]; congr 1; ring
theorem afun_integrable_of_half_lt (c σ B : ℝ) {ε : ℝ} (hε : 1 / 2 < ε) :
    IntegrableOn (fun u => afun c σ B u * Real.exp (-(ε * u))) (Ioi 0) := by
  have h1 := (integrableOn_rexp_neg (lt_trans (by norm_num) hε)).const_mul (|c| + |B|)
  have h2 := (integrableOn_rexp_neg (sub_pos.mpr hε)).const_mul |σ|
  have hm : Measurable fun u : ℝ => afun c σ B u * Real.exp (-(ε * u)) :=
    (measurable_afun c σ B).mul
      (by fun_prop : Continuous fun u : ℝ => Real.exp (-(ε * u))).measurable
  refine Integrable.mono' (h1.add h2) hm.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu => ?_)
  have hu' : (0 : ℝ) < u := hu
  have hm1 := abs_mfun_le_exp hu'.le
  have he1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hE := Real.exp_pos (-(ε * u))
  have ha : |afun c σ B u| ≤ |c| + |B| + |σ| * Real.exp (u / 2) := by
    unfold afun
    have a1 := abs_add_le (c - σ * mfun u) (B * Real.exp (-u))
    have a2 := abs_sub c (σ * mfun u)
    have a3 : |σ * mfun u| ≤ |σ| * Real.exp (u / 2) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hm1 (abs_nonneg _)
    have a4 : |B * Real.exp (-u)| ≤ |B| := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (abs_nonneg _) he1
    linarith
  have e : Real.exp (u / 2) * Real.exp (-(ε * u)) = Real.exp (-((ε - 1 / 2) * u)) := by
    rw [← Real.exp_add]; congr 1; ring
  show ‖afun c σ B u * Real.exp (-(ε * u))‖ ≤
    (|c| + |B|) * Real.exp (-(ε * u)) + |σ| * Real.exp (-((ε - 1 / 2) * u))
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hE]
  calc |afun c σ B u| * Real.exp (-(ε * u))
      ≤ (|c| + |B| + |σ| * Real.exp (u / 2)) * Real.exp (-(ε * u)) :=
        mul_le_mul_of_nonneg_right ha hE.le
    _ = (|c| + |B|) * Real.exp (-(ε * u)) + |σ| * Real.exp (-((ε - 1 / 2) * u)) := by
        rw [← e]; ring
theorem integral_cexp_neg {w : ℂ} (hw : 0 < w.re) :
    IntegrableOn (fun u : ℝ => cexp (-(w * u))) (Ioi 0) ∧
      ∫ u in Ioi (0 : ℝ), cexp (-(w * u)) = 1 / w := by
  have hre : (-w).re < 0 := by simpa using hw
  have hw0 : w ≠ 0 := by
    rintro rfl
    rw [Complex.zero_re] at hw
    exact lt_irrefl _ hw
  have e : (fun u : ℝ => cexp (-(w * u))) = fun u : ℝ => cexp (-w * u) := by
    funext u; rw [neg_mul]
  rw [e]
  refine ⟨integrableOn_exp_mul_complex_Ioi hre 0, ?_⟩
  rw [integral_exp_mul_complex_Ioi hre 0]
  simp
theorem lap_afun (c σ B : ℝ) {w : ℂ} (hw : 1 / 2 < w.re) :
    lapn (afun c σ B) 0 w =
      c / w - σ * wt (1/2+w) / ((1 / 2 + w) * riemannZeta (1 / 2 + w)) + B / (w + 1) := by
  have hw0 : 0 < w.re := lt_trans (by norm_num) hw
  have hw1 : 0 < (w + 1).re := by rw [Complex.add_re, Complex.one_re]; linarith
  have hmi : ∀ ε : ℝ, 1 / 2 < ε → IntegrableOn (fun u => mfun u * Real.exp (-(ε * u))) (Ioi 0) := by
    intro ε hε
    refine (afun_integrable_of_half_lt 0 (-1) 0 hε).congr (Eventually.of_forall fun u => ?_)
    show afun 0 (-1) 0 u * Real.exp (-(ε * u)) = mfun u * Real.exp (-(ε * u))
    unfold afun; ring
  have hmf : IntegrableOn (fun u : ℝ => (mfun u : ℂ) * cexp (-(w * u))) (Ioi 0) := by
    have := lapn_integrable measurable_mfun hmi 0 hw
    simpa using this
  have hI1 : Integrable (fun u : ℝ => (c : ℂ) * cexp (-(w * u)))
      (volume.restrict (Ioi (0 : ℝ))) := (integral_cexp_neg hw0).1.const_mul _
  have hI2 : Integrable (fun u : ℝ => (σ : ℂ) * ((mfun u : ℂ) * cexp (-(w * u))))
      (volume.restrict (Ioi (0 : ℝ))) := hmf.const_mul _
  have hI3 : Integrable (fun u : ℝ => (B : ℂ) * cexp (-((w + 1) * u)))
      (volume.restrict (Ioi (0 : ℝ))) := (integral_cexp_neg hw1).1.const_mul _
  have hfun : ∀ u : ℝ, ((afun c σ B u : ℝ) : ℂ) * cexp (-(w * u)) =
      (c : ℂ) * cexp (-(w * u)) - (σ : ℂ) * ((mfun u : ℂ) * cexp (-(w * u))) +
        (B : ℂ) * cexp (-((w + 1) * u)) := by
    intro u
    have e : cexp (-((w + 1) * u)) = cexp (-(u : ℂ)) * cexp (-(w * u)) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [e]; unfold afun; push_cast; ring
  have s1 : ∫ u in Ioi (0 : ℝ), ((c : ℂ) * cexp (-(w * u)) -
      (σ : ℂ) * ((mfun u : ℂ) * cexp (-(w * u))) + (B : ℂ) * cexp (-((w + 1) * u))) =
      (∫ u in Ioi (0 : ℝ), ((c : ℂ) * cexp (-(w * u)) -
        (σ : ℂ) * ((mfun u : ℂ) * cexp (-(w * u))))) +
      ∫ u in Ioi (0 : ℝ), (B : ℂ) * cexp (-((w + 1) * u)) := integral_add (hI1.sub hI2) hI3
  have s2 : ∫ u in Ioi (0 : ℝ), ((c : ℂ) * cexp (-(w * u)) -
      (σ : ℂ) * ((mfun u : ℂ) * cexp (-(w * u)))) =
      (∫ u in Ioi (0 : ℝ), (c : ℂ) * cexp (-(w * u))) -
      ∫ u in Ioi (0 : ℝ), (σ : ℂ) * ((mfun u : ℂ) * cexp (-(w * u))) := integral_sub hI1 hI2
  have hm := lap_mfun w
  unfold lap at hm
  rw [lapn_zero]
  unfold lap
  rw [integral_congr_ae (Eventually.of_forall hfun), s1, s2, integral_const_mul,
    integral_const_mul, integral_const_mul, (integral_cexp_neg hw0).2, (integral_cexp_neg hw1).2,
    hm, FM_of_one_lt (by rw [Complex.add_re]; norm_num; linarith)]
  ring
noncomputable def psi (c σ B : ℝ) (w : ℂ) : ℂ :=
  (c : ℂ) / w - (σ : ℂ) * wt (1/2+w) * (w - 1 / 2) / ((1 / 2 + w) * zeta1 (1 / 2 + w)) + (B : ℂ) / (w + 1)
theorem ne_of_re_pos {w : ℂ} (hw : 0 < w.re) : w ≠ 0 ∧ (1 / 2 + w) ≠ 0 ∧ w + 1 ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    rw [Complex.zero_re] at hw
    exact lt_irrefl _ hw
  · intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  · intro h
    have := congrArg Complex.re h
    simp at this
    linarith
theorem psi_differentiableAt (c σ B : ℝ) {w : ℂ} (hw : 0 < w.re) (hz : zeta1 (1 / 2 + w) ≠ 0) :
    DifferentiableAt ℂ (psi c σ B) w := by
  obtain ⟨n1, n2, n3⟩ := ne_of_re_pos hw
  have hzd : DifferentiableAt ℂ (fun w : ℂ => zeta1 (1 / 2 + w)) w :=
    DifferentiableAt.comp (g := zeta1) (f := fun w : ℂ => 1 / 2 + w) w
      (zeta1_differentiable (1 / 2 + w)) (by fun_prop)
  generalize hZ : (fun w : ℂ => zeta1 (1 / 2 + w)) = Zf at hzd
  have hz' : Zf w ≠ 0 := by rw [← hZ]; exact hz
  have e : psi c σ B = fun w : ℂ =>
      (c : ℂ) / w - (σ : ℂ) * wt (1/2+w) * (w - 1 / 2) / ((1 / 2 + w) * Zf w) + (B : ℂ) / (w + 1) := by
    funext v; rw [← hZ]; rfl
  rw [e]
  have dwt : DifferentiableAt ℂ (fun w : ℂ => wt (1/2+w)) w :=
    (wt_d (z := 1/2+w) (by simp; exact hw)).comp w
      (show DifferentiableAt ℂ (fun w : ℂ => 1/2+w) w by fun_prop)
  have dnum : DifferentiableAt ℂ (fun w : ℂ => (σ : ℂ) * wt (1/2+w) * (w - 1 / 2)) w :=
    (dwt.const_mul _).mul (by fun_prop)
  have dlin : DifferentiableAt ℂ (fun w : ℂ => 1 / 2 + w) w := by fun_prop
  have dw1 : DifferentiableAt ℂ (fun w : ℂ => w + 1) w := by fun_prop
  have d1 : DifferentiableAt ℂ (fun w : ℂ => (c : ℂ) / w) w := by
    fun_prop (disch := assumption)
  have d2 : DifferentiableAt ℂ (fun w : ℂ => (σ : ℂ) * wt (1/2+w) * (w - 1 / 2) / ((1 / 2 + w) * Zf w)) w :=
    dnum.div (dlin.mul hzd) (mul_ne_zero n2 hz')
  have d3 : DifferentiableAt ℂ (fun w : ℂ => (B : ℂ) / (w + 1)) w := by
    fun_prop (disch := assumption)
  exact (d1.sub d2).add d3
theorem psi_eq_lapn {c σ B ε₁ : ℝ} (hε₁ : 0 < ε₁)
    (hint : ∀ ε, ε₁ < ε → IntegrableOn (fun u => afun c σ B u * Real.exp (-(ε * u))) (Ioi 0))
    {w : ℂ} (hw0 : 0 < w.re) (hwre : ε₁ < w.re) (hwz : zeta1 (1 / 2 + w) ≠ 0) :
    psi c σ B w = lapn (afun c σ B) 0 w := by
  have hg := measurable_afun c σ B
  obtain ⟨n1, n2, n3⟩ := ne_of_re_pos hw0
  have hF : DifferentiableOn ℂ
      (fun s : ℂ => lapn (afun c σ B) 0 (s - 1 / 2) - (B : ℂ) / (s + 1 / 2))
      {s : ℂ | 1 / 2 + ε₁ < s.re} := by
    intro s hs
    have hs' : 1 / 2 + ε₁ < s.re := hs
    have h1 : ε₁ < (s - 1 / 2).re := by
      rw [Complex.sub_re]; norm_num; linarith
    have hd1 : DifferentiableAt ℂ (fun s : ℂ => lapn (afun c σ B) 0 (s - 1 / 2)) s :=
      DifferentiableAt.comp (g := lapn (afun c σ B) 0) (f := fun s : ℂ => s - 1 / 2) s
        (lapn_hasDerivAt hg hint 0 h1).differentiableAt (by fun_prop)
    have hn : s + 1 / 2 ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp at this
      linarith
    have dw1 : DifferentiableAt ℂ (fun s : ℂ => s + 1 / 2) s := by fun_prop
    have hd2 : DifferentiableAt ℂ (fun s : ℂ => (B : ℂ) / (s + 1 / 2)) s := by
      fun_prop (disch := assumption)
    exact (hd1.sub hd2).differentiableWithinAt
  have hid : ∀ s : ℂ, 1 < s.re → 1 / 2 + ε₁ < s.re →
      lapn (afun c σ B) 0 (s - 1 / 2) - (B : ℂ) / (s + 1 / 2) =
        (c : ℂ) / (s - 1 / 2) - (σ : ℂ) * wt s / (s * riemannZeta s) := by
    intro s hs _
    rw [lap_afun c σ B (w := s - 1 / 2) (by rw [Complex.sub_re]; norm_num; linarith)]
    have e1 : (1 / 2 : ℂ) + (s - 1 / 2) = s := by ring
    have e2 : s - 1 / 2 + 1 = s + 1 / 2 := by ring
    rw [e1, e2]
    ring
  have hP := product_identity_halfplane hF hid (s := 1 / 2 + w)
    (by rw [Complex.add_re]; norm_num; linarith)
  have e1 : (1 / 2 : ℂ) + w - 1 / 2 = w := by ring
  have e2 : (1 / 2 : ℂ) + w + 1 / 2 = w + 1 := by ring
  have e3 : (1 / 2 : ℂ) + w - 1 = w - 1 / 2 := by ring
  rw [reg_eq (sub_ne_zero.mp (by rwa [e1]))] at hP
  simp only [e1, e2, e3] at hP
  have hZ : (1 / 2 + w) * zeta1 (1 / 2 + w) ≠ 0 := mul_ne_zero n2 hwz
  unfold psi
  generalize (1 / 2 + w) * zeta1 (1 / 2 + w) = Z at hP hZ ⊢
  generalize lapn (afun c σ B) 0 w = Lw at hP ⊢
  have h1 : (c : ℂ) - w * (Lw - (B : ℂ) / (w + 1)) = (σ : ℂ) * wt (1/2+w) * (w - 1 / 2) * w / Z := by
    rw [eq_div_iff hZ]
    linear_combination hP
  have h2 : Lw = ((c : ℂ) - (σ : ℂ) * wt (1/2+w) * (w - 1 / 2) * w / Z) / w + (B : ℂ) / (w + 1) := by
    rw [← h1]
    field_simp
    ring
  rw [h2]
  field_simp
theorem afun_step {c σ B : ℝ} (hpos : ∀ u, 0 < u → 0 ≤ afun c σ B u) {ε₁ : ℝ} (hε₁ : 0 < ε₁)
    (hint : ∀ ε, ε₁ < ε → IntegrableOn (fun u => afun c σ B u * Real.exp (-(ε * u))) (Ioi 0)) :
    ∃ b, b < ε₁ ∧ IntegrableOn (fun u => afun c σ B u * Real.exp (-(b * u))) (Ioi 0) := by
  have hg := measurable_afun c σ B
  have hz1 : zeta1 ((1 / 2 + ε₁ : ℝ) : ℂ) ≠ 0 := zeta1_real_ne_zero (by linarith)
  obtain ⟨r₀, hr₀, hr₀z⟩ := Metric.eventually_nhds_iff_ball.mp
    (zeta1_differentiable.continuous.continuousAt.eventually_ne hz1)
  set r : ℝ := min r₀ ε₁ with hr
  have hrpos : 0 < r := lt_min hr₀ hε₁
  have hrε : r ≤ ε₁ := min_le_right _ _
  have hball : ∀ w ∈ Metric.ball (ε₁ : ℂ) r, 0 < w.re ∧ zeta1 (1 / 2 + w) ≠ 0 := by
    intro w hw
    have hd : ‖w - ε₁‖ < r := by simpa [dist_eq_norm] using hw
    constructor
    · have h1 : |w.re - ε₁| < r := by
        have := (Complex.abs_re_le_norm (w - ε₁)).trans_lt hd
        simpa using this
      have := (abs_lt.mp h1).1
      linarith
    · apply hr₀z
      rw [Metric.mem_ball, dist_eq_norm]
      have e : (1 / 2 + w) - ((1 / 2 + ε₁ : ℝ) : ℂ) = w - ε₁ := by push_cast; ring
      rw [e]
      exact hd.trans_le (min_le_left _ _)
  have hd4 : dist ((ε₁ + r / 4 : ℝ) : ℂ) (ε₁ : ℂ) = r / 4 := by
    rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      add_sub_cancel_left, abs_of_pos (by linarith)]
  refine ⟨ε₁ - r / 8, by linarith, ?_⟩
  refine landau_step hg hpos hint (p := ε₁ + r / 4) (ρ := r / 2) (b := ε₁ - r / 8)
    (by linarith) (by linarith) (by linarith) (Ψ := psi c σ B) ?_ ?_
  · intro w hw
    have hw' : w ∈ Metric.ball (ε₁ : ℂ) r := by
      rw [Metric.mem_ball] at hw ⊢
      have := dist_triangle w ((ε₁ + r / 4 : ℝ) : ℂ) (ε₁ : ℂ)
      linarith
    exact (psi_differentiableAt c σ B (hball w hw').1 (hball w hw').2).differentiableWithinAt
  · have ho : IsOpen (Metric.ball (ε₁ : ℂ) r ∩ {w : ℂ | ε₁ < w.re}) :=
      Metric.isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_re)
    have hmem : ((ε₁ + r / 4 : ℝ) : ℂ) ∈ Metric.ball (ε₁ : ℂ) r ∩ {w : ℂ | ε₁ < w.re} := by
      constructor
      · rw [Metric.mem_ball, hd4]; linarith
      · show ε₁ < ((ε₁ + r / 4 : ℝ) : ℂ).re
        rw [Complex.ofReal_re]; linarith
    filter_upwards [ho.mem_nhds hmem] with w hw
    exact psi_eq_lapn hε₁ hint (hball w hw.1).1 hw.2 (hball w hw.1).2

/- 由单侧上界导出对每个相位都成立的不等式。 -/
theorem ingham_negSum_one_sided {T : ℝ} {k K : ℝ → ℝ} (hK : BandKernel T k K) {Q : Finset ℝ}
    (hQ : ZeroSet T Q) {c x0 σ : ℝ} (hσ : σ ≠ 0) (hx0 : 1 ≤ x0)
    (hH : ∀ x : ℝ, x0 ≤ x → σ * (negSum x : ℝ) ≤ c * √x) (y : ℝ) :
    σ * (Ssum k Q y).re ≤ (c - σ * bias) * k 0 := by
  have hx0pos : 0 < x0 := lt_of_lt_of_le zero_lt_one hx0
  set u0 : ℝ := Real.log x0 with hu0
  have hu0nn : 0 ≤ u0 := Real.log_nonneg hx0
  have hpos0 : ∀ u : ℝ, u0 ≤ u → 0 ≤ c - σ * mfun u := by
    intro u hu
    have hxu : x0 ≤ Real.exp u := (Real.log_le_iff_le_exp hx0pos).mp hu
    have h1 := hH (Real.exp u) hxu
    rw [← Real.exp_half] at h1
    have h2 : σ * mfun u ≤ c := by
      rw [mfun, ← mul_assoc]
      calc σ * (negSum (Real.exp u) : ℝ) * Real.exp (-(u / 2))
          ≤ c * Real.exp (u / 2) * Real.exp (-(u / 2)) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = c := by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    linarith
  set B : ℝ := (|c| + |σ| * Real.exp u0) * Real.exp u0 with hB
  have hBnn : 0 ≤ B := by positivity
  have hposB : ∀ u, 0 < u → 0 ≤ afun c σ B u := by
    intro u hu
    unfold afun
    rcases le_or_gt u0 u with h | h
    · have := hpos0 u h
      have : 0 ≤ B * Real.exp (-u) := mul_nonneg hBnn (Real.exp_pos _).le
      linarith
    · have h1 := abs_mfun_le_exp hu.le
      have h2 : Real.exp (u / 2) ≤ Real.exp u0 := Real.exp_le_exp.mpr (by linarith)
      have h3 : |σ * mfun u| ≤ |σ| * Real.exp u0 := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h1.trans h2) (abs_nonneg _)
      have h4 : |c| + |σ| * Real.exp u0 ≤ B * Real.exp (-u) := by
        rw [hB, mul_assoc, ← Real.exp_add]
        have h5 : 1 ≤ Real.exp (u0 + -u) := Real.one_le_exp (by linarith)
        have hnn : 0 ≤ |c| + |σ| * Real.exp u0 := by positivity
        nlinarith
      have h6 := neg_abs_le c
      have h7 := (abs_le.mp h3).2
      linarith
  have hintB := landau (measurable_afun c σ B) hposB (ε₀ := 1 / 2) (by norm_num)
    (fun ε hε => afun_integrable_of_half_lt c σ B hε) (fun ε₁ h1 h2 => afun_step hposB h1 h2)
  have hint : ∀ ε : ℝ, 0 < ε →
      IntegrableOn (fun u => (c - σ * mfun u) * Real.exp (-(ε * u))) (Ioi 0) := by
    intro ε hε
    have h1 := hintB ε hε
    have h2 : IntegrableOn (fun u : ℝ => B * Real.exp (-((ε + 1) * u))) (Ioi 0) :=
      (integrableOn_rexp_neg (by linarith)).const_mul B
    refine (h1.sub h2).congr (Eventually.of_forall fun u => ?_)
    show afun c σ B u * Real.exp (-(ε * u)) - B * Real.exp (-((ε + 1) * u)) =
      (c - σ * mfun u) * Real.exp (-(ε * u))
    have e : Real.exp (-((ε + 1) * u)) = Real.exp (-u) * Real.exp (-(ε * u)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e]; unfold afun; ring
  have hint0 : ∀ ε, 0 < ε →
      IntegrableOn (fun u => afun c σ 0 u * Real.exp (-(ε * u))) (Ioi 0) := by
    intro ε hε
    refine (hint ε hε).congr (Eventually.of_forall fun u => ?_)
    show (c - σ * mfun u) * Real.exp (-(ε * u)) = afun c σ 0 u * Real.exp (-(ε * u))
    unfold afun; ring
  set F : ℂ → ℂ := fun s => lapn (afun c σ 0) 0 (s - 1 / 2) with hF
  have hFd : DifferentiableOn ℂ F {s : ℂ | 1 / 2 < s.re} := by
    intro s hs
    have hs' : 1 / 2 < s.re := hs
    have h1 : (0 : ℝ) < (s - 1 / 2).re := by
      rw [Complex.sub_re]; norm_num; linarith
    exact (DifferentiableAt.comp (g := lapn (afun c σ 0) 0) (f := fun s : ℂ => s - 1 / 2) s
      (lapn_hasDerivAt (measurable_afun c σ 0) hint0 0 h1).differentiableAt
      (by fun_prop)).differentiableWithinAt
  have hFid : ∀ s : ℂ, 1 < s.re →
      F s = (c : ℂ) / (s - 1 / 2) - (σ : ℂ) * wt s / (s * riemannZeta s) := by
    intro s hs
    simp only [hF]
    rw [lap_afun c σ 0 (w := s - 1 / 2) (by rw [Complex.sub_re]; norm_num; linarith)]
    have e1 : (1 / 2 : ℂ) + (s - 1 / 2) = s := by ring
    rw [e1]
    simp
  have hσc : (σ : ℂ) ≠ 0 := by exact_mod_cast hσ
  have hid := fun {z : ℂ} (hz : 1/2 < z.re) => product_identity_halfplane hFd (c := (c:ℂ)) (σ := (σ:ℂ)) (fun z hz _ => hFid z hz) hz
  have hRH : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0 := by
    intro s hs hs1
    by_cases h : 1 ≤ s.re
    · exact riemannZeta_ne_zero_of_one_le_re h
    have ne : s-1/2 ≠ 0 := by
      intro he
      have he' := congrArg Complex.re he
      norm_num at he'
      linarith
    have htw : tw s ≠ 0 := by
      unfold tw
      intro eq
      have hv : cexp (-(s * (Real.log 2 : ℂ))) = -1/2 := by linear_combination eq/2
      have hn := congrArg norm hv
      rw [norm_exp, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero, norm_div, norm_neg, norm_one, Complex.norm_ofNat] at hn
      have hlt : Real.exp (-Real.log 2) < Real.exp (-(s.re * Real.log 2)) :=
        Real.exp_strictMono (neg_lt_neg (mul_lt_of_lt_one_left (Real.log_pos (by norm_num)) (lt_of_not_ge h)))
      rw [Real.exp_neg, Real.exp_log (by norm_num), hn] at hlt
      norm_num at hlt
    have hw : wt s ≠ 0 := mul_ne_zero htw (riemannZeta_ne_zero_of_one_lt_re (by norm_num; linarith))
    have eq := hid hs
    rw [reg_eq (sub_ne_zero.mp ne), zeta1_of_ne hs1] at eq
    intro hz
    rw [hz, mul_zero, mul_zero, zero_mul] at eq
    exact mul_ne_zero (mul_ne_zero hσc (sub_ne_zero.mpr hs1)) (mul_ne_zero hw ne) eq.symm
  have ha : (fun u : ℝ => ((afun c σ 0 u : ℝ) : ℂ)) = fun u : ℝ => ((c - σ * mfun u : ℝ) : ℂ) := by
    funext u; unfold afun; simp
  refine ingham_core hK hQ hRH hu0nn hpos0 hint ?_ y
  intro ε hε _ t _
  have hs : 1 / 2 < ((1 / 2 : ℂ) + ε - I * t).re := by rw [line_re]; linarith
  have hs1 : ((1 / 2 : ℂ) + ε - I * t) ≠ 1 := by
    intro h
    have h' := congrArg Complex.re h
    rw [line_re, Complex.one_re] at h'
    linarith
  set z : ℂ := 1/2 + ε - I * t
  have hn : z - 1/2 ≠ 0 := by
    intro he
    have ht := congrArg Complex.re he
    change 1/2 < z.re at hs
    norm_num at ht
    linarith
  have hz0 : z ≠ 0 := by
    intro he
    change 1/2 < z.re at hs
    rw [he, Complex.zero_re] at hs
    norm_num at hs
  have hh : riemannZeta (1/2) ≠ 0 := by
    intro he
    exact hQ.off (hQ.complete 0 (by simpa using hK.T_pos.le) (by simpa [rho] using he))
  have he := hid hs
  rw [reg_eq (sub_ne_zero.mp hn), zeta1_of_ne hs1] at he
  have hz := hRH z hs hs1
  have ez : (ε:ℂ) - I*t = z-1/2 := by unfold z; ring
  rw [ez, num_eq (sub_ne_zero.mp hn) hh]
  have eF : lap (fun u => ((c - σ * mfun u : ℝ) : ℂ)) (z-1/2) = F z := by
    simp only [hF, lapn_zero, ha]
  rw [eF]
  change z * ((z-1)*riemannZeta z) * ((c:ℂ) - (z-1/2)*F z) =
    (σ:ℂ) * (z-1) * (wt z * (z-1/2)) at he
  have e0 : z * riemannZeta z * ((c:ℂ) - (z-1/2)*F z) =
      (σ:ℂ) * (wt z * (z-1/2)) := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hs1)
    change (z-1) * _ = (z-1) * _
    linear_combination he
  push_cast
  change F z = _ - (σ:ℂ) * (wt z - bias * (z * riemannZeta z) / (z-1/2)) / (z*riemannZeta z)
  rw [show (c:ℂ) = (σ:ℂ) * (wt z * (z-1/2)) / (z * riemannZeta z) + (z-1/2)*F z by
    rw [← e0, mul_div_cancel_left₀ _ (mul_ne_zero hz0 hz), sub_add_cancel]]
  generalize z - 1/2 = w at hn ⊢
  field_simp
  ring
end Sun212496

namespace Sun212496
open Complex

/- 用高斯整数和整数半径表示复数区间。 -/
abbrev GI := ℤ × ℤ
abbrev Ball := GI × ℕ
noncomputable def gz (c : GI) : ℂ := (c.1 : ℂ) + (c.2 : ℂ) * I
def n1 (c : GI) : ℕ := c.1.natAbs + c.2.natAbs
def gadd (a b : GI) : GI := (a.1 + b.1, a.2 + b.2)
def gneg (a : GI) : GI := (-a.1, -a.2)
def gmul (a b : GI) : GI := (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)
def gdiv (a : GI) (K : ℕ) : GI := (a.1 / (K : ℤ), a.2 / (K : ℤ))
theorem gz_gadd (a b : GI) : gz (gadd a b) = gz a + gz b := by
  simp only [gz, gadd]; push_cast; ring
theorem gz_gneg (a : GI) : gz (gneg a) = -gz a := by
  simp only [gz, gneg]; push_cast; ring
theorem gz_gmul (a b : GI) : gz (gmul a b) = gz a * gz b := by
  simp only [gz, gmul]; push_cast
  linear_combination (-(a.2 : ℂ) * b.2) * Complex.I_mul_I
theorem norm_gz_le (c : GI) : ‖gz c‖ ≤ (n1 c : ℝ) := by
  unfold gz n1
  calc ‖(c.1 : ℂ) + (c.2 : ℂ) * I‖ ≤ ‖(c.1 : ℂ)‖ + ‖(c.2 : ℂ) * I‖ := norm_add_le _ _
    _ = |(c.1 : ℝ)| + |(c.2 : ℝ)| := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_intCast, Complex.norm_intCast]
    _ = ((c.1.natAbs + c.2.natAbs : ℕ) : ℝ) := by
        rw [Nat.cast_add, Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs]
theorem real_div_le_nat_div_succ (a : ℕ) {b : ℕ} (hb : 0 < b) :
    (a : ℝ) / b ≤ ((a / b : ℕ) : ℝ) + 1 := by
  have hbr : (0 : ℝ) < b := by exact_mod_cast hb
  have h : a < b * (a / b + 1) := Nat.lt_mul_div_succ a hb
  have h' : (a : ℝ) < b * (((a / b : ℕ) : ℝ) + 1) := by exact_mod_cast h
  rw [div_le_iff₀ hbr]
  linarith
theorem gdiv_err (a : GI) {K : ℕ} (hK : 0 < K) : ‖gz a / (K : ℂ) - gz (gdiv a K)‖ ≤ 2 := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have key : ∀ x : ℤ, |(x : ℝ) / K - ((x / (K : ℤ) : ℤ) : ℝ)| ≤ 1 := by
    intro x
    have h1 := Int.emod_add_mul_ediv x K
    have h2 := Int.emod_nonneg x (by exact_mod_cast hK.ne' : (K : ℤ) ≠ 0)
    have h3 := Int.emod_lt_of_pos x (by exact_mod_cast hK : (0 : ℤ) < K)
    have h1' : (x : ℝ) = ((x % (K : ℤ) : ℤ) : ℝ) + K * ((x / (K : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast h1.symm
    have h2' : (0 : ℝ) ≤ ((x % (K : ℤ) : ℤ) : ℝ) := by exact_mod_cast h2
    have h3' : ((x % (K : ℤ) : ℤ) : ℝ) < K := by exact_mod_cast h3
    have e : (x : ℝ) / K - ((x / (K : ℤ) : ℤ) : ℝ) = ((x % (K : ℤ) : ℤ) : ℝ) / K := by
      field_simp; linarith
    rw [e, abs_of_nonneg (div_nonneg h2' hKr.le)]
    exact (div_le_one hKr).mpr h3'.le
  have e : gz a / (K : ℂ) - gz (gdiv a K) =
      (((a.1 : ℝ) / K - ((a.1 / (K : ℤ) : ℤ) : ℝ) : ℝ) : ℂ) +
        (((a.2 : ℝ) / K - ((a.2 / (K : ℤ) : ℤ) : ℝ) : ℝ) : ℂ) * I := by
    simp only [gz, gdiv]; push_cast; ring
  rw [e]
  calc _ ≤ ‖(((a.1 : ℝ) / K - ((a.1 / (K : ℤ) : ℤ) : ℝ) : ℝ) : ℂ)‖ +
        ‖(((a.2 : ℝ) / K - ((a.2 / (K : ℤ) : ℤ) : ℝ) : ℝ) : ℂ) * I‖ := norm_add_le _ _
    _ ≤ 1 + 1 := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real]
        exact add_le_add (key _) (key _)
    _ = 2 := by norm_num
def Ap (c : GI) (e : ℕ) (W : ℂ) : Prop := ‖W - gz c‖ ≤ (e : ℝ)
theorem Ap.weaken {c : GI} {e e' : ℕ} {W : ℂ} (h : Ap c e W) (he : e ≤ e') : Ap c e' W :=
  le_trans h (by exact_mod_cast he)
theorem Ap.add {c1 c2 : GI} {e1 e2 : ℕ} {W1 W2 : ℂ} (h1 : Ap c1 e1 W1) (h2 : Ap c2 e2 W2) :
    Ap (gadd c1 c2) (e1 + e2) (W1 + W2) := by
  unfold Ap at *
  rw [gz_gadd, Nat.cast_add]
  have e : W1 + W2 - (gz c1 + gz c2) = (W1 - gz c1) + (W2 - gz c2) := by ring
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add h1 h2)
theorem Ap.neg {c : GI} {e : ℕ} {W : ℂ} (h : Ap c e W) : Ap (gneg c) e (-W) := by
  unfold Ap at *
  rw [gz_gneg, ← neg_sub', norm_neg]
  exact h
theorem Ap.mul {c1 c2 : GI} {e1 e2 : ℕ} {W1 W2 : ℂ} (h1 : Ap c1 e1 W1) (h2 : Ap c2 e2 W2) :
    Ap (gmul c1 c2) (n1 c1 * e2 + n1 c2 * e1 + e1 * e2) (W1 * W2) := by
  unfold Ap at *
  rw [gz_gmul]
  have e : W1 * W2 - gz c1 * gz c2 =
      gz c1 * (W2 - gz c2) + gz c2 * (W1 - gz c1) + (W1 - gz c1) * (W2 - gz c2) := by ring
  rw [e]
  have k1 := mul_le_mul (norm_gz_le c1) h2 (norm_nonneg _) (Nat.cast_nonneg _)
  have k2 := mul_le_mul (norm_gz_le c2) h1 (norm_nonneg _) (Nat.cast_nonneg _)
  have k3 := mul_le_mul h1 h2 (norm_nonneg _) (Nat.cast_nonneg _)
  calc _ ≤ ‖gz c1 * (W2 - gz c2)‖ + ‖gz c2 * (W1 - gz c1)‖ + ‖(W1 - gz c1) * (W2 - gz c2)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ _ := by
        rw [norm_mul, norm_mul, norm_mul]; push_cast; linarith
theorem Ap.div {c : GI} {e : ℕ} {W : ℂ} (h : Ap c e W) {K : ℕ} (hK : 0 < K) :
    Ap (gdiv c K) (e / K + 3) (W / (K : ℂ)) := by
  unfold Ap at *
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have e1 : W / (K : ℂ) - gz (gdiv c K) =
      (W - gz c) / (K : ℂ) + (gz c / (K : ℂ) - gz (gdiv c K)) := by ring
  have k1 : ‖(W - gz c) / (K : ℂ)‖ ≤ (e : ℝ) / K := by
    rw [norm_div, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right h hKr.le
  have k2 := real_div_le_nat_div_succ e hK
  rw [e1]
  calc _ ≤ ‖(W - gz c) / (K : ℂ)‖ + ‖gz c / (K : ℂ) - gz (gdiv c K)‖ := norm_add_le _ _
    _ ≤ (e : ℝ) / K + 2 := add_le_add k1 (gdiv_err c hK)
    _ ≤ _ := by push_cast; linarith
theorem Ap.norm_le {c : GI} {e : ℕ} {W : ℂ} (h : Ap c e W) : ‖W‖ ≤ ((n1 c + e : ℕ) : ℝ) := by
  unfold Ap at h
  have e1 : W = (W - gz c) + gz c := by ring
  rw [e1, Nat.cast_add]
  exact (norm_add_le _ _).trans (by linarith [norm_gz_le c])
def Rp (D : ℕ) (b : Ball) (z : ℂ) : Prop := Ap b.1 b.2 ((D : ℂ) * z)
def bzero : Ball := ((0, 0), 0)
def bone (D : ℕ) : Ball := (((D : ℤ), 0), 0)
def badd (x y : Ball) : Ball := (gadd x.1 y.1, x.2 + y.2)
def bneg (x : Ball) : Ball := (gneg x.1, x.2)
def bmul (D : ℕ) (x y : Ball) : Ball :=
  (gdiv (gmul x.1 y.1) D, (n1 x.1 * y.2 + n1 y.1 * x.2 + x.2 * y.2) / D + 3)
def bdivN (x : Ball) (K : ℕ) : Ball := (gdiv x.1 K, x.2 / K + 3)
theorem rp_zero (D : ℕ) : Rp D bzero 0 := by
  simp [Rp, Ap, bzero, gz]
theorem rp_one (D : ℕ) : Rp D (bone D) 1 := by
  simp [Rp, Ap, bone, gz]
theorem Rp.weaken {D : ℕ} {x : Ball} {z : ℂ} (h : Rp D x z) {e : ℕ} (he : x.2 ≤ e) :
    Rp D (x.1, e) z := Ap.weaken h he
theorem Rp.add {D : ℕ} {x y : Ball} {z w : ℂ} (hx : Rp D x z) (hy : Rp D y w) :
    Rp D (badd x y) (z + w) := by
  unfold Rp at *
  rw [mul_add]
  exact Ap.add hx hy
theorem Rp.neg {D : ℕ} {x : Ball} {z : ℂ} (hx : Rp D x z) : Rp D (bneg x) (-z) := by
  unfold Rp at *
  rw [mul_neg]
  exact Ap.neg hx
theorem Rp.mul {D : ℕ} (hD : 0 < D) {x y : Ball} {z w : ℂ} (hx : Rp D x z) (hy : Rp D y w) :
    Rp D (bmul D x y) (z * w) := by
  unfold Rp at *
  have hDc : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  have e : (D : ℂ) * (z * w) = (D * z) * (D * w) / (D : ℂ) := by field_simp
  rw [e]
  exact (Ap.mul hx hy).div hD
theorem Rp.divN {D : ℕ} {x : Ball} {z : ℂ} (hx : Rp D x z) {K : ℕ} (hK : 0 < K) :
    Rp D (bdivN x K) (z / (K : ℂ)) := by
  unfold Rp at *
  rw [← mul_div_assoc]
  exact Ap.div hx hK
theorem Rp.norm_le {D : ℕ} (hD : 0 < D) {x : Ball} {z : ℂ} (hx : Rp D x z) :
    ‖z‖ ≤ ((n1 x.1 + x.2 : ℕ) : ℝ) / D := by
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have h := Ap.norm_le hx
  rw [norm_mul, Complex.norm_natCast] at h
  rw [le_div_iff₀ hDr]
  linarith
noncomputable def Hs (k n : ℕ) (x : ℂ) : ℂ :=
  ∑ i ∈ Finset.range n, x ^ i * (k.factorial : ℂ) / ((k + i).factorial : ℂ)
theorem Hs_succ (k n : ℕ) (x : ℂ) :
    Hs k (n + 1) x = 1 + x * Hs (k + 1) n x / ((k + 1 : ℕ) : ℂ) := by
  unfold Hs
  have hk : ((k.factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hk1 : (((k + 1 : ℕ)) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  rw [Finset.sum_range_succ', Finset.mul_sum, Finset.sum_div, add_comm]
  congr 1
  · rw [pow_zero, one_mul, add_zero, div_self hk]
  · refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : (((k + 1).factorial : ℕ) : ℂ) = ((k + 1 : ℕ) : ℂ) * (k.factorial : ℂ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have h2 : k + (i + 1) = k + 1 + i := by omega
    have h3 : (((k + 1 + i).factorial : ℕ) : ℂ) ≠ 0 := by
      exact_mod_cast Nat.factorial_ne_zero _
    rw [h2, h1, pow_succ]
    field_simp
theorem Hs_zero (n : ℕ) (x : ℂ) :
    Hs 0 n x = ∑ m ∈ Finset.range n, x ^ m / (m.factorial : ℂ) := by
  unfold Hs; simp
def hornerExp (D : ℕ) (x : Ball) : ℕ → Ball → Ball
  | 0, h => h
  | k + 1, h => hornerExp D x k (badd (bone D) (bdivN (bmul D x h) (k + 1)))
theorem hornerExp_sound {D : ℕ} (hD : 0 < D) {x : Ball} {z : ℂ} (hx : Rp D x z) :
    ∀ (k n : ℕ) (h : Ball), Rp D h (Hs (k) n z) → Rp D (hornerExp D x k h) (Hs 0 (n + k) z) := by
  intro k
  induction k with
  | zero => intro n h hh; simpa [hornerExp] using hh
  | succ k ih =>
    intro n h hh
    have hstep : Rp D (badd (bone D) (bdivN (bmul D x h) (k + 1))) (Hs k (n + 1) z) := by
      rw [Hs_succ]
      exact (rp_one D).add ((hx.mul hD hh).divN (Nat.succ_pos k))
    have := ih (n + 1) _ hstep
    rw [show n + (k + 1) = n + 1 + k by omega]
    exact this
def bsq (D : ℕ) : ℕ → Ball → Ball
  | 0, b => b
  | m + 1, b => bsq D m (bmul D b b)
theorem bsq_sound {D : ℕ} (hD : 0 < D) :
    ∀ (m : ℕ) (b : Ball) (w : ℂ), Rp D b w → Rp D (bsq D m b) (w ^ (2 ^ m)) := by
  intro m
  induction m with
  | zero => intro b w h; simpa [bsq] using h
  | succ m ih =>
    intro b w h
    have := ih _ _ (h.mul hD h)
    rw [← pow_two, ← pow_mul, ← pow_succ'] at this
    exact this
def bexp (D K m : ℕ) (x : Ball) : Option Ball :=
  let xs := bdivN x (2 ^ m)
  let q := n1 xs.1 + xs.2
  if q ≤ D then
    let h := hornerExp D xs K bzero
    let t := q ^ K * (K + 1) / (D ^ (K - 1) * K.factorial * K) + 1
    some (bsq D m (h.1, h.2 + t))
  else none
theorem bexp_sound {D K m : ℕ} (hD : 0 < D) (hK : 0 < K) {x y : Ball} {z : ℂ} (hx : Rp D x z)
    (h : bexp D K m x = some y) : Rp D y (cexp z) := by
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  unfold bexp at h
  simp only at h
  split_ifs at h with hq
  have hy := Option.some.inj h
  have h2m : 0 < 2 ^ m := Nat.pos_of_ne_zero (by positivity)
  set zs : ℂ := z / ((2 ^ m : ℕ) : ℂ) with hzs
  have hxs : Rp D (bdivN x (2 ^ m)) zs := hx.divN h2m
  have hnorm : ‖zs‖ ≤ ((n1 (bdivN x (2 ^ m)).1 + (bdivN x (2 ^ m)).2 : ℕ) : ℝ) / D :=
    hxs.norm_le hD
  set q : ℕ := n1 (bdivN x (2 ^ m)).1 + (bdivN x (2 ^ m)).2 with hqdef
  have hq1 : ((q : ℕ) : ℝ) / D ≤ 1 := (div_le_one hDr).mpr (by exact_mod_cast hq)
  have hzs1 : ‖zs‖ ≤ 1 := hnorm.trans hq1
  have hH := hornerExp_sound hD hxs K 0 bzero (by
    have : Hs K 0 zs = 0 := by simp [Hs]
    rw [this]; exact rp_zero D)
  rw [zero_add, Hs_zero] at hH
  have hbound := Complex.exp_bound hzs1 hK
  set S : ℂ := ∑ i ∈ Finset.range K, zs ^ i / (i.factorial : ℂ) with hS
  set t : ℕ := q ^ K * (K + 1) / (D ^ (K - 1) * K.factorial * K) + 1 with ht
  have htr : (D : ℝ) * (‖zs‖ ^ K * ((K.succ : ℝ) * ((K.factorial : ℝ) * K)⁻¹)) ≤ (t : ℝ) := by
    have hpos : 0 < D ^ (K - 1) * K.factorial * K :=
      Nat.mul_pos (Nat.mul_pos (Nat.pos_of_ne_zero (by positivity)) (Nat.factorial_pos K)) hK
    have h1 := real_div_le_nat_div_succ (q ^ K * (K + 1)) hpos
    have hpow : ‖zs‖ ^ K ≤ ((q : ℝ) / D) ^ K := pow_le_pow_left₀ (norm_nonneg _) hnorm K
    have hKf : (0 : ℝ) < (K.factorial : ℝ) * K := by positivity
    have hDK : (D : ℝ) ^ K = (D : ℝ) ^ (K - 1) * D := by
      rw [← pow_succ, Nat.sub_add_cancel hK]
    have e : (D : ℝ) * (((q : ℝ) / D) ^ K * ((K.succ : ℝ) * ((K.factorial : ℝ) * K)⁻¹)) =
        ((q ^ K * (K + 1) : ℕ) : ℝ) / ((D ^ (K - 1) * K.factorial * K : ℕ) : ℝ) := by
      rw [div_pow, hDK]
      push_cast
      field_simp
    calc (D : ℝ) * (‖zs‖ ^ K * ((K.succ : ℝ) * ((K.factorial : ℝ) * K)⁻¹))
        ≤ (D : ℝ) * (((q : ℝ) / D) ^ K * ((K.succ : ℝ) * ((K.factorial : ℝ) * K)⁻¹)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow ?_) hDr.le
          positivity
      _ = _ := e
      _ ≤ _ := by rw [ht]; push_cast at h1 ⊢; linarith
  have hexp : Rp D ((hornerExp D (bdivN x (2 ^ m)) K bzero).1,
      (hornerExp D (bdivN x (2 ^ m)) K bzero).2 + t) (cexp zs) := by
    unfold Rp Ap at *
    have e : (D : ℂ) * cexp zs - gz (hornerExp D (bdivN x (2 ^ m)) K bzero).1 =
        (D : ℂ) * (cexp zs - S) + ((D : ℂ) * S - gz (hornerExp D (bdivN x (2 ^ m)) K bzero).1) := by
      ring
    rw [e, Nat.cast_add]
    have k1 : ‖(D : ℂ) * (cexp zs - S)‖ ≤ (t : ℝ) := by
      rw [norm_mul, Complex.norm_natCast]
      exact (mul_le_mul_of_nonneg_left hbound hDr.le).trans htr
    exact (norm_add_le _ _).trans (by linarith)
  have hsq := bsq_sound hD m _ _ hexp
  have hfin : cexp zs ^ (2 ^ m) = cexp z := by
    rw [← Complex.exp_nat_mul, hzs]
    congr 1
    have : ((2 ^ m : ℕ) : ℂ) ≠ 0 := by exact_mod_cast h2m.ne'
    field_simp
  rw [hfin] at hsq
  rw [← hy]
  exact hsq
theorem abs_sub_log_le {l p δ : ℝ} (hp : 1 ≤ p) (hδ : δ ≤ 1 / 2) (h : |Real.exp l - p| ≤ δ) :
    |l - Real.log p| ≤ 2 * δ := by
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans h
  obtain ⟨h1, h2⟩ := abs_le.mp h
  have hp0 : 0 < p := by linarith
  have hpd : 0 < p - δ := by linarith
  rw [abs_le]
  constructor
  · have ha : Real.log (p - δ) ≤ l := by
      have := Real.log_le_log hpd (by linarith : p - δ ≤ Real.exp l)
      rwa [Real.log_exp] at this
    have hb : Real.log p - Real.log (p - δ) ≤ 2 * δ := by
      rw [← Real.log_div hp0.ne' hpd.ne']
      have hc := Real.log_le_sub_one_of_pos (div_pos hp0 hpd)
      have hd : p / (p - δ) - 1 = δ / (p - δ) := by field_simp; ring
      have he : δ / (p - δ) ≤ 2 * δ := by
        rw [div_le_iff₀ hpd]; nlinarith
      linarith
    linarith
  · have ha : l ≤ Real.log (p + δ) := by
      have := Real.log_le_log (Real.exp_pos l) (by linarith : Real.exp l ≤ p + δ)
      rwa [Real.log_exp] at this
    have hb : Real.log (p + δ) - Real.log p ≤ δ := by
      rw [← Real.log_div (by linarith) hp0.ne']
      have hc := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < p + δ) hp0)
      have hd : (p + δ) / p - 1 = δ / p := by field_simp; ring
      have he : δ / p ≤ δ := div_le_self hδ0 hp
      linarith
    linarith
def logErr (D K m p : ℕ) (L : ℤ) : Option ℕ :=
  match bexp D K m ((L, 0), 0) with
  | some y =>
    let δ := (y.1.1 - (p : ℤ) * (D : ℤ)).natAbs + y.1.2.natAbs + y.2
    if 2 * δ ≤ D then some (2 * δ) else none
  | none => none
theorem logErr_sound {D K m p : ℕ} (hD : 0 < D) (hK : 0 < K) (hp : 1 ≤ p) {L : ℤ} {e : ℕ}
    (h : logErr D K m p L = some e) : |(D : ℝ) * Real.log p - L| ≤ (e : ℝ) := by
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hDc : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  unfold logErr at h
  cases hy : bexp D K m ((L, 0), 0) with
  | none => rw [hy] at h; exact absurd h (by simp)
  | some y =>
    rw [hy] at h
    simp only at h
    split_ifs at h with hδ
    have he := Option.some.inj h
    set l : ℝ := (L : ℝ) / D with hl
    have hrep : Rp D ((L, 0), 0) ((l : ℂ)) := by
      unfold Rp Ap gz
      have : (D : ℂ) * ((l : ℂ)) - (((L : ℤ) : ℂ) + ((0 : ℤ) : ℂ) * I) = 0 := by
        rw [hl]; push_cast; field_simp; ring
      rw [this]; simp
    have hexp := bexp_sound hD hK hrep hy
    unfold Rp Ap at hexp
    rw [← Complex.ofReal_exp] at hexp
    set δ : ℕ := (y.1.1 - (p : ℤ) * (D : ℤ)).natAbs + y.1.2.natAbs + y.2 with hδdef
    have h1 : ‖gz y.1 - ((p : ℝ) * D : ℝ)‖ ≤
        (((y.1.1 - (p : ℤ) * (D : ℤ)).natAbs + y.1.2.natAbs : ℕ) : ℝ) := by
      have e1 : gz y.1 - ((p : ℝ) * D : ℝ) = gz (y.1.1 - (p : ℤ) * (D : ℤ), y.1.2) := by
        simp only [gz]; push_cast; ring
      rw [e1]
      exact norm_gz_le _
    have h2 : |(D : ℝ) * Real.exp l - (p : ℝ) * D| ≤ (δ : ℝ) := by
      have e2 : (((D : ℝ) * Real.exp l - (p : ℝ) * D : ℝ) : ℂ) =
          ((D : ℂ) * ((Real.exp l : ℝ) : ℂ) - gz y.1) + (gz y.1 - ((p : ℝ) * D : ℝ)) := by
        push_cast; ring
      have := congrArg norm e2
      rw [Complex.norm_real, Real.norm_eq_abs] at this
      rw [this, hδdef]
      refine (norm_add_le _ _).trans ?_
      push_cast at h1 hexp ⊢
      linarith
    have h3 : |Real.exp l - p| ≤ (δ : ℝ) / D := by
      have e3 : (D : ℝ) * Real.exp l - (p : ℝ) * D = D * (Real.exp l - p) := by ring
      rw [e3, abs_mul, abs_of_pos hDr] at h2
      rw [le_div_iff₀ hDr]; linarith
    have hδ' : (δ : ℝ) / D ≤ 1 / 2 := by
      rw [div_le_iff₀ hDr]
      have : ((2 * δ : ℕ) : ℝ) ≤ D := by exact_mod_cast hδ
      push_cast at this; linarith
    have h4 := abs_sub_log_le (by exact_mod_cast hp : (1 : ℝ) ≤ p) hδ' h3
    have e4 : (D : ℝ) * Real.log p - L = -(D * (l - Real.log p)) := by
      rw [hl]; field_simp; ring
    rw [e4, abs_neg, abs_mul, abs_of_pos hDr, ← he]
    have : (D : ℝ) * |l - Real.log p| ≤ D * (2 * ((δ : ℝ) / D)) :=
      mul_le_mul_of_nonneg_left h4 hDr.le
    have e5 : (D : ℝ) * (2 * ((δ : ℝ) / D)) = 2 * δ := by field_simp
    push_cast
    linarith
end Sun212496

namespace Sun212496
open Complex
noncomputable def pev : List ℂ → ℂ → ℂ
  | [], _ => 0
  | c :: cs, v => c + v * pev cs v
noncomputable def gpev (cs : List GI) (v : ℂ) : ℂ := pev (cs.map gz) v
@[simp] theorem gpev_nil (v : ℂ) : gpev [] v = 0 := rfl
@[simp] theorem gpev_cons (c : GI) (cs : List GI) (v : ℂ) :
    gpev (c :: cs) v = gz c + v * gpev cs v := rfl
def l1 : List GI → ℕ
  | [] => 0
  | c :: cs => n1 c + l1 cs
theorem norm_gpev_le (cs : List GI) {v : ℂ} (hv : ‖v‖ ≤ 1) : ‖gpev cs v‖ ≤ (l1 cs : ℝ) := by
  induction cs with
  | nil => simp [l1]
  | cons c cs ih =>
    rw [gpev_cons, l1, Nat.cast_add]
    calc ‖gz c + v * gpev cs v‖ ≤ ‖gz c‖ + ‖v * gpev cs v‖ := norm_add_le _ _
      _ ≤ (n1 c : ℝ) + 1 * (l1 cs : ℝ) := by
          rw [norm_mul]
          exact add_le_add (norm_gz_le c) (mul_le_mul hv ih (norm_nonneg _) zero_le_one)
      _ = _ := by ring
theorem gz_zero : gz (0, 0) = 0 := by simp [gz]
def gsmul (a : ℤ) (c : GI) : GI := (a * c.1, a * c.2)
theorem gz_gsmul (a : ℤ) (c : GI) : gz (gsmul a c) = (a : ℂ) * gz c := by
  simp only [gz, gsmul]; push_cast; ring
def grot (c : GI) : GI := (c.2, -c.1)
theorem gz_grot (c : GI) : gz (grot c) = -I * gz c := by
  simp only [gz, grot]; push_cast
  linear_combination (c.2 : ℂ) * Complex.I_mul_I
theorem n1_grot (c : GI) : n1 (grot c) = n1 c := by
  simp only [n1, grot, Int.natAbs_neg]; omega
def padd : List GI → List GI → List GI
  | [], b => b
  | a :: as, [] => a :: as
  | a :: as, b :: bs => gadd a b :: padd as bs
theorem gpev_padd (a b : List GI) (v : ℂ) : gpev (padd a b) v = gpev a v + gpev b v := by
  induction a generalizing b with
  | nil => simp [padd]
  | cons a as ih =>
    cases b with
    | nil => simp [padd]
    | cons b bs =>
      simp only [padd, gpev_cons, gz_gadd, ih]; ring
def psmul (a : GI) (b : List GI) : List GI := b.map (gmul a)
theorem gpev_psmul (a : GI) (b : List GI) (v : ℂ) : gpev (psmul a b) v = gz a * gpev b v := by
  induction b with
  | nil => simp [psmul]
  | cons b bs ih =>
    have : psmul a (b :: bs) = gmul a b :: psmul a bs := rfl
    rw [this, gpev_cons, gpev_cons, gz_gmul, ih]; ring
def pmul : List GI → List GI → List GI
  | [], _ => []
  | a :: as, b => padd (psmul a b) ((0, 0) :: pmul as b)
theorem gpev_pmul (a b : List GI) (v : ℂ) : gpev (pmul a b) v = gpev a v * gpev b v := by
  induction a with
  | nil => simp [pmul]
  | cons a as ih =>
    simp only [pmul, gpev_padd, gpev_psmul, gpev_cons, gz_zero, ih]; ring
def pdiv (K : ℕ) (cs : List GI) : List GI := cs.map (fun c => gdiv c K)
theorem length_pdiv (K : ℕ) (cs : List GI) : (pdiv K cs).length = cs.length := by
  simp [pdiv]
theorem gpev_pdiv_err {K : ℕ} (hK : 0 < K) (cs : List GI) {v : ℂ} (hv : ‖v‖ ≤ 1) :
    ‖gpev cs v / (K : ℂ) - gpev (pdiv K cs) v‖ ≤ 2 * (cs.length : ℝ) := by
  induction cs with
  | nil => simp [pdiv]
  | cons c cs ih =>
    have e0 : pdiv K (c :: cs) = gdiv c K :: pdiv K cs := rfl
    have e : gpev (c :: cs) v / (K : ℂ) - gpev (pdiv K (c :: cs)) v =
        (gz c / (K : ℂ) - gz (gdiv c K)) + v * (gpev cs v / (K : ℂ) - gpev (pdiv K cs) v) := by
      rw [e0, gpev_cons, gpev_cons]; ring
    rw [e, List.length_cons]
    calc _ ≤ ‖gz c / (K : ℂ) - gz (gdiv c K)‖ +
          ‖v * (gpev cs v / (K : ℂ) - gpev (pdiv K cs) v)‖ := norm_add_le _ _
      _ ≤ 2 + 1 * (2 * (cs.length : ℝ)) := by
          rw [norm_mul]
          exact add_le_add (gdiv_err c hK) (mul_le_mul hv ih (norm_nonneg _) zero_le_one)
      _ = _ := by push_cast; ring
theorem gpev_take_err (d : ℕ) (cs : List GI) {v : ℂ} (hv : ‖v‖ ≤ 1) :
    ‖gpev cs v - gpev (cs.take d) v‖ ≤ (l1 (cs.drop d) : ℝ) := by
  induction d generalizing cs with
  | zero => simpa using norm_gpev_le cs hv
  | succ d ih =>
    cases cs with
    | nil => simp [l1]
    | cons c cs =>
      have e : gpev (c :: cs) v - gpev ((c :: cs).take (d + 1)) v =
          v * (gpev cs v - gpev (cs.take d) v) := by
        rw [List.take_succ_cons, gpev_cons, gpev_cons]; ring
      rw [e, List.drop_succ_cons, norm_mul]
      calc ‖v‖ * ‖gpev cs v - gpev (cs.take d) v‖ ≤ 1 * (l1 (cs.drop d) : ℝ) :=
            mul_le_mul hv (ih cs) (norm_nonneg _) zero_le_one
        _ = _ := one_mul _
def TM (cs : List GI) (E : ℕ) (F : ℂ → ℂ) : Prop :=
  ∀ v : ℂ, ‖v‖ ≤ 1 → ‖F v - gpev cs v‖ ≤ (E : ℝ)
theorem TM.weaken {cs : List GI} {E E' : ℕ} {F : ℂ → ℂ} (h : TM cs E F) (he : E ≤ E') :
    TM cs E' F := fun v hv => (h v hv).trans (by exact_mod_cast he)
theorem TM.congr {cs : List GI} {E : ℕ} {F G : ℂ → ℂ} (h : TM cs E F)
    (hFG : ∀ v : ℂ, ‖v‖ ≤ 1 → G v = F v) : TM cs E G := fun v hv => by
  rw [hFG v hv]; exact h v hv
theorem TM.norm_le {cs : List GI} {E : ℕ} {F : ℂ → ℂ} (h : TM cs E F) {v : ℂ} (hv : ‖v‖ ≤ 1) :
    ‖F v‖ ≤ ((l1 cs + E : ℕ) : ℝ) := by
  have e : F v = (F v - gpev cs v) + gpev cs v := by ring
  rw [e, Nat.cast_add]
  exact (norm_add_le _ _).trans (by linarith [h v hv, norm_gpev_le cs hv])
theorem TM.const {c : GI} {e : ℕ} {W : ℂ} (h : Ap c e W) : TM [c] e (fun _ => W) := by
  intro v _
  unfold Ap at h
  simpa [gpev, pev] using h
theorem TM.add {a b : List GI} {Ea Eb : ℕ} {F G : ℂ → ℂ} (ha : TM a Ea F) (hb : TM b Eb G) :
    TM (padd a b) (Ea + Eb) (fun v => F v + G v) := by
  intro v hv
  have e : F v + G v - gpev (padd a b) v = (F v - gpev a v) + (G v - gpev b v) := by
    rw [gpev_padd]; ring
  rw [e, Nat.cast_add]
  exact (norm_add_le _ _).trans (add_le_add (ha v hv) (hb v hv))
def tadd (a b : List GI × ℕ) : List GI × ℕ := (padd a.1 b.1, a.2 + b.2)
theorem TM.tadd {a b : List GI × ℕ} {F G : ℂ → ℂ} (ha : TM a.1 a.2 F) (hb : TM b.1 b.2 G) :
    TM (tadd a b).1 (tadd a b).2 (fun v => F v + G v) := TM.add ha hb
def tmul (D d : ℕ) (a b : List GI × ℕ) : List GI × ℕ :=
  let pr := pdiv D (pmul a.1 b.1)
  (pr.take (d + 1),
    (l1 a.1 * b.2 + l1 b.1 * a.2 + a.2 * b.2) / D + 1 + 2 * pr.length + l1 (pr.drop (d + 1)))
theorem TM.mul {D : ℕ} (hD : 0 < D) (d : ℕ) {a b : List GI × ℕ} {F G : ℂ → ℂ}
    (ha : TM a.1 a.2 (fun v => (D : ℂ) * F v)) (hb : TM b.1 b.2 (fun v => (D : ℂ) * G v)) :
    TM (tmul D d a b).1 (tmul D d a b).2 (fun v => (D : ℂ) * (F v * G v)) := by
  intro v hv
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hDc : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  obtain ⟨pr, hpr⟩ : ∃ pr, pr = pdiv D (pmul a.1 b.1) := ⟨_, rfl⟩
  have h1 := ha v hv
  have h2 := hb v hv
  have ka := norm_gpev_le a.1 hv
  have kb := norm_gpev_le b.1 hv
  simp only at h1 h2
  have e1 : (D : ℂ) * F v * ((D : ℂ) * G v) - gpev a.1 v * gpev b.1 v =
      gpev a.1 v * ((D : ℂ) * G v - gpev b.1 v) + gpev b.1 v * ((D : ℂ) * F v - gpev a.1 v) +
        ((D : ℂ) * F v - gpev a.1 v) * ((D : ℂ) * G v - gpev b.1 v) := by ring
  have k1 : ‖(D : ℂ) * F v * ((D : ℂ) * G v) - gpev a.1 v * gpev b.1 v‖ ≤
      ((l1 a.1 * b.2 + l1 b.1 * a.2 + a.2 * b.2 : ℕ) : ℝ) := by
    rw [e1]
    have m1 := mul_le_mul ka h2 (norm_nonneg _) (Nat.cast_nonneg _)
    have m2 := mul_le_mul kb h1 (norm_nonneg _) (Nat.cast_nonneg _)
    have m3 := mul_le_mul h1 h2 (norm_nonneg _) (Nat.cast_nonneg _)
    calc _ ≤ ‖gpev a.1 v * ((D : ℂ) * G v - gpev b.1 v)‖ +
          ‖gpev b.1 v * ((D : ℂ) * F v - gpev a.1 v)‖ +
          ‖((D : ℂ) * F v - gpev a.1 v) * ((D : ℂ) * G v - gpev b.1 v)‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ _ := by rw [norm_mul, norm_mul, norm_mul]; push_cast; linarith
  have k2 : ‖(D : ℂ) * (F v * G v) - gpev (pmul a.1 b.1) v / (D : ℂ)‖ ≤
      (((l1 a.1 * b.2 + l1 b.1 * a.2 + a.2 * b.2) / D : ℕ) : ℝ) + 1 := by
    have e2 : (D : ℂ) * (F v * G v) - gpev (pmul a.1 b.1) v / (D : ℂ) =
        ((D : ℂ) * F v * ((D : ℂ) * G v) - gpev a.1 v * gpev b.1 v) / (D : ℂ) := by
      rw [gpev_pmul]; field_simp
    rw [e2, norm_div, Complex.norm_natCast]
    exact (div_le_div_of_nonneg_right k1 hDr.le).trans (real_div_le_nat_div_succ _ hD)
  have k3 := gpev_pdiv_err hD (pmul a.1 b.1) hv
  have k4 := gpev_take_err (d + 1) pr hv
  have hlen : (pr.length : ℝ) = ((pmul a.1 b.1).length : ℝ) := by rw [hpr, length_pdiv]
  have e3 : (D : ℂ) * (F v * G v) - gpev (pr.take (d + 1)) v =
      ((D : ℂ) * (F v * G v) - gpev (pmul a.1 b.1) v / (D : ℂ)) +
        (gpev (pmul a.1 b.1) v / (D : ℂ) - gpev pr v) + (gpev pr v - gpev (pr.take (d + 1)) v) := by
    ring
  have hgoal : (tmul D d a b) = (pr.take (d + 1),
      (l1 a.1 * b.2 + l1 b.1 * a.2 + a.2 * b.2) / D + 1 + 2 * pr.length + l1 (pr.drop (d + 1))) := by
    rw [hpr]; rfl
  rw [hgoal]
  simp only
  rw [e3]
  rw [← hpr] at k3
  calc _ ≤ ‖(D : ℂ) * (F v * G v) - gpev (pmul a.1 b.1) v / (D : ℂ)‖ +
        ‖gpev (pmul a.1 b.1) v / (D : ℂ) - gpev pr v‖ + ‖gpev pr v - gpev (pr.take (d + 1)) v‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ _ := by push_cast; linarith
def tscal (num : ℤ) (den : ℕ) (a : List GI × ℕ) : List GI × ℕ :=
  (pdiv den (a.1.map (gsmul num)), (num.natAbs * a.2) / den + 1 + 2 * a.1.length)
theorem gpev_map_gsmul (num : ℤ) (cs : List GI) (v : ℂ) :
    gpev (cs.map (gsmul num)) v = (num : ℂ) * gpev cs v := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    rw [List.map_cons, gpev_cons, gpev_cons, gz_gsmul, ih]; ring
theorem TM.scal {num : ℤ} {den : ℕ} (hden : 0 < den) {a : List GI × ℕ} {F : ℂ → ℂ}
    (ha : TM a.1 a.2 F) :
    TM (tscal num den a).1 (tscal num den a).2 (fun v => (num : ℂ) / (den : ℂ) * F v) := by
  intro v hv
  have hdr : (0 : ℝ) < den := by exact_mod_cast hden
  have h1 := ha v hv
  have k1 : ‖(num : ℂ) / (den : ℂ) * F v - gpev (a.1.map (gsmul num)) v / (den : ℂ)‖ ≤
      (((num.natAbs * a.2) / den : ℕ) : ℝ) + 1 := by
    have e : (num : ℂ) / (den : ℂ) * F v - gpev (a.1.map (gsmul num)) v / (den : ℂ) =
        (num : ℂ) * (F v - gpev a.1 v) / (den : ℂ) := by
      rw [gpev_map_gsmul]; ring
    rw [e, norm_div, norm_mul, Complex.norm_natCast, Complex.norm_intCast]
    have hn : |(num : ℝ)| = (num.natAbs : ℝ) := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    have : |(num : ℝ)| * ‖F v - gpev a.1 v‖ ≤ ((num.natAbs * a.2 : ℕ) : ℝ) := by
      rw [hn]; push_cast
      exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    exact (div_le_div_of_nonneg_right this hdr.le).trans (real_div_le_nat_div_succ _ hden)
  have k2 := gpev_pdiv_err hden (a.1.map (gsmul num)) hv
  rw [List.length_map] at k2
  have e3 : (num : ℂ) / (den : ℂ) * F v - gpev (pdiv den (a.1.map (gsmul num))) v =
      ((num : ℂ) / (den : ℂ) * F v - gpev (a.1.map (gsmul num)) v / (den : ℂ)) +
        (gpev (a.1.map (gsmul num)) v / (den : ℂ) - gpev (pdiv den (a.1.map (gsmul num))) v) := by
    ring
  simp only [tscal]
  rw [e3]
  exact (norm_add_le _ _).trans (by push_cast; linarith)
theorem Ap.smul {c : GI} {e : ℕ} {W : ℂ} (h : Ap c e W) {L : ℤ} {eL : ℕ} {lam : ℝ}
    (hl : |lam - L| ≤ (eL : ℝ)) :
    Ap (gsmul L c) (L.natAbs * e + n1 c * eL + e * eL) ((lam : ℂ) * W) := by
  unfold Ap at *
  rw [gz_gsmul]
  have e1 : (lam : ℂ) * W - (L : ℂ) * gz c =
      (L : ℂ) * (W - gz c) + ((lam - L : ℝ) : ℂ) * gz c + ((lam - L : ℝ) : ℂ) * (W - gz c) := by
    push_cast; ring
  have hL : ‖(L : ℂ)‖ = (L.natAbs : ℝ) := by
    rw [Complex.norm_intCast, Nat.cast_natAbs, Int.cast_abs]
  have m1 : ‖(L : ℂ) * (W - gz c)‖ ≤ (L.natAbs : ℝ) * e := by
    rw [norm_mul, hL]; exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
  have m2 : ‖((lam - L : ℝ) : ℂ) * gz c‖ ≤ (n1 c : ℝ) * eL := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul (norm_gz_le c) hl (abs_nonneg _) (Nat.cast_nonneg _)
  have m3 : ‖((lam - L : ℝ) : ℂ) * (W - gz c)‖ ≤ (e : ℝ) * eL := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul h hl (abs_nonneg _) (Nat.cast_nonneg _)
  rw [e1]
  calc _ ≤ ‖(L : ℂ) * (W - gz c)‖ + ‖((lam - L : ℝ) : ℂ) * gz c‖ +
        ‖((lam - L : ℝ) : ℂ) * (W - gz c)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ _ := by simp only [Nat.cast_add, Nat.cast_mul]; linarith
theorem Ap.rot {c : GI} {e : ℕ} {W : ℂ} (h : Ap c e W) : Ap (grot c) e (-I * W) := by
  unfold Ap at *
  rw [gz_grot, ← mul_sub, norm_mul, norm_neg, Complex.norm_I, one_mul]
  exact h
theorem Ap.smulZ {c : GI} {e : ℕ} {W : ℂ} (h : Ap c e W) (a : ℤ) :
    Ap (gsmul a c) (a.natAbs * e) ((a : ℂ) * W) := by
  unfold Ap at *
  rw [gz_gsmul, ← mul_sub, norm_mul, Complex.norm_intCast]
  have : |(a : ℝ)| = (a.natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
  rw [this]; push_cast
  exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
def expCoef (L : ℤ) (eL DR : ℕ) : ℕ → ℕ → GI → ℕ → List (GI × ℕ)
  | 0, _, _, _ => []
  | m + 1, k, c, e =>
    (c, e) :: expCoef L eL DR m (k + 1) (gdiv (grot (gsmul L c)) (DR * (k + 1)))
      ((L.natAbs * e + n1 c * eL + e * eL) / (DR * (k + 1)) + 3)
noncomputable def expTrue (x : ℂ) : ℕ → ℕ → ℂ → List ℂ
  | 0, _, _ => []
  | m + 1, k, W => W :: expTrue x m (k + 1) (W * x / ((k + 1 : ℕ) : ℂ))
theorem length_expTrue (x : ℂ) (m k : ℕ) (W : ℂ) : (expTrue x m k W).length = m := by
  induction m generalizing k W with
  | zero => rfl
  | succ m ih => simp [expTrue, ih]
theorem pev_expTrue (x : ℂ) (m k : ℕ) (W v : ℂ) :
    pev (expTrue x m k W) v = W * Hs k m (x * v) := by
  induction m generalizing k W with
  | zero => simp [expTrue, pev, Hs]
  | succ m ih =>
    rw [expTrue, pev, ih, Hs_succ]
    have hk : (((k + 1 : ℕ)) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    field_simp
theorem expTrue_succ (x : ℂ) (m k : ℕ) (W : ℂ) :
    expTrue x (m + 1) k W =
      expTrue x m k W ++ [W * x ^ m * (k.factorial : ℂ) / ((k + m).factorial : ℂ)] := by
  induction m generalizing k W with
  | zero =>
    have hk : ((k.factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    simp [expTrue, hk]
  | succ m ih =>
    have h1 : expTrue x (m + 1 + 1) k W =
        W :: expTrue x (m + 1) (k + 1) (W * x / ((k + 1 : ℕ) : ℂ)) := rfl
    have h2 : expTrue x (m + 1) k W = W :: expTrue x m (k + 1) (W * x / ((k + 1 : ℕ) : ℂ)) := rfl
    rw [h1, ih, h2, List.cons_append]
    congr 2
    have hk1 : (((k + 1 : ℕ)) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    have hf : (((k + 1 + m).factorial : ℕ) : ℂ) ≠ 0 := by
      exact_mod_cast Nat.factorial_ne_zero _
    have e1 : (((k + 1).factorial : ℕ) : ℂ) = ((k + 1 : ℕ) : ℂ) * (k.factorial : ℂ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have e2 : k + (m + 1) = k + 1 + m := by omega
    rw [e2, e1, pow_succ]
    field_simp
theorem expCoef_sound {D R : ℕ} (hD : 0 < D) (hR : 0 < R) {L : ℤ} {eL : ℕ} {ell : ℝ}
    (hL : |(D : ℝ) * ell - L| ≤ (eL : ℝ)) (m : ℕ) :
    ∀ (k : ℕ) (c : GI) (e : ℕ) (W : ℂ), Ap c e W →
      List.Forall₂ (fun (b : GI × ℕ) (z : ℂ) => Ap b.1 b.2 z)
        (expCoef L eL (D * R) m k c e) (expTrue (-I * ((ell : ℂ) / (R : ℂ))) m k W) := by
  induction m with
  | zero => intro k c e W _; exact List.Forall₂.nil
  | succ m ih =>
    intro k c e W h
    refine List.Forall₂.cons h (ih (k + 1) _ _ _ ?_)
    have hpos : 0 < D * R * (k + 1) := Nat.mul_pos (Nat.mul_pos hD hR) (Nat.succ_pos k)
    have h1 := ((h.smul hL).rot).div hpos
    have hDc : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
    have hRc : (R : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hR.ne'
    have hk : (((k + 1 : ℕ)) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    have e1 : W * (-I * ((ell : ℂ) / (R : ℂ))) / ((k + 1 : ℕ) : ℂ) =
        -I * ((((D : ℝ) * ell : ℝ) : ℂ) * W) / ((D * R * (k + 1) : ℕ) : ℂ) := by
      push_cast; field_simp
    rw [e1]
    exact h1
theorem pev_sub_le {bs : List (GI × ℕ)} {zs : List ℂ}
    (h : List.Forall₂ (fun (b : GI × ℕ) (z : ℂ) => Ap b.1 b.2 z) bs zs) {v : ℂ} (hv : ‖v‖ ≤ 1) :
    ‖pev zs v - gpev (bs.map Prod.fst) v‖ ≤ (((bs.map Prod.snd).sum : ℕ) : ℝ) := by
  induction h with
  | nil => simp [pev]
  | @cons b z bs zs hb _ ih =>
    have e : pev (z :: zs) v - gpev ((b :: bs).map Prod.fst) v =
        (z - gz b.1) + v * (pev zs v - gpev (bs.map Prod.fst) v) := by
      rw [List.map_cons, gpev_cons, pev]; ring
    rw [e, List.map_cons, List.sum_cons, Nat.cast_add]
    calc _ ≤ ‖z - gz b.1‖ + ‖v * (pev zs v - gpev (bs.map Prod.fst) v)‖ := norm_add_le _ _
      _ ≤ (b.2 : ℝ) + 1 * (((bs.map Prod.snd).sum : ℕ) : ℝ) := by
          rw [norm_mul]
          exact add_le_add hb (mul_le_mul hv ih (norm_nonneg _) zero_le_one)
      _ = _ := by ring
def termTM (L : ℤ) (eL DR d : ℕ) (c : GI) (e : ℕ) : List GI × ℕ :=
  let l := expCoef L eL DR (d + 2) 0 c e
  (((l.take (d + 1)).map Prod.fst),
    ((l.take (d + 1)).map Prod.snd).sum + 2 * ((l.drop (d + 1)).map (fun b => n1 b.1 + b.2)).sum)
theorem termTM_sound {D R : ℕ} (hD : 0 < D) (hR : 0 < R) {L : ℤ} {eL : ℕ} {ell : ℝ}
    (hL : |(D : ℝ) * ell - L| ≤ (eL : ℝ)) (d : ℕ) (hcond : 2 * (L.natAbs + eL) ≤ D * R * (d + 2))
    {c : GI} {e : ℕ} {W : ℂ} (h : Ap c e W) :
    TM (termTM L eL (D * R) d c e).1 (termTM L eL (D * R) d c e).2
      (fun v => W * cexp (-I * ((ell : ℂ) / (R : ℂ)) * v)) := by
  intro v hv
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hRr : (0 : ℝ) < R := by exact_mod_cast hR
  obtain ⟨x, hx⟩ : ∃ x : ℂ, x = -I * ((ell : ℂ) / (R : ℂ)) := ⟨_, rfl⟩
  have hF := expCoef_sound hD hR hL (d + 2) 0 c e W h
  rw [← hx] at hF ⊢
  obtain ⟨l, hl⟩ : ∃ l, l = expCoef L eL (D * R) (d + 2) 0 c e := ⟨_, rfl⟩
  rw [← hl] at hF
  have hsplit := expTrue_succ x (d + 1) 0 W
  have hlenT : (expTrue x (d + 1) 0 W).length = d + 1 := length_expTrue _ _ _ _
  have htake : (expTrue x (d + 2) 0 W).take (d + 1) = expTrue x (d + 1) 0 W := by
    rw [hsplit, List.take_left' hlenT]
  have hdrop : (expTrue x (d + 2) 0 W).drop (d + 1) =
      [W * x ^ (d + 1) * ((0 : ℕ).factorial : ℂ) / ((0 + (d + 1)).factorial : ℂ)] := by
    rw [hsplit, List.drop_left' hlenT]
  have hF1 := List.forall₂_take (d + 1) hF
  have hF2 := List.forall₂_drop (d + 1) hF
  rw [htake] at hF1
  rw [hdrop] at hF2
  have k1 := pev_sub_le hF1 hv
  obtain ⟨b, hb⟩ : ∃ b, l.drop (d + 1) = [b] := by
    cases hdl : l.drop (d + 1) with
    | nil => rw [hdl] at hF2; cases hF2
    | cons b t =>
      rw [hdl] at hF2
      cases hF2 with
      | cons _ ht => cases ht; exact ⟨b, rfl⟩
  rw [hb] at hF2
  have hlast : Ap b.1 b.2 (W * x ^ (d + 1) * ((0 : ℕ).factorial : ℂ) /
      ((0 + (d + 1)).factorial : ℂ)) := by
    cases hF2 with
    | cons h' _ => exact h'
  have k2 := hlast.norm_le
  rw [Nat.factorial_zero, Nat.cast_one, mul_one, zero_add] at k2
  have hxn : ‖x‖ = |ell| / R := by
    rw [hx, norm_mul, norm_neg, Complex.norm_I, one_mul, norm_div, Complex.norm_real,
      Complex.norm_natCast, Real.norm_eq_abs]
  have hell : |ell| / R ≤ ((d + 2 : ℕ) : ℝ) / 2 := by
    have h3 : (D : ℝ) * |ell| ≤ (L.natAbs : ℝ) + eL := by
      have h4 : |(D : ℝ) * ell| ≤ |(L : ℝ)| + eL := by
        have := abs_sub_abs_le_abs_sub ((D : ℝ) * ell) (L : ℝ)
        linarith
      rw [abs_mul, abs_of_pos hDr] at h4
      rwa [Nat.cast_natAbs, Int.cast_abs]
    have h5 : ((2 * (L.natAbs + eL) : ℕ) : ℝ) ≤ ((D * R * (d + 2) : ℕ) : ℝ) := by
      exact_mod_cast hcond
    push_cast at h5 ⊢
    rw [div_le_div_iff₀ hRr (by norm_num : (0 : ℝ) < 2)]
    have h6 : (D : ℝ) * (|ell| * 2) ≤ D * ((d + 2) * R) := by nlinarith
    exact le_of_mul_le_mul_left h6 hDr
  have hxv : ‖x * v‖ / ((d + 1).succ : ℝ) ≤ 1 / 2 := by
    rw [norm_mul, hxn]
    have h7 : |ell| / R * ‖v‖ ≤ |ell| / R := mul_le_of_le_one_right (by positivity) hv
    have h8 : (0 : ℝ) < ((d + 1).succ : ℝ) := by positivity
    rw [div_le_iff₀ h8]
    have h9 : (((d + 1).succ : ℕ) : ℝ) = ((d + 2 : ℕ) : ℝ) := rfl
    rw [h9]; linarith
  have k3 := Complex.exp_bound' hxv
  have k4 : ‖W * cexp (x * v) - pev (expTrue x (d + 1) 0 W) v‖ ≤
      2 * ((n1 b.1 + b.2 : ℕ) : ℝ) := by
    rw [pev_expTrue, Hs_zero, ← mul_sub, norm_mul]
    have h10 : ‖x * v‖ ^ (d + 1) ≤ ‖x‖ ^ (d + 1) := by
      rw [norm_mul]
      exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_right (norm_nonneg _) hv) _
    have h11 : ‖W‖ * (‖x‖ ^ (d + 1) / ((d + 1).factorial : ℝ)) ≤ ((n1 b.1 + b.2 : ℕ) : ℝ) := by
      have : ‖W * x ^ (d + 1) / (((d + 1).factorial : ℕ) : ℂ)‖ =
          ‖W‖ * (‖x‖ ^ (d + 1) / ((d + 1).factorial : ℝ)) := by
        rw [norm_div, norm_mul, norm_pow, Complex.norm_natCast]; ring
      rw [← this]; exact k2
    have hfpos : (0 : ℝ) < ((d + 1).factorial : ℝ) := by positivity
    calc ‖W‖ * ‖cexp (x * v) - ∑ m ∈ Finset.range (d + 1), (x * v) ^ m / (m.factorial : ℂ)‖
        ≤ ‖W‖ * (‖x * v‖ ^ (d + 1) / ((d + 1).factorial : ℝ) * 2) :=
          mul_le_mul_of_nonneg_left k3 (norm_nonneg _)
      _ ≤ ‖W‖ * (‖x‖ ^ (d + 1) / ((d + 1).factorial : ℝ) * 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h10 hfpos.le) (by norm_num)
      _ = 2 * (‖W‖ * (‖x‖ ^ (d + 1) / ((d + 1).factorial : ℝ))) := by ring
      _ ≤ _ := by linarith
  have hgoal : termTM L eL (D * R) d c e = (((l.take (d + 1)).map Prod.fst),
      ((l.take (d + 1)).map Prod.snd).sum +
        2 * ((l.drop (d + 1)).map (fun b => n1 b.1 + b.2)).sum) := by
    rw [hl]; rfl
  rw [hgoal, hb]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have e3 : W * cexp (x * v) - gpev ((l.take (d + 1)).map Prod.fst) v =
      (W * cexp (x * v) - pev (expTrue x (d + 1) 0 W) v) +
        (pev (expTrue x (d + 1) 0 W) v - gpev ((l.take (d + 1)).map Prod.fst) v) := by ring
  rw [e3]
  refine (norm_add_le _ _).trans ?_
  push_cast at k1 k4 ⊢
  linarith
noncomputable def pev3 : List ℂ → ℂ → ℂ × ℂ × ℂ
  | [], _ => (0, 0, 0)
  | c :: cs, v =>
    (c + v * (pev3 cs v).1, (pev3 cs v).1 + v * (pev3 cs v).2.1,
      2 * (pev3 cs v).2.1 + v * (pev3 cs v).2.2)
theorem pev3_fst (zs : List ℂ) (v : ℂ) : (pev3 zs v).1 = pev zs v := by
  induction zs with
  | nil => rfl
  | cons z zs ih => simp [pev3, pev, ih]
theorem hasDerivAt_pev (zs : List ℂ) (v : ℂ) : HasDerivAt (pev zs) (pev3 zs v).2.1 v := by
  induction zs with
  | nil => simpa [pev, pev3] using hasDerivAt_const v (0 : ℂ)
  | cons z zs ih =>
    have h : HasDerivAt (fun y => z + y * pev zs y) (1 * pev zs v + v * (pev3 zs v).2.1) v :=
      ((hasDerivAt_id' v).mul ih).const_add z
    have e : (fun y => z + y * pev zs y) = pev (z :: zs) := by
      funext y; simp [pev]
    rw [e] at h
    convert h using 1
    simp only [pev3, pev3_fst]; ring
theorem hasDerivAt_pev3 (zs : List ℂ) (v : ℂ) :
    HasDerivAt (fun y => (pev3 zs y).2.1) (pev3 zs v).2.2 v := by
  induction zs with
  | nil => simpa [pev3] using hasDerivAt_const v (0 : ℂ)
  | cons z zs ih =>
    have h1 : HasDerivAt (fun y => (pev3 zs y).1) (pev3 zs v).2.1 v := by
      have := hasDerivAt_pev zs v
      have e : (fun y => (pev3 zs y).1) = pev zs := by funext y; exact pev3_fst zs y
      rw [e]; exact this
    have h : HasDerivAt (fun y => (pev3 zs y).1 + y * (pev3 zs y).2.1)
        ((pev3 zs v).2.1 + (1 * (pev3 zs v).2.1 + v * (pev3 zs v).2.2)) v :=
      h1.add ((hasDerivAt_id' v).mul ih)
    have e : (fun y => (pev3 zs y).1 + y * (pev3 zs y).2.1) =
        fun y => (pev3 (z :: zs) y).2.1 := by
      funext y; simp [pev3]
    rw [e] at h
    convert h using 1
    simp only [pev3]; ring
def maj3 (a b : ℕ) : List GI → ℕ × ℕ × ℕ
  | [] => (0, 0, 0)
  | c :: cs =>
    (n1 c + (a * (maj3 a b cs).1) / b + 1, (maj3 a b cs).1 + (a * (maj3 a b cs).2.1) / b + 1,
      2 * (maj3 a b cs).2.1 + (a * (maj3 a b cs).2.2) / b + 1)
theorem maj3_sound {a b : ℕ} (hb : 0 < b) (cs : List GI) {v : ℂ} (hv : ‖v‖ ≤ (a : ℝ) / b) :
    ‖(pev3 (cs.map gz) v).1‖ ≤ ((maj3 a b cs).1 : ℝ) ∧
      ‖(pev3 (cs.map gz) v).2.1‖ ≤ ((maj3 a b cs).2.1 : ℝ) ∧
        ‖(pev3 (cs.map gz) v).2.2‖ ≤ ((maj3 a b cs).2.2 : ℝ) := by
  have hbr : (0 : ℝ) < b := by exact_mod_cast hb
  have key : ∀ (z : ℂ) (m : ℕ), ‖z‖ ≤ (m : ℝ) → ‖v * z‖ ≤ ((a * m / b : ℕ) : ℝ) + 1 := by
    intro z m hz
    have h1 := real_div_le_nat_div_succ (a * m) hb
    have h2 : ‖v * z‖ ≤ (a : ℝ) / b * m := by
      rw [norm_mul]; exact mul_le_mul hv hz (norm_nonneg _) (by positivity)
    have h3 : (a : ℝ) / b * m = ((a * m : ℕ) : ℝ) / b := by push_cast; ring
    linarith
  induction cs with
  | nil => simp [pev3, maj3]
  | cons c cs ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    have q1 := key _ _ i1
    have q2 := key _ _ i2
    have q3 := key _ _ i3
    refine ⟨?_, ?_, ?_⟩
    · simp only [List.map_cons, pev3, maj3]
      refine (norm_add_le _ _).trans ?_
      push_cast
      linarith [norm_gz_le c]
    · simp only [List.map_cons, pev3, maj3]
      refine (norm_add_le _ _).trans ?_
      push_cast
      linarith
    · simp only [List.map_cons, pev3, maj3]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul]
      have : ‖(2 : ℂ)‖ = 2 := by norm_num
      rw [this]
      push_cast
      linarith
def nlow (c : GI) : ℕ := max c.1.natAbs c.2.natAbs
theorem nlow_le (c : GI) : (nlow c : ℝ) ≤ ‖gz c‖ := by
  have h1 : (gz c).re = c.1 := by simp [gz]
  have h2 : (gz c).im = c.2 := by simp [gz]
  have k1 := Complex.abs_re_le_norm (gz c)
  have k2 := Complex.abs_im_le_norm (gz c)
  rw [h1] at k1
  rw [h2] at k2
  unfold nlow
  rw [Nat.cast_max, Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs]
  exact max_le k1 k2
def bev2 (Mn : ℤ) (Md : ℕ) : List GI → (GI × ℕ) × (GI × ℕ)
  | [] => (((0, 0), 0), ((0, 0), 0))
  | c :: cs =>
    ((gadd c (gdiv (gsmul Mn (bev2 Mn Md cs).1.1) Md), (Mn.natAbs * (bev2 Mn Md cs).1.2) / Md + 3),
      (gadd (bev2 Mn Md cs).1.1 (gdiv (gsmul Mn (bev2 Mn Md cs).2.1) Md),
        (bev2 Mn Md cs).1.2 + ((Mn.natAbs * (bev2 Mn Md cs).2.2) / Md + 3)))
theorem bev2_sound (Mn : ℤ) {Md : ℕ} (hMd : 0 < Md) (cs : List GI) :
    Ap (bev2 Mn Md cs).1.1 (bev2 Mn Md cs).1.2
        (pev3 (cs.map gz) ((Mn : ℂ) / (Md : ℂ))).1 ∧
      Ap (bev2 Mn Md cs).2.1 (bev2 Mn Md cs).2.2
        (pev3 (cs.map gz) ((Mn : ℂ) / (Md : ℂ))).2.1 := by
  induction cs with
  | nil => simp [bev2, pev3, Ap, gz]
  | cons c cs ih =>
    obtain ⟨i1, i2⟩ := ih
    have hc : Ap c 0 (gz c) := by simp [Ap]
    have q1 := (i1.smulZ Mn).div hMd
    have q2 := (i2.smulZ Mn).div hMd
    have e1 : ∀ z : ℂ, (Mn : ℂ) * z / (Md : ℂ) = (Mn : ℂ) / (Md : ℂ) * z := fun z => by ring
    rw [e1] at q1 q2
    refine ⟨?_, ?_⟩
    · have := hc.add q1
      simpa only [List.map_cons, pev3, bev2, zero_add] using this
    · have := i1.add q2
      simpa only [List.map_cons, pev3, bev2] using this
end Sun212496

namespace Sun212496
open Complex
noncomputable def sv (s0 : ℂ) (R : ℕ) (v : ℂ) : ℂ := s0 + I * v / (R : ℂ)
theorem natCast_cpow_neg {n : ℕ} (hn : 1 ≤ n) (s : ℂ) :
    (n : ℂ) ^ (-s) = cexp (-(s * (Real.log n : ℂ))) := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Complex.cpow_def_of_ne_zero hn0, Complex.natCast_log]
  congr 1; ring
theorem cpow_sv {n : ℕ} (hn : 1 ≤ n) (s0 : ℂ) (R : ℕ) (v : ℂ) :
    (n : ℂ) ^ (-(sv s0 R v)) =
      (n : ℂ) ^ (-s0) * cexp (-I * ((Real.log n : ℂ) / (R : ℂ)) * v) := by
  rw [natCast_cpow_neg hn, natCast_cpow_neg hn, ← Complex.exp_add, sv]
  congr 1; ring
structure PE where
  p : ℕ
  c : GI
  e : ℕ
  L : ℤ
  eL : ℕ
def PEvalid (D : ℕ) (s0 : ℂ) (q : PE) : Prop :=
  1 ≤ q.p ∧ Ap q.c q.e ((D : ℂ) * (q.p : ℂ) ^ (-s0)) ∧
    |(D : ℝ) * Real.log q.p - q.L| ≤ (q.eL : ℝ)
def LogValid (D : ℕ) (x : ℕ × ℤ × ℕ) : Prop :=
  1 ≤ x.1 ∧ |(D : ℝ) * Real.log x.1 - x.2.1| ≤ (x.2.2 : ℝ)
def mkTable (D K ms : ℕ) (sc : GI) (es : ℕ) : List (ℕ × ℤ × ℕ) → List PE
  | [] => []
  | x :: xs =>
    match bexp D K ms (bmul D (gneg sc, es) ((x.2.1, 0), x.2.2)) with
    | some y => ⟨x.1, y.1, y.2, x.2.1, x.2.2⟩ :: mkTable D K ms sc es xs
    | none => mkTable D K ms sc es xs
theorem mkTable_sound {D K ms : ℕ} (hD : 0 < D) (hK : 0 < K) {sc : GI} {es : ℕ} {s0 : ℂ}
    (hs : Ap sc es ((D : ℂ) * s0)) (logs : List (ℕ × ℤ × ℕ)) (hl : ∀ x ∈ logs, LogValid D x) :
    ∀ q ∈ mkTable D K ms sc es logs, PEvalid D s0 q := by
  induction logs with
  | nil => intro q hq; simp [mkTable] at hq
  | cons x xs ih =>
    intro q hq
    have hx := hl x (List.mem_cons_self)
    have ih' := ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))
    unfold mkTable at hq
    cases hb : bexp D K ms (bmul D (gneg sc, es) ((x.2.1, 0), x.2.2)) with
    | none => rw [hb] at hq; exact ih' q hq
    | some y =>
      rw [hb] at hq
      rcases List.mem_cons.mp hq with rfl | hq'
      · refine ⟨hx.1, ?_, hx.2⟩
        have r1 : Rp D (gneg sc, es) (-s0) := by
          unfold Rp; rw [mul_neg]; exact hs.neg
        have r2 : Rp D ((x.2.1, 0), x.2.2) ((Real.log x.1 : ℝ) : ℂ) := by
          unfold Rp Ap
          have e : (D : ℂ) * ((Real.log x.1 : ℝ) : ℂ) - gz (x.2.1, 0) =
              (((D : ℝ) * Real.log x.1 - x.2.1 : ℝ) : ℂ) := by
            simp only [gz]; push_cast; ring
          rw [e, Complex.norm_real, Real.norm_eq_abs]
          exact hx.2
        have r3 := bexp_sound hD hK (r1.mul hD r2) hb
        unfold Rp at r3
        rw [natCast_cpow_neg hx.1]
        have e2 : -s0 * ((Real.log x.1 : ℝ) : ℂ) = -(s0 * ((Real.log x.1 : ℝ) : ℂ)) := by ring
        rw [e2] at r3
        exact r3
      · exact ih' q hq'
def visit (D R d : ℕ) (n : ℕ) (c : GI) (e : ℕ) (L : ℤ) (eL : ℕ) (acc : List GI × ℕ × ℕ) :
    List GI × ℕ × ℕ :=
  if 2 * (L.natAbs + eL) ≤ D * R * (d + 2) ∧ acc.2.2.testBit n = false then
    (padd acc.1 (termTM L eL (D * R) d c e).1, acc.2.1 + (termTM L eL (D * R) d c e).2,
      acc.2.2 ||| 2 ^ n)
  else acc
def SumInv (D R N : ℕ) (s0 : ℂ) (acc : List GI × ℕ × ℕ) (vis : List ℕ) : Prop :=
  vis.Nodup ∧ (∀ m ∈ vis, 1 ≤ m ∧ m < N) ∧
    (∀ m, acc.2.2.testBit m = true ↔ (m = 0 ∨ m ∈ vis)) ∧
      TM acc.1 acc.2.1
        (fun v => (vis.map (fun m : ℕ => (D : ℂ) * (m : ℂ) ^ (-(sv s0 R v)))).sum)
theorem visit_sound {D R d N : ℕ} (hD : 0 < D) (hR : 0 < R) {s0 : ℂ} {n : ℕ} (hn : 1 ≤ n)
    (hnN : n < N) {c : GI} {e : ℕ} (hc : Ap c e ((D : ℂ) * (n : ℂ) ^ (-s0))) {L : ℤ} {eL : ℕ}
    (hL : |(D : ℝ) * Real.log n - L| ≤ (eL : ℝ)) {acc : List GI × ℕ × ℕ} {vis : List ℕ}
    (hinv : SumInv D R N s0 acc vis) :
    ∃ vis', SumInv D R N s0 (visit D R d n c e L eL acc) vis' := by
  unfold visit
  split_ifs with hcond
  · obtain ⟨h1, h2, h3, h4⟩ := hinv
    have hnot : n ∉ vis := by
      intro hmem
      have := (h3 n).mpr (Or.inr hmem)
      rw [hcond.2] at this
      exact absurd this (by simp)
    refine ⟨n :: vis, List.nodup_cons.mpr ⟨hnot, h1⟩, ?_, ?_, ?_⟩
    · intro m hm
      rcases List.mem_cons.mp hm with rfl | hm'
      · exact ⟨hn, hnN⟩
      · exact h2 m hm'
    · intro m
      simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq,
        List.mem_cons]
      rw [h3 m]
      constructor
      · rintro (h | h)
        · rcases h with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
        · exact Or.inr (Or.inl h.symm)
      · rintro (h | h | h)
        · exact Or.inl (Or.inl h)
        · exact Or.inr h.symm
        · exact Or.inl (Or.inr h)
    · have ht := termTM_sound hD hR hL d hcond.1 hc
      have hsum := TM.add h4 ht
      refine hsum.congr ?_
      intro v _
      simp only [List.map_cons, List.sum_cons]
      rw [cpow_sv hn]
      ring
  · exact ⟨vis, hinv⟩
def dfs (D R d N : ℕ) :
    ℕ → List PE → ℕ → GI → ℕ → ℤ → ℕ → (List GI × ℕ × ℕ) → (List GI × ℕ × ℕ)
  | 0, _, _, _, _, _, _, acc => acc
  | _ + 1, [], _, _, _, _, _, acc => acc
  | f + 1, q :: ps, n, c, e, L, eL, acc =>
    if n * q.p < N then
      dfs D R d N f ps n c e L eL
        (dfs D R d N f (q :: ps) (n * q.p) (gdiv (gmul c q.c) D)
          ((n1 c * q.e + n1 q.c * e + e * q.e) / D + 3) (L + q.L) (eL + q.eL)
          (visit D R d (n * q.p) (gdiv (gmul c q.c) D)
            ((n1 c * q.e + n1 q.c * e + e * q.e) / D + 3) (L + q.L) (eL + q.eL) acc))
    else acc
theorem dfs_sound {D R d N : ℕ} (hD : 0 < D) (hR : 0 < R) {s0 : ℂ} (f : ℕ) :
    ∀ (ps : List PE) (n : ℕ) (c : GI) (e : ℕ) (L : ℤ) (eL : ℕ) (acc : List GI × ℕ × ℕ)
      (vis : List ℕ), 1 ≤ n → Ap c e ((D : ℂ) * (n : ℂ) ^ (-s0)) →
      |(D : ℝ) * Real.log n - L| ≤ (eL : ℝ) → (∀ q ∈ ps, PEvalid D s0 q) →
      SumInv D R N s0 acc vis → ∃ vis', SumInv D R N s0 (dfs D R d N f ps n c e L eL acc) vis' := by
  induction f with
  | zero => intro ps n c e L eL acc vis _ _ _ _ hinv; exact ⟨vis, by simpa [dfs] using hinv⟩
  | succ f ih =>
    intro ps n c e L eL acc vis hn hc hL hps hinv
    cases ps with
    | nil => exact ⟨vis, by simpa [dfs] using hinv⟩
    | cons q ps =>
      unfold dfs
      split_ifs with hlt
      · obtain ⟨hq1, hq2, hq3⟩ := hps q List.mem_cons_self
        have hDc : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
        have hn' : 1 ≤ n * q.p := Nat.mul_pos hn hq1
        have hc' : Ap (gdiv (gmul c q.c) D) ((n1 c * q.e + n1 q.c * e + e * q.e) / D + 3)
            ((D : ℂ) * ((n * q.p : ℕ) : ℂ) ^ (-s0)) := by
          have h1 := (hc.mul hq2).div hD
          have e1 : ((n * q.p : ℕ) : ℂ) ^ (-s0) = (n : ℂ) ^ (-s0) * (q.p : ℂ) ^ (-s0) := by
            rw [natCast_cpow_neg hn', natCast_cpow_neg hn, natCast_cpow_neg hq1,
              ← Complex.exp_add]
            congr 1
            have : Real.log ((n * q.p : ℕ) : ℝ) = Real.log n + Real.log q.p := by
              rw [Nat.cast_mul]
              exact Real.log_mul (Nat.cast_ne_zero.mpr (by omega))
                (Nat.cast_ne_zero.mpr (by omega))
            rw [this]; push_cast; ring
          have e2 : (D : ℂ) * ((n * q.p : ℕ) : ℂ) ^ (-s0) =
              (D : ℂ) * (n : ℂ) ^ (-s0) * ((D : ℂ) * (q.p : ℂ) ^ (-s0)) / (D : ℂ) := by
            rw [e1]; field_simp
          rw [e2]; exact h1
        have hL' : |(D : ℝ) * Real.log ((n * q.p : ℕ) : ℝ) - ((L + q.L : ℤ) : ℝ)| ≤
            ((eL + q.eL : ℕ) : ℝ) := by
          have : Real.log ((n * q.p : ℕ) : ℝ) = Real.log n + Real.log q.p := by
            rw [Nat.cast_mul]
            exact Real.log_mul (Nat.cast_ne_zero.mpr (by omega))
              (Nat.cast_ne_zero.mpr (by omega))
          rw [this]
          have e3 : (D : ℝ) * (Real.log n + Real.log q.p) - ((L + q.L : ℤ) : ℝ) =
              ((D : ℝ) * Real.log n - L) + ((D : ℝ) * Real.log q.p - q.L) := by
            push_cast; ring
          rw [e3]
          push_cast
          exact (abs_add_le _ _).trans (add_le_add hL hq3)
        obtain ⟨vis1, hv1⟩ := visit_sound (d := d) hD hR hn' hlt hc' hL' hinv
        obtain ⟨vis2, hv2⟩ := ih (q :: ps) _ _ _ _ _ _ vis1 hn' hc' hL' hps hv1
        exact ih ps n c e L eL _ vis2 hn hc hL
          (fun y hy => hps y (List.mem_cons_of_mem _ hy)) hv2
      · exact ⟨vis, hinv⟩
def mainSum (D R d N fuel : ℕ) (ps : List PE) : List GI × ℕ × ℕ :=
  dfs D R d N fuel ps 1 ((D : ℤ), 0) 0 0 0 (visit D R d 1 ((D : ℤ), 0) 0 0 0 ([], 0, 1))
theorem mainSum_sound {D R d N fuel : ℕ} (hD : 0 < D) (hR : 0 < R) (hN : 1 < N) {s0 : ℂ}
    {ps : List PE} (hps : ∀ q ∈ ps, PEvalid D s0 q)
    (hmask : (mainSum D R d N fuel ps).2.2 = 2 ^ N - 1) :
    TM (mainSum D R d N fuel ps).1 (mainSum D R d N fuel ps).2.1
      (fun v => ∑ n ∈ Finset.Ico 1 N, (D : ℂ) * (n : ℂ) ^ (-(sv s0 R v))) := by
  have h0 : SumInv D R N s0 ([], 0, 1) [] := by
    refine ⟨List.nodup_nil, by simp, ?_, ?_⟩
    · intro m
      simp [Nat.testBit_one_eq_true_iff_self_eq_zero]
    · intro v _; simp
  have hc1 : Ap ((D : ℤ), 0) 0 ((D : ℂ) * ((1 : ℕ) : ℂ) ^ (-s0)) := by
    simp [Ap, gz]
  have hL1 : |(D : ℝ) * Real.log ((1 : ℕ) : ℝ) - ((0 : ℤ) : ℝ)| ≤ ((0 : ℕ) : ℝ) := by simp
  obtain ⟨vis1, hv1⟩ := visit_sound (d := d) hD hR (le_refl 1) hN hc1 hL1 h0
  obtain ⟨vis, hv⟩ := dfs_sound (d := d) (N := N) hD hR fuel ps 1 _ _ _ _ _ vis1 (le_refl 1)
    hc1 hL1 hps hv1
  obtain ⟨g1, g2, g3, g4⟩ := hv
  have hmem : ∀ m, m ∈ vis ↔ m ∈ Finset.Ico 1 N := by
    intro m
    rw [Finset.mem_Ico]
    constructor
    · exact g2 m
    · rintro ⟨hm1, hm2⟩
      have := (g3 m)
      change (mainSum D R d N fuel ps).2.2.testBit m = true ↔ _ at this
      rw [hmask, Nat.testBit_two_pow_sub_one] at this
      rcases this.mp (by simpa using hm2) with h | h
      · omega
      · exact h
  have hfin : vis.toFinset = Finset.Ico 1 N := by
    ext m; rw [List.mem_toFinset]; exact hmem m
  refine TM.congr g4 ?_
  intro v _
  rw [← hfin, List.sum_toFinset _ g1]
theorem abs_div_sub_natDiv_le (a : ℕ) {b : ℕ} (hb : 0 < b) :
    |(a : ℝ) / b - ((a / b : ℕ) : ℝ)| ≤ 1 := by
  have h1 := real_div_le_nat_div_succ a hb
  have h2 : ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / b := Nat.cast_div_le
  rw [abs_le]; constructor <;> linarith
theorem TM.smulN {a : List GI} {E : ℕ} {F : ℂ → ℂ} (h : TM a E F) (n : ℕ) :
    TM (a.map (gsmul (n : ℤ))) (n * E) (fun v => (n : ℂ) * F v) := by
  intro v hv
  rw [gpev_map_gsmul, Int.cast_natCast, ← mul_sub, norm_mul, Complex.norm_natCast]
  push_cast
  exact mul_le_mul_of_nonneg_left (h v hv) (Nat.cast_nonneg _)
def xlin (D R N : ℕ) (sc : GI) (j : ℕ) : List GI :=
  [gdiv (sc.1 + ((j * D : ℕ) : ℤ), sc.2) N, (0, ((D / (R * N) : ℕ) : ℤ))]
theorem xlin_sound {D R N : ℕ} (hR : 0 < R) (hN : 0 < N) {sc : GI} {es : ℕ} {s0 : ℂ}
    (hs : Ap sc es ((D : ℂ) * s0)) (j : ℕ) :
    TM (xlin D R N sc j) (es / N + 4) (fun v => (D : ℂ) * ((sv s0 R v + j) / (N : ℂ))) := by
  intro v hv
  have hRc : (R : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hR.ne'
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have h1 : Ap (sc.1 + ((j * D : ℕ) : ℤ), sc.2) es ((D : ℂ) * s0 + ((j * D : ℕ) : ℂ)) := by
    unfold Ap at *
    have e : (D : ℂ) * s0 + ((j * D : ℕ) : ℂ) - gz (sc.1 + ((j * D : ℕ) : ℤ), sc.2) =
        (D : ℂ) * s0 - gz sc := by
      simp only [gz]; push_cast; ring
    rw [e]; exact hs
  have h2 := h1.div hN
  unfold Ap at h2
  have hk := abs_div_sub_natDiv_le D (Nat.mul_pos hR hN)
  have hx : xlin D R N sc j =
      [gdiv (sc.1 + ((j * D : ℕ) : ℤ), sc.2) N, (0, ((D / (R * N) : ℕ) : ℤ))] := rfl
  rw [hx]
  generalize D / (R * N) = k at hk ⊢
  generalize gdiv (sc.1 + ((j * D : ℕ) : ℤ), sc.2) N = g0 at h2 ⊢
  have h3 : ‖(D : ℂ) * I / ((R : ℂ) * (N : ℂ)) - gz (0, (k : ℤ))‖ ≤ 1 := by
    have e : (D : ℂ) * I / ((R : ℂ) * (N : ℂ)) - gz (0, (k : ℤ)) =
        (((D : ℝ) / ((R * N : ℕ) : ℝ) - (k : ℝ) : ℝ) : ℂ) * I := by
      simp only [gz]; push_cast; ring
    rw [e, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact hk
  have e : (D : ℂ) * ((sv s0 R v + j) / (N : ℂ)) - gpev [g0, (0, (k : ℤ))] v =
      (((D : ℂ) * s0 + ((j * D : ℕ) : ℂ)) / (N : ℂ) - gz g0) +
        v * ((D : ℂ) * I / ((R : ℂ) * (N : ℂ)) - gz (0, (k : ℤ))) := by
    simp only [gpev_cons, gpev_nil, sv]
    push_cast
    field_simp
    ring
  rw [e]
  calc _ ≤ ‖((D : ℂ) * s0 + ((j * D : ℕ) : ℂ)) / (N : ℂ) - gz g0‖ +
        ‖v * ((D : ℂ) * I / ((R : ℂ) * (N : ℂ)) - gz (0, (k : ℤ)))‖ :=
        norm_add_le _ _
    _ ≤ ((es / N + 3 : ℕ) : ℝ) + 1 * 1 := by
        rw [norm_mul]
        exact add_le_add h2 (mul_le_mul hv h3 (norm_nonneg _) zero_le_one)
    _ = _ := by push_cast; ring
theorem slin_sound {D R : ℕ} (hR : 0 < R) {sc : GI} {es : ℕ} {s0 : ℂ}
    (hs : Ap sc es ((D : ℂ) * s0)) :
    TM [(sc.1 - (D : ℤ), sc.2), (0, ((D / R : ℕ) : ℤ))] (es + 1)
      (fun v => (D : ℂ) * (sv s0 R v - 1)) := by
  intro v hv
  have hRc : (R : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hR.ne'
  unfold Ap at hs
  have hk := abs_div_sub_natDiv_le D hR
  generalize D / R = k at hk ⊢
  have h3 : ‖(D : ℂ) * I / (R : ℂ) - gz (0, (k : ℤ))‖ ≤ 1 := by
    have e : (D : ℂ) * I / (R : ℂ) - gz (0, (k : ℤ)) =
        (((D : ℝ) / (R : ℝ) - (k : ℝ) : ℝ) : ℂ) * I := by
      simp only [gz]; push_cast; ring
    rw [e, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact hk
  have e : (D : ℂ) * (sv s0 R v - 1) -
        gpev [(sc.1 - (D : ℤ), sc.2), (0, (k : ℤ))] v =
      ((D : ℂ) * s0 - gz sc) + v * ((D : ℂ) * I / (R : ℂ) - gz (0, (k : ℤ))) := by
    simp only [gpev_cons, gpev_nil, sv, gz]
    push_cast
    field_simp
    ring
  rw [e]
  calc _ ≤ ‖(D : ℂ) * s0 - gz sc‖ +
        ‖v * ((D : ℂ) * I / (R : ℂ) - gz (0, (k : ℤ)))‖ := norm_add_le _ _
    _ ≤ (es : ℝ) + 1 * 1 := by
        rw [norm_mul]
        exact add_le_add hs (mul_le_mul hv h3 (norm_nonneg _) zero_le_one)
    _ = _ := by push_cast; ring
def BernList : ℕ → List (ℤ × ℕ) → Prop
  | _, [] => True
  | m, b :: bs =>
    0 < b.2 ∧ ((b.1 : ℂ) / (b.2 : ℂ) = ((bernoulli m : ℚ) : ℂ) / (m.factorial : ℂ)) ∧
      BernList (m + 1) bs
noncomputable def xprod (s0 : ℂ) (R N j : ℕ) (v : ℂ) : ℂ :=
  ∏ i ∈ Finset.range j, ((sv s0 R v + i) / (N : ℂ))
noncomputable def gsum (s0 : ℂ) (R N j : ℕ) (v : ℂ) : ℂ :=
  ∑ m ∈ Finset.Ico 2 (j + 2),
    ((bernoulli m : ℚ) : ℂ) / (m.factorial : ℂ) * xprod s0 R N (m - 1) v
theorem xprod_succ (s0 : ℂ) (R N j : ℕ) (v : ℂ) :
    xprod s0 R N (j + 1) v = xprod s0 R N j v * ((sv s0 R v + j) / (N : ℂ)) := by
  unfold xprod; rw [Finset.prod_range_succ]
theorem gsum_succ (s0 : ℂ) (R N j : ℕ) (v : ℂ) :
    gsum s0 R N (j + 1) v = gsum s0 R N j v +
      ((bernoulli (j + 2) : ℚ) : ℂ) / ((j + 2).factorial : ℂ) * xprod s0 R N (j + 1) v := by
  unfold gsum
  rw [show j + 1 + 2 = (j + 2) + 1 from rfl, Finset.sum_Ico_succ_top (by omega : 2 ≤ j + 2)]
  rfl
def emLoop (D R d N : ℕ) (sc : GI) (es : ℕ) :
    List (ℤ × ℕ) → ℕ → (List GI × ℕ) → (List GI × ℕ) → (List GI × ℕ) × (List GI × ℕ)
  | [], _, P, G => (P, G)
  | b :: bs, j, P, G =>
    emLoop D R d N sc es bs (j + 1) (tmul D d P (xlin D R N sc j, es / N + 4))
      (if b.1 = 0 then G
        else tadd G (tscal b.1 b.2 (tmul D d P (xlin D R N sc j, es / N + 4))))
theorem emLoop_sound {D R d N : ℕ} (hD : 0 < D) (hR : 0 < R) (hN : 0 < N) {sc : GI} {es : ℕ}
    {s0 : ℂ} (hs : Ap sc es ((D : ℂ) * s0)) (bs : List (ℤ × ℕ)) :
    ∀ (j : ℕ) (P G : List GI × ℕ), BernList (j + 2) bs →
      TM P.1 P.2 (fun v => (D : ℂ) * xprod s0 R N j v) →
      TM G.1 G.2 (fun v => (D : ℂ) * gsum s0 R N j v) →
      TM (emLoop D R d N sc es bs j P G).1.1 (emLoop D R d N sc es bs j P G).1.2
          (fun v => (D : ℂ) * xprod s0 R N (j + bs.length) v) ∧
        TM (emLoop D R d N sc es bs j P G).2.1 (emLoop D R d N sc es bs j P G).2.2
          (fun v => (D : ℂ) * gsum s0 R N (j + bs.length) v) := by
  induction bs with
  | nil => intro j P G _ hP hG; exact ⟨by simpa [emLoop] using hP, by simpa [emLoop] using hG⟩
  | cons b bs ih =>
    intro j P G hb hP hG
    obtain ⟨hb1, hb2, hb3⟩ := hb
    have hP' : TM (tmul D d P (xlin D R N sc j, es / N + 4)).1
        (tmul D d P (xlin D R N sc j, es / N + 4)).2
        (fun v => (D : ℂ) * xprod s0 R N (j + 1) v) := by
      have := TM.mul hD d (a := P) (b := (xlin D R N sc j, es / N + 4)) hP (xlin_sound hR hN hs j)
      refine this.congr ?_
      intro v _; rw [xprod_succ]
    have hG' : TM (if b.1 = 0 then G
        else tadd G (tscal b.1 b.2 (tmul D d P (xlin D R N sc j, es / N + 4)))).1
        (if b.1 = 0 then G
        else tadd G (tscal b.1 b.2 (tmul D d P (xlin D R N sc j, es / N + 4)))).2
        (fun v => (D : ℂ) * gsum s0 R N (j + 1) v) := by
      split_ifs with hz
      · refine hG.congr ?_
        intro v _
        rw [gsum_succ, ← hb2, hz]; simp
      · have := TM.tadd hG (TM.scal (num := b.1) hb1 hP')
        refine this.congr ?_
        intro v _
        rw [gsum_succ, ← hb2]; ring
    have := ih (j + 1) _ _ hb3 hP' hG'
    have e : j + (b :: bs).length = j + 1 + bs.length := by
      rw [List.length_cons]; omega
    rw [e]
    exact this
def invErr (D : ℕ) (pr : List GI) : ℕ :=
  match pr with
  | [] => D * D
  | h :: t => n1 (h.1 - ((D * D : ℕ) : ℤ), h.2) + l1 t
theorem invErr_sound (D : ℕ) (pr : List GI) {v : ℂ} (hv : ‖v‖ ≤ 1) :
    ‖gpev pr v - ((D * D : ℕ) : ℂ)‖ ≤ (invErr D pr : ℝ) := by
  cases pr with
  | nil => simp [invErr]
  | cons h t =>
    have e : gpev (h :: t) v - ((D * D : ℕ) : ℂ) =
        gz (h.1 - ((D * D : ℕ) : ℤ), h.2) + v * gpev t v := by
      simp only [gpev_cons, gz]; push_cast; ring
    rw [e]
    simp only [invErr, Nat.cast_add]
    calc _ ≤ ‖gz (h.1 - ((D * D : ℕ) : ℤ), h.2)‖ + ‖v * gpev t v‖ := norm_add_le _ _
      _ ≤ (n1 (h.1 - ((D * D : ℕ) : ℤ), h.2) : ℝ) + 1 * (l1 t : ℝ) := by
          rw [norm_mul]
          exact add_le_add (norm_gz_le _)
            (mul_le_mul hv (norm_gpev_le t hv) (norm_nonneg _) zero_le_one)
      _ = _ := by ring
theorem inv_sound {D : ℕ} (hD : 0 < D) {q S : List GI} {e1 : ℕ} {u : ℂ → ℂ}
    (hS : TM S e1 (fun v => (D : ℂ) * u v))
    (hη : 2 * (invErr D (pmul q S) + l1 q * e1) ≤ D * D) :
    (∀ v : ℂ, ‖v‖ ≤ 1 → u v ≠ 0) ∧
      TM q (2 * l1 q * (invErr D (pmul q S) + l1 q * e1) / (D * D) + 1)
        (fun v => (D : ℂ) / u v) := by
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hDc : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  obtain ⟨η, hηd⟩ : ∃ η, η = invErr D (pmul q S) + l1 q * e1 := ⟨_, rfl⟩
  rw [← hηd] at hη ⊢
  have hηr : 2 * (η : ℝ) ≤ (D : ℝ) * D := by exact_mod_cast hη
  have key : ∀ v : ℂ, ‖v‖ ≤ 1 →
      ‖gpev q v * ((D : ℂ) * u v) - ((D * D : ℕ) : ℂ)‖ ≤ (η : ℝ) := by
    intro v hv
    have e : gpev q v * ((D : ℂ) * u v) - ((D * D : ℕ) : ℂ) =
        (gpev (pmul q S) v - ((D * D : ℕ) : ℂ)) + gpev q v * ((D : ℂ) * u v - gpev S v) := by
      rw [gpev_pmul]; ring
    rw [e, hηd]
    have k1 := invErr_sound D (pmul q S) hv
    have k2 : ‖gpev q v * ((D : ℂ) * u v - gpev S v)‖ ≤ (l1 q : ℝ) * e1 := by
      rw [norm_mul]
      exact mul_le_mul (norm_gpev_le q hv) (hS v hv) (norm_nonneg _) (Nat.cast_nonneg _)
    refine (norm_add_le _ _).trans ?_
    push_cast at k1 ⊢; linarith
  have hu : ∀ v : ℂ, ‖v‖ ≤ 1 → u v ≠ 0 := by
    intro v hv h0
    have := key v hv
    rw [h0, mul_zero, mul_zero, zero_sub, norm_neg, Complex.norm_natCast] at this
    push_cast at this
    nlinarith
  refine ⟨hu, ?_⟩
  intro v hv
  have hk := key v hv
  have hq := norm_gpev_le q hv
  have huv := hu v hv
  have hDu : (D : ℂ) * u v ≠ 0 := mul_ne_zero hDc huv
  have h1 : (D : ℝ) * D - η ≤ ‖gpev q v‖ * ‖(D : ℂ) * u v‖ := by
    have e : gpev q v * ((D : ℂ) * u v) =
        ((D * D : ℕ) : ℂ) + (gpev q v * ((D : ℂ) * u v) - ((D * D : ℕ) : ℂ)) := by ring
    have := norm_sub_norm_le ((D * D : ℕ) : ℂ)
      (-(gpev q v * ((D : ℂ) * u v) - ((D * D : ℕ) : ℂ)))
    rw [norm_neg, sub_neg_eq_add, ← e, Complex.norm_natCast, norm_mul] at this
    push_cast at this hk
    linarith
  have hpos : 0 < ‖(D : ℂ) * u v‖ := norm_pos_iff.mpr hDu
  have h2 : (D : ℝ) * D / 2 ≤ (l1 q : ℝ) * ‖(D : ℂ) * u v‖ := by
    have : ‖gpev q v‖ * ‖(D : ℂ) * u v‖ ≤ (l1 q : ℝ) * ‖(D : ℂ) * u v‖ :=
      mul_le_mul_of_nonneg_right hq hpos.le
    linarith
  have e3 : (D : ℂ) / u v - gpev q v =
      -(gpev q v * ((D : ℂ) * u v) - ((D * D : ℕ) : ℂ)) / ((D : ℂ) * u v) := by
    push_cast; field_simp; ring
  rw [e3, norm_div, norm_neg]
  have h4 : (η : ℝ) / ‖(D : ℂ) * u v‖ ≤ ((2 * l1 q * η : ℕ) : ℝ) / ((D * D : ℕ) : ℝ) := by
    rw [div_le_div_iff₀ hpos (by positivity)]
    push_cast
    have hη0 : (0 : ℝ) ≤ η := Nat.cast_nonneg _
    nlinarith
  have h5 := real_div_le_nat_div_succ (2 * l1 q * η) (Nat.mul_pos hD hD)
  calc _ ≤ (η : ℝ) / ‖(D : ℂ) * u v‖ := div_le_div_of_nonneg_right hk hpos.le
    _ ≤ _ := h4
    _ ≤ _ := by push_cast at h5 ⊢; linarith
theorem rem_bound {N M : ℕ} (hN : 1 ≤ N) (hM : 3 ≤ M) {s : ℂ} (hs : -(1 / 2 : ℝ) ≤ s.re)
    (hs1 : s ≠ 1) {bb : ℝ} (hbb : betaB M / (M.factorial : ℝ) ≤ bb) :
    ‖riemannZeta s - EMmain N M s‖ ≤
      ‖∏ j ∈ Finset.range M, ((s + j) / (N : ℂ))‖ * ‖(N : ℂ) ^ (-s)‖ * N * (bb / ((M : ℝ) - 2)) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hM3 : (3 : ℝ) ≤ M := by exact_mod_cast hM
  have h := zeta_EM_bound hN (by omega : 1 ≤ M) (s := s) (by linarith) hs1
  have hfac : (0 : ℝ) < (M.factorial : ℝ) := by positivity
  have e1 : ‖∏ j ∈ Finset.range M, ((s + j) / (N : ℂ))‖ =
      (∏ j ∈ Finset.range M, ‖s + j‖) / (N : ℝ) ^ M := by
    rw [norm_prod]
    simp only [norm_div, Complex.norm_natCast]
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]
  have e2 : ‖(N : ℂ) ^ (-s)‖ = (N : ℝ) ^ (-s.re) := by
    rw [Complex.norm_natCast_cpow_of_pos hN, Complex.neg_re]
  have e3 : (N : ℝ) ^ (1 - s.re - M) = (N : ℝ) ^ (-s.re) * N / (N : ℝ) ^ M := by
    rw [show 1 - s.re - (M : ℝ) = -s.re + 1 - M by ring, Real.rpow_sub hNr,
      Real.rpow_add hNr, Real.rpow_one, Real.rpow_natCast]
  have hX : 0 ≤ (∏ j ∈ Finset.range M, ‖s + j‖) / (N : ℝ) ^ M * (N : ℝ) ^ (-s.re) * N := by
    have : 0 ≤ ∏ j ∈ Finset.range M, ‖s + j‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
    have h2 : 0 ≤ (N : ℝ) ^ (-s.re) := Real.rpow_nonneg hNr.le _
    positivity
  have hden : 0 < s.re + M - 1 := by linarith
  have hB : 0 ≤ betaB M / (M.factorial : ℝ) := div_nonneg (betaB_nonneg M) hfac.le
  have e4 : (∏ j ∈ Finset.range M, ‖s + j‖) / (M.factorial : ℝ) *
        (betaB M * ((N : ℝ) ^ (1 - s.re - M) / (s.re + M - 1))) =
      (∏ j ∈ Finset.range M, ‖s + j‖) / (N : ℝ) ^ M * (N : ℝ) ^ (-s.re) * N *
        (betaB M / (M.factorial : ℝ) / (s.re + M - 1)) := by
    rw [e3]; field_simp
  rw [e4] at h
  rw [e1, e2]
  refine h.trans (mul_le_mul_of_nonneg_left ?_ hX)
  calc betaB M / (M.factorial : ℝ) / (s.re + M - 1)
      ≤ betaB M / (M.factorial : ℝ) / ((M : ℝ) - 2) :=
        div_le_div_of_nonneg_left hB (by linarith) (by linarith)
    _ ≤ bb / ((M : ℝ) - 2) := div_le_div_of_nonneg_right hbb (by linarith)
theorem EMmain_sv {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) (s0 : ℂ) (R : ℕ) (v : ℂ) :
    EMmain N M (sv s0 R v) = ∑ n ∈ Finset.Ico 1 N, (n : ℂ) ^ (-(sv s0 R v)) +
      ((N : ℂ) / (sv s0 R v - 1) + 1 / 2 + gsum s0 R N (M - 1) v) * (N : ℂ) ^ (-(sv s0 R v)) := by
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold EMmain gsum
  rw [show M - 1 + 2 = M + 1 by omega]
  have hT : ∀ m ∈ Finset.Ico 2 (M + 1), Tterm N m (sv s0 R v) =
      ((bernoulli m : ℚ) : ℂ) / (m.factorial : ℂ) * xprod s0 R N (m - 1) v *
        (N : ℂ) ^ (-(sv s0 R v)) := by
    intro m _
    unfold Tterm Ppoly xprod
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]
    field_simp
  rw [Finset.sum_congr rfl hT, ← Finset.sum_mul]
  ring
def findP (N : ℕ) : List PE → Option PE
  | [] => none
  | q :: ps => if q.p = N then some q else findP N ps
theorem findP_sound {N : ℕ} {ps : List PE} {q : PE} (h : findP N ps = some q) :
    q ∈ ps ∧ q.p = N := by
  induction ps with
  | nil => simp [findP] at h
  | cons a ps ih =>
    unfold findP at h
    split_ifs at h with ha
    · have := Option.some.inj h
      subst this
      exact ⟨List.mem_cons_self, ha⟩
    · exact ⟨List.mem_cons_of_mem _ (ih h).1, (ih h).2⟩
def zetaFin (D R d N M bbn bbd : ℕ) (bs : List (ℤ × ℕ)) (q : List GI) (sc : GI)
    (main : List GI × ℕ × ℕ) (qN : PE) : Option (List GI × ℕ) :=
  let TN := termTM qN.L qN.eL (D * R) d qN.c qN.e
  let em := emLoop D R d N sc 2 bs 0 ([((D : ℤ), 0)], 0) ([], 0)
  let PM := tmul D d em.1 (xlin D R N sc (M - 1), 2 / N + 4)
  let η := invErr D (pmul q [(sc.1 - (D : ℤ), sc.2), (0, ((D / R : ℕ) : ℤ))]) + l1 q * (2 + 1)
  let H := tadd (tadd (q.map (gsmul (N : ℤ)), N * (2 * l1 q * η / (D * D) + 1))
    ([(((D / 2 : ℕ) : ℤ), 0)], 1)) em.2
  let tail := tmul D d H TN
  let rem := ((l1 PM.1 + PM.2) * (l1 TN.1 + TN.2) * N * bbn) / (D * bbd * (M - 2)) + 1
  if 0 < D ∧ 0 < R ∧ 1 < N ∧ 3 ≤ M ∧ bs.length + 1 = M ∧ 0 < bbd ∧ main.2.2 = 2 ^ N - 1 ∧
      2 * (qN.L.natAbs + qN.eL) ≤ D * R * (d + 2) ∧ 2 * η ≤ D * D then
    some (padd main.1 tail.1, main.2.1 + tail.2 + rem)
  else none
theorem sv_re_ge {s0 : ℂ} (hs0 : 1/2 ≤ s0.re) {R : ℕ} (hR : 0 < R) {v : ℂ} (hv : ‖v‖ ≤ 1) :
    -(1 / 2 : ℝ) ≤ (sv s0 R v).re := by
  have hRr : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have h1 : (sv s0 R v).re = s0.re - v.im / R := by
    unfold sv
    rw [Complex.add_re, Complex.div_natCast_re, Complex.I_mul_re]
    ring
  have h2 : |v.im| ≤ 1 := (Complex.abs_im_le_norm v).trans hv
  have h3 : v.im / R ≤ 1 := by
    rw [div_le_one (by linarith)]
    exact (le_abs_self _).trans (h2.trans hRr)
  rw [h1]; linarith
theorem zetaFin_sound {D R d N M bbn bbd : ℕ} {bs : List (ℤ × ℕ)} {q : List GI} {sc : GI}
    {main : List GI × ℕ × ℕ} {qN : PE} {s0 : ℂ} {cs : List GI} {E : ℕ} (hs0 : 1/2 ≤ s0.re)
    (hsc : Ap sc 2 ((D : ℂ) * s0))
    (hmain : 0 < D → 0 < R → 1 < N → main.2.2 = 2 ^ N - 1 → TM main.1 main.2.1
      (fun v => ∑ n ∈ Finset.Ico 1 N, (D : ℂ) * (n : ℂ) ^ (-(sv s0 R v))))
    (hqN : PEvalid D s0 qN) (hqNp : qN.p = N) (hbs : BernList 2 bs)
    (hbb : betaB M / (M.factorial : ℝ) ≤ (bbn : ℝ) / bbd)
    (h : zetaFin D R d N M bbn bbd bs q sc main qN = some (cs, E)) :
    0 < D ∧ 0 < R ∧ (∀ v : ℂ, ‖v‖ ≤ 1 → sv s0 R v ≠ 1) ∧
      TM cs E (fun v => (D : ℂ) * riemannZeta (sv s0 R v)) := by
  unfold zetaFin at h
  simp only at h
  split_ifs at h with hc
  obtain ⟨hD, hR, hN, hM, hlen, hbbd, hmask, hcond, hη⟩ := hc
  have hres := Prod.mk.inj (Option.some.inj h)
  obtain ⟨hcs, hE⟩ := hres
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hDc : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  have hN0 : 0 < N := by omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  obtain ⟨hq1, hq2, hq3⟩ := hqN
  rw [hqNp] at hq2 hq3
  obtain ⟨TN, hTN⟩ : ∃ TN, TN = termTM qN.L qN.eL (D * R) d qN.c qN.e := ⟨_, rfl⟩
  have tTN : TM TN.1 TN.2 (fun v => (D : ℂ) * (N : ℂ) ^ (-(sv s0 R v))) := by
    rw [hTN]
    refine (termTM_sound hD hR hq3 d hcond hq2).congr ?_
    intro v _
    rw [cpow_sv (by omega : 1 ≤ N)]; ring
  obtain ⟨em, hem⟩ : ∃ em, em = emLoop D R d N sc 2 bs 0 ([((D : ℤ), 0)], 0) ([], 0) :=
    ⟨_, rfl⟩
  have hP0 : TM ([((D : ℤ), 0)], 0).1 ([((D : ℤ), 0)], 0).2
      (fun v => (D : ℂ) * xprod s0 R N 0 v) := by
    intro v _; simp [xprod, gz]
  have hG0 : TM (([] : List GI), 0).1 (([] : List GI), 0).2
      (fun v => (D : ℂ) * gsum s0 R N 0 v) := by
    intro v _; simp [gsum]
  have hemS := emLoop_sound (d := d) hD hR hN0 hsc bs 0 _ _ hbs hP0 hG0
  rw [← hem, zero_add, show bs.length = M - 1 by omega] at hemS
  obtain ⟨tP, tG⟩ := hemS
  obtain ⟨PM, hPM⟩ : ∃ PM, PM = tmul D d em.1 (xlin D R N sc (M - 1), 2 / N + 4) := ⟨_, rfl⟩
  have tPM : TM PM.1 PM.2 (fun v => (D : ℂ) * xprod s0 R N M v) := by
    rw [hPM]
    have := TM.mul hD d (a := em.1) (b := (xlin D R N sc (M - 1), 2 / N + 4)) tP
      (xlin_sound hR hN0 hsc (M - 1))
    refine this.congr ?_
    intro v _
    rw [← xprod_succ, show M - 1 + 1 = M by omega]
  have tS := slin_sound (D := D) hR hsc
  obtain ⟨hne, tinv⟩ := inv_sound hD tS hη
  obtain ⟨η, hηd⟩ : ∃ η, η = invErr D (pmul q [(sc.1 - (D : ℤ), sc.2),
      (0, ((D / R : ℕ) : ℤ))]) + l1 q * (2 + 1) := ⟨_, rfl⟩
  rw [← hηd] at tinv
  have hne1 : ∀ v : ℂ, ‖v‖ ≤ 1 → sv s0 R v ≠ 1 := fun v hv h1 => hne v hv (by rw [h1, sub_self])
  have thalf : TM [(((D / 2 : ℕ) : ℤ), 0)] 1 (fun _ => (D : ℂ) * (1 / 2)) := by
    refine TM.const ?_
    unfold Ap
    have hk := abs_div_sub_natDiv_le D (by norm_num : 0 < 2)
    generalize D / 2 = k at hk ⊢
    have e : (D : ℂ) * (1 / 2) - gz ((k : ℤ), 0) =
        (((D : ℝ) / ((2 : ℕ) : ℝ) - (k : ℝ) : ℝ) : ℂ) := by
      simp only [gz]; push_cast; ring
    rw [e, Complex.norm_real, Real.norm_eq_abs]
    simpa using hk
  obtain ⟨H, hH⟩ : ∃ H, H = tadd (tadd (q.map (gsmul (N : ℤ)),
      N * (2 * l1 q * η / (D * D) + 1)) ([(((D / 2 : ℕ) : ℤ), 0)], 1)) em.2 := ⟨_, rfl⟩
  have tH : TM H.1 H.2 (fun v => (D : ℂ) *
      ((N : ℂ) / (sv s0 R v - 1) + 1 / 2 + gsum s0 R N (M - 1) v)) := by
    rw [hH]
    have t1 := TM.tadd (a := (q.map (gsmul (N : ℤ)), N * (2 * l1 q * η / (D * D) + 1)))
      (b := ([(((D / 2 : ℕ) : ℤ), 0)], 1)) (tinv.smulN N) thalf
    have t2 := TM.tadd t1 tG
    refine t2.congr ?_
    intro v _; ring
  obtain ⟨tail, htail⟩ : ∃ tail, tail = tmul D d H TN := ⟨_, rfl⟩
  have ttail : TM tail.1 tail.2 (fun v => (D : ℂ) *
      (((N : ℂ) / (sv s0 R v - 1) + 1 / 2 + gsum s0 R N (M - 1) v) *
        (N : ℂ) ^ (-(sv s0 R v)))) := by
    rw [htail]; exact TM.mul hD d tH tTN
  have tmain := hmain hD hR hN hmask
  have tEM : TM (padd main.1 tail.1) (main.2.1 + tail.2)
      (fun v => (D : ℂ) * EMmain N M (sv s0 R v)) := by
    refine (TM.add tmain ttail).congr ?_
    intro v _
    rw [EMmain_sv (by omega) (by omega), mul_add, Finset.mul_sum]
  refine ⟨hD, hR, hne1, ?_⟩
  intro v hv
  have hrem := rem_bound (N := N) (M := M) (by omega) hM (sv_re_ge hs0 hR hv) (hne1 v hv) hbb
  have kP := tPM.norm_le hv
  have kN := tTN.norm_le hv
  rw [norm_mul, Complex.norm_natCast] at kP kN
  have hM2 : (0 : ℝ) < (M : ℝ) - 2 := by
    have : (3 : ℝ) ≤ M := by exact_mod_cast hM
    linarith
  have hbbdr : (0 : ℝ) < bbd := by exact_mod_cast hbbd
  have hremN : (D : ℝ) * ‖riemannZeta (sv s0 R v) - EMmain N M (sv s0 R v)‖ ≤
      (((l1 PM.1 + PM.2) * (l1 TN.1 + TN.2) * N * bbn / (D * bbd * (M - 2)) : ℕ) : ℝ) + 1 := by
    have hpos : 0 < D * bbd * (M - 2) := Nat.mul_pos (Nat.mul_pos hD hbbd) (by omega)
    have k := real_div_le_nat_div_succ ((l1 PM.1 + PM.2) * (l1 TN.1 + TN.2) * N * bbn) hpos
    refine le_trans ?_ k
    have a1 : ‖xprod s0 R N M v‖ ≤ ((l1 PM.1 + PM.2 : ℕ) : ℝ) / D := by
      rw [le_div_iff₀ hDr]; linarith
    have a2 : ‖(N : ℂ) ^ (-(sv s0 R v))‖ ≤ ((l1 TN.1 + TN.2 : ℕ) : ℝ) / D := by
      rw [le_div_iff₀ hDr]; linarith
    have hbb0 : 0 ≤ (bbn : ℝ) / bbd / ((M : ℝ) - 2) := by positivity
    have step : ‖xprod s0 R N M v‖ * ‖(N : ℂ) ^ (-(sv s0 R v))‖ * N *
          ((bbn : ℝ) / bbd / ((M : ℝ) - 2)) ≤
        ((l1 PM.1 + PM.2 : ℕ) : ℝ) / D * (((l1 TN.1 + TN.2 : ℕ) : ℝ) / D) * N *
          ((bbn : ℝ) / bbd / ((M : ℝ) - 2)) := by
      refine mul_le_mul_of_nonneg_right ?_ hbb0
      refine mul_le_mul_of_nonneg_right ?_ hNr.le
      exact mul_le_mul a1 a2 (norm_nonneg _) (by positivity)
    have hcast : ((D * bbd * (M - 2) : ℕ) : ℝ) = (D : ℝ) * bbd * ((M : ℝ) - 2) := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ M)]; norm_num
    have hx : (D : ℝ) * ‖riemannZeta (sv s0 R v) - EMmain N M (sv s0 R v)‖ ≤
        (D : ℝ) * (((l1 PM.1 + PM.2 : ℕ) : ℝ) / D * (((l1 TN.1 + TN.2 : ℕ) : ℝ) / D) * N *
          ((bbn : ℝ) / bbd / ((M : ℝ) - 2))) :=
      mul_le_mul_of_nonneg_left ((hrem.trans_eq (by rfl)).trans step) hDr.le
    refine hx.trans (le_of_eq ?_)
    rw [hcast]
    push_cast
    field_simp
  have hfin := tEM v hv
  have hcs' : padd main.1 tail.1 = cs := by
    subst htail hH hηd hPM hem hTN; exact hcs
  have hE' : main.2.1 + tail.2 +
      ((l1 PM.1 + PM.2) * (l1 TN.1 + TN.2) * N * bbn / (D * bbd * (M - 2)) + 1) = E := by
    subst htail hH hηd hPM hem hTN; exact hE
  rw [← hcs', ← hE']
  have e : (D : ℂ) * riemannZeta (sv s0 R v) - gpev (padd main.1 tail.1) v =
      (D : ℂ) * (riemannZeta (sv s0 R v) - EMmain N M (sv s0 R v)) +
        ((D : ℂ) * EMmain N M (sv s0 R v) - gpev (padd main.1 tail.1) v) := by ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_natCast]
  push_cast at hfin hremN ⊢
  linarith
def scOf (D Tn Td : ℕ) : GI := (((D / 2 : ℕ) : ℤ), ((Tn * D / Td : ℕ) : ℤ))
def zetaTM (D R d N M Tn Td K ms fuel : ℕ) (logs : List (ℕ × ℤ × ℕ)) (bs : List (ℤ × ℕ))
    (bbn bbd : ℕ) (q : List GI) : Option (List GI × ℕ) :=
  (findP N (mkTable D K ms (scOf D Tn Td) 2 logs)).bind fun qN =>
    if 0 < Td ∧ 0 < K ∧ 0 < D then
      zetaFin D R d N M bbn bbd bs q (scOf D Tn Td)
        (mainSum D R d N fuel (mkTable D K ms (scOf D Tn Td) 2 logs)) qN
    else none
noncomputable def cellS0 (Tn Td : ℕ) : ℂ := 1 / 2 + I * ((Tn : ℂ) / (Td : ℂ))
theorem cellS0_re (Tn Td : ℕ) : (cellS0 Tn Td).re = 1 / 2 := by
  unfold cellS0
  rw [Complex.add_re, Complex.I_mul_re]
  have : ((Tn : ℂ) / (Td : ℂ)).im = 0 := by
    rw [Complex.div_natCast_im]; simp
  rw [this]; norm_num
theorem scOf_sound (D Tn : ℕ) {Td : ℕ} (hTd : 0 < Td) :
    Ap (scOf D Tn Td) 2 ((D : ℂ) * cellS0 Tn Td) := by
  unfold Ap cellS0 scOf
  have hk1 := abs_div_sub_natDiv_le D (by norm_num : 0 < 2)
  have hk2 := abs_div_sub_natDiv_le (Tn * D) hTd
  generalize D / 2 = k1 at hk1 ⊢
  generalize Tn * D / Td = k2 at hk2 ⊢
  have e : (D : ℂ) * (1 / 2 + I * ((Tn : ℂ) / (Td : ℂ))) - gz ((k1 : ℤ), (k2 : ℤ)) =
      (((D : ℝ) / ((2 : ℕ) : ℝ) - (k1 : ℝ) : ℝ) : ℂ) +
        ((((Tn * D : ℕ) : ℝ) / (Td : ℝ) - (k2 : ℝ) : ℝ) : ℂ) * I := by
    simp only [gz]; push_cast; ring
  rw [e]
  calc _ ≤ ‖(((D : ℝ) / ((2 : ℕ) : ℝ) - (k1 : ℝ) : ℝ) : ℂ)‖ +
        ‖((((Tn * D : ℕ) : ℝ) / (Td : ℝ) - (k2 : ℝ) : ℝ) : ℂ) * I‖ := norm_add_le _ _
    _ ≤ 1 + 1 := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs]
        exact add_le_add hk1 hk2
    _ = _ := by norm_num
theorem zetaTM_sound {D R d N M Tn Td K ms fuel : ℕ} {logs : List (ℕ × ℤ × ℕ)}
    {bs : List (ℤ × ℕ)} {bbn bbd : ℕ} {q : List GI} {cs : List GI} {E : ℕ}
    (hlogs : ∀ x ∈ logs, LogValid D x) (hbs : BernList 2 bs)
    (hbb : betaB M / (M.factorial : ℝ) ≤ (bbn : ℝ) / bbd)
    (h : zetaTM D R d N M Tn Td K ms fuel logs bs bbn bbd q = some (cs, E)) :
    0 < D ∧ 0 < R ∧ (∀ v : ℂ, ‖v‖ ≤ 1 → sv (cellS0 Tn Td) R v ≠ 1) ∧
      TM cs E (fun v => (D : ℂ) * riemannZeta (sv (cellS0 Tn Td) R v)) := by
  unfold zetaTM at h
  obtain ⟨qN, hqN, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hc
  obtain ⟨hTd, hK, hD⟩ := hc
  have hsc := scOf_sound D Tn hTd
  have htab := mkTable_sound (ms := ms) hD hK hsc logs hlogs
  obtain ⟨hmem, hp⟩ := findP_sound hqN
  refine zetaFin_sound (cellS0_re Tn Td).ge hsc ?_ (htab qN hmem) hp hbs hbb h
  intro hD' hR' hN' hmask
  exact mainSum_sound hD' hR' hN' htab hmask
end Sun212496

namespace Sun212496
open Finset
def logsChk (D K m : ℕ) (logs : List (ℕ × ℤ × ℕ)) : Bool :=
  decide (0 < D ∧ 0 < K) && logs.all fun x =>
    decide (1 ≤ x.1) && (match logErr D K m x.1 x.2.1 with
      | some e => decide (e ≤ x.2.2)
      | none => false)
theorem logsChk_sound {D K m : ℕ} {logs : List (ℕ × ℤ × ℕ)} (h : logsChk D K m logs = true) :
    ∀ x ∈ logs, LogValid D x := by
  unfold logsChk at h
  rw [Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨hD, hK⟩ := of_decide_eq_true h1
  intro x hx
  have hx' := List.all_eq_true.mp h2 x hx
  rw [Bool.and_eq_true] at hx'
  obtain ⟨hp, he⟩ := hx'
  have hp' : 1 ≤ x.1 := of_decide_eq_true hp
  cases hl : logErr D K m x.1 x.2.1 with
  | none => rw [hl] at he; exact absurd he (by simp)
  | some e =>
    rw [hl] at he
    have he' : e ≤ x.2.2 := of_decide_eq_true he
    exact ⟨hp', (logErr_sound hD hK hp' hl).trans (by exact_mod_cast he')⟩
def dotC (n : ℕ) : ℕ → ℕ → ℤ → List ℤ → ℤ
  | _, _, s, [] => s
  | t, c, s, x :: xs => dotC n (t + 1) (c * (n - t) / (t + 1)) (s + (c : ℤ) * x) xs
noncomputable def csum (n : ℕ) : ℕ → List ℚ → ℚ
  | _, [] => 0
  | t, x :: xs => (n.choose t : ℚ) * x + csum n (t + 1) xs
theorem choose_step (n t : ℕ) : n.choose t * (n - t) / (t + 1) = n.choose (t + 1) := by
  rw [← Nat.choose_succ_right_eq]
  exact Nat.mul_div_cancel _ (Nat.succ_pos t)
theorem dotC_eq (n : ℕ) (xs : List ℤ) : ∀ (t : ℕ) (s : ℤ),
    ((dotC n t (n.choose t) s xs : ℤ) : ℚ) =
      (s : ℚ) + csum n t (xs.map fun z : ℤ => (z : ℚ)) := by
  induction xs with
  | nil => intro t s; simp [dotC, csum]
  | cons x xs ih =>
    intro t s
    simp only [dotC, List.map_cons, csum]
    rw [choose_step, ih (t + 1)]
    push_cast
    ring
theorem csum_rev (n : ℕ) (f : ℕ → ℚ) (m : ℕ) : ∀ t : ℕ,
    csum n t ((List.range m).reverse.map f) =
      ∑ k ∈ range m, (n.choose (t + m - 1 - k) : ℚ) * f k := by
  induction m with
  | zero => intro t; simp [csum]
  | succ m ih =>
    intro t
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.map_cons, csum, ih (t + 1), sum_range_succ]
    have e1 : t + (m + 1) - 1 - m = t := by omega
    have e2 : ∑ k ∈ range m, (n.choose (t + 1 + m - 1 - k) : ℚ) * f k =
        ∑ k ∈ range m, (n.choose (t + (m + 1) - 1 - k) : ℚ) * f k :=
      sum_congr rfl fun k _ => by rw [show t + 1 + m - 1 - k = t + (m + 1) - 1 - k by omega]
    rw [e1, e2]; ring
def bernLoop : ℕ → List ℤ → List ℤ → Option (List ℤ)
  | _, acc, [] => some acc
  | m, acc, a :: rest =>
    if dotC (m + 1) 1 (m + 1) 0 (a :: acc) = 0 then bernLoop (m + 1) (a :: acc) rest else none
theorem bernLoop_sound {L : ℚ} : ∀ (rest acc : List ℤ) (m : ℕ) (fin : List ℤ), 1 ≤ m →
    acc.map (fun z : ℤ => (z : ℚ)) = (List.range m).reverse.map (fun k => L * bernoulli k) →
    bernLoop m acc rest = some fin →
    fin.map (fun z : ℤ => (z : ℚ)) =
        (List.range (m + rest.length)).reverse.map (fun k => L * bernoulli k) ∧
      ∀ (i : ℕ) (hi : i < rest.length), ((rest[i] : ℤ) : ℚ) = L * bernoulli (m + i) := by
  intro rest
  induction rest with
  | nil =>
    intro acc m fin _ hacc h
    simp only [bernLoop, Option.some.injEq] at h
    subst h
    exact ⟨by simpa using hacc, fun i hi => absurd hi (by simp)⟩
  | cons a rest ih =>
    intro acc m fin hm hacc h
    simp only [bernLoop] at h
    split_ifs at h with hz
    have ha : (a : ℚ) = L * bernoulli m := by
      have h1 := dotC_eq (m + 1) (a :: acc) 1 0
      rw [Nat.choose_one_right, hz, Int.cast_zero, zero_add, List.map_cons, csum, hacc,
        csum_rev, Nat.choose_one_right] at h1
      have h4 := sum_bernoulli (m + 1)
      rw [if_neg (by omega), sum_range_succ, Nat.choose_succ_self_right] at h4
      have e2 : ∑ k ∈ range m, ((m + 1).choose (1 + 1 + m - 1 - k) : ℚ) * (L * bernoulli k) =
          L * ∑ k ∈ range m, ((m + 1).choose k : ℚ) * bernoulli k := by
        rw [mul_sum]
        refine sum_congr rfl fun k hk => ?_
        have hk' : k ≤ m + 1 := (mem_range.mp hk).le.trans (Nat.le_succ m)
        rw [show 1 + 1 + m - 1 - k = m + 1 - k by omega, Nat.choose_symm hk']
        ring
      rw [e2] at h1
      have hm0 : ((m + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      have : ((m + 1 : ℕ) : ℚ) * ((a : ℚ) - L * bernoulli m) = 0 := by
        linear_combination -h1 - L * h4
      have := (mul_eq_zero.mp this).resolve_left hm0
      linarith
    have hacc' : (a :: acc).map (fun z : ℤ => (z : ℚ)) =
        (List.range (m + 1)).reverse.map (fun k => L * bernoulli k) := by
      rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
        List.map_cons, List.map_cons, hacc, ha]
    obtain ⟨g1, g2⟩ := ih (a :: acc) (m + 1) fin (by omega) hacc' h
    refine ⟨?_, ?_⟩
    · have e : m + (a :: rest).length = m + 1 + rest.length := by
        simp only [List.length_cons]; omega
      rw [e]; exact g1
    · intro i hi
      cases i with
      | zero => simpa using ha
      | succ i =>
        have := g2 i (by simpa using hi)
        simp only [List.getElem_cons_succ]
        rw [this]
        congr 2
        omega
def bernChk (L M bbn bbd : ℕ) (as : List ℤ) : Bool :=
  decide (0 < L ∧ 0 < bbd ∧ as.length = M) &&
    match bernLoop 1 [(L : ℤ)] as with
    | some fin =>
      decide (dotC M 0 1 0 (fin.map fun z => (z.natAbs : ℤ)) * (bbd : ℤ) ≤
        (L : ℤ) * (M.factorial : ℤ) * (bbn : ℤ))
    | none => false
def bsAux : ℕ → ℕ → List ℤ → List (ℤ × ℕ)
  | _, _, [] => []
  | m, f, a :: as => (a, f) :: bsAux (m + 1) (f * (m + 1)) as
def bernBs (L : ℕ) (as : List ℤ) : List (ℤ × ℕ) := bsAux 2 (L * 2) (as.drop 1)
theorem bsAux_length : ∀ (l : List ℤ) (m f : ℕ), (bsAux m f l).length = l.length := by
  intro l
  induction l with
  | nil => intro m f; rfl
  | cons a l ih => intro m f; simp [bsAux, ih]
theorem bernList_of {L : ℕ} (hL : 0 < L) : ∀ (l : List ℤ) (m f : ℕ), f = L * m.factorial →
    (∀ (i : ℕ) (hi : i < l.length), ((l[i] : ℤ) : ℚ) = (L : ℚ) * bernoulli (m + i)) →
    BernList m (bsAux m f l) := by
  intro l
  induction l with
  | nil => intro m f _ _; trivial
  | cons a l ih =>
    intro m f hf h
    refine ⟨?_, ?_, ih (m + 1) _ ?_ fun i hi => ?_⟩
    · rw [hf]; exact Nat.mul_pos hL m.factorial_pos
    · have h0 := h 0 (by simp)
      simp only [List.getElem_cons_zero, add_zero] at h0
      have h1 := congrArg (fun r : ℚ => (r : ℂ)) h0
      push_cast at h1
      have hLc : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
      have hmc : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
      show (a : ℂ) / (f : ℂ) = ((bernoulli m : ℚ) : ℂ) / (m.factorial : ℂ)
      rw [h1, hf]
      push_cast
      field_simp
    · rw [hf, Nat.factorial_succ]; ring
    · have := h (i + 1) (by simpa using hi)
      simp only [List.getElem_cons_succ] at this
      rw [this]
      congr 2
      omega
theorem bernChk_sound {L M bbn bbd : ℕ} {as : List ℤ} (h : bernChk L M bbn bbd as = true) :
    BernList 2 (bernBs L as) ∧ (bernBs L as).length = M - 1 ∧
      betaB M / (M.factorial : ℝ) ≤ (bbn : ℝ) / bbd := by
  unfold bernChk at h
  rw [Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨hL, hbbd, hlen⟩ := of_decide_eq_true h1
  have hLq : (0 : ℚ) < (L : ℚ) := by exact_mod_cast hL
  cases hb : bernLoop 1 [(L : ℤ)] as with
  | none => rw [hb] at h2; exact absurd h2 (by simp)
  | some fin =>
    rw [hb] at h2
    simp only at h2
    have h3 := of_decide_eq_true h2
    have hacc : [(L : ℤ)].map (fun z : ℤ => (z : ℚ)) =
        (List.range 1).reverse.map (fun k => (L : ℚ) * bernoulli k) := by
      simp
    obtain ⟨g1, g2⟩ := bernLoop_sound as [(L : ℤ)] 1 fin le_rfl hacc hb
    refine ⟨?_, ?_, ?_⟩
    · unfold bernBs
      refine bernList_of hL _ 2 _ (by simp [Nat.factorial]) fun i hi => ?_
      have hi' : 1 + i < as.length := by
        rw [List.length_drop] at hi; omega
      rw [List.getElem_drop, g2 (1 + i) hi']
      congr 2
      omega
    · unfold bernBs
      rw [bsAux_length, List.length_drop, hlen]
    · have habs : ∀ z : ℤ, (((z.natAbs : ℤ) : ℤ) : ℚ) = |(z : ℚ)| := fun z => by
        rw [Int.cast_natCast, Nat.cast_natAbs, Int.cast_abs]
      have hmap : (fin.map fun z => (z.natAbs : ℤ)).map (fun z : ℤ => (z : ℚ)) =
          (List.range (1 + M)).reverse.map (fun k => |(L : ℚ) * bernoulli k|) := by
        rw [List.map_map]
        have : ((fun z : ℤ => (z : ℚ)) ∘ fun z : ℤ => (z.natAbs : ℤ)) =
            (fun r : ℚ => |r|) ∘ (fun z : ℤ => (z : ℚ)) := by
          funext z; exact habs z
        rw [this, ← List.map_map, g1, List.map_map, hlen]
        rfl
      have hH := dotC_eq M (fin.map fun z => (z.natAbs : ℤ)) 0 0
      rw [Nat.choose_zero_right, hmap, csum_rev, Int.cast_zero, zero_add] at hH
      have e : ∑ k ∈ range (1 + M), (M.choose (0 + (1 + M) - 1 - k) : ℚ) * |(L : ℚ) * bernoulli k| =
          (L : ℚ) * ∑ k ∈ range (M + 1), |bernoulli k| * (M.choose k : ℚ) := by
        rw [mul_sum, add_comm 1 M]
        refine sum_congr rfl fun k hk => ?_
        have hk' : k ≤ M := Nat.lt_succ_iff.mp (mem_range.mp hk)
        rw [show 0 + (M + 1) - 1 - k = M - k by omega, Nat.choose_symm hk', abs_mul,
          abs_of_pos hLq]
        ring
      rw [e] at hH
      have h3q := (Int.cast_le (R := ℚ)).mpr h3
      simp only [Int.cast_mul, Int.cast_natCast] at h3q
      rw [hH] at h3q
      have hMf : (0 : ℚ) < (M.factorial : ℚ) := by exact_mod_cast M.factorial_pos
      have hbq : (0 : ℚ) < (bbd : ℚ) := by exact_mod_cast hbbd
      have key : (∑ k ∈ range (M + 1), |bernoulli k| * (M.choose k : ℚ)) / (M.factorial : ℚ) ≤
          (bbn : ℚ) / bbd := by
        rw [div_le_div_iff₀ hMf hbq]
        have : (L : ℚ) * ((∑ k ∈ range (M + 1), |bernoulli k| * (M.choose k : ℚ)) * bbd) ≤
            (L : ℚ) * ((bbn : ℚ) * (M.factorial : ℚ)) := by linarith
        exact le_of_mul_le_mul_left this hLq
      have key' := (Rat.cast_le (K := ℝ)).mpr key
      unfold betaB
      push_cast at key' ⊢
      exact key'
end Sun212496

namespace Sun212496
open Complex Metric Set
noncomputable def pd1 (cs : List GI) (v : ℂ) : ℂ := (pev3 (cs.map gz) v).2.1
noncomputable def pd2 (cs : List GI) (v : ℂ) : ℂ := (pev3 (cs.map gz) v).2.2
theorem hasDerivAt_gpev (cs : List GI) (v : ℂ) : HasDerivAt (gpev cs) (pd1 cs v) v :=
  hasDerivAt_pev _ v
theorem hasDerivAt_pd1 (cs : List GI) (v : ℂ) : HasDerivAt (pd1 cs) (pd2 cs v) v :=
  hasDerivAt_pev3 _ v
theorem pd1_sub_le {a b : ℕ} (hb : 0 < b) (cs : List GI) {x y : ℂ} (hx : ‖x‖ ≤ (a : ℝ) / b)
    (hy : ‖y‖ ≤ (a : ℝ) / b) :
    ‖pd1 cs y - pd1 cs x‖ ≤ ((maj3 a b cs).2.2 : ℝ) * ‖y - x‖ := by
  refine Convex.norm_image_sub_le_of_norm_deriv_le (s := closedBall (0 : ℂ) ((a : ℝ) / b))
    (fun w _ => (hasDerivAt_pd1 cs w).differentiableAt) (fun w hw => ?_) (convex_closedBall _ _)
    (mem_closedBall_zero_iff.mpr hx) (mem_closedBall_zero_iff.mpr hy)
  rw [(hasDerivAt_pd1 cs w).deriv]
  exact (maj3_sound hb cs (mem_closedBall_zero_iff.mp hw)).2.2
theorem gpev_sub_lin_le {a b : ℕ} (hb : 0 < b) (cs : List GI) {x y : ℂ}
    (hx : ‖x‖ ≤ (a : ℝ) / b) (hy : ‖y‖ ≤ (a : ℝ) / b) :
    ‖gpev cs y - gpev cs x - pd1 cs x * (y - x)‖ ≤
      ((maj3 a b cs).2.2 : ℝ) * ‖y - x‖ * ‖y - x‖ := by
  have hd : ∀ w : ℂ, HasDerivAt (fun w => gpev cs w - pd1 cs x * w) (pd1 cs w - pd1 cs x) w := by
    intro w
    have h := (hasDerivAt_gpev cs w).sub ((hasDerivAt_id' w).const_mul (pd1 cs x))
    exact h.congr_deriv (by ring)
  have key := Convex.norm_image_sub_le_of_norm_deriv_le
    (f := fun w => gpev cs w - pd1 cs x * w) (C := ((maj3 a b cs).2.2 : ℝ) * ‖y - x‖)
    (s := closedBall (0 : ℂ) ((a : ℝ) / b) ∩ closedBall x ‖y - x‖) (x := x) (y := y)
    (fun w _ => (hd w).differentiableAt) (fun w hw => ?_)
    ((convex_closedBall _ _).inter (convex_closedBall _ _))
    ⟨mem_closedBall_zero_iff.mpr hx, mem_closedBall_self (norm_nonneg _)⟩
    ⟨mem_closedBall_zero_iff.mpr hy, by rw [mem_closedBall, dist_eq_norm]⟩
  · have e : gpev cs y - gpev cs x - pd1 cs x * (y - x) =
        (gpev cs y - pd1 cs x * y) - (gpev cs x - pd1 cs x * x) := by ring
    rw [e]; exact key
  · rw [(hd w).deriv]
    have h1 := pd1_sub_le hb cs hx (mem_closedBall_zero_iff.mp hw.1)
    have h2 : ‖w - x‖ ≤ ‖y - x‖ := by
      have := hw.2; rwa [mem_closedBall, dist_eq_norm] at this
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
theorem deriv_sub_pd1_le {f : ℂ → ℂ} {cs : List GI} {E : ℕ}
    (hf : ∀ v : ℂ, ‖v‖ ≤ 1 → DifferentiableAt ℂ f v) (hT : TM cs E f) {v : ℂ} (hv : ‖v‖ < 1) :
    ‖deriv f v - pd1 cs v‖ ≤ (E : ℝ) / (1 - ‖v‖) := by
  have hr : 0 < 1 - ‖v‖ := by linarith
  have hsub : ∀ z ∈ closedBall v (1 - ‖v‖), ‖z‖ ≤ 1 := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    have : ‖z‖ ≤ ‖z - v‖ + ‖v‖ := by
      have := norm_add_le (z - v) v
      rwa [sub_add_cancel] at this
    linarith
  have hgd : ∀ z ∈ closedBall v (1 - ‖v‖),
      DifferentiableAt ℂ (fun w => f w - gpev cs w) z := fun z hz =>
    (hf z (hsub z hz)).sub (hasDerivAt_gpev cs z).differentiableAt
  have hcl : DiffContOnCl ℂ (fun w => f w - gpev cs w) (ball v (1 - ‖v‖)) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball v hr.ne']
    exact fun z hz => (hgd z hz).differentiableWithinAt
  have hC : ∀ z ∈ sphere v (1 - ‖v‖), ‖f z - gpev cs z‖ ≤ (E : ℝ) := fun z hz =>
    hT z (hsub z (sphere_subset_closedBall hz))
  have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hcl hC
  have hd : deriv (fun w => f w - gpev cs w) v = deriv f v - pd1 cs v :=
    ((hf v hv.le).hasDerivAt.sub (hasDerivAt_gpev cs v)).deriv
  rwa [hd] at h
theorem deriv_approx {f : ℂ → ℂ} {cs : List GI} {E : ℕ}
    (hf : ∀ v : ℂ, ‖v‖ ≤ 1 → DifferentiableAt ℂ f v) (hT : TM cs E f) {a b : ℕ} (hab : a < b)
    {g v : ℂ} (hg : ‖g‖ ≤ (a : ℝ) / b) (hv : ‖v‖ ≤ (a : ℝ) / b) :
    ‖deriv f v - pd1 cs g‖ ≤ (E : ℝ) * b / ((b : ℝ) - a) + ((maj3 a b cs).2.2 : ℝ) * ‖v - g‖ := by
  have hb : 0 < b := by omega
  have hbr : (0 : ℝ) < b := by exact_mod_cast hb
  have habr : (a : ℝ) < b := by exact_mod_cast hab
  have hv1 : ‖v‖ < 1 := lt_of_le_of_lt hv ((div_lt_one hbr).mpr habr)
  have h1 := deriv_sub_pd1_le hf hT hv1
  have h2 := pd1_sub_le hb cs hg hv
  have h3 : (E : ℝ) / (1 - ‖v‖) ≤ (E : ℝ) * b / ((b : ℝ) - a) := by
    have e : (E : ℝ) * b / ((b : ℝ) - a) = (E : ℝ) / (1 - (a : ℝ) / b) := by
      field_simp
    rw [e]
    apply div_le_div_of_nonneg_left (Nat.cast_nonneg _)
    · rw [sub_pos, div_lt_one hbr]; exact habr
    · linarith
  have e : deriv f v - pd1 cs g = (deriv f v - pd1 cs v) + (pd1 cs v - pd1 cs g) := by ring
  rw [e]
  exact (norm_add_le _ _).trans (by linarith)
theorem zero_free_of_enclosure {f : ℂ → ℂ} {cs : List GI} {E : ℕ} (hT : TM cs E f) {a b : ℕ}
    (hb : 0 < b) (hab : a ≤ b) {m v : ℂ} (hm : ‖m‖ ≤ (a : ℝ) / b) (hv : ‖v‖ ≤ (a : ℝ) / b)
    {h : ℝ} (hvm : ‖v - m‖ ≤ h)
    (hpos : (E : ℝ) + ‖pd1 cs m‖ * h + ((maj3 a b cs).2.2 : ℝ) * h * h < ‖gpev cs m‖) :
    f v ≠ 0 := by
  intro h0
  have hbr : (0 : ℝ) < b := by exact_mod_cast hb
  have hv1 : ‖v‖ ≤ 1 := hv.trans ((div_le_one hbr).mpr (by exact_mod_cast hab))
  have h1 := hT v hv1
  rw [h0, zero_sub, norm_neg] at h1
  have h2 := gpev_sub_lin_le hb cs hm hv
  have hh : 0 ≤ h := (norm_nonneg _).trans hvm
  have hB : (0 : ℝ) ≤ ((maj3 a b cs).2.2 : ℝ) := Nat.cast_nonneg _
  have h3 : ‖gpev cs m‖ ≤ ‖gpev cs v‖ + ‖pd1 cs m‖ * h + ((maj3 a b cs).2.2 : ℝ) * h * h := by
    have e : gpev cs m = gpev cs v - pd1 cs m * (v - m) -
        (gpev cs v - gpev cs m - pd1 cs m * (v - m)) := by ring
    have k1 : ‖pd1 cs m * (v - m)‖ ≤ ‖pd1 cs m‖ * h := by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left hvm (norm_nonneg _)
    have k2 : ((maj3 a b cs).2.2 : ℝ) * ‖v - m‖ * ‖v - m‖ ≤ ((maj3 a b cs).2.2 : ℝ) * h * h := by
      have := mul_le_mul hvm hvm (norm_nonneg _) hh
      nlinarith
    calc ‖gpev cs m‖ = ‖gpev cs v - pd1 cs m * (v - m) -
          (gpev cs v - gpev cs m - pd1 cs m * (v - m))‖ := by rw [← e]
      _ ≤ ‖gpev cs v - pd1 cs m * (v - m)‖ +
          ‖gpev cs v - gpev cs m - pd1 cs m * (v - m)‖ := norm_sub_le _ _
      _ ≤ ‖gpev cs v‖ + ‖pd1 cs m * (v - m)‖ +
          ‖gpev cs v - gpev cs m - pd1 cs m * (v - m)‖ := by
          gcongr; exact norm_sub_le _ _
      _ ≤ _ := by linarith
  linarith
theorem lip_of_deriv_approx {f : ℂ → ℂ} {c : ℂ} {κ : ℝ} {g : ℂ} {η : ℝ}
    (hf : ∀ v ∈ closedBall g η, DifferentiableAt ℂ f v)
    (hd : ∀ v ∈ closedBall g η, ‖deriv f v - c‖ ≤ κ) {x y : ℂ} (hx : x ∈ closedBall g η)
    (hy : y ∈ closedBall g η) : ‖(f y - c * y) - (f x - c * x)‖ ≤ κ * ‖y - x‖ := by
  have hdd : ∀ w ∈ closedBall g η, HasDerivAt (fun w => f w - c * w) (deriv f w - c) w := by
    intro w hw
    have h := (hf w hw).hasDerivAt.sub ((hasDerivAt_id' w).const_mul c)
    exact h.congr_deriv (by ring)
  refine Convex.norm_image_sub_le_of_norm_deriv_le (f := fun w => f w - c * w)
    (fun w hw => (hdd w hw).differentiableAt) (fun w hw => ?_) (convex_closedBall g η) hx hy
  rw [(hdd w hw).deriv]; exact hd w hw
theorem injOn_of_deriv_approx {f : ℂ → ℂ} {c : ℂ} {κ : ℝ} {g : ℂ} {η : ℝ}
    (hf : ∀ v ∈ closedBall g η, DifferentiableAt ℂ f v)
    (hd : ∀ v ∈ closedBall g η, ‖deriv f v - c‖ ≤ κ) (hκ : κ < ‖c‖) :
    InjOn f (closedBall g η) := by
  intro x hx y hy hxy
  by_contra hne
  have h := lip_of_deriv_approx hf hd hx hy
  have e : (f y - c * y) - (f x - c * x) = -(c * (y - x)) := by rw [hxy]; ring
  rw [e, norm_neg, norm_mul] at h
  have hpos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne))
  have : ‖c‖ ≤ κ := le_of_mul_le_mul_right h hpos
  linarith
theorem exists_zero_of_deriv_approx {f : ℂ → ℂ} {c : ℂ} {κ r : ℝ} (hr : 0 ≤ r)
    (hf : ∀ v ∈ closedBall (0 : ℂ) r, DifferentiableAt ℂ f v)
    (hd : ∀ v ∈ closedBall (0 : ℂ) r, ‖deriv f v - c‖ ≤ κ) (hκ : κ < ‖c‖)
    (h0 : ‖f 0‖ ≤ (‖c‖ - κ) * r) :
    ∃ v ∈ closedBall (0 : ℂ) r, f v = 0 ∧ ‖v‖ * (‖c‖ - κ) ≤ ‖f 0‖ := by
  have h0mem : (0 : ℂ) ∈ closedBall (0 : ℂ) r := mem_closedBall_self hr
  have hκ0 : 0 ≤ κ := (norm_nonneg _).trans (hd 0 h0mem)
  have hcpos : 0 < ‖c‖ := lt_of_le_of_lt hκ0 hκ
  have hc : c ≠ 0 := norm_pos_iff.mp hcpos
  have hlip : ∀ x ∈ closedBall (0 : ℂ) r, ∀ y ∈ closedBall (0 : ℂ) r,
      ‖(f y - c * y) - (f x - c * x)‖ ≤ κ * ‖y - x‖ := fun x hx y hy =>
    lip_of_deriv_approx hf hd hx hy
  have hTlip : ∀ x ∈ closedBall (0 : ℂ) r, ∀ y ∈ closedBall (0 : ℂ) r,
      ‖(y - f y / c) - (x - f x / c)‖ ≤ κ / ‖c‖ * ‖y - x‖ := by
    intro x hx y hy
    have e : (y - f y / c) - (x - f x / c) = -((f y - c * y) - (f x - c * x)) / c := by
      field_simp; ring
    rw [e, norm_div, norm_neg, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (hlip x hx y hy) hcpos.le
  have hmaps : MapsTo (fun v => v - f v / c) (closedBall (0 : ℂ) r) (closedBall (0 : ℂ) r) := by
    intro v hv
    rw [mem_closedBall_zero_iff] at hv ⊢
    have h1 := hTlip 0 h0mem v (mem_closedBall_zero_iff.mpr hv)
    rw [sub_zero, zero_sub] at h1
    have h2 : ‖-(f 0 / c)‖ ≤ (‖c‖ - κ) * r / ‖c‖ := by
      rw [norm_neg, norm_div]; exact div_le_div_of_nonneg_right h0 hcpos.le
    have e : v - f v / c = ((v - f v / c) - -(f 0 / c)) + -(f 0 / c) := by ring
    have h3 : κ / ‖c‖ * ‖v‖ ≤ κ / ‖c‖ * r :=
      mul_le_mul_of_nonneg_left hv (div_nonneg hκ0 hcpos.le)
    have h4 : κ / ‖c‖ * r + (‖c‖ - κ) * r / ‖c‖ = r := by field_simp; ring
    calc ‖v - f v / c‖ = ‖((v - f v / c) - -(f 0 / c)) + -(f 0 / c)‖ := by rw [← e]
      _ ≤ ‖(v - f v / c) - -(f 0 / c)‖ + ‖-(f 0 / c)‖ := norm_add_le _ _
      _ ≤ κ / ‖c‖ * r + (‖c‖ - κ) * r / ‖c‖ := by linarith
      _ = r := h4
  have hK : (κ / ‖c‖) < 1 := (div_lt_one hcpos).mpr hκ
  have hcontr : ContractingWith ⟨κ / ‖c‖, div_nonneg hκ0 hcpos.le⟩
      (hmaps.restrict (fun v => v - f v / c) (closedBall (0 : ℂ) r) (closedBall (0 : ℂ) r)) := by
    refine ⟨by exact_mod_cast hK, LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    rw [Subtype.dist_eq, Subtype.dist_eq, MapsTo.val_restrict_apply, MapsTo.val_restrict_apply,
      dist_eq_norm, dist_eq_norm, ← norm_neg, neg_sub, ← norm_neg ((x : ℂ) - y), neg_sub]
    exact hTlip x.1 x.2 y.1 y.2
  obtain ⟨y, hy, hfix, -⟩ := hcontr.exists_fixedPoint' isClosed_closedBall.isComplete hmaps
    h0mem (edist_ne_top _ _)
  have hfy : f y = 0 := by
    have h1 : y - f y / c = y := hfix
    have h2 : f y / c = 0 := by linear_combination -h1
    rcases div_eq_zero_iff.mp h2 with h | h
    · exact h
    · exact absurd h hc
  refine ⟨y, hy, hfy, ?_⟩
  have h5 := hlip 0 h0mem y hy
  rw [hfy, mul_zero, sub_zero, sub_zero, zero_sub] at h5
  have h6 : ‖c‖ * ‖y‖ - ‖f 0‖ ≤ ‖-(c * y) - f 0‖ := by
    have := norm_sub_norm_le (-(c * y)) (f 0)
    rwa [norm_neg, norm_mul] at this
  nlinarith
theorem zeta_reflect {s : ℂ} (h : riemannZeta s = 0) (h0 : 0 < s.re) (h1 : s.re < 1) :
    riemannZeta (1 - (starRingEnd ℂ) s) = 0 := by
  have hc : riemannZeta ((starRingEnd ℂ) s) = 0 := by rw [riemannZeta_conj, h, map_zero]
  have hn : ∀ n : ℕ, (starRingEnd ℂ) s ≠ -(n : ℂ) := by
    intro n hn
    have := congrArg Complex.re hn
    rw [Complex.conj_re, Complex.neg_re, Complex.natCast_re] at this
    have hnn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have h1' : (starRingEnd ℂ) s ≠ 1 := by
    intro h1'
    have := congrArg Complex.re h1'
    rw [Complex.conj_re, Complex.one_re] at this
    linarith
  rw [riemannZeta_one_sub hn h1', hc, mul_zero]
theorem sv_reflect (Tn Td R : ℕ) (v : ℂ) :
    1 - (starRingEnd ℂ) (sv (cellS0 Tn Td) R v) = sv (cellS0 Tn Td) R ((starRingEnd ℂ) v) := by
  simp only [sv, cellS0, map_add, map_mul, map_div₀, map_one, map_ofNat, Complex.conj_I,
    map_natCast]
  ring
theorem sv_re (Tn Td R : ℕ) (v : ℂ) : (sv (cellS0 Tn Td) R v).re = 1 / 2 - v.im / R := by
  unfold sv
  rw [Complex.add_re, cellS0_re, Complex.div_natCast_re, Complex.I_mul_re]
  ring
theorem hasDerivAt_sv (s0 : ℂ) (R : ℕ) (v : ℂ) : HasDerivAt (sv s0 R) (I / (R : ℂ)) v := by
  have h := (((hasDerivAt_id' v).const_mul I).div_const (R : ℂ)).const_add s0
  have e : (fun y : ℂ => s0 + I * y / (R : ℂ)) = sv s0 R := by funext y; rfl
  rw [e] at h
  simpa using h
theorem hasDerivAt_zeta_sv {s0 : ℂ} {R : ℕ} {v : ℂ} (hne : sv s0 R v ≠ 1) (D : ℕ) :
    HasDerivAt (fun w => (D : ℂ) * riemannZeta (sv s0 R w))
      ((D : ℂ) * (deriv riemannZeta (sv s0 R v) * (I / (R : ℂ)))) v := by
  have h1 := (differentiableAt_riemannZeta hne).hasDerivAt
  have h2 := h1.comp v (hasDerivAt_sv s0 R v)
  exact h2.const_mul (D : ℂ)
theorem im_eq_zero_of_injOn {Tn Td R : ℕ} (hR : 0 < R) {g : ℂ} (hg : g.im = 0) {η : ℝ}
    (hη : 2 * (‖g‖ + η) < R)
    (hinj : InjOn (fun w => riemannZeta (sv (cellS0 Tn Td) R w)) (closedBall g η)) {v : ℂ}
    (hv : v ∈ closedBall g η) (hz : riemannZeta (sv (cellS0 Tn Td) R v) = 0) : v.im = 0 := by
  have hRr : (0 : ℝ) < R := by exact_mod_cast hR
  have hgc : (starRingEnd ℂ) g = g := Complex.conj_eq_iff_im.mpr hg
  have hcv : (starRingEnd ℂ) v ∈ closedBall g η := by
    rw [mem_closedBall, dist_eq_norm] at hv ⊢
    have : (starRingEnd ℂ) v - g = (starRingEnd ℂ) (v - g) := by rw [map_sub, hgc]
    rw [this, Complex.norm_conj]; exact hv
  have hvn : ‖v‖ ≤ ‖g‖ + η := by
    rw [mem_closedBall, dist_eq_norm] at hv
    have := norm_add_le (v - g) g
    rw [sub_add_cancel] at this
    linarith
  have him : |v.im| / R < 1 / 2 := by
    rw [div_lt_iff₀ hRr]
    have := Complex.abs_im_le_norm v
    linarith
  have hre := sv_re Tn Td R v
  have h0 : 0 < (sv (cellS0 Tn Td) R v).re := by
    rw [hre]
    have : v.im / R ≤ |v.im| / R := div_le_div_of_nonneg_right (le_abs_self _) hRr.le
    linarith
  have h1 : (sv (cellS0 Tn Td) R v).re < 1 := by
    rw [hre]
    have : -(|v.im| / R) ≤ v.im / R := by
      rw [← neg_div]; exact div_le_div_of_nonneg_right (neg_abs_le _) hRr.le
    linarith
  have hz2 := zeta_reflect hz h0 h1
  rw [sv_reflect] at hz2
  have := hinj hcv hv (by simp only; rw [hz2, hz])
  exact Complex.conj_eq_iff_im.mp this
end Sun212496

namespace Sun212496
open Complex Metric Set
noncomputable def cellF (Tn Td R : ℕ) (v : ℂ) : ℂ := riemannZeta (sv (cellS0 Tn Td) R v)
structure Encl (D R Tn Td : ℕ) (cs : List GI) (E : ℕ) : Prop where
  hD : 0 < D
  hR : 0 < R
  ne1 : ∀ v : ℂ, ‖v‖ ≤ 1 → sv (cellS0 Tn Td) R v ≠ 1
  tm : TM cs E (fun v => (D : ℂ) * cellF Tn Td R v)
theorem Encl.hasDerivAt {D R Tn Td : ℕ} {cs : List GI} {E : ℕ} (h : Encl D R Tn Td cs E) {v : ℂ}
    (hv : ‖v‖ ≤ 1) :
    HasDerivAt (fun w => (D : ℂ) * cellF Tn Td R w)
      ((D : ℂ) * (deriv riemannZeta (sv (cellS0 Tn Td) R v) * (I / (R : ℂ)))) v :=
  hasDerivAt_zeta_sv (h.ne1 v hv) D
theorem Encl.diff {D R Tn Td : ℕ} {cs : List GI} {E : ℕ} (h : Encl D R Tn Td cs E) :
    ∀ v : ℂ, ‖v‖ ≤ 1 → DifferentiableAt ℂ (fun w => (D : ℂ) * cellF Tn Td R w) v :=
  fun _ hv => (h.hasDerivAt hv).differentiableAt
theorem norm_intCast_div_natCast (Mn : ℤ) (Q : ℕ) :
    ‖(Mn : ℂ) / (Q : ℂ)‖ = (Mn.natAbs : ℝ) / Q := by
  rw [norm_div, Complex.norm_intCast, Complex.norm_natCast, Nat.cast_natAbs, Int.cast_abs]
theorem item_dom {a b Q : ℕ} (hQ : 0 < Q) (hb : 0 < b) {Mn : ℤ} {hn : ℕ}
    (hdom : (Mn.natAbs + hn) * b ≤ a * Q) :
    ‖(Mn : ℂ) / (Q : ℂ)‖ ≤ (a : ℝ) / b ∧
      ∀ v : ℂ, ‖v - (Mn : ℂ) / (Q : ℂ)‖ ≤ (hn : ℝ) / Q → ‖v‖ ≤ (a : ℝ) / b := by
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hbr : (0 : ℝ) < b := by exact_mod_cast hb
  have hd : ((Mn.natAbs : ℝ) + hn) * b ≤ a * Q := by exact_mod_cast hdom
  have hsum : (Mn.natAbs : ℝ) / Q + (hn : ℝ) / Q ≤ (a : ℝ) / b := by
    rw [← add_div, div_le_div_iff₀ hQr hbr]; exact hd
  have hn0 : (0 : ℝ) ≤ (hn : ℝ) / Q := by positivity
  refine ⟨?_, fun v hv => ?_⟩
  · rw [norm_intCast_div_natCast]; linarith
  · have := norm_add_le (v - (Mn : ℂ) / (Q : ℂ)) ((Mn : ℂ) / (Q : ℂ))
    rw [sub_add_cancel, norm_intCast_div_natCast] at this
    linarith
def clearChk (cs : List GI) (E a b Q B2 : ℕ) (Mn : ℤ) (hn : ℕ) : Bool :=
  decide ((Mn.natAbs + hn) * b ≤ a * Q ∧
    (E + (bev2 Mn Q cs).1.2) * Q * Q + (n1 (bev2 Mn Q cs).2.1 + (bev2 Mn Q cs).2.2) * hn * Q +
      B2 * hn * hn < nlow (bev2 Mn Q cs).1.1 * Q * Q)
theorem clearChk_sound {f : ℂ → ℂ} {cs : List GI} {E a b Q : ℕ} (hT : TM cs E f) (hQ : 0 < Q)
    (hb : 0 < b) (hab : a ≤ b) {Mn : ℤ} {hn : ℕ}
    (h : clearChk cs E a b Q (maj3 a b cs).2.2 Mn hn = true) {v : ℂ}
    (hv : ‖v - (Mn : ℂ) / (Q : ℂ)‖ ≤ (hn : ℝ) / Q) : f v ≠ 0 := by
  obtain ⟨hdom, hineq⟩ := of_decide_eq_true h
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  obtain ⟨hm, hall⟩ := item_dom hQ hb hdom
  obtain ⟨s1, s2⟩ := bev2_sound Mn hQ cs
  rw [pev3_fst] at s1
  have k1 : ‖pd1 cs ((Mn : ℂ) / (Q : ℂ))‖ ≤
      ((n1 (bev2 Mn Q cs).2.1 + (bev2 Mn Q cs).2.2 : ℕ) : ℝ) := s2.norm_le
  have k2 : (nlow (bev2 Mn Q cs).1.1 : ℝ) - ((bev2 Mn Q cs).1.2 : ℝ) ≤
      ‖gpev cs ((Mn : ℂ) / (Q : ℂ))‖ := by
    have h1 := nlow_le (bev2 Mn Q cs).1.1
    have h2 : ‖gz (bev2 Mn Q cs).1.1‖ ≤ ‖gpev cs ((Mn : ℂ) / (Q : ℂ))‖ +
        ‖gpev cs ((Mn : ℂ) / (Q : ℂ)) - gz (bev2 Mn Q cs).1.1‖ := by
      have := norm_sub_le (gpev cs ((Mn : ℂ) / (Q : ℂ)))
        (gpev cs ((Mn : ℂ) / (Q : ℂ)) - gz (bev2 Mn Q cs).1.1)
      rwa [sub_sub_cancel] at this
    have h3 : ‖gpev cs ((Mn : ℂ) / (Q : ℂ)) - gz (bev2 Mn Q cs).1.1‖ ≤
        ((bev2 Mn Q cs).1.2 : ℝ) := s1
    linarith
  refine zero_free_of_enclosure hT hb hab hm (hall v hv) hv ?_
  have hi : (((E : ℝ) + ((bev2 Mn Q cs).1.2 : ℝ)) * Q * Q +
      ((n1 (bev2 Mn Q cs).2.1 + (bev2 Mn Q cs).2.2 : ℕ) : ℝ) * hn * Q +
        ((maj3 a b cs).2.2 : ℝ) * hn * hn) < (nlow (bev2 Mn Q cs).1.1 : ℝ) * Q * Q := by
    exact_mod_cast hineq
  have hB : (0 : ℝ) ≤ ((maj3 a b cs).2.2 : ℝ) := Nat.cast_nonneg _
  have hh : (0 : ℝ) ≤ (hn : ℝ) / Q := by positivity
  have step : (E : ℝ) + ‖pd1 cs ((Mn : ℂ) / (Q : ℂ))‖ * ((hn : ℝ) / Q) +
        ((maj3 a b cs).2.2 : ℝ) * ((hn : ℝ) / Q) * ((hn : ℝ) / Q) ≤
      (E : ℝ) + ((n1 (bev2 Mn Q cs).2.1 + (bev2 Mn Q cs).2.2 : ℕ) : ℝ) * ((hn : ℝ) / Q) +
        ((maj3 a b cs).2.2 : ℝ) * ((hn : ℝ) / Q) * ((hn : ℝ) / Q) := by
    have := mul_le_mul_of_nonneg_right k1 hh
    linarith
  refine lt_of_le_of_lt step (lt_of_lt_of_le ?_ k2)
  have hQQ : (0 : ℝ) < (Q : ℝ) * Q := by positivity
  rw [← mul_lt_mul_iff_of_pos_right hQQ]
  have e : ((E : ℝ) + ((n1 (bev2 Mn Q cs).2.1 + (bev2 Mn Q cs).2.2 : ℕ) : ℝ) * ((hn : ℝ) / Q) +
        ((maj3 a b cs).2.2 : ℝ) * ((hn : ℝ) / Q) * ((hn : ℝ) / Q)) * ((Q : ℝ) * Q) =
      (E : ℝ) * Q * Q + ((n1 (bev2 Mn Q cs).2.1 + (bev2 Mn Q cs).2.2 : ℕ) : ℝ) * hn * Q +
        ((maj3 a b cs).2.2 : ℝ) * hn * hn := by
    field_simp
  rw [e]
  nlinarith
def holeChk (cs : List GI) (E a b Q B2 : ℕ) (Mn : ℤ) (hn : ℕ) : Bool :=
  decide (a < b ∧ (Mn.natAbs + hn) * b ≤ a * Q ∧
    E * b / (b - a) + 1 + (B2 * hn / Q + 1) + (bev2 Mn Q cs).2.2 < nlow (bev2 Mn Q cs).2.1)
theorem holeChk_sound {f : ℂ → ℂ} {cs : List GI} {E a b Q : ℕ}
    (hf : ∀ v : ℂ, ‖v‖ ≤ 1 → DifferentiableAt ℂ f v) (hT : TM cs E f) (hQ : 0 < Q) {Mn : ℤ}
    {hn : ℕ} (h : holeChk cs E a b Q (maj3 a b cs).2.2 Mn hn = true) :
    InjOn f (closedBall ((Mn : ℂ) / (Q : ℂ)) ((hn : ℝ) / Q)) := by
  obtain ⟨hab, hdom, hineq⟩ := of_decide_eq_true h
  have hb : 0 < b := by omega
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hbr : (0 : ℝ) < b := by exact_mod_cast hb
  have habr : (a : ℝ) < b := by exact_mod_cast hab
  obtain ⟨hm, hall⟩ := item_dom hQ hb hdom
  obtain ⟨-, s2⟩ := bev2_sound Mn hQ cs
  have hball : ∀ v ∈ closedBall ((Mn : ℂ) / (Q : ℂ)) ((hn : ℝ) / Q), ‖v‖ ≤ (a : ℝ) / b := by
    intro v hv
    rw [mem_closedBall, dist_eq_norm] at hv
    exact hall v hv
  have hle1 : (a : ℝ) / b ≤ 1 := (div_le_one hbr).mpr habr.le
  refine injOn_of_deriv_approx (c := pd1 cs ((Mn : ℂ) / (Q : ℂ)))
    (κ := (E : ℝ) * b / ((b : ℝ) - a) + ((maj3 a b cs).2.2 : ℝ) * ((hn : ℝ) / Q))
    (fun v hv => hf v ((hball v hv).trans hle1)) (fun v hv => ?_) ?_
  · have h1 := deriv_approx hf hT hab hm (hball v hv)
    have h2 : ‖v - (Mn : ℂ) / (Q : ℂ)‖ ≤ (hn : ℝ) / Q := by
      rwa [mem_closedBall, dist_eq_norm] at hv
    have := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (maj3 a b cs).2.2)
    linarith
  · have k1 : (nlow (bev2 Mn Q cs).2.1 : ℝ) - ((bev2 Mn Q cs).2.2 : ℝ) ≤
        ‖pd1 cs ((Mn : ℂ) / (Q : ℂ))‖ := by
      have h1 := nlow_le (bev2 Mn Q cs).2.1
      have h2 : ‖gz (bev2 Mn Q cs).2.1‖ ≤ ‖pd1 cs ((Mn : ℂ) / (Q : ℂ))‖ +
          ‖pd1 cs ((Mn : ℂ) / (Q : ℂ)) - gz (bev2 Mn Q cs).2.1‖ := by
        have := norm_sub_le (pd1 cs ((Mn : ℂ) / (Q : ℂ)))
          (pd1 cs ((Mn : ℂ) / (Q : ℂ)) - gz (bev2 Mn Q cs).2.1)
        rwa [sub_sub_cancel] at this
      have h3 : ‖pd1 cs ((Mn : ℂ) / (Q : ℂ)) - gz (bev2 Mn Q cs).2.1‖ ≤
          ((bev2 Mn Q cs).2.2 : ℝ) := s2
      linarith
    refine lt_of_lt_of_le ?_ k1
    have hi : (((E * b / (b - a) + 1 + ((maj3 a b cs).2.2 * hn / Q + 1) +
        (bev2 Mn Q cs).2.2 : ℕ)) : ℝ) < (nlow (bev2 Mn Q cs).2.1 : ℝ) := by
      exact_mod_cast hineq
    have q1 := real_div_le_nat_div_succ (E * b) (by omega : 0 < b - a)
    have q2 := real_div_le_nat_div_succ ((maj3 a b cs).2.2 * hn) hQ
    have e1 : ((b - a : ℕ) : ℝ) = (b : ℝ) - a := by
      rw [Nat.cast_sub hab.le]
    rw [e1] at q1
    have e2 : ((maj3 a b cs).2.2 : ℝ) * ((hn : ℝ) / Q) =
        (((maj3 a b cs).2.2 * hn : ℕ) : ℝ) / Q := by push_cast; ring
    rw [e2]
    push_cast at hi q1 q2 ⊢
    linarith
def coverEnd : ℤ → List (ℤ × ℕ × Bool) → ℤ
  | cur, [] => cur
  | cur, it :: its =>
    if it.1 - (it.2.1 : ℤ) ≤ cur then coverEnd (max cur (it.1 + (it.2.1 : ℤ))) its
    else coverEnd cur its
theorem cover_sound (its : List (ℤ × ℕ × Bool)) :
    ∀ (lo : ℤ) (x : ℝ), (lo : ℝ) < x → x ≤ (coverEnd lo its : ℝ) →
      ∃ it ∈ its, |x - (it.1 : ℝ)| ≤ (it.2.1 : ℝ) := by
  induction its with
  | nil =>
    intro lo x h1 h2
    simp only [coverEnd] at h2
    linarith
  | cons it its ih =>
    intro lo x h1 h2
    unfold coverEnd at h2
    split_ifs at h2 with hc
    · by_cases hx : x ≤ (it.1 : ℝ) + (it.2.1 : ℝ)
      · refine ⟨it, List.mem_cons_self, ?_⟩
        have hc' : (it.1 : ℝ) - (it.2.1 : ℝ) ≤ (lo : ℝ) := by exact_mod_cast hc
        rw [abs_le]; constructor <;> linarith
      · replace hx := not_le.mp hx
        have hmax : ((max lo (it.1 + (it.2.1 : ℤ)) : ℤ) : ℝ) < x := by
          rw [Int.cast_max]
          push_cast
          exact max_lt h1 hx
        obtain ⟨it', hmem, hit⟩ := ih _ x hmax h2
        exact ⟨it', List.mem_cons_of_mem _ hmem, hit⟩
    · obtain ⟨it', hmem, hit⟩ := ih lo x h1 h2
      exact ⟨it', List.mem_cons_of_mem _ hmem, hit⟩
def itemChk (cs : List GI) (E a b Q B2 : ℕ) (it : ℤ × ℕ × Bool) : Bool :=
  if it.2.2 then holeChk cs E a b Q B2 it.1 it.2.1 else clearChk cs E a b Q B2 it.1 it.2.1
def coverChk (cs : List GI) (E a b Q W : ℕ) (its : List (ℤ × ℕ × Bool)) : Bool :=
  decide (0 < Q ∧ a < b) && its.all (itemChk cs E a b Q (maj3 a b cs).2.2) &&
    decide ((W : ℤ) ≤ coverEnd (-(W : ℤ) - 1) its)
theorem coverChk_sound {f : ℂ → ℂ} {cs : List GI} {E a b Q W : ℕ}
    {its : List (ℤ × ℕ × Bool)} (hf : ∀ v : ℂ, ‖v‖ ≤ 1 → DifferentiableAt ℂ f v)
    (hT : TM cs E f) (h : coverChk cs E a b Q W its = true) :
    (∀ x : ℝ, |x| * Q ≤ W → f (x : ℂ) = 0 →
        ∃ it ∈ its, it.2.2 = true ∧ |x * Q - (it.1 : ℝ)| ≤ (it.2.1 : ℝ)) ∧
      ∀ it ∈ its, it.2.2 = true →
        InjOn f (closedBall ((it.1 : ℂ) / (Q : ℂ)) ((it.2.1 : ℝ) / Q)) := by
  unfold coverChk at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨hQ, hab⟩ := of_decide_eq_true h1
  have h3' : (W : ℤ) ≤ coverEnd (-(W : ℤ) - 1) its := of_decide_eq_true h3
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hall : ∀ it ∈ its, itemChk cs E a b Q (maj3 a b cs).2.2 it = true :=
    List.all_eq_true.mp h2
  refine ⟨fun x hx h0 => ?_, fun it hit hh => ?_⟩
  · have hx' := abs_le.mp (show |x * Q| ≤ (W : ℝ) by rwa [abs_mul, abs_of_pos hQr])
    have hlo : ((-(W : ℤ) - 1 : ℤ) : ℝ) < x * Q := by push_cast; linarith
    have hhi : x * Q ≤ (coverEnd (-(W : ℤ) - 1) its : ℝ) := by
      have : ((W : ℤ) : ℝ) ≤ (coverEnd (-(W : ℤ) - 1) its : ℝ) := by exact_mod_cast h3'
      push_cast at this; linarith
    obtain ⟨it, hmem, hit⟩ := cover_sound its _ _ hlo hhi
    refine ⟨it, hmem, ?_, hit⟩
    by_contra hnh
    have hchk := hall it hmem
    unfold itemChk at hchk
    rw [if_neg hnh] at hchk
    have hv : ‖(x : ℂ) - (it.1 : ℂ) / (Q : ℂ)‖ ≤ (it.2.1 : ℝ) / Q := by
      have hQc : (Q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hQ.ne'
      have e : (x : ℂ) - (it.1 : ℂ) / (Q : ℂ) = (((x * Q - (it.1 : ℝ)) / Q : ℝ) : ℂ) := by
        push_cast; field_simp
      rw [e, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hQr]
      exact div_le_div_of_nonneg_right hit hQr.le
    exact clearChk_sound hT hQ (by omega) hab.le hchk hv h0
  · have hchk := hall it hit
    unfold itemChk at hchk
    rw [if_pos hh] at hchk
    exact holeChk_sound hf hT hQ hchk
structure CP where
  R : ℕ
  d : ℕ
  N : ℕ
  Tn : ℕ
  Td : ℕ
  K : ℕ
  ms : ℕ
  fuel : ℕ
  q : List GI
  a : ℕ
  b : ℕ
  Q : ℕ
  W : ℕ
  items : List (ℤ × ℕ × Bool)
def coarseChk (D : ℕ) (logs : List (ℕ × ℤ × ℕ)) (bs : List (ℤ × ℕ)) (bbn bbd M : ℕ) (c : CP) :
    Bool :=
  match zetaTM D c.R c.d c.N M c.Tn c.Td c.K c.ms c.fuel logs bs bbn bbd c.q with
  | none => false
  | some r => coverChk r.1 r.2 c.a c.b c.Q c.W c.items
theorem rho_eq_sv (Tn Td : ℕ) {R : ℕ} (hR : 0 < R) (t : ℝ) :
    rho t = sv (cellS0 Tn Td) R (((t - (Tn : ℝ) / Td) * R : ℝ) : ℂ) := by
  have hRc : (R : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hR.ne'
  unfold rho sv cellS0
  push_cast
  field_simp
  ring
theorem coarseChk_sound {D : ℕ} {logs : List (ℕ × ℤ × ℕ)} {bs : List (ℤ × ℕ)} {bbn bbd M : ℕ}
    {c : CP} (hlogs : ∀ x ∈ logs, LogValid D x) (hbs : BernList 2 bs)
    (hbb : betaB M / (M.factorial : ℝ) ≤ (bbn : ℝ) / bbd)
    (h : coarseChk D logs bs bbn bbd M c = true) :
    0 < c.R ∧ 0 < c.Q ∧
    (∀ t : ℝ, |t - (c.Tn : ℝ) / c.Td| * (c.R * c.Q) ≤ c.W → riemannZeta (rho t) = 0 →
        ∃ it ∈ c.items, it.2.2 = true ∧
          |(t - (c.Tn : ℝ) / c.Td) * (c.R * c.Q) - (it.1 : ℝ)| ≤ (it.2.1 : ℝ)) ∧
      ∀ it ∈ c.items, it.2.2 = true →
        InjOn riemannZeta (closedBall (rho ((c.Tn : ℝ) / c.Td + (it.1 : ℝ) / (c.R * c.Q)))
          ((it.2.1 : ℝ) / (c.R * c.Q))) := by
  unfold coarseChk at h
  cases hz : zetaTM D c.R c.d c.N M c.Tn c.Td c.K c.ms c.fuel logs bs bbn bbd c.q with
  | none => rw [hz] at h; exact absurd h (by simp)
  | some r =>
    rw [hz] at h
    simp only at h
    obtain ⟨hD, hR, hne, hT⟩ := zetaTM_sound hlogs hbs hbb (cs := r.1) (E := r.2) hz
    have hE : Encl D c.R c.Tn c.Td r.1 r.2 := ⟨hD, hR, hne, hT⟩
    have hQ : 0 < c.Q := by
      unfold coverChk at h
      rw [Bool.and_eq_true, Bool.and_eq_true] at h
      exact (of_decide_eq_true h.1.1).1
    obtain ⟨g1, g2⟩ := coverChk_sound hE.diff hE.tm h
    have hDc : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
    have hRr : (0 : ℝ) < c.R := by exact_mod_cast hR
    have hQr : (0 : ℝ) < c.Q := by exact_mod_cast hQ
    have hRc : (c.R : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hR.ne'
    refine ⟨hR, hQ, fun t ht h0 => ?_, fun it hit hh => ?_⟩
    · have hx : |(t - (c.Tn : ℝ) / c.Td) * c.R| * c.Q ≤ c.W := by
        rw [abs_mul, abs_of_pos hRr, mul_assoc]; exact ht
      have hf0 : (D : ℂ) * cellF c.Tn c.Td c.R (((t - (c.Tn : ℝ) / c.Td) * c.R : ℝ) : ℂ) = 0 := by
        unfold cellF
        rw [← rho_eq_sv c.Tn c.Td hR t, h0, mul_zero]
      obtain ⟨it, hmem, hh, hit⟩ := g1 _ hx hf0
      refine ⟨it, hmem, hh, ?_⟩
      rwa [mul_assoc] at hit
    · have hinj := g2 it hit hh
      intro s1 hs1 s2 hs2 heq
      have key : ∀ s : ℂ, s ∈ closedBall (rho ((c.Tn : ℝ) / c.Td + (it.1 : ℝ) / (c.R * c.Q)))
          ((it.2.1 : ℝ) / (c.R * c.Q)) →
          (-I * (c.R : ℂ) * (s - cellS0 c.Tn c.Td)) ∈
              closedBall ((it.1 : ℂ) / (c.Q : ℂ)) ((it.2.1 : ℝ) / c.Q) ∧
            sv (cellS0 c.Tn c.Td) c.R (-I * (c.R : ℂ) * (s - cellS0 c.Tn c.Td)) = s := by
        intro s hs
        constructor
        · rw [mem_closedBall, dist_eq_norm] at hs ⊢
          have e : -I * (c.R : ℂ) * (s - cellS0 c.Tn c.Td) - (it.1 : ℂ) / (c.Q : ℂ) =
              -I * (c.R : ℂ) * (s - rho ((c.Tn : ℝ) / c.Td + (it.1 : ℝ) / (c.R * c.Q))) := by
            have hQc : (c.Q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hQ.ne'
            unfold rho cellS0
            push_cast
            field_simp
            ring_nf
            rw [Complex.I_sq]
            ring
          rw [e, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_natCast]
          have : (c.R : ℝ) * ((it.2.1 : ℝ) / (c.R * c.Q)) = (it.2.1 : ℝ) / c.Q := by
            field_simp
          rw [← this]
          exact mul_le_mul_of_nonneg_left hs hRr.le
        · unfold sv
          field_simp
          ring_nf
          rw [Complex.I_sq]
          ring
      obtain ⟨m1, e1⟩ := key s1 hs1
      obtain ⟨m2, e2⟩ := key s2 hs2
      have hv := hinj m1 m2 (by
        simp only [cellF]
        rw [e1, e2, heq])
      have := congrArg (sv (cellS0 c.Tn c.Td) c.R) hv
      rwa [e1, e2] at this
end Sun212496

namespace Sun212496
open Complex Metric Set
theorem int_div_err (x : ℤ) {K : ℕ} (hK : 0 < K) :
    |(x : ℝ) / K - ((x / (K : ℤ) : ℤ) : ℝ)| ≤ 1 := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have h1 := Int.emod_add_mul_ediv x K
  have h2 := Int.emod_nonneg x (by exact_mod_cast hK.ne' : (K : ℤ) ≠ 0)
  have h3 := Int.emod_lt_of_pos x (by exact_mod_cast hK : (0 : ℤ) < K)
  have h1' : (x : ℝ) = ((x % (K : ℤ) : ℤ) : ℝ) + K * ((x / (K : ℤ) : ℤ) : ℝ) := by
    exact_mod_cast h1.symm
  have h2' : (0 : ℝ) ≤ ((x % (K : ℤ) : ℤ) : ℝ) := by exact_mod_cast h2
  have h3' : ((x % (K : ℤ) : ℤ) : ℝ) < K := by exact_mod_cast h3
  have e : (x : ℝ) / K - ((x / (K : ℤ) : ℤ) : ℝ) = ((x % (K : ℤ) : ℤ) : ℝ) / K := by
    field_simp; linarith
  rw [e, abs_of_nonneg (by positivity), div_le_one hKr]
  exact h3'.le
theorem abs_mul_le_div {δ c L : ℝ} (hδ : |δ| ≤ 1 / L) : |c * δ| ≤ |c| / L := by
  rw [abs_mul]
  calc |c| * |δ| ≤ |c| * (1 / L) := mul_le_mul_of_nonneg_left hδ (abs_nonneg c)
    _ = |c| / L := by ring
def binv (D : ℕ) (x : Ball) (u : GI) : Option Ball :=
  if (bmul D x (u, 0)).2 + n1 (gadd (bmul D x (u, 0)).1 (gneg ((D : ℤ), 0))) < D then
    some (u, n1 u * ((bmul D x (u, 0)).2 + n1 (gadd (bmul D x (u, 0)).1 (gneg ((D : ℤ), 0)))) /
      (D - ((bmul D x (u, 0)).2 + n1 (gadd (bmul D x (u, 0)).1 (gneg ((D : ℤ), 0))))) + 1)
  else none
theorem binv_sound {D : ℕ} (hD : 0 < D) {x y : Ball} {u : GI} {W : ℂ} (hx : Rp D x W)
    (h : binv D x u = some y) : W ≠ 0 ∧ Rp D y (1 / W) := by
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hDc : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  have hu : Rp D (u, 0) (gz u / (D : ℂ)) := by
    unfold Rp Ap
    have : (D : ℂ) * (gz u / (D : ℂ)) = gz u := by field_simp
    simp [this]
  have hP := hx.mul hD hu
  unfold binv at h
  generalize bmul D x (u, 0) = P at hP h
  split_ifs at h with hε
  have hy := Option.some.inj h
  unfold Rp Ap at hP
  have e1 : (D : ℂ) * (W * (gz u / (D : ℂ))) = W * gz u := by field_simp
  rw [e1] at hP
  generalize hεd : P.2 + n1 (gadd P.1 (gneg ((D : ℤ), 0))) = ε at hε hy
  have hθ : ‖W * gz u - (D : ℂ)‖ ≤ (ε : ℝ) := by
    have k := norm_gz_le (gadd P.1 (gneg ((D : ℤ), 0)))
    rw [gz_gadd, gz_gneg] at k
    have e2 : gz ((D : ℤ), 0) = (D : ℂ) := by simp [gz]
    rw [e2] at k
    have e3 : W * gz u - (D : ℂ) = (W * gz u - gz P.1) + (gz P.1 + -(D : ℂ)) := by ring
    rw [e3, ← hεd]; push_cast
    exact (norm_add_le _ _).trans (add_le_add hP k)
  have hεr : (ε : ℝ) < D := by exact_mod_cast hε
  have hlow : (D : ℝ) - ε ≤ ‖W‖ * ‖gz u‖ := by
    rw [← norm_mul]
    have k := norm_add_le ((D : ℂ) - W * gz u) (W * gz u)
    rw [sub_add_cancel, Complex.norm_natCast, norm_sub_rev] at k
    linarith
  have hW : W ≠ 0 := by
    intro h0
    rw [h0, norm_zero, zero_mul] at hlow
    linarith
  refine ⟨hW, ?_⟩
  have hWpos : 0 < ‖W‖ := norm_pos_iff.mpr hW
  rw [← hy]
  unfold Rp Ap
  dsimp only
  have e4 : (D : ℂ) * (1 / W) - gz u = ((D : ℂ) - W * gz u) / W := by field_simp
  rw [e4, norm_div, div_le_iff₀ hWpos, norm_sub_rev]
  refine hθ.trans ?_
  have hDε : 0 < D - ε := by omega
  have q := real_div_le_nat_div_succ (n1 u * ε) hDε
  generalize n1 u * ε / (D - ε) = B at q ⊢
  have hc : ((D - ε : ℕ) : ℝ) = (D : ℝ) - ε := by rw [Nat.cast_sub hε.le]
  rw [hc, div_le_iff₀ (by linarith)] at q
  push_cast at q ⊢
  have t1 : (D : ℝ) - ε ≤ ‖W‖ * (n1 u : ℝ) :=
    hlow.trans (mul_le_mul_of_nonneg_left (norm_gz_le u) hWpos.le)
  have t2 := mul_le_mul_of_nonneg_left t1 (Nat.cast_nonneg ε : (0 : ℝ) ≤ ε)
  have t3 := mul_le_mul_of_nonneg_left q hWpos.le
  have t4 : (ε : ℝ) * ((D : ℝ) - ε) ≤ ((B : ℝ) + 1) * ‖W‖ * ((D : ℝ) - ε) := by linarith
  exact le_of_mul_le_mul_right t4 (by linarith)
def bmulU (D : ℕ) (x : Ball) : Ball := (gdiv (gmul x.1 x.1) D, x.2 * (2 * D + x.2) / D + 3)
theorem bmulU_sound {D : ℕ} (hD : 0 < D) {x : Ball} {w : ℂ} (hx : Rp D x w) (hw : ‖w‖ = 1) :
    Rp D (bmulU D x) (w * w) := by
  have hDc : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  unfold Rp at *
  have hn : ‖(D : ℂ) * w‖ = (D : ℝ) := by rw [norm_mul, hw, mul_one, Complex.norm_natCast]
  have h1 : ‖(D : ℂ) * w - gz x.1‖ ≤ (x.2 : ℝ) := hx
  have h2 : ‖(D : ℂ) * w + gz x.1‖ ≤ 2 * (D : ℝ) + x.2 := by
    have e : (D : ℂ) * w + gz x.1 = 2 * ((D : ℂ) * w) - ((D : ℂ) * w - gz x.1) := by ring
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, hn]
    norm_num
    linarith
  have hA : Ap (gmul x.1 x.1) (x.2 * (2 * D + x.2)) ((D : ℂ) * w * ((D : ℂ) * w)) := by
    unfold Ap
    rw [gz_gmul]
    have e : (D : ℂ) * w * ((D : ℂ) * w) - gz x.1 * gz x.1 =
        ((D : ℂ) * w - gz x.1) * ((D : ℂ) * w + gz x.1) := by ring
    rw [e, norm_mul]
    push_cast
    exact mul_le_mul h1 h2 (norm_nonneg _) (Nat.cast_nonneg _)
  have e : (D : ℂ) * (w * w) = (D : ℂ) * w * ((D : ℂ) * w) / (D : ℂ) := by field_simp
  rw [e]
  exact hA.div hD
def bsqU (D : ℕ) : ℕ → Ball → Ball
  | 0, b => b
  | m + 1, b => bsqU D m (bmulU D b)
theorem bsqU_sound {D : ℕ} (hD : 0 < D) :
    ∀ (m : ℕ) (b : Ball) (w : ℂ), Rp D b w → ‖w‖ = 1 → Rp D (bsqU D m b) (w ^ (2 ^ m)) := by
  intro m
  induction m with
  | zero => intro b w h _; simpa [bsqU] using h
  | succ m ih =>
    intro b w h hw
    have := ih _ _ (bmulU_sound hD h hw) (by rw [norm_mul, hw, mul_one])
    rw [← pow_two, ← pow_mul, ← pow_succ'] at this
    exact this
def bexpI (D K m : ℕ) (x : Ball) : Option Ball :=
  match bexp D K 0 (bdivN x (2 ^ m)) with
  | none => none
  | some y => some (bsqU D m y)
theorem bexpI_sound {D K m : ℕ} (hD : 0 < D) (hK : 0 < K) {x y : Ball} {t : ℝ}
    (hx : Rp D x (I * (t : ℂ))) (h : bexpI D K m x = some y) : Rp D y (cexp (I * (t : ℂ))) := by
  unfold bexpI at h
  cases h0 : bexp D K 0 (bdivN x (2 ^ m)) with
  | none => rw [h0] at h; exact absurd h (by simp)
  | some y0 =>
    rw [h0] at h
    have hy := Option.some.inj h
    have h2m : 0 < 2 ^ m := Nat.pos_of_ne_zero (by positivity)
    have h1 := bexp_sound hD hK (hx.divN h2m) h0
    have e1 : I * (t : ℂ) / ((2 ^ m : ℕ) : ℂ) = ((t / (2 ^ m : ℕ) : ℝ) : ℂ) * I := by
      push_cast; ring
    have hn : ‖cexp (I * (t : ℂ) / ((2 ^ m : ℕ) : ℂ))‖ = 1 := by
      rw [e1]; exact Complex.norm_exp_ofReal_mul_I _
    have h2 := bsqU_sound hD m y0 _ h1 hn
    rw [← Complex.exp_nat_mul] at h2
    have e2 : ((2 ^ m : ℕ) : ℂ) * (I * (t : ℂ) / ((2 ^ m : ℕ) : ℂ)) = I * (t : ℂ) := by
      have : ((2 ^ m : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr h2m.ne'
      field_simp
    rw [e2] at h2
    rw [← hy]
    exact h2
theorem fine_zero {D R Tn Td : ℕ} {cs : List GI} {E : ℕ} (hE : Encl D R Tn Td cs E)
    (hR : 2 ≤ R) {κ : ℕ} (hκ : 2 * E + (maj3 1 2 cs).2.2 / 2 + 1 ≤ κ)
    (h1 : κ + (bev2 0 1 cs).2.2 < nlow (bev2 0 1 cs).2.1)
    (h2 : 2 * (n1 (bev2 0 1 cs).1.1 + (bev2 0 1 cs).1.2 + E) ≤
      nlow (bev2 0 1 cs).2.1 - (bev2 0 1 cs).2.2 - κ) :
    ∃ x : ℝ, |x| * ((nlow (bev2 0 1 cs).2.1 - (bev2 0 1 cs).2.2 - κ : ℕ) : ℝ) ≤
          ((n1 (bev2 0 1 cs).1.1 + (bev2 0 1 cs).1.2 + E : ℕ) : ℝ) ∧
        riemannZeta (sv (cellS0 Tn Td) R (x : ℂ)) = 0 ∧
        Ap (bev2 0 1 cs).2.1 ((bev2 0 1 cs).2.2 + κ)
          ((D : ℂ) * (deriv riemannZeta (sv (cellS0 Tn Td) R (x : ℂ)) * (I / (R : ℂ)))) := by
  obtain ⟨s1, s2⟩ := bev2_sound 0 (Md := 1) one_pos cs
  have z0 : ((0 : ℤ) : ℂ) / ((1 : ℕ) : ℂ) = 0 := by simp
  rw [z0] at s1 s2
  rw [pev3_fst] at s1
  generalize bev2 0 1 cs = bv at *
  have s1' : ‖gpev cs 0 - gz bv.1.1‖ ≤ (bv.1.2 : ℝ) := s1
  have s2' : ‖pd1 cs 0 - gz bv.2.1‖ ≤ (bv.2.2 : ℝ) := s2
  have hT := hE.tm
  have hf := hE.diff
  have hDc : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hE.hD.ne'
  have hκr : 2 * (E : ℝ) + ((maj3 1 2 cs).2.2 : ℝ) / 2 ≤ (κ : ℝ) := by
    have q := real_div_le_nat_div_succ (maj3 1 2 cs).2.2 (by norm_num : 0 < 2)
    have : ((2 * E + (maj3 1 2 cs).2.2 / 2 + 1 : ℕ) : ℝ) ≤ (κ : ℝ) := by exact_mod_cast hκ
    push_cast at this q
    linarith
  have hd : ∀ v ∈ closedBall (0 : ℂ) (1 / 2),
      ‖deriv (fun w => (D : ℂ) * cellF Tn Td R w) v - pd1 cs 0‖ ≤ (κ : ℝ) := by
    intro v hv
    rw [mem_closedBall, dist_zero_right] at hv
    have h := deriv_approx hf hT (a := 1) (b := 2) (by norm_num) (g := 0) (v := v)
      (by simp) (by simpa using hv)
    rw [sub_zero] at h
    have hB : (0 : ℝ) ≤ ((maj3 1 2 cs).2.2 : ℝ) := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_left hv hB
    have e : (E : ℝ) * ((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) = 2 * E := by
      push_cast; ring
    rw [e] at h
    linarith
  have hcl : (nlow bv.2.1 : ℝ) - (bv.2.2 : ℝ) ≤ ‖pd1 cs 0‖ := by
    have k1 := nlow_le bv.2.1
    have k2 : ‖gz bv.2.1‖ ≤ ‖pd1 cs 0‖ + ‖pd1 cs 0 - gz bv.2.1‖ := by
      have := norm_sub_le (pd1 cs 0) (pd1 cs 0 - gz bv.2.1)
      rwa [sub_sub_cancel] at this
    linarith
  have h1r : (κ : ℝ) + (bv.2.2 : ℝ) < (nlow bv.2.1 : ℝ) := by exact_mod_cast h1
  have hκc : (κ : ℝ) < ‖pd1 cs 0‖ := by linarith
  have hxd : ((nlow bv.2.1 - bv.2.2 - κ : ℕ) : ℝ) = (nlow bv.2.1 : ℝ) - bv.2.2 - κ := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  have hf0 : ‖(D : ℂ) * cellF Tn Td R 0‖ ≤ ((n1 bv.1.1 + bv.1.2 + E : ℕ) : ℝ) := by
    have a1 : ‖(D : ℂ) * cellF Tn Td R 0 - gpev cs 0‖ ≤ (E : ℝ) := hT 0 (by simp)
    have a2 : ‖gpev cs 0‖ ≤ ((n1 bv.1.1 + bv.1.2 : ℕ) : ℝ) := Ap.norm_le s1
    have a3 : ‖(D : ℂ) * cellF Tn Td R 0‖ ≤
        ‖(D : ℂ) * cellF Tn Td R 0 - gpev cs 0‖ + ‖gpev cs 0‖ := by
      have := norm_add_le ((D : ℂ) * cellF Tn Td R 0 - gpev cs 0) (gpev cs 0)
      rwa [sub_add_cancel] at this
    push_cast at a2 ⊢
    linarith
  have h2r : 2 * ((n1 bv.1.1 + bv.1.2 + E : ℕ) : ℝ) ≤ ((nlow bv.2.1 - bv.2.2 - κ : ℕ) : ℝ) := by
    exact_mod_cast h2
  have h0 : ‖(fun w => (D : ℂ) * cellF Tn Td R w) 0‖ ≤ (‖pd1 cs 0‖ - (κ : ℝ)) * (1 / 2) := by
    rw [hxd] at h2r
    have : ‖(D : ℂ) * cellF Tn Td R 0‖ ≤ (‖pd1 cs 0‖ - (κ : ℝ)) * (1 / 2) := by linarith
    exact this
  have hfd : ∀ v ∈ closedBall (0 : ℂ) (1 / 2),
      DifferentiableAt ℂ (fun w => (D : ℂ) * cellF Tn Td R w) v := by
    intro v hv
    rw [mem_closedBall, dist_zero_right] at hv
    exact hf v (by linarith)
  obtain ⟨v, hv, hfv, hvb⟩ := exists_zero_of_deriv_approx (by norm_num) hfd hd hκc h0
  have hinj : InjOn (fun w => riemannZeta (sv (cellS0 Tn Td) R w))
      (closedBall (0 : ℂ) (1 / 2)) := by
    have hi := injOn_of_deriv_approx hfd hd hκc
    intro a ha b hb hab
    refine hi ha hb ?_
    have hab' : riemannZeta (sv (cellS0 Tn Td) R a) = riemannZeta (sv (cellS0 Tn Td) R b) := hab
    show (D : ℂ) * cellF Tn Td R a = (D : ℂ) * cellF Tn Td R b
    unfold cellF
    rw [hab']
  have hz : riemannZeta (sv (cellS0 Tn Td) R v) = 0 := by
    have : (D : ℂ) * riemannZeta (sv (cellS0 Tn Td) R v) = 0 := hfv
    exact (mul_eq_zero.mp this).resolve_left hDc
  have hRr : (2 : ℝ) ≤ R := by exact_mod_cast hR
  have him : v.im = 0 := im_eq_zero_of_injOn hE.hR (g := 0) (by simp) (η := 1 / 2)
    (by rw [norm_zero]; linarith) hinj hv hz
  have hvx : v = ((v.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [him])
  have hv1 : ‖v‖ ≤ 1 := by
    rw [mem_closedBall, dist_zero_right] at hv; linarith
  have hn : ‖v‖ = |v.re| := by
    conv_lhs => rw [hvx]
    rw [Complex.norm_real, Real.norm_eq_abs]
  refine ⟨v.re, ?_, ?_, ?_⟩
  · rw [hxd, ← hn]
    have t := mul_le_mul_of_nonneg_left
      (show (nlow bv.2.1 : ℝ) - bv.2.2 - κ ≤ ‖pd1 cs 0‖ - κ by linarith) (norm_nonneg v)
    have hvb' : ‖v‖ * (‖pd1 cs 0‖ - (κ : ℝ)) ≤ ‖(D : ℂ) * cellF Tn Td R 0‖ := hvb
    linarith
  · rw [← hvx]; exact hz
  · rw [← hvx]
    have hder := (hE.hasDerivAt hv1).deriv
    have hdv := hd v hv
    unfold Ap
    rw [← hder]
    have e : deriv (fun w => (D : ℂ) * cellF Tn Td R w) v - gz bv.2.1 =
        (deriv (fun w => (D : ℂ) * cellF Tn Td R w) v - pd1 cs 0) + (pd1 cs 0 - gz bv.2.1) := by
      ring
    rw [e]
    push_cast
    exact (norm_add_le _ _).trans (by linarith)
structure FG where
  D : ℕ
  R : ℕ
  d : ℕ
  N : ℕ
  M : ℕ
  K : ℕ
  ms : ℕ
  fuel : ℕ
  Td : ℕ
  Dl : ℕ
  Yn : ℤ
  Yd : ℕ
  TTn : ℕ
  TTd : ℕ
  Ke : ℕ
  me : ℕ
  logs : List (ℕ × ℤ × ℕ)
  bs : List (ℤ × ℕ)
  bbn : ℕ
  bbd : ℕ
structure FP where
  Tn : ℕ
  q : List GI
  u : GI
  lo : ℤ
  v : GI
def kap (E B2 : ℕ) : ℕ := 2 * E + B2 / 2 + 1
def rhoBall (g : FG) (p : FP) : Ball := (scOf g.D p.Tn g.Td, 2 + (g.D / g.Dl + 1))
def centre : List GI → ℕ → Ball
  | [], e => ((0,0),e)
  | c::cs, e => (c,e+l1 cs)
theorem centre_ok {cs : List GI} {E : ℕ} {F : ℂ → ℂ} (h : TM cs E F) {v : ℂ} (hv : ‖v‖ ≤ 1) :
    Ap (centre cs E).1 (centre cs E).2 (F v) := by
  have hh := h v hv
  cases cs with
  | nil => simpa [centre, Ap, gz] using hh
  | cons c cs =>
    rw [gpev_cons] at hh
    have hm := (norm_mul_le v (gpev cs v)).trans (mul_le_mul hv (norm_gpev_le cs hv)
      (norm_nonneg _) zero_le_one)
    rw [one_mul] at hm
    simp only [centre, Ap, Nat.cast_add]
    have he : F v - gz c = F v - (gz c + v * gpev cs v) + v * gpev cs v := by ring
    rw [he]
    exact (norm_add_le _ _).trans (add_le_add hh hm)
def dbl (g : FG) (p : FP) : GI :=
  ((g.D:ℤ), ((2*p.Tn*g.D/g.Td : ℕ) : ℤ))

/- 在两倍零点处计算 ζ 值的包围区间。 -/
def value2 (g : FG) (p : FP) : Option Ball :=
  let sc := dbl g p
  let tab := mkTable g.D g.K g.ms sc 2 g.logs
  (findP g.N tab).bind fun qN =>
    (zetaFin g.D g.R 0 g.N g.M g.bbn g.bbd g.bs [p.v] sc
      (mainSum g.D g.R 0 g.N g.fuel tab) qN).map fun r => centre r.1 r.2
theorem value2_ok {g : FG} {p : FP} {b : Ball} {γ : ℝ}
    (hlogs : ∀ x ∈ g.logs, LogValid g.D x) (hbs : BernList 2 g.bs)
    (hbb : betaB g.M / (g.M.factorial : ℝ) ≤ (g.bbn : ℝ) / g.bbd)
    (hD : 0 < g.D) (hK : 0 < g.K) (ht : 0 < g.Td) (hl : 0 < g.Dl)
    (hr : 2*g.R ≤ g.Dl)
    (hd : |γ - (p.Tn:ℝ)/g.Td| ≤ 1/(g.Dl:ℝ)) (h : value2 g p = some b) :
    Rp g.D b (riemannZeta (2*rho γ)) := by
  let s : ℂ := 1 + I * (2 * (p.Tn:ℂ) / g.Td)
  have hs : 1/2 ≤ s.re := by
    have he : s = 1 + I * ((2 * (p.Tn:ℝ) / g.Td : ℝ) : ℂ) := by simp [s]
    rw [he]; simp; norm_num
  have hsc : Ap (dbl g p) 2 ((g.D:ℂ)*s) := by
    have ha := abs_div_sub_natDiv_le (2*p.Tn*g.D) ht
    unfold dbl Ap
    generalize 2*p.Tn*g.D/g.Td = u at *
    have he : (g.D:ℂ)*s - gz ((g.D:ℤ),(u:ℤ)) =
        (((((2*p.Tn*g.D:ℕ):ℝ)/g.Td - u):ℝ):ℂ)*I := by
      simp only [s,gz]; push_cast; ring
    rw [he,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
    exact ha.trans (by norm_num)
  unfold value2 at h
  simp only at h
  obtain ⟨q,hq,he⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨r,hr',rfl⟩ := Option.map_eq_some_iff.mp he
  have htab := mkTable_sound (ms := g.ms) hD hK hsc g.logs hlogs
  obtain ⟨hm,hp⟩ := findP_sound hq
  have hm' := fun (hD' : 0 < g.D) (hR' : 0 < g.R) (hN' : 1 < g.N) =>
    mainSum_sound (d := 0) (fuel := g.fuel) hD' hR' hN' htab
  obtain ⟨-,hR,-,hc⟩ := zetaFin_sound (cs := r.1) (E := r.2) hs hsc hm' (htab q hm) hp hbs hbb hr'
  let v : ℝ := 2 * (γ - (p.Tn:ℝ)/g.Td) * g.R
  have hv : ‖(v:ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    unfold v
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),Nat.abs_cast]
    calc
      _ ≤ 2 * (1/(g.Dl:ℝ)) * g.R := by gcongr
      _ = 2 * g.R / (g.Dl:ℝ) := by ring
      _ ≤ 1 := by rw [div_le_one (by positivity)]; exact_mod_cast hr
  have hv' : sv s g.R (v:ℂ) = 2*rho γ := by
    have hn : (g.R:ℂ) ≠ 0 := by exact_mod_cast hR.ne'
    simp only [sv,s,v,rho]; push_cast; field_simp; ring
  have h0 := centre_ok hc hv
  rw [hv'] at h0
  exact h0
def calcW (g : FG) (p : FP) : Option Ball :=
  if 0 < g.K ∧ 2*g.R ≤ g.Dl then
    (findP 2 (mkTable g.D g.K g.ms (rhoBall g p).1 (rhoBall g p).2 g.logs)).bind fun x =>
      (value2 g p).map fun b =>
        bmul g.D (badd (bone g.D) (badd (x.c,x.e) (x.c,x.e))) b
  else none
theorem calcW_ok {g : FG} {p : FP} {b : Ball} {γ : ℝ}
    (hlogs : ∀ x ∈ g.logs, LogValid g.D x) (hbs : BernList 2 g.bs)
    (hbb : betaB g.M / (g.M.factorial : ℝ) ≤ (g.bbn : ℝ) / g.bbd)
    (hD : 0 < g.D) (ht : 0 < g.Td) (hl : 0 < g.Dl)
    (hd : |γ - (p.Tn:ℝ)/g.Td| ≤ 1/(g.Dl:ℝ)) (hρ : Rp g.D (rhoBall g p) (rho γ))
    (h : calcW g p = some b) : Rp g.D b (wt (rho γ)) := by
  unfold calcW at h
  split_ifs at h with hk
  obtain ⟨x,hx,he⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨r,hr,rfl⟩ := Option.map_eq_some_iff.mp he
  have htab := mkTable_sound (ms := g.ms) hD hk.1 hρ g.logs hlogs
  obtain ⟨hm,hp⟩ := findP_sound hx
  have hh := (htab x hm).2.1
  rw [hp, Nat.cast_ofNat, Complex.cpow_def_of_ne_zero (by norm_num), mul_neg,
    mul_comm (Complex.log 2), ← show (Real.log 2 : ℂ) = Complex.log 2 by simp] at hh
  change Rp g.D (x.c,x.e) _ at hh
  rw [wt,tw,two_mul]
  exact ((rp_one g.D).add (hh.add hh)).mul hD
    (value2_ok hlogs hbs hbb hD hk.1 ht hl hk.2 hd hr)
def thetaBall (g : FG) (p : FP) : Ball :=
  ((0, ((g.D * p.Tn : ℕ) : ℤ) * g.Yn / ((g.Td * g.Yd : ℕ) : ℤ)),
    1 + (g.D * g.Yn.natAbs / (g.Dl * g.Yd) + 1))
def triBall (g : FG) (p : FP) : Ball :=
  (((g.D : ℤ) - ((g.D * p.Tn * g.TTd / (g.Td * g.TTn) : ℕ) : ℤ), 0),
    1 + (g.D * g.TTd / (g.Dl * g.TTn) + 1))
def fineTail (lo : ℤ) (b : Ball) : Bool := decide (lo ≤ 2 * (b.1.1 - (b.2 : ℤ)))
def fineStep (g : FG) (p : FP) (E B2 : ℕ) (bv : (GI × ℕ) × (GI × ℕ)) : Bool :=
  decide (2 ≤ g.R ∧ 0 < g.Td ∧ 0 < g.Dl ∧ 0 < g.Yd ∧ 0 < g.TTn ∧ 0 < g.TTd ∧ 0 < g.Ke ∧
      kap E B2 + bv.2.2 < nlow bv.2.1 ∧
      2 * (n1 bv.1.1 + bv.1.2 + E) ≤ nlow bv.2.1 - bv.2.2 - kap E B2 ∧
      (n1 bv.1.1 + bv.1.2 + E) * g.Dl ≤ (nlow bv.2.1 - bv.2.2 - kap E B2) * g.R ∧
      g.Td < p.Tn * g.Dl ∧ (p.Tn * g.Dl + g.Td) * g.TTd < g.TTn * g.Td * g.Dl) &&
    (match binv g.D (bmul g.D (rhoBall g p)
        (grot (gsmul (g.R : ℤ) bv.2.1), g.R * (bv.2.2 + kap E B2))) p.u with
    | none => false
    | some U =>
      match bexpI g.D g.Ke g.me (thetaBall g p) with
      | none => false
      | some Ex =>
        match calcW g p with
        | none => false
        | some W => fineTail p.lo (bmul g.D (bmul g.D (bmul g.D W U) Ex) (triBall g p)))
def fineChk (g : FG) (p : FP) : Bool :=
  match zetaTM g.D g.R g.d g.N g.M p.Tn g.Td g.K g.ms g.fuel g.logs g.bs g.bbn g.bbd p.q with
  | none => false
  | some r => fineStep g p r.2 (maj3 1 2 r.1).2.2 (bev2 0 1 r.1)
def FineOK (g : FG) (p : FP) (γ : ℝ) : Prop :=
  |γ - (p.Tn : ℝ) / g.Td| ≤ 1 / (g.Dl : ℝ) ∧ 0 < γ ∧ γ < (g.TTn : ℝ) / g.TTd ∧
    riemannZeta (rho γ) = 0 ∧ deriv riemannZeta (rho γ) ≠ 0 ∧
    (p.lo : ℝ) ≤ (g.D : ℝ) *
      (2 * (tri ((g.TTn : ℝ) / g.TTd) γ * (res γ * eexp γ ((g.Yn : ℝ) / g.Yd)).re))
theorem fineStep_sound {g : FG} {p : FP} {cs : List GI} {E : ℕ}
    (hlogs : ∀ x ∈ g.logs, LogValid g.D x) (hbs : BernList 2 g.bs)
    (hbb : betaB g.M / (g.M.factorial : ℝ) ≤ (g.bbn : ℝ) / g.bbd)
    (hE : Encl g.D g.R p.Tn g.Td cs E)
    (h : fineStep g p E (maj3 1 2 cs).2.2 (bev2 0 1 cs) = true) : ∃ γ : ℝ, FineOK g p γ := by
  unfold fineStep at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hc, hm⟩ := h
  obtain ⟨hR, hTd, hDl, hYd, hTTn, hTTd, hKe, h1, h2, h3, h4, h5⟩ := of_decide_eq_true hc
  obtain ⟨x, hx, hz, hA⟩ := fine_zero hE hR (κ := kap E (maj3 1 2 cs).2.2) (le_refl _) h1 h2
  generalize kap E (maj3 1 2 cs).2.2 = κ at *
  generalize bev2 0 1 cs = bv at *
  have hD := hE.hD
  have hR0 := hE.hR
  have hDr : (0 : ℝ) < g.D := by exact_mod_cast hD
  have hDc : (g.D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  have hRr : (0 : ℝ) < g.R := by exact_mod_cast hR0
  have hRc : (g.R : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hR0.ne'
  have hTdr : (0 : ℝ) < g.Td := by exact_mod_cast hTd
  have hDlr : (0 : ℝ) < g.Dl := by exact_mod_cast hDl
  have hYdr : (0 : ℝ) < g.Yd := by exact_mod_cast hYd
  have hTTnr : (0 : ℝ) < g.TTn := by exact_mod_cast hTTn
  have hTTdr : (0 : ℝ) < g.TTd := by exact_mod_cast hTTd
  have hxdpos : 0 < nlow bv.2.1 - bv.2.2 - κ := by omega
  have hδb : |x / (g.R : ℝ)| ≤ 1 / (g.Dl : ℝ) := by
    have h3r : ((n1 bv.1.1 + bv.1.2 + E : ℕ) : ℝ) * g.Dl ≤
        ((nlow bv.2.1 - bv.2.2 - κ : ℕ) : ℝ) * g.R := by exact_mod_cast h3
    have hxdr : (0 : ℝ) < ((nlow bv.2.1 - bv.2.2 - κ : ℕ) : ℝ) := by exact_mod_cast hxdpos
    rw [abs_div, abs_of_pos hRr, div_le_div_iff₀ hRr hDlr, one_mul]
    have a := mul_le_mul_of_nonneg_right hx hDlr.le
    have : |x| * g.Dl * ((nlow bv.2.1 - bv.2.2 - κ : ℕ) : ℝ) ≤
        g.R * ((nlow bv.2.1 - bv.2.2 - κ : ℕ) : ℝ) := by linarith
    exact le_of_mul_le_mul_right this hxdr
  generalize hδ : x / (g.R : ℝ) = δ at hδb
  have hxδ : x = δ * g.R := by rw [← hδ, div_mul_cancel₀ _ hRr.ne']
  obtain ⟨hδ1, hδ2⟩ := abs_le.mp hδb
  have hγpos : 0 < (p.Tn : ℝ) / g.Td + δ := by
    have a : (g.Td : ℝ) < p.Tn * g.Dl := by exact_mod_cast h4
    have : 1 / (g.Dl : ℝ) < (p.Tn : ℝ) / g.Td := by
      rw [div_lt_div_iff₀ hDlr hTdr]; linarith
    linarith
  have hγT : (p.Tn : ℝ) / g.Td + δ < (g.TTn : ℝ) / g.TTd := by
    have h5r : ((p.Tn : ℝ) * g.Dl + g.Td) * g.TTd < g.TTn * g.Td * g.Dl := by exact_mod_cast h5
    have : (p.Tn : ℝ) / g.Td + 1 / g.Dl < (g.TTn : ℝ) / g.TTd := by
      rw [div_add_div _ _ hTdr.ne' hDlr.ne', div_lt_div_iff₀ (by positivity) hTTdr]
      linarith
    linarith
  generalize hγ : (p.Tn : ℝ) / g.Td + δ = γ at hγpos hγT
  have hrho : rho γ = sv (cellS0 p.Tn g.Td) g.R (x : ℂ) := by
    have e : (γ - (p.Tn : ℝ) / g.Td) * g.R = x := by
      rw [← hγ, add_sub_cancel_left, hxδ]
    rw [rho_eq_sv p.Tn g.Td hR0 γ, e]
  have hrho2 : rho γ = cellS0 p.Tn g.Td + I * (δ : ℂ) := by
    unfold rho cellS0; rw [← hγ]; push_cast; ring
  rw [← hrho] at hz hA
  have b1 : Rp g.D (rhoBall g p) (rho γ) := by
    unfold Rp Ap rhoBall
    dsimp only
    have s := scOf_sound g.D p.Tn hTd
    unfold Ap at s
    push_cast at s
    rw [hrho2, mul_add]
    have e : (g.D : ℂ) * cellS0 p.Tn g.Td + (g.D : ℂ) * (I * (δ : ℂ)) -
        gz (scOf g.D p.Tn g.Td) =
        ((g.D : ℂ) * cellS0 p.Tn g.Td - gz (scOf g.D p.Tn g.Td)) +
          (g.D : ℂ) * (I * (δ : ℂ)) := by ring
    rw [e]
    have n2 : ‖(g.D : ℂ) * (I * (δ : ℂ))‖ ≤ (g.D : ℝ) / g.Dl := by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_natCast, Complex.norm_real,
        Real.norm_eq_abs]
      calc (g.D : ℝ) * |δ| ≤ g.D * (1 / g.Dl) := mul_le_mul_of_nonneg_left hδb hDr.le
        _ = _ := by ring
    have q := real_div_le_nat_div_succ g.D hDl
    push_cast
    exact (norm_add_le _ _).trans (by linarith)
  have b2 : Rp g.D (grot (gsmul (g.R : ℤ) bv.2.1), g.R * (bv.2.2 + κ))
      (deriv riemannZeta (rho γ)) := by
    have t := (hA.smulZ (g.R : ℤ)).rot
    rw [Int.natAbs_natCast, Int.cast_natCast] at t
    have e : (g.D : ℂ) * deriv riemannZeta (rho γ) =
        -I * ((g.R : ℂ) * ((g.D : ℂ) * (deriv riemannZeta (rho γ) * (I / (g.R : ℂ))))) := by
      generalize deriv riemannZeta (rho γ) = Z
      have hRR : (g.R : ℂ) / (g.R : ℂ) = 1 := div_self hRc
      rw [show -I * ((g.R : ℂ) * ((g.D : ℂ) * (Z * (I / (g.R : ℂ))))) =
        (g.D : ℂ) * Z * (-(I * I)) * ((g.R : ℂ) / (g.R : ℂ)) by ring, hRR, Complex.I_mul_I]
      ring
    unfold Rp
    rw [e]
    exact t
  have bW := b1.mul hD b2
  cases hU : binv g.D (bmul g.D (rhoBall g p)
      (grot (gsmul (g.R : ℤ) bv.2.1), g.R * (bv.2.2 + κ))) p.u with
  | none => rw [hU] at hm; exact absurd hm (by simp)
  | some U =>
    rw [hU] at hm
    cases hEx : bexpI g.D g.Ke g.me (thetaBall g p) with
    | none => rw [hEx] at hm; exact absurd hm (by simp)
    | some Ex =>
      rw [hEx] at hm
      obtain ⟨W,hw⟩ : ∃ W, calcW g p = some W := by
        cases hw : calcW g p with
        | none => simp [hw] at hm
        | some W => exact ⟨W,rfl⟩
      rw [hw] at hm
      have hw' := calcW_ok hlogs hbs hbb hD hTd hDl (γ := γ)
        (by rw [← hγ, add_sub_cancel_left]; exact hδb) b1 hw
      have hlo : p.lo ≤ 2 * ((bmul g.D (bmul g.D (bmul g.D W U) Ex) (triBall g p)).1.1 -
          ((bmul g.D (bmul g.D (bmul g.D W U) Ex) (triBall g p)).2 : ℤ)) := of_decide_eq_true hm
      obtain ⟨hW0, bU⟩ := binv_sound hD bW hU
      have bθ : Rp g.D (thetaBall g p) (I * (γ : ℂ) * (((g.Yn : ℝ) / g.Yd : ℝ) : ℂ)) := by
        unfold Rp Ap thetaBall
        dsimp only
        have hK : 0 < g.Td * g.Yd := Nat.mul_pos hTd hYd
        have i1 := int_div_err (((g.D * p.Tn : ℕ) : ℤ) * g.Yn) hK
        generalize ((g.D * p.Tn : ℕ) : ℤ) * g.Yn / ((g.Td * g.Yd : ℕ) : ℤ) = C at i1 ⊢
        have q := real_div_le_nat_div_succ (g.D * g.Yn.natAbs) (Nat.mul_pos hDl hYd)
        generalize g.D * g.Yn.natAbs / (g.Dl * g.Yd) = C2 at q ⊢
        have e : (g.D : ℂ) * (I * (γ : ℂ) * (((g.Yn : ℝ) / g.Yd : ℝ) : ℂ)) - gz ((0, C) : GI) =
            I * (((g.D : ℝ) * γ * ((g.Yn : ℝ) / g.Yd) - C : ℝ) : ℂ) := by
          simp only [gz]; push_cast; ring
        rw [e, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
        have e2 : (g.D : ℝ) * γ * ((g.Yn : ℝ) / g.Yd) - C =
            (((((g.D * p.Tn : ℕ) : ℤ) * g.Yn : ℤ) : ℝ) / ((g.Td * g.Yd : ℕ) : ℝ) - C) +
              (g.D : ℝ) * ((g.Yn : ℝ) / g.Yd) * δ := by
          rw [← hγ]; push_cast; ring
        have n3 := abs_mul_le_div (c := (g.D : ℝ) * ((g.Yn : ℝ) / g.Yd)) hδb
        have e3 : |(g.D : ℝ) * ((g.Yn : ℝ) / g.Yd)| / g.Dl =
            ((g.D * g.Yn.natAbs : ℕ) : ℝ) / ((g.Dl * g.Yd : ℕ) : ℝ) := by
          have hY : |(g.Yn : ℝ)| = (g.Yn.natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
          rw [abs_mul, abs_div, abs_of_pos hDr, abs_of_pos hYdr, hY]
          push_cast; field_simp
        rw [e3] at n3
        rw [e2]
        have t := abs_add_le
          (((((g.D * p.Tn : ℕ) : ℤ) * g.Yn : ℤ) : ℝ) / ((g.Td * g.Yd : ℕ) : ℝ) - C)
          ((g.D : ℝ) * ((g.Yn : ℝ) / g.Yd) * δ)
        push_cast at t i1 n3 q ⊢
        linarith
      have bE : Rp g.D Ex (eexp γ ((g.Yn : ℝ) / g.Yd)) := by
        have eθ : I * (γ : ℂ) * (((g.Yn : ℝ) / g.Yd : ℝ) : ℂ) =
            I * ((γ * ((g.Yn : ℝ) / g.Yd) : ℝ) : ℂ) := by push_cast; ring
        rw [eθ] at bθ
        have := bexpI_sound hD hKe bθ hEx
        rw [← eθ] at this
        exact this
      have htri : tri ((g.TTn : ℝ) / g.TTd) γ = 1 - γ * g.TTd / g.TTn := by
        unfold tri
        rw [abs_of_pos hγpos, max_eq_right]
        · field_simp
        · rw [sub_nonneg, div_le_one (by positivity)]; exact hγT.le
      have bT : Rp g.D (triBall g p) ((tri ((g.TTn : ℝ) / g.TTd) γ : ℝ) : ℂ) := by
        unfold Rp Ap triBall
        dsimp only
        have i1 := abs_div_sub_natDiv_le (g.D * p.Tn * g.TTd) (Nat.mul_pos hTd hTTn)
        generalize g.D * p.Tn * g.TTd / (g.Td * g.TTn) = C at i1 ⊢
        have q := real_div_le_nat_div_succ (g.D * g.TTd) (Nat.mul_pos hDl hTTn)
        generalize g.D * g.TTd / (g.Dl * g.TTn) = C2 at q ⊢
        have e : (g.D : ℂ) * ((tri ((g.TTn : ℝ) / g.TTd) γ : ℝ) : ℂ) -
            gz (((g.D : ℤ) - (C : ℤ), 0) : GI) =
            (((C : ℝ) - ((g.D * p.Tn * g.TTd : ℕ) : ℝ) / ((g.Td * g.TTn : ℕ) : ℝ) -
              (g.D : ℝ) * ((g.TTd : ℝ) / g.TTn) * δ : ℝ) : ℂ) := by
          rw [htri, ← hγ]; simp only [gz]; push_cast; ring
        rw [e, Complex.norm_real, Real.norm_eq_abs]
        have n3 := abs_mul_le_div (c := (g.D : ℝ) * ((g.TTd : ℝ) / g.TTn)) hδb
        have e3 : |(g.D : ℝ) * ((g.TTd : ℝ) / g.TTn)| / g.Dl =
            ((g.D * g.TTd : ℕ) : ℝ) / ((g.Dl * g.TTn : ℕ) : ℝ) := by
          rw [abs_mul, abs_div, abs_of_pos hDr, abs_of_pos hTTdr, abs_of_pos hTTnr]
          push_cast; field_simp
        rw [e3] at n3
        have t := abs_sub ((C : ℝ) - ((g.D * p.Tn * g.TTd : ℕ) : ℝ) / ((g.Td * g.TTn : ℕ) : ℝ))
          ((g.D : ℝ) * ((g.TTd : ℝ) / g.TTn) * δ)
        rw [abs_sub_comm] at i1
        push_cast at t i1 n3 q ⊢
        linarith
      have bF := ((hw'.mul hD bU).mul hD bE).mul hD bT
      generalize bmul g.D (bmul g.D (bmul g.D W U) Ex) (triBall g p) = Bt at bF hlo
      unfold Rp Ap at bF
      have e0 : (g.D : ℂ) * (wt (rho γ) * (1 / (rho γ * deriv riemannZeta (rho γ))) *
            eexp γ ((g.Yn : ℝ) / g.Yd) * ((tri ((g.TTn : ℝ) / g.TTd) γ : ℝ) : ℂ)) =
          (((g.D : ℝ) * tri ((g.TTn : ℝ) / g.TTd) γ : ℝ) : ℂ) *
            (res γ * eexp γ ((g.Yn : ℝ) / g.Yd)) := by
        unfold res; push_cast; ring
      rw [e0] at bF
      have hre := (Complex.abs_re_le_norm _).trans bF
      rw [Complex.sub_re, Complex.re_ofReal_mul] at hre
      have e5 : (gz Bt.1).re = (Bt.1.1 : ℝ) := by simp [gz]
      rw [e5] at hre
      have hlo' : (p.lo : ℝ) ≤ 2 * ((Bt.1.1 : ℝ) - (Bt.2 : ℝ)) := by exact_mod_cast hlo
      have hre' := (abs_le.mp hre).1
      refine ⟨γ, ?_, hγpos, hγT, hz, right_ne_zero_of_mul hW0, ?_⟩
      · rw [← hγ, add_sub_cancel_left]; exact hδb
      · linarith
theorem fineChk_sound {g : FG} {p : FP} (hlogs : ∀ x ∈ g.logs, LogValid g.D x)
    (hbs : BernList 2 g.bs) (hbb : betaB g.M / (g.M.factorial : ℝ) ≤ (g.bbn : ℝ) / g.bbd)
    (h : fineChk g p = true) : ∃ γ : ℝ, FineOK g p γ := by
  unfold fineChk at h
  cases hz : zetaTM g.D g.R g.d g.N g.M p.Tn g.Td g.K g.ms g.fuel g.logs g.bs g.bbn g.bbd p.q with
  | none => rw [hz] at h; exact absurd h (by simp)
  | some r =>
    rw [hz] at h
    simp only at h
    obtain ⟨hD, hR, hne, hT⟩ := zetaTM_sound hlogs hbs hbb (cs := r.1) (E := r.2) hz
    exact fineStep_sound hlogs hbs hbb ⟨hD, hR, hne, hT⟩ h
end Sun212496

namespace Sun212496
open Complex Metric Set
theorem rho_neg (γ : ℝ) : rho (-γ) = (starRingEnd ℂ) (rho γ) :=
  Complex.ext (by rw [Complex.conj_re, rho_re, rho_re])
    (by rw [Complex.conj_im, rho_im, rho_im])
theorem dist_rho (a b : ℝ) : dist (rho a) (rho b) = |a - b| := by
  rw [dist_eq_norm]
  have e : rho a - rho b = I * ((a - b : ℝ) : ℂ) := by unfold rho; push_cast; ring
  rw [e, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
theorem deriv_zeta_conj (s : ℂ) :
    deriv riemannZeta ((starRingEnd ℂ) s) = (starRingEnd ℂ) (deriv riemannZeta s) := by
  have h : (starRingEnd ℂ) ∘ riemannZeta ∘ (starRingEnd ℂ) = riemannZeta := by
    funext z
    simp only [Function.comp_apply]
    rw [riemannZeta_conj, Complex.conj_conj]
  have h2 := congrFun (deriv_conj_conj (f := riemannZeta)) ((starRingEnd ℂ) s)
  rw [h] at h2
  simpa using h2
theorem res_neg (γ : ℝ) : res (-γ) = (starRingEnd ℂ) (res γ) := by
  unfold res
  rw [rho_neg, deriv_zeta_conj]
  simp only [wt, tw, map_div₀, map_mul, map_one, map_ofNat, map_add, ← Complex.exp_conj,
    map_neg, Complex.conj_ofReal, ← riemannZeta_conj]
theorem eexp_neg (γ y : ℝ) : eexp (-γ) y = (starRingEnd ℂ) (eexp γ y) := by
  show cexp (I * ((-γ : ℝ) : ℂ) * (y : ℂ)) = (starRingEnd ℂ) (cexp (I * (γ : ℂ) * (y : ℂ)))
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  push_cast
  ring
noncomputable def stm (T y γ : ℝ) : ℂ := (tri T γ : ℂ) * (res γ * eexp γ y)
theorem stm_neg (T y γ : ℝ) : stm T y (-γ) = (starRingEnd ℂ) (stm T y γ) := by
  unfold stm
  rw [tri_neg, res_neg, eexp_neg]
  simp only [map_mul, Complex.conj_ofReal]
theorem stm_re (T y γ : ℝ) : (stm T y γ).re = tri T γ * (res γ * eexp γ y).re := by
  unfold stm
  rw [Complex.re_ofReal_mul]
theorem exists_forall₂ {α β : Type*} {R : α → β → Prop} :
    ∀ l : List α, (∀ a ∈ l, ∃ b, R a b) → ∃ l' : List β, List.Forall₂ R l l'
  | [], _ => ⟨[], List.Forall₂.nil⟩
  | a :: l, h => by
    obtain ⟨b, hb⟩ := h a List.mem_cons_self
    obtain ⟨l', hl'⟩ := exists_forall₂ l fun x hx => h x (List.mem_cons_of_mem _ hx)
    exact ⟨b :: l', List.Forall₂.cons hb hl'⟩
theorem forall₂_mem_left {α β : Type*} {R : α → β → Prop} {l : List α} {l' : List β}
    (h : List.Forall₂ R l l') : ∀ a ∈ l, ∃ b ∈ l', R a b := by
  induction h with
  | nil => intro a ha; exact absurd ha (by simp)
  | cons hab _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨b, hb, hr⟩ := ih x hx
      exact ⟨b, List.mem_cons_of_mem _ hb, hr⟩
theorem forall₂_mem_right {α β : Type*} {R : α → β → Prop} {l : List α} {l' : List β}
    (h : List.Forall₂ R l l') : ∀ b ∈ l', ∃ a ∈ l, R a b := by
  induction h with
  | nil => intro a ha; exact absurd ha (by simp)
  | cons hab _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨b, hb, hr⟩ := ih x hx
      exact ⟨b, List.mem_cons_of_mem _ hb, hr⟩
theorem nodup_of_forall₂ {α β : Type*} {R : α → α → Prop} {P : α → β → Prop}
    (hsep : ∀ a b x y, R a b → P a x → P b y → x ≠ y) {l : List α} {l' : List β}
    (h : List.Forall₂ P l l') : l.Pairwise R → l'.Nodup := by
  induction h with
  | nil => intro _; exact List.nodup_nil
  | @cons a b l l' hab hrest ih =>
    intro hp
    rw [List.pairwise_cons] at hp
    rw [List.nodup_cons]
    refine ⟨fun hmem => ?_, ih hp.2⟩
    obtain ⟨a', ha', hr⟩ := forall₂_mem_right hrest b hmem
    exact hsep a a' b b (hp.1 a' ha') hab hr rfl
theorem sum_le_of_forall₂ {α : Type*} {P : α → ℝ → Prop} {f : α → ℝ} {h : ℝ → ℝ}
    (hP : ∀ p x, P p x → f p ≤ h x) {l : List α} {l' : List ℝ} (hl : List.Forall₂ P l l') :
    (l.map f).sum ≤ (l'.map h).sum := by
  induction hl with
  | nil => simp
  | cons hab _ ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
    exact add_le_add (hP _ _ hab) ih
def sepChk (Td Dl : ℕ) : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: l => decide (a * Dl + 2 * Td < b * Dl) && sepChk Td Dl (b :: l)
theorem sepChk_sound {Td Dl : ℕ} : ∀ l : List ℕ, sepChk Td Dl l = true →
    l.Pairwise (fun a b => a * Dl + 2 * Td < b * Dl)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: l, h => by
    simp only [sepChk, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := sepChk_sound (b :: l) h.2
    refine List.Pairwise.cons (fun x hx => ?_) ih
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · have := (List.pairwise_cons.mp ih).1 x hx
      have h1 := h.1
      linarith
def chainEnd : ℤ × ℕ → List CP → ℤ × ℕ
  | cur, [] => cur
  | cur, c :: cs =>
    if 0 < c.Td * (c.R * c.Q) ∧
        (((c.Tn * (c.R * c.Q) : ℕ) : ℤ) - ((c.W * c.Td : ℕ) : ℤ)) * (cur.2 : ℤ) ≤
          cur.1 * ((c.Td * (c.R * c.Q) : ℕ) : ℤ) then
      chainEnd (((c.Tn * (c.R * c.Q) + c.W * c.Td : ℕ) : ℤ), c.Td * (c.R * c.Q)) cs
    else chainEnd cur cs
theorem chain_sound : ∀ (cs : List CP) (cur : ℤ × ℕ), 0 < cur.2 →
    0 < (chainEnd cur cs).2 ∧ ∀ t : ℝ, (cur.1 : ℝ) / cur.2 < t →
      t ≤ ((chainEnd cur cs).1 : ℝ) / (chainEnd cur cs).2 →
      ∃ c ∈ cs, 0 < c.Td ∧ |t - (c.Tn : ℝ) / c.Td| * ((c.R : ℝ) * c.Q) ≤ c.W := by
  intro cs
  induction cs with
  | nil =>
    intro cur hcur
    refine ⟨hcur, fun t h1 h2 => ?_⟩
    simp only [chainEnd] at h2
    linarith
  | cons c cs ih =>
    intro cur hcur
    unfold chainEnd
    split_ifs with hc
    · obtain ⟨hden, hle⟩ := hc
      obtain ⟨i1, i2⟩ := ih (((c.Tn * (c.R * c.Q) + c.W * c.Td : ℕ) : ℤ), c.Td * (c.R * c.Q)) hden
      refine ⟨i1, fun t h1 h2 => ?_⟩
      have hTd : 0 < c.Td := Nat.pos_of_mul_pos_right hden
      have hRQ : 0 < c.R * c.Q := Nat.pos_of_mul_pos_left hden
      have hTdr : (0 : ℝ) < c.Td := by exact_mod_cast hTd
      have hRQr : (0 : ℝ) < (c.R : ℝ) * c.Q := by exact_mod_cast hRQ
      have hcr : (0 : ℝ) < cur.2 := by exact_mod_cast hcur
      by_cases hhi : t ≤ (((c.Tn * (c.R * c.Q) + c.W * c.Td : ℕ) : ℤ) : ℝ) /
          ((c.Td * (c.R * c.Q) : ℕ) : ℝ)
      · refine ⟨c, List.mem_cons_self, hTd, ?_⟩
        have hle' : ((c.Tn : ℝ) * ((c.R : ℝ) * c.Q) - (c.W : ℝ) * c.Td) * cur.2 ≤
            (cur.1 : ℝ) * ((c.Td : ℝ) * ((c.R : ℝ) * c.Q)) := by exact_mod_cast hle
        have hlo : ((c.Tn : ℝ) * ((c.R : ℝ) * c.Q) - (c.W : ℝ) * c.Td) <
            t * ((c.Td : ℝ) * ((c.R : ℝ) * c.Q)) := by
          have a1 : (cur.1 : ℝ) < t * cur.2 := (div_lt_iff₀ hcr).mp h1
          have a2 := mul_lt_mul_of_pos_right a1 (mul_pos hTdr hRQr)
          have a3 : ((c.Tn : ℝ) * ((c.R : ℝ) * c.Q) - (c.W : ℝ) * c.Td) * cur.2 <
              t * ((c.Td : ℝ) * ((c.R : ℝ) * c.Q)) * cur.2 := by linarith
          exact lt_of_mul_lt_mul_right a3 hcr.le
        have hhi' : t * ((c.Td : ℝ) * ((c.R : ℝ) * c.Q)) ≤
            (c.Tn : ℝ) * ((c.R : ℝ) * c.Q) + (c.W : ℝ) * c.Td := by
          push_cast at hhi
          exact (le_div_iff₀ (mul_pos hTdr hRQr)).mp hhi
        have e : (t - (c.Tn : ℝ) / c.Td) * ((c.R : ℝ) * c.Q) =
            (t * ((c.Td : ℝ) * ((c.R : ℝ) * c.Q)) - (c.Tn : ℝ) * ((c.R : ℝ) * c.Q)) / c.Td := by
          field_simp
        rw [← abs_of_pos hRQr, ← abs_mul, e, abs_div, abs_of_pos hTdr, div_le_iff₀ hTdr, abs_le]
        constructor <;> linarith
      · exact
          let ⟨c', hc', h'⟩ := i2 t (by push_cast at hhi ⊢; exact not_le.mp hhi) h2
          ⟨c', List.mem_cons_of_mem _ hc', h'⟩
    · obtain ⟨i1, i2⟩ := ih cur hcur
      refine ⟨i1, fun t h1 h2 => ?_⟩
      obtain ⟨c', hc', h'⟩ := i2 t h1 h2
      exact ⟨c', List.mem_cons_of_mem _ hc', h'⟩
def linkChk (Td Dl : ℕ) (tns : List ℕ) (c : CP) : Bool :=
  c.items.all fun it => !it.2.2 || tns.any fun tn =>
    decide ((((tn * (c.Td * (c.R * c.Q)) : ℕ) : ℤ) -
        (((c.Tn * (c.R * c.Q) : ℕ) : ℤ) + it.1 * (c.Td : ℤ)) * (Td : ℤ)).natAbs * Dl +
      Td * (c.Td * (c.R * c.Q)) ≤ it.2.1 * (c.Td * Td * Dl))
theorem linkChk_sound {Td Dl : ℕ} {tns : List ℕ} {c : CP} (hTd : 0 < Td) (hDl : 0 < Dl)
    (hcTd : 0 < c.Td) (hR : 0 < c.R) (hQ : 0 < c.Q) (h : linkChk Td Dl tns c = true)
    {it : ℤ × ℕ × Bool} (hit : it ∈ c.items) (hh : it.2.2 = true) :
    ∃ tn ∈ tns, |(tn : ℝ) / Td - ((c.Tn : ℝ) / c.Td + (it.1 : ℝ) / ((c.R : ℝ) * c.Q))| +
      1 / (Dl : ℝ) ≤ (it.2.1 : ℝ) / ((c.R : ℝ) * c.Q) := by
  unfold linkChk at h
  have h1 := List.all_eq_true.mp h it hit
  rw [hh] at h1
  simp only [Bool.not_true, Bool.false_or] at h1
  obtain ⟨tn, htn, h2⟩ := List.any_eq_true.mp h1
  have h3 := of_decide_eq_true h2
  refine ⟨tn, htn, ?_⟩
  have hTdr : (0 : ℝ) < Td := by exact_mod_cast hTd
  have hDlr : (0 : ℝ) < Dl := by exact_mod_cast hDl
  have hcTdr : (0 : ℝ) < c.Td := by exact_mod_cast hcTd
  have hRQr : (0 : ℝ) < (c.R : ℝ) * c.Q := by
    have : 0 < c.R * c.Q := Nat.mul_pos hR hQ
    exact_mod_cast this
  generalize hX : ((tn * (c.Td * (c.R * c.Q)) : ℕ) : ℤ) -
      (((c.Tn * (c.R * c.Q) : ℕ) : ℤ) + it.1 * (c.Td : ℤ)) * (Td : ℤ) = X at h3
  have hXr : (X : ℝ) = (tn : ℝ) * ((c.Td : ℝ) * ((c.R : ℝ) * c.Q)) -
      ((c.Tn : ℝ) * ((c.R : ℝ) * c.Q) + (it.1 : ℝ) * c.Td) * Td := by
    rw [← hX]; push_cast; ring
  have h3r : |(X : ℝ)| * Dl + (Td : ℝ) * ((c.Td : ℝ) * ((c.R : ℝ) * c.Q)) ≤
      (it.2.1 : ℝ) * ((c.Td : ℝ) * Td * Dl) := by
    have : ((X.natAbs * Dl + Td * (c.Td * (c.R * c.Q)) : ℕ) : ℝ) ≤
        ((it.2.1 * (c.Td * Td * Dl) : ℕ) : ℝ) := by exact_mod_cast h3
    push_cast at this
    rw [Nat.cast_natAbs, Int.cast_abs] at this
    exact this
  have e : (tn : ℝ) / Td - ((c.Tn : ℝ) / c.Td + (it.1 : ℝ) / ((c.R : ℝ) * c.Q)) =
      (X : ℝ) / ((Td : ℝ) * ((c.Td : ℝ) * ((c.R : ℝ) * c.Q))) := by
    rw [hXr]; field_simp
  have hden : (0 : ℝ) < (Td : ℝ) * ((c.Td : ℝ) * ((c.R : ℝ) * c.Q)) :=
    mul_pos hTdr (mul_pos hcTdr hRQr)
  rw [e, abs_div, abs_of_pos hden, div_add_div _ _ hden.ne' hDlr.ne',
    div_le_div_iff₀ (mul_pos hden hDlr) hRQr]
  have := mul_le_mul_of_nonneg_right h3r hRQr.le
  nlinarith [this]
def glueChk (g : FG) (fps : List FP) (cells : List CP) (start : ℤ × ℕ) (cn cd : ℕ) : Bool :=
  decide (0 < g.D ∧ 0 < g.Td ∧ 0 < g.Dl ∧ 0 < g.TTn ∧ 0 < g.TTd ∧ 0 < cd ∧ start.1 < 0 ∧
      0 < start.2) &&
    sepChk g.Td g.Dl (fps.map FP.Tn) &&
    decide ((g.TTn : ℤ) * ((chainEnd start cells).2 : ℤ) ≤
      (chainEnd start cells).1 * (g.TTd : ℤ)) &&
    decide ((cn : ℤ) * (g.D : ℤ) < (fps.map FP.lo).sum * (cd : ℤ))
theorem fineOK_sep {g : FG} (hTd : 0 < g.Td) (hDl : 0 < g.Dl) {a b : FP} {x y : ℝ}
    (hR : a.Tn * g.Dl + 2 * g.Td < b.Tn * g.Dl) (ha : FineOK g a x) (hb : FineOK g b y) :
    x ≠ y := by
  have hTdr : (0 : ℝ) < g.Td := by exact_mod_cast hTd
  have hDlr : (0 : ℝ) < g.Dl := by exact_mod_cast hDl
  have h1 := (abs_le.mp ha.1).2
  have h2 := (abs_le.mp hb.1).1
  have hRr : (a.Tn : ℝ) * g.Dl + 2 * g.Td < (b.Tn : ℝ) * g.Dl := by exact_mod_cast hR
  have h3 : (a.Tn : ℝ) / g.Td + 2 * (1 / (g.Dl : ℝ)) < (b.Tn : ℝ) / g.Td := by
    rw [mul_one_div, div_add_div _ _ hTdr.ne' hDlr.ne', div_lt_div_iff₀ (mul_pos hTdr hDlr) hTdr]
    nlinarith
  intro hxy
  rw [hxy] at h1
  linarith
noncomputable def zset (gs : List ℝ) : Finset ℝ := by
  classical exact gs.toFinset ∪ gs.toFinset.image (fun x => -x)
theorem mem_zset {gs : List ℝ} {t : ℝ} : t ∈ zset gs ↔ t ∈ gs ∨ -t ∈ gs := by
  classical
  unfold zset
  rw [Finset.mem_union, List.mem_toFinset, Finset.mem_image]
  constructor
  · rintro (h | ⟨a, ha, rfl⟩)
    · exact Or.inl h
    · right; rw [neg_neg]; exact List.mem_toFinset.mp ha
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr ⟨-t, List.mem_toFinset.mpr h, neg_neg t⟩
theorem zeroSet_zset {T : ℝ} {gs : List ℝ}
    (hpos : ∀ γ ∈ gs, 0 < γ ∧ γ < T ∧ riemannZeta (rho γ) = 0 ∧ deriv riemannZeta (rho γ) ≠ 0)
    (key : ∀ t : ℝ, 0 ≤ t → t ≤ T → riemannZeta (rho t) = 0 → t ∈ gs) : ZeroSet T (zset gs) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h0 : (0:ℝ) ∈ gs := by simpa using (mem_zset.mp h)
    exact (lt_irrefl _) (hpos 0 h0).1
  · intro γ hγ
    rcases mem_zset.mp hγ with h | h
    · obtain ⟨a, b, -, -⟩ := hpos γ h
      rw [abs_lt]; constructor <;> linarith
    · obtain ⟨a, b, -, -⟩ := hpos (-γ) h
      rw [abs_lt]; constructor <;> linarith
  · intro γ hγ
    rcases mem_zset.mp hγ with h | h
    · exact (hpos γ h).2.2.1
    · have := (hpos (-γ) h).2.2.1
      have e : rho γ = (starRingEnd ℂ) (rho (-γ)) := by rw [← rho_neg, neg_neg]
      rw [e, riemannZeta_conj, this, map_zero]
  · intro γ hγ
    rcases mem_zset.mp hγ with h | h
    · exact (hpos γ h).2.2.2
    · have := (hpos (-γ) h).2.2.2
      have e : rho γ = (starRingEnd ℂ) (rho (-γ)) := by rw [← rho_neg, neg_neg]
      rw [e, deriv_zeta_conj]
      intro h0
      exact this ((map_eq_zero _).mp h0)
  · intro t ht h0
    obtain ⟨ht1, ht2⟩ := abs_le.mp ht
    by_cases htn : 0 ≤ t
    · exact mem_zset.mpr (Or.inl (key t htn ht2 h0))
    · have h0' : riemannZeta (rho (-t)) = 0 := by
        rw [rho_neg, riemannZeta_conj, h0, map_zero]
      exact mem_zset.mpr (Or.inr (key (-t) (by linarith) (by linarith) h0'))
theorem ssum_zset (T y : ℝ) {gs : List ℝ} (hnodup : gs.Nodup) (hpos : ∀ γ ∈ gs, 0 < γ) :
    (Ssum (tri T) (zset gs) y).re =
      (gs.map fun γ => 2 * (tri T γ * (res γ * eexp γ y).re)).sum := by
  classical
  have hdisj : Disjoint gs.toFinset (gs.toFinset.image (fun x => -x)) := by
    rw [Finset.disjoint_left]
    intro γ h1 h2
    obtain ⟨γ', hγ', rfl⟩ := Finset.mem_image.mp h2
    have a := hpos _ (List.mem_toFinset.mp h1)
    have b := hpos _ (List.mem_toFinset.mp hγ')
    linarith
  have e1 : Ssum (tri T) (zset gs) y =
      ∑ γ ∈ gs.toFinset ∪ gs.toFinset.image (fun x => -x), stm T y γ := by
    unfold Ssum zset stm
    rfl
  have e2 : ∑ γ ∈ gs.toFinset.image (fun x => -x), stm T y γ =
      ∑ γ ∈ gs.toFinset, (starRingEnd ℂ) (stm T y γ) := by
    rw [Finset.sum_image (fun a _ b _ h => neg_injective h)]
    exact Finset.sum_congr rfl fun γ _ => stm_neg T y γ
  rw [e1, Finset.sum_union hdisj, e2, ← Finset.sum_add_distrib, Complex.re_sum,
    ← List.sum_toFinset _ hnodup]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [Complex.add_re, Complex.conj_re, stm_re]
  ring
theorem complete_nonneg {g : FG} {fps : List FP} {cells : List CP} {cD cM cBbn cBbd : ℕ}
    {cLogs : List (ℕ × ℤ × ℕ)} {cBs : List (ℤ × ℕ)} {start : ℤ × ℕ} {gs : List ℝ}
    (hcl : ∀ x ∈ cLogs, LogValid cD x) (hcb : BernList 2 cBs)
    (hcbb : betaB cM / (cM.factorial : ℝ) ≤ (cBbn : ℝ) / cBbd)
    (hcoarse : ∀ c ∈ cells, coarseChk cD cLogs cBs cBbn cBbd cM c = true)
    (hlink : ∀ c ∈ cells, linkChk g.Td g.Dl (fps.map FP.Tn) c = true)
    (hTd : 0 < g.Td) (hDl : 0 < g.Dl) (hs1 : start.1 < 0) (hs2 : 0 < start.2)
    (hgs : List.Forall₂ (FineOK g) fps gs) {t : ℝ} (ht0 : 0 ≤ t)
    (htT : t ≤ ((chainEnd start cells).1 : ℝ) / (chainEnd start cells).2)
    (h0 : riemannZeta (rho t) = 0) : t ∈ gs := by
  obtain ⟨hend, hcover⟩ := chain_sound cells start hs2
  have hs2r : (0 : ℝ) < start.2 := by exact_mod_cast hs2
  have hstart : (start.1 : ℝ) / start.2 < t := by
    have : (start.1 : ℝ) < 0 := by exact_mod_cast hs1
    have : (start.1 : ℝ) / start.2 < 0 := div_neg_of_neg_of_pos this hs2r
    linarith
  obtain ⟨c, hc, hcTd, hct⟩ := hcover t hstart htT
  obtain ⟨hR, hQ, g1, g2⟩ := coarseChk_sound hcl hcb hcbb (hcoarse c hc)
  obtain ⟨it, hit, hh, hitb⟩ := g1 t hct h0
  have hinj := g2 it hit hh
  obtain ⟨tn, htn, hl⟩ := linkChk_sound hTd hDl hcTd hR hQ (hlink c hc) hit hh
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp htn
  obtain ⟨γ, hγ, hpγ⟩ := forall₂_mem_left hgs p hp
  have hRQr : (0 : ℝ) < (c.R : ℝ) * c.Q := by
    have : 0 < c.R * c.Q := Nat.mul_pos hR hQ
    exact_mod_cast this
  have m1 : rho γ ∈ closedBall (rho ((c.Tn : ℝ) / c.Td + (it.1 : ℝ) / ((c.R : ℝ) * c.Q)))
      ((it.2.1 : ℝ) / ((c.R : ℝ) * c.Q)) := by
    rw [mem_closedBall, dist_rho]
    have a1 := hpγ.1
    have a2 := abs_sub_le γ ((p.Tn : ℝ) / g.Td)
      ((c.Tn : ℝ) / c.Td + (it.1 : ℝ) / ((c.R : ℝ) * c.Q))
    linarith
  have m2 : rho t ∈ closedBall (rho ((c.Tn : ℝ) / c.Td + (it.1 : ℝ) / ((c.R : ℝ) * c.Q)))
      ((it.2.1 : ℝ) / ((c.R : ℝ) * c.Q)) := by
    rw [mem_closedBall, dist_rho]
    have e : t - ((c.Tn : ℝ) / c.Td + (it.1 : ℝ) / ((c.R : ℝ) * c.Q)) =
        ((t - (c.Tn : ℝ) / c.Td) * ((c.R : ℝ) * c.Q) - (it.1 : ℝ)) / ((c.R : ℝ) * c.Q) := by
      field_simp
      ring
    rw [e, abs_div, abs_of_pos hRQr]
    exact div_le_div_of_nonneg_right hitb hRQr.le
  have heq := hinj m2 m1 (by rw [h0, hpγ.2.2.2.1])
  have := congrArg Complex.im heq
  rw [rho_im, rho_im] at this
  rw [this]
  exact hγ
theorem glue {g : FG} {fps : List FP} {cells : List CP} {cD cM cBbn cBbd : ℕ}
    {cLogs : List (ℕ × ℤ × ℕ)} {cBs : List (ℤ × ℕ)} {start : ℤ × ℕ} {cn cd : ℕ}
    (hfl : ∀ x ∈ g.logs, LogValid g.D x) (hfb : BernList 2 g.bs)
    (hfbb : betaB g.M / (g.M.factorial : ℝ) ≤ (g.bbn : ℝ) / g.bbd)
    (hcl : ∀ x ∈ cLogs, LogValid cD x) (hcb : BernList 2 cBs)
    (hcbb : betaB cM / (cM.factorial : ℝ) ≤ (cBbn : ℝ) / cBbd)
    (hfine : ∀ p ∈ fps, fineChk g p = true)
    (hcoarse : ∀ c ∈ cells, coarseChk cD cLogs cBs cBbn cBbd cM c = true)
    (hlink : ∀ c ∈ cells, linkChk g.Td g.Dl (fps.map FP.Tn) c = true)
    (hglue : glueChk g fps cells start cn cd = true) :
    ∃ Q : Finset ℝ, ZeroSet ((g.TTn : ℝ) / g.TTd) Q ∧
      (cn : ℝ) / cd < (Ssum (tri ((g.TTn : ℝ) / g.TTd)) Q ((g.Yn : ℝ) / g.Yd)).re := by
  unfold glueChk at hglue
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hglue
  obtain ⟨⟨⟨hpos, hsep⟩, hchain⟩, hsum⟩ := hglue
  obtain ⟨hD, hTd, hDl, hTTn, hTTd, hcd, hs1, hs2⟩ := hpos
  have hDr : (0 : ℝ) < g.D := by exact_mod_cast hD
  have hTTdr : (0 : ℝ) < g.TTd := by exact_mod_cast hTTd
  have hcdr : (0 : ℝ) < cd := by exact_mod_cast hcd
  obtain ⟨gs, hgs⟩ := exists_forall₂ fps fun p hp => fineChk_sound hfl hfb hfbb (hfine p hp)
  have hnodup : gs.Nodup :=
    nodup_of_forall₂ (R := fun a b : FP => a.Tn * g.Dl + 2 * g.Td < b.Tn * g.Dl)
      (fun a b x y hR ha hb => fineOK_sep hTd hDl hR ha hb) hgs
      (List.pairwise_map.mp (sepChk_sound _ hsep))
  have hmem : ∀ γ ∈ gs, ∃ p ∈ fps, FineOK g p γ := forall₂_mem_right hgs
  have hpos' : ∀ γ ∈ gs, 0 < γ ∧ γ < (g.TTn : ℝ) / g.TTd ∧ riemannZeta (rho γ) = 0 ∧
      deriv riemannZeta (rho γ) ≠ 0 := by
    intro γ hγ
    obtain ⟨p, -, hp⟩ := hmem γ hγ
    exact ⟨hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1⟩
  have hend := (chain_sound cells start hs2).1
  have hendr : (0 : ℝ) < (chainEnd start cells).2 := by exact_mod_cast hend
  have hchr : (g.TTn : ℝ) * (chainEnd start cells).2 ≤
      ((chainEnd start cells).1 : ℝ) * g.TTd := by exact_mod_cast hchain
  have hTend : (g.TTn : ℝ) / g.TTd ≤
      ((chainEnd start cells).1 : ℝ) / (chainEnd start cells).2 := by
    rw [div_le_div_iff₀ hTTdr hendr]; exact hchr
  refine ⟨zset gs, zeroSet_zset hpos' fun t ht0 htT h0 =>
    complete_nonneg hcl hcb hcbb hcoarse hlink hTd hDl hs1 hs2 hgs ht0 (htT.trans hTend) h0, ?_⟩
  rw [ssum_zset _ _ hnodup fun γ hγ => (hpos' γ hγ).1]
  have hle := sum_le_of_forall₂ (P := FineOK g) (f := fun p => (p.lo : ℝ))
    (h := fun γ => (g.D : ℝ) * (2 * (tri ((g.TTn : ℝ) / g.TTd) γ *
      (res γ * eexp γ ((g.Yn : ℝ) / g.Yd)).re)))
    (fun p x hp => hp.2.2.2.2.2) hgs
  rw [List.sum_map_mul_left] at hle
  have hcast : (fps.map fun p => (p.lo : ℝ)).sum = (((fps.map FP.lo).sum : ℤ) : ℝ) := by
    rw [Int.cast_list_sum, List.map_map]
    rfl
  rw [hcast] at hle
  have hsumr : (cn : ℝ) * g.D < (((fps.map FP.lo).sum : ℤ) : ℝ) * cd := by exact_mod_cast hsum
  rw [div_lt_iff₀ hcdr]
  have := mul_le_mul_of_nonneg_right hle hcdr.le
  generalize (gs.map fun γ => 2 * (tri ((g.TTn : ℝ) / g.TTd) γ *
      (res γ * eexp γ ((g.Yn : ℝ) / g.Yd)).re)).sum = S at this ⊢
  have h5 : (cn : ℝ) * g.D < S * cd * g.D := by linarith
  exact lt_of_mul_lt_mul_right h5 hDr.le
end Sun212496

namespace Sun212496
open Complex

/- 精细区间的公共参数和对数表。所有数据由 Lean 内核复核。 -/
def fL : ℕ := 232862364358497360900063316880507363070
def fAs : List ℤ := [-116431182179248680450031658440253681535, 38810394059749560150010552813417893845, 0, -7762078811949912030002110562683578769, 0, 5544342008535651450001507544773984835, 0, -7762078811949912030002110562683578769, 0, 17641088208977072795459342187917224475, 0, -58940620429202079260785257129828054169, 0, 271672758418246921050073869693925256915, 0, -1651496415460166577206919641483912023969, 0, 12800718467812285376695585866663178566155, 0, -123213122130307826315518047950976579312169, 0, 1441912446051251125759389892010963683616195, 0, -20161282446779130708806742760771457322654769, 0, 331949297863626142167735709300103028099351035, 0, -6356730629256243284707358744696652263193699769, 0, 140085544649354638681861927342343472639633194675, 0, -3520021029914712361952201479165607130654995007169, 0, 100041081546255182339450949134068917326713801051115, 0, -3192928450325366202739422333220164972370348864048969, 0, 113714218388858805958487066719362184506237314811304355, 0, -4493447089595501383895901388299709710640599610609209169, 0, 195998633122116934157827457336072869771906715921932818395, 0, -9393218785599240087519101659563432865707185245214877783769, 0, 492521333581604055892151262500440380302769187701250806937235, 0, -28145204291000914485469162289041801081315576418090793955980769, 0, 1746669565229510581341423309047746268449951794157344312263484875, 0, -117334178218870226013505741980689794781230868737970043811720920169, 0, 8506177259377828276572968147456346450490108284275478235056800765315, 0, -663629080107607701292299597179448375598935163236598200292996984633969, 0, 55573598740026315608163924727757655702280753162169030305675906489562555, 0, -4983242781189360610220028356468081777334505884660390260111380757190066169, 0, 477390567862526579509779426923510468276476772107316056885066845517661140595, 0, -48756735614683119609080657023056544269434551328325107786364433014068139072769, 0, 5298246699834894605445018030432451606827584612401726769231577426592847339243435, 0, -611443249989418418962809814036896289699992656572777796851992707199394998152421769, 0, 74807225736497690301403124067017380186616902629035040492957142339618227413976095075, 0, -9686673407162275626893958214856596981027312637680225933062912907487566905175781793169, 0, 1325468773087677394866928336580397177064929861966176384009790798014818831429748652399515, 0, -191374742582535989226253103850631556295104360500817445416619678584130384171501548913778969, 0, 29114558629721936215231330229825252651955135863563794677021736849988314222774536426501340755, 0, -4660876035708512667361539282792493475089644617890113774832784130136039499305953248909825883169, 0, 784163614140375260888228635287767045179970139745068322715420168734840119379255015497549716582795, 0, -138485508020545757435052589072330988805923449343219178687591413652562792649714290247527075474521769, 0, 25642594740637567005478464137847918548796998367330551737899935230635896882994756447642626723104269635, 0, -4972836229197099454377067969991962148615174492531889830934605144800197658962965587896789013715015022769, 0, 1008966939735503970703237797893497450823435231145628012781195239474091001344460887131628867238820739025275, 0, -213966813566846024565916775101751122046875575643672511180464608706902361547334991793090548680914407273626169, 0, 47380264906942763252980194433638170888835399039882676799764739323499051728131522520125070619979226387883953715, 0, -10945423909382427561565890831495044562618707720502892804757401455860777687280129752917799476236128799989611483969, 0, 2635546356627656115693062757375456121176978253095019608369104559508945188086690723199178495453615055145355934638955, 0, -660915774084468328995815214761748480267852539020012174324378769515675663896832903683589414874392717402444826340660169]
def fLogs : List (ℕ × ℤ × ℕ) := [(2, 693147180559945309417232121458176568075500134360255254120680009493393621969695, 1000000000000000), (3, 1098612288668109691395245236922525704647490557822749451734694333637494293218610, 1000000000000000), (5, 1609437912434100374600759333226187639525601354268517721912647891474178987707659, 1000000000000000), (7, 1945910149055313305105352743443179729637084729581861188459390149937579862752071, 1000000000000000), (11, 2397895272798370544061943577965129299821706853937417175218567709130573623913239, 1000000000000000), (13, 2564949357461536736053487441565318604805267944760207116419045510663464667324413, 1000000000000000), (17, 2833213344056216080249534617873126535588203012585744787297237737882292575800934, 1000000000000000), (19, 2944438979166440460009027431887853537237379261299128818537960236409292702064200, 1000000000000000), (23, 3135494215929149690806752831810196118442380314840435741998635377482993245984801, 1000000000000000), (29, 3367295829986474027183272032361911605494512913922744078921670351642780781137856, 1000000000000000), (31, 3433987204485146245929164324542357210449938930480591971756718072474981416597555, 1000000000000000), (37, 3610917912644224444368095671031447163900077587167636163644912681192989746990365, 1000000000000000), (41, 3713572066704307803866763373037407588376410469399301633619262910259978616405661, 1000000000000000), (43, 3761200115693562423472842513345847035559136184881555415191685264922859173872990, 1000000000000000), (47, 3850147601710058586820950669772173708896050502020224033200508346806818213505805, 1000000000000000), (53, 3970291913552121834144469139029057770359977752911217603048129470018004633943494, 1000000000000000), (59, 4077537443905719450616050373719697624063346789330454529512036697059200114265432, 1000000000000000), (61, 4110873864173311248751389103425614746315681743081261062937383646419439806844953, 1000000000000000), (67, 4204692619390966059670071996363722750566932903221895337137784130775268505528091, 1000000000000000), (71, 4262679877041315421329454532513034096759576526710566108121425802027351506824235, 1000000000000000), (73, 4290459441148391129092108857438542570904752844871597664595698857161789975920602, 1000000000000000), (79, 4369447852467021494172945541481410922173541224422609625412171117559806061124437, 1000000000000000), (83, 4418840607796597923475472223291370453029313056663236370187943462938578989888995, 1000000000000000), (89, 4488636369732139838317815540669849219404660387132959364106697577287953892779461, 1000000000000000), (97, 4574710978503382822116721621703961713808914902658781355976234368760177291778192, 1000000000000000), (101, 4615120516841259450884198266912989156890882587197604749931265361702011883602348, 1000000000000000), (103, 4634728988229635770768602315053440820628261108370803162611230959030531204447799, 1000000000000000), (107, 4672828834461906173304398817023277001563146276131407553560116719246717369529997, 1000000000000000), (109, 4691347882229143700377316452209201651060348883503231153074873554680903284195168, 1000000000000000)]
def fG : FG where
  D := 1000000000000000000000000000000000000000000000000000000000000000000000000000001
  R := 100000000000000
  d := 3
  N := 109
  M := 100
  K := 30
  ms := 20
  fuel := 60
  Td := 100000000000000000000000000000000000000000000000000
  Dl := 100000000000000000000000000000000000000000000
  Yn := 19698243129642249261805320706274192386
  Yd := 1
  TTn := 155
  TTd := 1
  Ke := 38
  me := 146
  logs := fLogs
  bs := bernBs fL fAs
  bbn := 8142680349811454423647092019619101429839351350146156086824848533475666963
  bbd := 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
theorem fLogs_ok : logsChk fG.D 34 15 fG.logs = true := by decide +kernel
theorem fBern_ok : bernChk fL fG.M fG.bbn fG.bbd fAs = true := by decide +kernel
def cD : ℕ := 1329227995784915884304521879603543061

def cM : ℕ := 40

def cL : ℕ := 304250263527210

def cAs : List ℤ := [(-152125131763605), 50708377254535, 0, (-10141675450907), 0, 7244053893505, 0, (-10141675450907), 0, 23049262388425, 0, (-77009865237107), 0, 354958640781745, 0, (-2157790594466507), 0, 16724995376125465, 0, (-160986190196211107), 0, 1883955111865411585, 0, (-26342064826051078907), 0, 433713973620895072105, 0, (-8305493996209717213907), 0, 183031139417199728979025, 0, (-4599143055698308306296107), 0, 130710368366508219388444345, 0, (-4171774709542365924835541507), 0, 148575236736569292899404220065, 0, (-5870989349958982259323635702107)]

def cLogs : List (ℕ × ℤ × ℕ) := [(2, 921350637599661313128717641054339780, 233854), (3, 1460306210610990901601114558939057915, 369612), (5, 2139309930685038192830751799455903230, 582952), (7, 2586558247406321034064906514838391500, 817042), (11, 3187349527563902206068682162858666832, 1329492), (13, 3409402493708406258391458627309533100, 1463190), (17, 3765986494950923425010104442972504210, 1867092), (19, 3913830722988391349057807504303345053, 2260086), (23, 4167786692434699920793672002136330450, 2593850), (29, 4475903887307825732381158405534250522, 3347766), (31, 4564551929368837055057071575674071295, 3734272), (37, 4799733179967934433071572567871424266, 4447910), (41, 4936183955428215022662453797758139342, 4945678), (43, 4999492491529347729416029942490896776, 5247374), (47, 5117723980097161756191730414565351333, 5621602), (53, 5277423162931945421868431299623817924, 6249424)]

def cBs : List (ℤ × ℕ) := bernBs cL cAs

def cBbn : ℕ := 606511060186569668454373

def cBbd : ℕ := 95780971304118053647396689196894323976171195136475136

theorem cLogs_ok : logsChk cD 40 12 cLogs = true := by decide +kernel

theorem cBern_ok : bernChk cL cM cBbn cBbd cAs = true := by decide +kernel



/- 根据区间中心生成倒数的多项式近似。 -/
def qC (R d Tn : ℕ) : List GI :=
  let r : GI := (-8, -(Tn:ℤ))
  let n := 64 + Tn*Tn
  let v := gdiv (gsmul (16*cD) r) n
  let w := fun x => gdiv (gsmul 16 (grot (gmul x r))) (n*R)
  (List.range (d+1)).map fun j => w^[j] v
def small (N t : ℕ) (xs : List (ℤ × ℕ × Bool)) : CP :=
  let R := if t = 2 then 4 else 2
  let d := if t = 2 then 14 else 18
  ⟨R,d,N,t,16,10,22,60,qC R d t,7,8,65536,57343,xs⟩

/- 高度 155 以下的 55 个正纵坐标及其留数贡献。 -/
def fp1 : FP := ⟨1413472514173469379045725198356247027078425711569924, [(-2499494416861569870774151123345891458013114978675207113724738532662580493510, -70659333151277457993020560939625416229718546118448814299709465226979124731220), (3532252174215592841047265419853833186994988211063194591780656, 49864938890432954231108423120875586093508419253769423793931271), (-3742237195060042521326600263610605796066328047, -35145944850387948099760497035065561001642975167), (3522710776257189484562238831875, 24740353251243621218139418014345)], (-10893854269763689118794195999413854187939598652738093486500582001793032678327, -88473356294354032944198690063823823218532301704506482154213222182771530820266), (190413750000000000000000000000000000000000000000000000000000000000000000000000), (0, -35373874977142792798073414173962207640789725879723831028645274375612086777259)⟩
def fp2 : FP := ⟨2102203963877155499262847959389690277733434052490278, [(-1130771072457987900842187460305250962905444514984676456003891493952796068953, -47542228615176087615407398385485379043742725909101290929227008055483705905113), (1075187536764510110929280417218991821553236573652450519235134, 22589848584793602254375620147066089548298498426274829543082969), (-766607589879370061753578944841036445203704653, -10727559548364287761439508140695115090592778045), (485766473115349758477647466980, 5091452308446877797997436706310)], (10120315595262894011373866213386169932584653184174584071686108787384880523050, -40588826044611918463338843351820464369070766926639068551345548165098626104245), (80013420000000000000000000000000000000000000000000000000000000000000000000000), (0, -23784561754789747230264050313717971540003593496738150867336948611278458466387)⟩
def fp3 : FP := ⟨2501085758014568876321379099256282181865954967255800, [(-798986250215944860694363620138081640664353192375582823497335613227130889274, -39966662625291288949156907930230525932749310373391009596827569606181689887443), (638656278092544750163809498509000208958862749471217988168074, 15966957423758214484908221279704804637797098219315690044478495), (-382823394394151671682087310060009603171630340, -6376357229229246821160198097783478124351371480), (203947952014390962410301181647, 2545358475305605358702530982165)], (-9008805636443079860295539275374952089892574910479663243143516350042734037806, -27714532478643707184541622498669382714024704639109593109545186376463921870110), (46214390000000000000000000000000000000000000000000000000000000000000000000000), (0, -19991317706631292954182138299044889036010133249323889165024761536748972352663)⟩
def fp4 : FP := ⟨3042487612585951321031189753058409132018156002371544, [(-540001655506939107715982626269827181870205903300426445662402153564415185559, -32858966953115369973350623359046196628781129784031714325117828111578968817199), (354877931058602051584558169740731762622638516097406742461433, 10794201074379777455528478624692427978495359918962339772221374), (-174898086590844199625140062098144536723003248, -3544946617180530065614361727289578616324121478), (76612474894128697196665758832, 1163888384881891080021964125821)], (13255924132106371987871347893515563417554260147587621970237277662907377091275, -21435452984704736882101956763100116876548862878168653624999733435510926839635), (23205580000000000000000000000000000000000000000000000000000000000000000000000), (0, -16433920648736078563251467351804439017284479754303212998189794107435328117886)⟩
def fp5 : FP := ⟨3293506158773918969066236896407490348881271560351704, [(-460842965082751390584010256637089280925943641075629222394058280752003511094, -30355782874553515938195435203836286790008146915852657443051336550659896324434), (279784979746348971625366574581237574918580861353831316450929, 9212611776885702571332283842158551983963947234854361626853136), (-127386594241578044969789210093599345349642991, -2795271058670451216170724459330498771380893158), (51551007988138846099656684108, 847939361167214771499002389580)], (-11647044554586950378152743756979928142919757774656050289311386661341298090932, -18623645267334886889083819119693706630469588638224826957568875274693270933819), (29351820000000000000000000000000000000000000000000000000000000000000000000000), (0, -15181389555565189456726090091630290748379756354052188927061877537988787967685)⟩
def fp6 : FP := ⟨3758617815882567125721776348070533282140559735083079, [(-353864357309195347605735218646630400490654747151184221832738854255468904948, -26600817555763522911035883730177438356079961681792630242358182117353525878233), (188261624165388394194390551096914658712235245590467127202500, 7074782746516429954618076538366641610105522888574702479852149), (-75114265668734382693691755853339315701097990, -1881283860081058533062075549141544906747710323), (26638201809529008073183555013, 500171084712731700297748321301)], (4154343931550839162200411200314920036599351185110476367472708640475767966207, -13094499155906914644611643994267216892842971557142529781353455719549354065064), (42264370000000000000000000000000000000000000000000000000000000000000000000000), (0, -13302762464626752472154403802184921320498408130541583761066137033933739718998)⟩
def fp7 : FP := ⟨4091871901214749518739812691463325439572616596277728, [(-298580268928035947381265153728855576568839561621396953103602867024549052014, -24435044253675473065296259702676867091366334810753242054233771630282775307935), (145916441690617643522515910039940696417150197310194726898902, 5969822375020856182252768778273297768578520861959572774562718), (-53479458802354323885079827097195930606300759, -1458293061498156301379332365502445828591537521), (17421904769761505915441286520, 356174875813440046131935717174)], (3526858464377550605552483358437424272659646077573372375347678103728231217962, -16009997161391598098286899834922489219604290961372258969342748924401020582825), (19614970000000000000000000000000000000000000000000000000000000000000000000000), (0, -12219346354698091818640610037962040238641271399783494651691500244363515573324)⟩
def fp8 : FP := ⟨4332707328091499951949612216540680578264566837183687, [(-266313672638969739886313307054509813455640063683584936506631164842038683174, -23077184020276499572513480824777008610917691740997847814330607551334167390864), (122915392612103586544143125482945130949272779822922411457982, 5324854993334705670929060136146622610874600107756597559426059), (-42546228237789712017815151781528407062950683, -1228499245128428061556984845811652670908633476), (13090132842165111479890622181, 283389725063005608062320401599)], (-7460661656336063830785288532816172450353256605145172984244161452648501747047, -10137822069022440177988552608271441528406488358921838953888270545440385814182), (32832850000000000000000000000000000000000000000000000000000000000000000000000), (0, -11540128657160957164558664938985359267760470726234662882660279693654260149263)⟩
def fp9 : FP := ⟨4800515088116715972794247274942751604168684400114443, [(-216943785997449551034081388278931151428511862818503129305199519044634996697, -20828838359078410085645860627342790768614703351758820225137258263661162421385), (90373741030947497311727996306288024650521685673844212956834, 4337934427823332876923814282226609779542950583141941040667657), (-28234679620194915439784024320086206639109218, -903345289878794837124886512717568161832699488), (7840707251786745864388251734, 188095076870270176298411583363)], (10077833344640530002269423450563377022939130609105012240445069030424163531730, -8654823145038079682782119314166052241074188067261724019720202614211947572789), (14656300000000000000000000000000000000000000000000000000000000000000000000000), (0, -10415548973853019805221914306955458075543922097243274739547383210046032441719)⟩
def fp10 : FP := ⟨4977383247767230218191678467856372405772317829967666, [(-201801327117285694110512141983656758388006402408086169356928341792026481637, -20088850899415453884279901719069039656483360923831930427264876756414640684003), (81079135435266338795510325047303775667286042980424276690982, 4035212066833187927281583023596198901462955877792976051456494), (-24430978130992002476747115048763894123337832, -810464116810016210106207830497350715036864696), (6543430113535780980607589638, 162763625981132380498407802912)], (-6366937547765596151583846586596083333800663493688571351631485820814586072669, -12646085413414711575185531794742465796578311074243900698009419859462848382712), (10626260000000000000000000000000000000000000000000000000000000000000000000000), (0, -10045439041172719166467240961061961587947558728926479320233065354092833141904)⟩
def fp11 : FP := ⟨5297032147771446064414729660888099006382501788882122, [(-178182928857349528141870225702765625358181555640093648376757868095452968420, -18876814046829058939913196377361100878520213130570005303099608362954813896817), (67270520287191169065380616890974565993472595039320860577038, 3563023594024266897172954076338741171168524912961653550804474), (-19047230818658332162240530886459980707263019, -672465473705301101209288288931898886674622175), (4793729019311004763339489116, 126906118086738944917140525239)], (-1929532923039881703239258632570777168071044496286969336088118888212920608991, -7536448496980685740341517354777344458860907953772214358681794766199644479369), (14228650000000000000000000000000000000000000000000000000000000000000000000000), (0, -9439247979840158839594375223704363370054717786063208281704847574250100460075)⟩
def fp12 : FP := ⟨5644624769706339480436775947670612755278226447171663, [(-156915474650304843780697967701448891465637873384914294880449567447132423364, -17714579499226758588843795258753415145597270015939837824828490139873869207910), (55593833007034526226748146484705825375612455685976504654223, 3137817043682402266373247659285976687816263084808757187351207), (-14771934252450901996935518511906784203754159, -555763859416466690129360556550997064396148683), (3488865534662124658481940784, 98428051253553567311286600645)], (2691814966878454043400135399838868649384410408123889181840208694357615615746, -6980275983376911878078025865249308113074643828047220932266427641780178522107), (17505720000000000000000000000000000000000000000000000000000000000000000000000), (0, -8857984727052324577675920348037412242531838702820909355515905848996898486664)⟩
def fp13 : FP := ⟨5934704400260235307965364867499221903109877280646667, [(-141951829577198642329181882218236144077499504452584688007424671280483447599, -16848842952335836007825824856768602855396401692416953742319124255692842991628), (47834481666859220409215665195062139922788423879051793451830, 2838633585105566565637976711380408216940099737924059462403797), (-12089049002163165125939540659939608127163243, -478209012824802451434211980445315417091830441), (2715691323713261729383202365, 80555524928529447314958994908)], (5231754716274159670090124271894310201020945977976310371231031093336699575925, -10917334406418310462806983238219529785100219169549151193265822860824832448603), (8205200000000000000000000000000000000000000000000000000000000000000000000000), (0, -8425019449630467267908276363235809179671713112173755040638737966127368001045)⟩
def fp14 : FP := ⟨6083177852460980984425990182452400380291009045121918, [(-135107555722272904367783983558436208609938307218108409913082243703277854541, -16437665813397368179801205551756782723705640275474695874555563212570225987689), (44417056996553705725545814051722047022999496545044930111085, 2701786033413193145799170903609577071011332895691704859817106), (-10951444463830049085194599136157884091845734, -444050548365473432228115375693950493360295527), (2400107684772131095424378222, 72976748953943609291722362499)], (-8461173752744079113828570460251157855452463320348325396595744746513440707294, -5211902409397814886678236047035466840804408349532336634580661594267534187267), (10859420000000000000000000000000000000000000000000000000000000000000000000000), (0, -8219388157420424924938230616699914714021837697910417737087524823276156040564)⟩
def fp15 : FP := ⟨6511254404808160666087505425318370502934814929516672, [(-117927493388082011352420592890817471117560712526487212942480941307521894835, -15357118215422684782763376634869431575103440497380639097720144010011867145220), (36220529136185049547573321017049462065693105703470152250998, 2358271729887704304518312164865595107148875261414722764258311), (-8343480216031884829147444269733227770426466, -362119863437646089590200295105879116419743211), (1708356998068782257732576300, 55601336252566401418107490142)], (4682260994128724666660414902266270203254379954240620891764959544963427875183, -4810312035214790605919085041681462903650739868788128340174289655404813591209), (10658500000000000000000000000000000000000000000000000000000000000000000000000), (0, -7679011891023345220724798868313778629869477506778534049353963544502762389756)⟩
def fp16 : FP := ⟨6707981052949417371447882889652221677010714495174556, [(-111112321478052961478308239733625814375191471228272786580424056159981050788, -14906786944480077352842855313073842954305402155199902923732656394864332954795), (33126554063598263557375764192736907324712389210673728439563, 2221999510601374385777162965206143566829009834680887148007339), (-7407020075768763094818065788814152964454268, -331191925269491142934775558451383752422621418), (1472143738344506231285003851, 49361844565286187827803412878)], (-461421803440727525896085720752916860960489028094643864510212588184826096917, -8345277571503085964336449650428009757863564143881111930319073502538038876536), (5167870000000000000000000000000000000000000000000000000000000000000000000000), (0, -7453807577171913812794581682763316190934645709482328385249702719920156860593)⟩
def fp17 : FP := ⟨6954640171117397925292685752655473844301247420960251, [(-103370883344146084810519379262408435622237563631682392570328258974679867261, -14378145956581774127117719888804032636208027698614262624752890696926026387419), (29725632967658405820370609542907669803020201240148352983878, 2067203956092454715041304603657441846548564918433796059432308), (-6410881884545620121337178662902400746863106, -297194874377827443802578931631284885631552489), (1228978921361915029879416341, 42724485828289675010944142545)], (-1654145928408990323872790584993015143624299211150915607719593361082643261970, -6365187838812052007380028391916954378495749318542819745745613133618793032292), (6723730000000000000000000000000000000000000000000000000000000000000000000000), (0, -7189444567908756313960666941438110370211541782418057138739706329866233321557)⟩
def fp18 : FP := ⟨7206715767448190758252210796982616839048090662145670, [(-96266307133029579474702225909499086798466325503058433772949304930566956682, -13875278269792290121316176903955315578200491062456828697865763642047139821860), (26714435989521517207532651639422503740812617634959078541687, 1925140798622810973860178877481157925922057091513991061906819), (-5559964285697143724315965105021205270695536, -267092925893218113328442596013646103000830873), (1028581012712508343396788962, 37054534334318361923443404603)], (-1576058608222237403100664470480402517114695928666108425287024220780587225986, -4407206560298773101210597784244541115145669220682911045104547254178596958896), (24720910000000000000000000000000000000000000000000000000000000000000000000000), (0, -6937973081419913391168016295183131221442883812567785815882453850965752104528)⟩
def fp19 : FP := ⟨7570469069908393316832691676203034592281190353069740, [(-87237956030227721022700665582130866806840415522880660587362399704763393646, -13208644956977347345214390224110110513379956794235034108003715114665304301057), (23045903759513579110918861515408426916445634793321012340425, 1744606911385107781550132691913643825863579285689426492407388), (-4566011014975297493081249034026661246373914, -230418828044358805002279826280488063817994105), (804120859559268579717968370, 30431221615725925533731805765)], (6234057031280140210358350394796756498374755207262656259432201302249510042545, -4028837252703423198439414697692073144627977951225798877179981750237290247701), (6357640000000000000000000000000000000000000000000000000000000000000000000000), (0, -6604610564851700327659858859559940015649884093540152143544337110084397362398)⟩
def fp20 : FP := ⟨7714484006887480537268266485630463701579603244923446, [(-84011356094392987106635993166388122254388086695141705489463302603525188337, -12962085259742475375119902557699001975928494797580266851617198393566316831720), (21779247209642150277168392261434265883767438076331253187010, 1680085963728803364098792902352091574119951433883085779157085), (-4234507593924018731021496806905463795875196, -217755878014565561541272068976410573246752544), (731820150749989671354672453, 28222145099095232677613295756)], (-3012894232918127387479718248469208866082030673526167125384354511645259035595, -8367387876506470223794083526058460943281968035539639806966991653677344899396), (9702850000000000000000000000000000000000000000000000000000000000000000000000), (0, -6481314881897489176855363249131046410129341634460813316182210154020103236073)⟩
def fp21 : FP := ⟨7933737502024936792276359287711622819061324674312003, [(-79432293268215024177713297562180101414489619157665904127456367298061425829, -12603899279477609370316500634625053826234307925582257745509497027172370368496), (20023132477810190088421519779276802000199260267578804561849, 1588519675580023529197327716990830790692957353580005607251884), (-3785493057429587911593652220252240469470860, -200199515111479386084632425581392432298350218), (636142798154937516726253471, 25229938338706392642797376769)], (-3160456735937588822693501732351085062716254851712757922863161445941430314376, -3583572245223294376054875815758346290179516091299068064700833672658365325440), (4201780000000000000000000000000000000000000000000000000000000000000000000000), (0, -6302199938835692946933243534062868427428085276222138354427632407919937580276)⟩
def fp22 : FP := ⟨8291038085408603018316483749477060949750888059378215, [(-72733818735310390573352949365182187292301685170626130229925079725252048566, -12060777224633284808176522595119375780521520731198504035824103901823215152232), (17544527689268745312867531179351293604335356092529484854513, 1454570570538451391691386513131185393537350129316437580574676), (-3173971121869412554009972690831349306609531, -175419755282752494989029398459561238073510595), (510395073016145942075547493, 21154677342247164780497097312)], (2976398087944104571450042465174266699828682643633187700620959495961641057414, -3495983550429741317477395669602354238824474713693152958377303642765657921105), (7727040000000000000000000000000000000000000000000000000000000000000000000000), (0, -6030607926888551423026061896394675916117574156055643005163122119118549936048)⟩
def fp23 : FP := ⟨8473549298051705010573531120682774141710662793424082, [(-69634452002028622286456037856547690756032276764751260977996245930422242162, -11801019237640095540567072994353457264448341884026216173672139602171975257033), (16435150153569312736468100731695542501751669205348917857949, 1392592060902459989169071380696056914875880778111482075058078), (-2909239081590935002261818253937088202252853, -164328612482202830251714940143138557134177383), (457749192472009420120891467, 19390425339279904621794785755)], (-393669700563869355952036404566702456423235457398353542489856773771009784581, -5444821302007021849151546553960488020153653279703476207596228917134397195536), (2291500000000000000000000000000000000000000000000000000000000000000000000000), (0, -5900715065350045652753182520253981961404082205804560702260126576448503068650)⟩
def fp24 : FP := ⟨8742527461312522940653166785091921325217188640126903, [(-65415669259494263256760874202966577982056457339069577863024892607343079626, -11437965698025320576319346981615979452437439333734890534384509955109730554268), (14964443622069296128091576609295806734348883901546187221632, 1308227800994191914280566613351707701287735767142174486145653), (-2567413899851739318069789688801671632923596, -149624858038800288612049077566213802660269843), (391538023456025511439409018, 17112360447211809121476379457)], (1914481138452565458896544875132031139043593337256692808194759958707333256489, -6057632691073308320680296857077086301632378707560454505636698521658488150666), (3284190000000000000000000000000000000000000000000000000000000000000000000000), (0, -5719169910676318114846848846566282875149905325496251938303798048721226068188)⟩
def fp25 : FP := ⟨8880911120763446542368234807950937839544489340981868, [(-63392983410610212660731613574924137554823731820558652077594076389518304146, -11259749026993218351989868207408998720780371431125293349088620490584431632905), (14275781665516311491662659691425614732980597780855072007533, 1267779294805290295182027130805780216887607139891442561341816), (-2411100305217717962839643601995806802784297, -142739716967357203537302806881586089717794435), (361970808254051239195239499, 16070605423948376687578588945)], (-4376598147419197769935802193216378995114101457191258706048285688809029492726, -2758718391334766840505385658280260500567544985960451079709027031092314581125), (8483970000000000000000000000000000000000000000000000000000000000000000000000), (0, -5630052966423759855107496781156289676872499683222505335050992693810229739616)⟩
def fp26 : FP := ⟨9249189927055848429625972524181068487872179402773065, [(-58445343820420773590190207178462065647102262260659033883786944245150470778, -10811441706943031933265108559419008924638194594315529325505434475582426608801), (12637568555134447032701622525181964182272629528111409567108, 1168838559244129727869670178330723339009894059379262655922252), (-2049435072169207694518688612359594826804319, -126360913410559290908251344373771157337512745), (295425548446645305865281277, 13660238694369072367688836019)], (2490563324925595798226012438608345246345776094716436001428632580758844681651, -2596352305141080932621383363063130437840701662546942557179035704423632106987), (2088220000000000000000000000000000000000000000000000000000000000000000000000), (0, -5405878827694884046976165788432301587718122116751666026211182580199704714246)⟩
def fp27 : FP := ⟨9465134404051988696659792581520815393772802701565485, [(-55809009514037899620659348529837592982829610257879332948852522605311282378, -10564795520147697646518202869784728177065255847859434853983365426832487167023), (11792215473955756767645739508258402101525208876275105153258, 1116117897369899232957251452385102044808555703432338636453355), (-1868717795649688205640261667229630837641968, -117908992502246016041074318938851770097467183), (263230054802485779464622925, 12455801044836207155239289798)], (3665675029115537486877201959777255827341131107644613781807373972570189274006, -6128771735144425047014869371804875893379660405067262262295810948071123178731), (3571210000000000000000000000000000000000000000000000000000000000000000000000), (0, -5282545166880587210066984672749068571903036169672420303006395244631944463560)⟩
def fp28 : FP := ⟨9587063422824530975874102921924678169525646122498800, [(-54398508306024081570349883147065336230553143899079004658406358068687625104, -10430438984737998196278144277410479530895567180017203497021499541384582641342), (11348006434934947669284815632269139722988470351568386701433, 1087910982166363219987144754944040213476236958501073462278760), (-1775454233175948720551780950879962548003348, -113467718056903324223304705138754521462201071), (246912416525205778319217440, 11834215278681337470967802075)], (-4992438871213871000000665647282577089998128169925771162154007557381776379844, -3606722203357380718692109738940922410970791440055537619777978086966135413813), (2058610000000000000000000000000000000000000000000000000000000000000000000000), (0, -5215361346307757117870122063519058306151480646586762438509079939091784275265)⟩
def fp29 : FP := ⟨9883119421819369223332442013862232782065803906342820, [(-51188311305705624246732383448960596322714800783884718041423680227880953190, -10118003872711104999601291855129843625453021219485827842050238510754749550056), (10358470640573422918224998807492214361247988849219382333228, 1023713821249825888330042915286179973938095104183363215600973), (-1572092278267757426905043761537894547752038, -103574101753338215495768176536362160070269698), (212082191235311010723740162, 10478826899039088489380222559)], (-87350875271388150484894681724200965597513207558393293345010819896694200528, -2876604577018476220781243358087252302297316125503519211197990901065564710318), (3029480000000000000000000000000000000000000000000000000000000000000000000000), (0, -5059131420552598361363568856968510269906098899134569756920770145501138821316)⟩
def fp30 : FP := ⟨10131785100573139122878544794029230890633286638430089, [(-48706563442354832478151098924631811281383346047753259018598817226667067784, -9869688675707420753298136473590610139025175827049887965438137923912580553878), (9614372352792690784841684334910935431466330546293438567992, 974083822260649366838450362031369090718958283718502210446985), (-1423351374215023382168439699031708956959337, -96134357867187713458593771566869364974971483), (187304091400908333593345694, 9487468566341782025110581003)], (832912027396407011070250917822344524746818690644303477595529204269159979340, -3015750518345235546790220913627871225709905827153461051666465667854536591852), (607140000000000000000000000000000000000000000000000000000000000000000000000), (0, -4934964520434960544447509873388808612411632920044852093532312124442617646280)⟩
def fp31 : FP := ⟨10372553804047833941639840810869528083448117306949576, [(-46471695786956003119316148390667749648179790344145855147164373339600638175, -9640603298310883762401525408117247807165099281856861660001331222910779379784), (8960303673636560893688110941494074668326366510545895295930, 929390723368933754699721776450180976313756626286134493408780), (-1295730961135478284455841839994651465466448, -89594708726236009285592294321438521793912092), (166552462256927956915655328, 8636868296423061623263132461)], (2089818078963725257083098553705098309543796654203644539079765775088989279922, -3926524072301468026518112593268855563173024683217904299229789034175495936349), (2094160000000000000000000000000000000000000000000000000000000000000000000000), (0, -4820413655553925976484656834895150715454361261803786512912125994573477109708)⟩
def fp32 : FP := ⟨10544662305232609449367083241411180899728275392853514, [(-44967100801766247699433233656688920696208864651405909847433787311933557937, -9483257855999592041892791260545666419307553625933677415414515031979007399274), (8528692238797506449559247733470530728962101321712846070932, 899301575232234629854331083448331287528719713820019299235802), (-1213187722596342690301117107701396376665289, -85279252176702879517065438715120867264994016), (153397327300430626827598695, 8086705846238744370262399933)], (-1166805684557730826939563898565748292301141201942224820749038821450997961071, -4925013227021209793500887692951263449814322587155270903225557429465799447726), (4636220000000000000000000000000000000000000000000000000000000000000000000000), (0, -4741735539049775905290814525663260921618142374344520436043030137255909326561)⟩
def fp33 : FP := ⟨10716861118427640751512335196308619121347670788140477, [(-43533676502178451938833763835864918731735652053371560835731527208922835613, -9330887300968065360324115178761901497589772583501641524185727129308156799912), (8124156584772575675180783859786948398758477235937156903869, 870635626423773112290796142329757060764227737387943520779086), (-1137075592199345427756670080071169067849151, -81234492359633466107404267073263593531022353), (141463603146965852225204680, 7579403920781019103815419242)], (-2524701814288829774852433641092781236901893830219632175260355414366386027602, -1847676962107678193172561607042912942054963638702743099948130804408517697087), (2009660000000000000000000000000000000000000000000000000000000000000000000000), (0, -4665545204651855482080896815237371194170148902853751161513424553485797836185)⟩
def fp34 : FP := ⟨11102953554316967452465645030994435041534596839007306, [(-40558711622956290071607300753913584648897957262781207361048944314261037964, -9006429827452388806712487938002956244147472846453346911445693433953319567316), (7305783802480668319421861408179752781647670257271696254808, 811141332277355518838998664698805359713323757209575321836786), (-986978765328782519715269569307076914830866, -73051911761238193624556356394699301877024632), (118520464137489873238572569, 6578968864517146851613104601)], (5604958424495746090636375811030833657604975086997580830413069036187271682963, -797904987172367858660757648443634428459117011505269215339954363813589134916), (4674550000000000000000000000000000000000000000000000000000000000000000000000), (0, -4503306237875720334127220006590512481009550991094075309453245079649392703688)⟩
def fp35 : FP := ⟨11187465917699263708561207871677059496031174987338587, [(-39948261038580058436591436212478349827716303709719078988241226958946846816, -8938396176809355899992873991061396646186399246687912946210483956508670317597), (7141467674748522871310313163374437575520012307958698011385, 798933303500401038062046147565620342890227927311114140288763), (-957492635214289254008928183104732836781812, -71408970963187840006278283622168072917260543), (114111127224563298193554004, 6382434228815144395034257093)], (-3131427359724953839742304740490375683005035817630316749769036029216583497311, -5772157474416411133439927918957484292023326651839039442974356125591290579260), (3187450000000000000000000000000000000000000000000000000000000000000000000000), (0, -4469287358533705515202777300408679097341893285252251695176779645772899997728)⟩
def fp36 : FP := ⟨11432022091545271276589093727619107980991765772382989, [(-38257411890474368961406269090656611167349082914371651498875042625961094864, -8747191557944994525131898549175535650094472030338497247300022724831795238474), (6692898206343637073726601025631697864708831295636282336212, 765118965218196231035533603266604815404774144235304904948365), (-878155340862803238366881572409281738583083, -66923861004167948624514386776615317415605468), (102417266998967303910279807, 5853622360501628960868816549)], (-358319717866722096168216154723459340173808521096705592533384050812114214483, -3416579356395924500665577731517900708963383154389491232574423550692412045858), (1846310000000000000000000000000000000000000000000000000000000000000000000000), (0, -4373679441800438192258388298085283652499081764971624756089738943269681352855)⟩
def fp37 : FP := ⟨11622668032085755438216080431206475512732985123238322, [(-37012660174412741481918407468563366684098709425209840205784821759497441993, -8603717243832011033763460262527400347534503061567131724555640839862698469029), (6368929251653784658818631510374122210896631162476878759721, 740225804747991098457754227596907547778750046232897845710483), (-821941925906683648779213029728105941341207, -63684577896256519820578807311393941865918105), (94288915613768869313222484, 5478936787549984698034830122)], (-1256214744816741300274809496482491582888367772109771352723811817335835437845, -2455866465445410595974422647662984076321918266618778862251516447719352309274), (1492030000000000000000000000000000000000000000000000000000000000000000000000), (0, -4301938235004997293333916228992561105647151181743081472396741216069709078326)⟩
def fp38 : FP := ⟨11879078286597621732297913970269982434730621059280938, [(-35432094155300186104971096039081270790390768059648345953622592816478394850, -8418012406578178841187087073204628189843088948331195312458269847944233619923), (5965356163807262888505974542613720310924277858090486926244, 708616774440079120947248004635855052447603871988354570155579), (-753242184685731476308938920984587582071507, -59649334336847310499880346234555808927840958), (84543028863666937650571464, 5021021475437008968705951709)], (302436103410568612456415605164690796006082027431855598002600808335434432423, -2144134459062833886771164940660399268935638667360267614680513787076649762234), (1536530000000000000000000000000000000000000000000000000000000000000000000000), (0, -4209080771562192048164869083565525203835742200573116937964519498827686102335)⟩
def fp39 : FP := ⟨12137012500242064591894553297049992272300131063172874, [(-33942125535262930961746677673737791710012752993782187855251286701664561835, -8239120038125431412701671330535942690388825917754303515832753157239043856012), (5593064932683073976830463302179132130945464371873604020331, 678819469347541588276780626331443173703641698793068698592179), (-691225090057806057306305249919628876976019, -55926852516589299652079970356901782567783435), (75933627392605353845592281, 4607645895899367448208708441)], (2583697025953190680819762370820883217878537979743189784515606818097563904649, -2492734814047330831285835608745200440087421095762190006363106502710716293815), (838020000000000000000000000000000000000000000000000000000000000000000000000), (0, -4119629933560897581787610057547436123928397737789421527739411252194812116670)⟩
def fp40 : FP := ⟨12294682929355258820081746033077001649621438987386352, [(-33077155541465832192133868608842498612699590400880669090641003976613169496, -8133462791745773398774569226674922638310093857899524129609531398137181750917), (5380636277065997328850496671681763634830194322812397248199, 661521228864942357366468739158110598064498894132744955894537), (-656444455365811064502232993792953516826987, -53802803247799001975737752735291600680632088), (71188102441599740312858083, 4375813849922373669007151738)], (5482656404105987109454192217288217413231581763742746938829859834226147826, -5216655561490854117590981111765288761174495769414026981591935893323444032475), (3519080000000000000000000000000000000000000000000000000000000000000000000000), (0, -4066798654938719315413460447958403780475205233995632507260814340369559539969)⟩
def fp41 : FP := ⟨12425681855434576718473200796612992444157353877469356, [(-32383405097191217413943885871185985152841353026726768473005312603081593761, -8047717782667129912118565000579897369743580854847155798029555938612520630661), (5212250101279582736660266636807735888595560146607565835685, 647647128245310572476450442868733997128397744938886178459802), (-629197371417766913634608063356633086356244, -52119125204665875113026634513549517129217049), (67513976195801018813434665, 4194196351732794705044993621)], (-3225057472469791682712055253152575730245847397809549146350122616781311739690, -1293963459656851697313247746277029221925973194970709862317748423680551918400), (1055320000000000000000000000000000000000000000000000000000000000000000000000), (0, -4023924045514788073005493565722712222826096453783321768021970236898084397717)⟩
def fp42 : FP := ⟨12751668387959649512427932376690607626808830988155498, [(-30748880369910428012827295492487783222096475985535296623098688881999058778, -7841990515562796379349968352115116896451219327570171433840491015145897482285), (4822648564500252528348657080351864715867791241033273093853, 614958697525328498999340632755910080837387393537914539191522), (-567284557253457731815089099056076403280405, -48223519824127006513094298303282893348932148), (59314593596949409651889763, 3781509417228717914127994643)], (1048809276999539663271389893847095662561057079397669598390664895577776444364, -1692556777639019903138284382179387746064095109112120925900813530704938903178), (1346430000000000000000000000000000000000000000000000000000000000000000000000), (0, -3921055541815287715973923634945066682062290952835778120982940910581390183942)⟩
def fp43 : FP := ⟨12957870419995605098576803390617997360864095326465943, [(-29778051232841972799959767402625043499276751260209273427607170047157131955, -7717202584703133205586000169634249580953818400600262680671620916765253139448), (4596065078830207895499191055255165202554288055022200448104, 595543290010134940772471927776486785659060824028244301115380), (-532028839071093533573063556374117764486787, -45957913551074341318769418436697882538741679), (54743114362944644176598702, 3546506864618868494181722070)], (1650508521941794888734004478159789462326837560567266411235752936678010420360, -2848840392805637811719300211933386845777201013218204174369217279819694259270), (571650000000000000000000000000000000000000000000000000000000000000000000000), (0, -3858658744020451350122833341536901867871715938780782788583450506875824418026)⟩
def fp44 : FP := ⟨13108768853093265672356637246150134905920354750297505, [(-29096441292503524739886499768405334017459397937796391560313863334962705832, -7628370467020539333265396788236504492727088224278408005301012906390592535319), (4439168669022616362473956282635085998753937910334973312405, 581911893792152732714023383212913215697934996329037119246473), (-507951884280279202519511619511381829049780, -44389103410014848873394355946888006408913049), (51664100941074814788894672, 3386017459182976100777302983)], (-1061772837088111256488166119521792332487266922314816104327092287166080113092, -3112495580475099253900522853212197692811618671719953131559004010963561551101), (1258900000000000000000000000000000000000000000000000000000000000000000000000), (0, -3814240723925919259959734859020591490041816032749092176767019840586234793624)⟩
def fp45 : FP := ⟨13349773720299758645013049204264060766497417494390468, [(-28055376629735483585387750000080374312533108167215322139312518492598535386, -7490658592895095420071220731386502553468129168495201710423818580858894046680), (4203064960568726838716182136026187253348436387672831577750, 561091790511552945548922469158595192767002878090559161718301), (-472253661700346793622636796192747000146810, -42028291234277908388146100965502748544893905), (47166104887237532417374036, 3148063316243976554640257351)], (654694817790489469250631978176359585956963945864364378945188209000652268491, -3205935144642326690115566113673340337473070609140970780526589723633967680175), (519320000000000000000000000000000000000000000000000000000000000000000000000), (0, -3745381835496556222972074851903727666164292540424233940604651930539021611451)⟩
def fp46 : FP := ⟨13475650975337387133132606415716973617839606861364716, [(-27533696270269464479184428198156175558503415972432524134691600069303835496, -7420689619982001747416393191704367427423689438287913425473450608738608574674), (4086380282250515424872199397304362001744338907870200490862, 550658763316783220571305545799568534106891460379025280052377), (-454854308815220323140346457178100742145178, -40861552559434428174760116227171397289490958), (45004022253323127725258872, 3032083751137579160561450072)], (-2235520062046121692606150443748400503828008683711387584815556205725470774073, -1392555307903145095508151060771535961423877399680449706809225120490995850492), (1532840000000000000000000000000000000000000000000000000000000000000000000000), (0, -3710395890447745895833045692693826078692656060887495333219672824261890113548)⟩
def fp47 : FP := ⟨13811604205453344320019155519028244785983527462414624, [(-26210545755022258772175918106673555563846382292076880663649117680069415297, -7240193679545854623380491532355105091621256810863389545566763239041288625930), (3795388554259191760966303989776921351274380049669468039978, 524197175246269653136535199442664288493380934920785631047106), (-412188422684138512273670940904480591855497, -37951895958484727643133654404243530424001677), (39790639182093831233151976, 2747682735618905363076502313)], (1946312208768016884979859958754889737638287363880655536683519833384359054883, -1209233191587777463175411599083653015535816647997676597008622652798092541594), (-106750000000000000000000000000000000000000000000000000000000000000000000001), (0, -3620144282751608733329231574746646757226293432422687666249241945210372939823)⟩
def fp48 : FP := ⟨13973620895212138895045004652338246084679005256538260, [(-25606282390603573047200997781438522162282026109490379462348675694861514511, -7156249653240814568931593721390140911875779966618057000691010190140959731790), (3664898989570863918708523032010411247342514525822285578608, 512112534178114114251302363480830725963726139379555601210556), (-393402302892115204974467103485844817216010, -36647113006939439402271839688324484175653342), (37536814181118898626537984, 2622458161777263392732061812)], (1478230005592657466976529438701448905386440615458848552067110110572203920688, -3687126099081501073028373319825300026040095479480211149660036852222246264436), (539420000000000000000000000000000000000000000000000000000000000000000000000), (0, -3578170638444312170133333560113214758609478217121932708224677429134233879966)⟩
def fp49 : FP := ⟨14112370740402112376194035381847535509030066087974762, [(-25105252778790223894732466203946051900665974849902339366589019635596994838, -7085892694915959622798050856596028885135570180308157222927146404918802414211), (3557862545384964870396388378804622666335599130369350866357, 502092450101462738809478492620775625581001276976214010500744), (-378157900979777636844216434876378356921209, -35576839033078567112996094023805229273918456), (35727518450731273662073522, 2520841700629979970542047702)], (-1996909963507242768288924061582683843297794255114887653741475090127356480223, -2887947483446247076336128065193722890599636882434975841363723034539945539088), (-408050000000000000000000000000000000000000000000000000000000000000000000001), (0, -3542990821298060622096027776419091264185064836811798736427242447971333555295)⟩
def fp50 : FP := ⟨14311184580762063273940512386891392996623310243035463, [(-24412571985572832629760183583924356751244326161069478266771351010080658262, -6987456475533476586611577127325053820455388179217447327120765892863115059910), (3411635684100360630323637582638150708975811201587495662139, 488239520238037637085686790022341525919615872668522144912670), (-357578382870407848745305358422986934357934, -34114691104969073321834516973004420984486504), (33313907392642588056331414, 2383661898642281364662903793)], (-1122304888237081211925965423627133218417531572556948076843257015131559773242, -1487578725358312440743827564749094868143738323448115304161652899534288114587), (404740000000000000000000000000000000000000000000000000000000000000000000000), (0, -3493770883733338412573540776523608332003089353294560004238961434059798046706)⟩
def fp51 : FP := ⟨14600098248676551854740250759642468242897574123309580, [(-23455967667175944730015673093166227319769882234744673692818589701302849631, -6849188649170986723808037999502935522998210224435512286970291434304218727599), (3213086950026862991916648007716274620725160802016761552376, 469108349695134822533699744177294524033368963097008978296198), (-330104289497747643067005913797081791927332, -32129362178996396817789764574423926374630854), (30145718331081516611589782, 2200523198259444664168386578)], (1424789423496646968093370760320459826265585153093964259189770075724483603788, -1554666918742316950048638913759393594049178002920818984665080802163958358248), (-14550000000000000000000000000000000000000000000000000000000000000000000001), (0, -3424634488643412119653899832020226459088939125846160595801005267512365327668)⟩
def fp52 : FP := ⟨14742276534255960204952118501043150616877277525047683, [(-23005723821846576734634334539875753941442484471810903025798198662737119264, -6783134849047642690554835597525678752157977378762650757556848165914059336229), (3121018539670660735221700521909799795806274585076152146117, 460103891170360193111463845203437786237926801012105807060255), (-317553126705861018500338313808235749822956, -31208749370895276829519902281964534355549821), (28719855490346123678783556, 2116858499133816884895169568)], (-383757245005969338774942527200626715718615044545252973020810473885421049622, -2376996096168737338558693595246564939684314609887063742197437898046637231051), (-177470000000000000000000000000000000000000000000000000000000000000000000001), (0, -3391606437704330456638839973006842150761293594219090410672482639882795672625)⟩
def fp53 : FP := ⟨15005352042078488035143246723695937062303732155952820, [(-22206126244188737114080749220654337427234925781018895142484350874629750083, -6664214835697803446104440324934192803524012474084722872574584228101253307347), (2959727919198018516667943392345314879418427616020350706467, 444112662642919285325856975486764625720935786810986095148455), (-295862845620398935278532835720940074285126, -29595964710143741941860999690970539908629092), (26289052937872381342649351, 1972272971304277546953274037)], (3118658604348258231798069037652607180344456192514384086056027075790978736870, -2682044020139792378144135387210586637041313997332866211303594726198995976901), (15610000000000000000000000000000000000000000000000000000000000000000000000), (0, -3332144414858671833089952324012306010006074306203937563191390918535795355860)⟩
def fp54 : FP := ⟨15092525761224146676185252467830562760242677047299672, [(-21950346801966580969809924139155438434650440129418861544817322560375683217, -6625723491529693720494460772918559288203061177814142654511318390683292714067), (2908738569060273227846010864176815788516244361104560400719, 438997299684837087306026501107697106188863768545212134538823), (-289086404409501471784362839178720292023549, -29086108734195789698112707812996344978512267), (25538567546131939291926946, 1927101683705155258278614457)], (-3271847812386945955841196654125607923553785834047961961920889403890928624258, -2613688102364596689157687935048735186537875719942547305765045114682040152505), (69880000000000000000000000000000000000000000000000000000000000000000000000), (0, -3312898105396013370510824956785881936004073815318229400176341323707950807104)⟩
def fp55 : FP := ⟨15302469381119889619825654425518544650859043490414551, [(-21352185282705066471310570855791172417913225137333634545892676139629079869, -6534823230171860278135803388882957135804735701598800960971487826164244108001), (2790655128007095562338146948204023949381761144428499404497, 427034587337774390089423665203597747334817097647556354449625), (-273545595888586521164033702646594342979323, -27905359548363888852797040025899099176182358), (23834125219811080406902451, 1823507510266997911572005444)], (-985556213017409075944612210635295900185463286798806858817874769185584222530, -1184016124075608766515661068847011017109473035320313276130445694083344109284), (-41340000000000000000000000000000000000000000000000000000000000000000000001), (0, -3267446498647450362212653624456193391524257895828849144341966190991472930824)⟩

/- 用 192 个区间覆盖临界线的指定线段。 -/
def c1 : CP := small 13 2 [((-40960),16384,false),((-6144),18432,false),(29184,16896,false),(51712,5632,false)]
def c2 : CP := small 13 12 [((-40960),16384,false),((-6144),18432,false),(29184,16896,false),(51712,5632,false)]
def c3 : CP := small 13 25 [((-40960),16384,false),(8192,32768,false),(49152,8192,false)]
def c4 : CP := small 13 38 [((-40960),16384,false),(8192,32768,false),(49152,8192,false)]
def c5 : CP := small 13 51 [((-40960),16384,false),(8192,32768,false),(49152,8192,false)]
def c6 : CP := small 13 64 [((-40960),16384,false),(8192,32768,false),(49152,8192,false)]
def c7 : CP := small 13 77 [((-40960),16384,false),(8192,32768,false),(49152,8192,false)]
def c8 : CP := small 13 90 [((-40960),16384,false),(8192,32768,false),(49152,8192,false)]
def c9 : CP := small 13 103 [((-40960),16384,false),(8192,32768,false),(49152,8192,false)]
def c10 : CP := small 13 116 [((-40960),16384,false),(8192,32768,false),(49152,8192,false)]
def c11 : CP := small 17 129 [((-40960),16384,false),(8192,32768,false),(49152,8192,false)]
def c12 : CP := small 17 142 [((-40960),16384,false),(8192,32768,false),(49152,8192,false)]
def c13 : CP := small 17 155 [((-40960),16384,false),(8192,32768,false),(49152,8192,false)]
def c14 : CP := small 17 168 [((-40960),16384,false),(8192,32768,false),(49152,8192,false)]
def c15 : CP := small 17 181 [((-40960),16384,false),(8192,32768,false),(49152,8192,false)]
def c16 : CP := small 17 194 [((-40960),16384,false),(8192,32768,false),(49152,8192,false)]
def c17 : CP := small 17 207 [((-40960),16384,false),(8192,32768,false),(49152,8192,false)]
def c18 : CP := small 17 220 [((-40960),16384,false),(0,24576,false),(33792,9216,false),(46032,3024,false),(50427,6917,true)]
def c19 : CP := small 17 233 [((-56069),1275,true),((-49610),5184,false),((-34058),10368,false),((-2954),20736,false),(37563,19781,false)]
def c20 : CP := small 17 246 [((-40960),16384,false),(8192,32768,false),(49152,8192,false)]
def c21 : CP := small 17 259 [((-40960),16384,false),(8192,32768,false),(49152,8192,false)]
def c22 : CP := small 17 272 [((-40960),16384,false),(8192,32768,false),(49152,8192,false)]
def c23 : CP := small 17 285 [((-40960),16384,false),(8192,32768,false),(49152,8192,false)]
def c24 : CP := small 17 298 [((-40960),16384,false),(8192,32768,false),(49152,8192,false)]
def c25 : CP := small 17 311 [((-40960),16384,false),(8192,32768,false),(49152,8192,false)]
def c26 : CP := small 17 324 [((-40960),16384,false),(8192,32768,false),(49152,8192,false)]
def c27 : CP := small 17 337 [((-40960),16384,false),((-16800),7776,false),((-5303),16384,true),(26633,15552,false),(49764,7579,false)]
def c28 : CP := small 17 350 [((-40960),16384,false),(8192,32768,false),(49152,8192,false)]
def c29 : CP := small 17 363 [((-40960),16384,false),(8192,32768,false),(49152,8192,false)]
def c30 : CP := small 17 376 [((-40960),16384,false),(8192,32768,false),(49152,8192,false)]
def c31 : CP := small 19 389 [((-40960),16384,false),(0,24576,false),(40960,16384,false)]
def c32 : CP := small 19 402 [((-45056),12288,false),((-26936),5832,false),((-14961),16384,true),(13087,11664,false),(41047,16296,false)]
def c33 : CP := small 19 415 [((-40960),16384,false),(8192,32768,false),(49152,8192,false)]
def c34 : CP := small 19 428 [((-40960),16384,false),(8192,32768,false),(49152,8192,false)]
def c35 : CP := small 19 441 [((-40960),16384,false),(8192,32768,false),(49152,8192,false)]
def c36 : CP := small 19 454 [((-40960),16384,false),(8192,32768,false),(49152,8192,false)]
def c37 : CP := small 19 467 [((-40960),16384,false),(8192,32768,false),(49152,8192,false)]
def c38 : CP := small 19 480 [((-40960),16384,false),(0,24576,false),(33792,9216,false),(47040,4032,false),(52395,1323,false),(54291,573,false),(55689,1655,true)]
def c39 : CP := small 19 493 [((-50807),6537,true),((-37358),6912,false),((-16622),13824,false),(24850,27648,false),(54921,2423,false)]
def c40 : CP := small 19 506 [((-40960),16384,false),(8192,32768,false),(49152,8192,false)]
def c41 : CP := small 23 519 [((-40960),16384,false),(0,24576,false),(33792,9216,false),(50176,7168,false)]
def c42 : CP := small 23 532 [((-41280),16064,true),((-12928),12288,false),(23936,24576,false),(52928,4416,false)]
def c43 : CP := small 23 545 [((-40960),16384,false),(8192,32768,false),(49152,8192,false)]
def c44 : CP := small 23 558 [((-40960),16384,false),(8192,32768,false),(49152,8192,false)]
def c45 : CP := small 23 571 [((-40960),16384,false),(8192,32768,false),(49152,8192,false)]
def c46 : CP := small 23 584 [((-40960),16384,false),(8192,32768,false),(49152,8192,false)]
def c47 : CP := small 23 597 [((-40960),16384,false),((-6144),18432,false),(21792,9504,false),(35872,16384,true),(54800,2544,false)]
def c48 : CP := small 23 610 [((-45056),12288,false),((-14336),18432,false),(30720,26624,false)]
def c49 : CP := small 23 623 [((-40960),16384,false),(8192,32768,false),(49152,8192,false)]
def c50 : CP := small 23 636 [((-40960),16384,false),(8192,32768,false),(49152,8192,false)]
def c51 : CP := small 23 649 [((-40960),16384,false),((-6144),18432,false),(24960,12672,false),(46690,10654,true)]
def c52 : CP := small 23 662 [((-53456),3888,false),((-41792),7776,false),((-18464),15552,false),(19684,22596,false),(49812,7532,false)]
def c53 : CP := small 23 675 [((-40960),16384,false),(8192,32768,false),(49152,8192,false)]
def c54 : CP := small 23 688 [((-40960),16384,false),((-6144),18432,false),(19416,7128,false),(31054,4510,false),(42870,14474,true)]
def c55 : CP := small 23 701 [((-52160),5184,false),((-36608),10368,false),((-5504),20736,false),(36288,21056,false)]
def c56 : CP := small 23 714 [((-40960),16384,false),(8192,32768,false),(49152,8192,false)]
def c57 : CP := small 23 727 [((-40960),16384,false),(8192,32768,false),(49152,8192,false)]
def c58 : CP := small 23 740 [((-40960),16384,false),(8192,32768,false),(49152,8192,false)]
def c59 : CP := small 23 753 [((-40960),16384,false),(0,24576,false),(40960,16384,false)]
def c60 : CP := small 23 766 [((-40960),16384,false),((-14208),10368,false),(1080,4920,false),(9113,3113,false),(17059,8192,true),(31477,6226,false),(47523,9820,false)]
def c61 : CP := small 29 779 [((-40960),16384,false),(0,24576,false),(40960,16384,false)]
def c62 : CP := small 29 792 [((-40960),16384,false),((-10752),13824,false),(11658,8586,false),(35892,16384,true),(54810,2534,false)]
def c63 : CP := small 29 805 [((-45056),12288,false),((-14336),18432,false),(30720,26624,false)]
def c64 : CP := small 29 818 [((-40960),16384,false),(8192,32768,false),(49152,8192,false)]
def c65 : CP := small 29 831 [((-40960),16384,false),(0,24576,false),(40960,16384,false)]
def c66 : CP := small 29 844 [((-40960),16384,false),((-10752),13824,false),(11658,8586,false),(28878,16384,true),(51303,6041,false)]
def c67 : CP := small 29 857 [((-45056),12288,false),((-14336),18432,false),(30720,26624,false)]
def c68 : CP := small 29 870 [((-40960),16384,false),(8192,32768,false),(49152,8192,false)]
def c69 : CP := small 29 883 [((-40960),16384,false),(0,24576,false),(40960,16384,false)]
def c70 : CP := small 29 896 [((-40960),16384,false),((-6144),18432,false),(24960,12672,false),(45024,7392,false),(54264,1848,false),(56728,616,false)]
def c71 : CP := small 29 909 [((-48005),9339,true),((-31754),6912,false),((-14474),10368,false),(16630,20736,false),(47355,9989,false)]
def c72 : CP := small 29 922 [((-40960),16384,false),(8192,32768,false),(49152,8192,false)]
def c73 : CP := small 29 935 [((-40960),16384,false),(0,24576,false),(40960,16384,false)]
def c74 : CP := small 29 948 [((-40960),16384,false),((-14208),10368,false),(1080,4920,false),(12720,8192,true),(26447,5535,false),(40284,8302,false),(52965,4379,false)]
def c75 : CP := small 29 961 [((-40960),16384,false),((-6144),18432,false),(29184,16896,false),(51712,5632,false)]
def c76 : CP := small 29 974 [((-45056),12288,false),((-24992),7776,false),((-13526),3690,false),((-5665),8192,true),(8062,5535,false),(21899,8302,false),(43772,13571,false)]
def c77 : CP := small 29 987 [((-40960),16384,false),(0,24576,false),(40960,16384,false)]
def c78 : CP := small 29 1000 [((-40960),16384,false),(0,24576,false),(40960,16384,false)]
def c79 : CP := small 29 1013 [((-40960),16384,false),(8192,32768,false),(49152,8192,false)]
def c80 : CP := small 29 1026 [((-40960),16384,false),(0,24576,false),(40960,16384,false)]
def c81 : CP := small 29 1039 [((-40960),16384,false),((-14208),10368,false),(2721,6561,false),(13433,4151,false),(22943,8192,true),(35804,4669,false),(48908,8435,false)]
def c82 : CP := small 29 1052 [((-40960),16384,false),(0,24576,false),(40960,16384,false)]
def c83 : CP := small 29 1065 [((-40960),16384,false),((-6144),18432,false),(24960,12672,false),(47488,9856,false)]
def c84 : CP := small 29 1078 [((-52160),5184,false),((-43696),3280,false),((-38691),8192,true),((-23939),6560,false),((-4259),13120,false),(27041,18180,false),(51282,6061,false)]
def c85 : CP := small 29 1091 [((-40960),16384,false),(0,24576,false),(40960,16384,false)]
def c86 : CP := small 29 1104 [((-40960),16384,false),((-6144),18432,false),(24960,12672,false),(47488,9856,false)]
def c87 : CP := small 29 1117 [((-50432),6912,false),((-40240),3280,false),((-34878),8192,true),((-20126),6560,false),((-446),13120,false),(29425,16751,false),(51760,5584,false)]
def c88 : CP := small 29 1130 [((-40960),16384,false),(0,24576,false),(40960,16384,false)]
def c89 : CP := small 29 1143 [((-40960),16384,false),((-6144),18432,false),(24960,12672,false),(47488,9856,false)]
def c90 : CP := small 31 1156 [((-48128),9216,false),((-34538),4374,false),((-23966),8192,true),((-7026),8748,false),(14844,13122,false),(42655,14689,false)]
def c91 : CP := small 31 1169 [((-40960),16384,false),(0,24576,false),(40960,16384,false)]
def c92 : CP := small 31 1182 [((-40960),16384,false),(0,24576,false),(40960,16384,false)]
def c93 : CP := small 31 1195 [((-40960),16384,false),(0,24576,false),(40960,16384,false)]
def c94 : CP := small 31 1208 [((-40960),16384,false),((-14208),10368,false),(2721,6561,false),(13433,4151,false),(20209,2625,false),(26829,8192,true),(40271,5250,false),(51432,5911,false)]
def c95 : CP := small 31 1221 [((-40960),16384,false),((-6144),18432,false),(29184,16896,false),(51712,5632,false)]
def c96 : CP := small 31 1234 [((-45056),12288,false),((-24992),7776,false),((-12296),4920,false),((-4263),3113,false),(2600,8192,true),(17018,6226,false),(35696,12452,false),(52746,4598,false)]
def c97 : CP := small 31 1247 [((-40960),16384,false),(0,24576,false),(40960,16384,false)]
def c98 : CP := small 31 1260 [((-40960),16384,false),((-6144),18432,false),(29184,16896,false),(51712,5632,false)]
def c99 : CP := small 31 1273 [((-50432),6912,false),((-40240),3280,false),((-29508),8192,true),((-16396),4920,false),((-1636),9840,false),(22964,14760,false),(47534,9810,false)]
def c100 : CP := small 37 1286 [((-40960),16384,false),(0,24576,false),(40960,16384,false)]
def c101 : CP := small 37 1299 [((-40960),16384,false),(8192,32768,false),(49152,8192,false)]
def c102 : CP := small 37 1312 [((-40960),16384,false),(0,24576,false),(40960,16384,false)]
def c103 : CP := small 37 1325 [((-40960),16384,false),((-14208),10368,false),(1080,4920,false),(12829,8192,true),(25172,4151,false),(37625,8302,false),(51635,5708,false)]
def c104 : CP := small 37 1338 [((-40960),16384,false),(0,24576,false),(40960,16384,false)]
def c105 : CP := small 37 1351 [((-40960),16384,false),((-10752),13824,false),(11658,8586,false),(25677,5433,false),(39059,8192,true),(52297,5046,false)]
def c106 : CP := small 37 1364 [((-50432),6912,false),((-33152),10368,false),((-7232),15552,false),(26704,18384,false),(51216,6128,false)]
def c107 : CP := small 37 1377 [((-40960),16384,false),(0,24576,false),(40960,16384,false)]
def c108 : CP := small 37 1390 [((-40960),16384,false),((-6144),18432,false),(24960,12672,false),(47488,9856,false)]
def c109 : CP := small 37 1403 [((-50432),6912,false),((-40240),3280,false),((-34370),8192,true),((-19618),6560,false),((-3218),9840,false),(21382,14760,false),(46743,10601,false)]
def c110 : CP := small 37 1416 [((-40960),16384,false),((-10752),13824,false),(14520,11448,false),(30931,4963,false),(40516,8192,true),(53026,4318,false)]
def c111 : CP := small 37 1429 [((-53456),3888,false),((-43736),5832,false),((-26240),11664,false),(2920,17496,false),(38880,18464,false)]
def c112 : CP := small 37 1442 [((-40960),16384,false),(0,24576,false),(40960,16384,false)]
def c113 : CP := small 37 1455 [((-40960),16384,false),(0,24576,false),(40960,16384,false)]
def c114 : CP := small 37 1468 [((-40960),16384,false),((-6144),18432,false),(29184,16896,false),(51712,5632,false)]
def c115 : CP := small 37 1481 [((-45056),12288,false),((-26936),5832,false),((-17414),3690,false),((-9254),8192,true),(4473,5535,false),(21078,11070,false),(44746,12598,false)]
def c116 : CP := small 37 1494 [((-40960),16384,false),((-6144),18432,false),(29184,16896,false),(51712,5632,false)]
def c117 : CP := small 37 1507 [((-40960),16384,false),((-10752),13824,false),(14520,11448,false),(34792,8824,false),(48764,5148,false),(55628,1716,false)]
def c118 : CP := small 37 1520 [((-53456),3888,false),((-45699),5822,true),((-35503),4374,false),((-24568),6561,false),((-8166),9841,false),(16436,14761,false),(44270,13073,false)]
def c119 : CP := small 37 1533 [((-45056),12288,false),((-22400),10368,false),((-7112),4920,false),(921,3113,false),(7620,8192,true),(20481,4669,false),(32153,7003,false),(48250,9094,false)]
def c120 : CP := small 37 1546 [((-45056),12288,false),((-14336),18432,false),(24064,19968,false),(50688,6656,false)]
def c121 : CP := small 37 1559 [((-40960),16384,false),(0,24576,false),(40960,16384,false)]
def c122 : CP := small 37 1572 [((-40960),16384,false),((-6144),18432,false),(24960,12672,false),(47488,9856,false)]
def c123 : CP := small 37 1585 [((-50432),6912,false),((-39146),4374,false),((-30318),8192,true),((-15565),6561,false),(837,9841,false),(25439,14761,false),(48772,8572,false)]
def c124 : CP := small 37 1598 [((-40960),16384,false),(0,24576,false),(40960,16384,false)]
def c125 : CP := small 37 1611 [((-40960),16384,false),((-6144),18432,false),(24960,12672,false),(47488,9856,false)]
def c126 : CP := small 37 1624 [((-48128),9216,false),((-34538),4374,false),((-23875),8192,true),((-9122),6561,false),(7280,9841,false),(31882,14761,false),(51993,5350,false)]
def c127 : CP := small 37 1637 [((-40960),16384,false),(0,24576,false),(40960,16384,false)]
def c128 : CP := small 37 1650 [((-40960),16384,false),((-6144),18432,false),(24960,12672,false),(47488,9856,false)]
def c129 : CP := small 37 1663 [((-48128),9216,false),((-35632),3280,false),((-27782),8192,true),((-14670),4920,false),((-2370),7380,false),(19770,14760,false),(45937,11407,false)]
def c130 : CP := small 41 1676 [((-40960),16384,false),((-6144),18432,false),(24960,12672,false),(47488,9856,false)]
def c131 : CP := small 41 1689 [((-48128),9216,false),((-33080),5832,false),((-23558),3690,false),((-15188),8192,true),(384,7380,false),(18834,11070,false),(43624,13720,false)]
def c132 : CP := small 41 1702 [((-40960),16384,false),((-6144),18432,false),(29184,16896,false),(51712,5632,false)]
def c133 : CP := small 41 1715 [((-45056),12288,false),((-24992),7776,false),((-13526),3690,false),((-2476),8192,true),(9867,4151,false),(22320,8302,false),(43983,13361,false)]
def c134 : CP := small 41 1728 [((-40960),16384,false),((-6144),18432,false),(34816,22528,false)]
def c135 : CP := small 41 1741 [((-40960),16384,false),(0,24576,false),(40960,16384,false)]
def c136 : CP := small 41 1754 [((-40960),16384,false),(0,24576,false),(40960,16384,false)]
def c137 : CP := small 41 1767 [((-40960),16384,false),((-10752),13824,false),(14520,11448,false),(34792,8824,false),(50480,6864,false)]
def c138 : CP := small 41 1780 [((-50432),6912,false),((-39146),4374,false),((-28897),8192,true),((-14144),6561,false),(2258,9841,false),(23169,11070,false),(42903,8664,false),(54455,2888,false)]
def c139 : CP := small 41 1793 [((-50432),6912,false),((-39146),4374,false),((-32005),2767,false),((-27926),1312,false),((-24621),4096,true),((-17901),2624,false),((-10029),5248,false),(5715,10496,false),(27779,11568,false),(48345,8998,false)]
def c140 : CP := small 41 1806 [((-40960),16384,false),((-6144),18432,false),(34816,22528,false)]
def c141 : CP := small 41 1819 [((-40960),16384,false),((-6144),18432,false),(24960,12672,false),(47488,9856,false)]
def c142 : CP := small 41 1832 [((-48128),9216,false),((-34538),4374,false),((-23564),8192,true),((-8811),6561,false),(7591,9841,false),(32193,14761,false),(52149,5195,false)]
def c143 : CP := small 41 1845 [((-40960),16384,false),((-6144),18432,false),(29184,16896,false),(51712,5632,false)]
def c144 : CP := small 41 1858 [((-45056),12288,false),((-22400),10368,false),((-5471),6561,false),(4203,3113,false),(13327,8192,true),(27745,6226,false),(45657,11686,false)]
def c145 : CP := small 41 1871 [((-45056),12288,false),((-14336),18432,false),(24064,19968,false),(50688,6656,false)]
def c146 : CP := small 41 1884 [((-40960),16384,false),(0,24576,false),(40960,16384,false)]
def c147 : CP := small 41 1897 [((-40960),16384,false),((-14208),10368,false),(4908,8748,false),(19191,5535,false),(29921,8192,true),(43521,5408,false),(53136,4207,false)]
def c148 : CP := small 41 1910 [((-48128),9216,false),((-25088),13824,false),(4288,15552,false),(38592,18752,false)]
def c149 : CP := small 43 1923 [((-40960),16384,false),((-6144),18432,false),(29184,16896,false),(51712,5632,false)]
def c150 : CP := small 43 1936 [((-40960),16384,false),((-10752),13824,false),(14520,11448,false),(30931,4963,false),(39034,3140,false),(43663,1489,false),(48513,4415,true),(55136,2208,false)]
def c151 : CP := small 43 1949 [((-56826),518,false),((-55272),1036,false),((-52164),2072,false),((-45948),4144,false),((-33516),8288,false),((-12796),12432,false),(13622,13986,false),(42476,14868,false)]
def c152 : CP := small 43 1962 [((-45056),12288,false),((-18944),13824,false),(3628,8748,false),(19756,7380,false),(31805,4669,false),(38689,2215,false),(42183,3790,true),(50403,4430,false),(56088,1255,false)]
def c153 : CP := small 43 1975 [((-52160),5184,false),((-39200),7776,false),((-19760),11664,false),(5026,13122,false),(32846,14698,false),(52444,4900,false)]
def c154 : CP := small 43 1988 [((-45056),12288,false),((-24992),7776,false),((-12296),4920,false),((-5042),2334,false),(894,4096,true),(8491,3501,false),(17243,5251,false),(30370,7876,false),(47795,9549,false)]
def c155 : CP := small 43 2001 [((-45056),12288,false),((-14336),18432,false),(24064,19968,false),(50688,6656,false)]
def c156 : CP := small 43 2014 [((-40960),16384,false),(0,24576,false),(40960,16384,false)]
def c157 : CP := small 43 2027 [((-40960),16384,false),((-6144),18432,false),(29184,16896,false),(51712,5632,false)]
def c158 : CP := small 43 2040 [((-45056),12288,false),((-22400),10368,false),((-8342),3690,false),((-2318),2334,false),(2187,4096,true),(8908,2625,false),(16783,5250,false),(29908,7875,false),(47563,9780,false)]
def c159 : CP := small 47 2053 [((-40960),16384,false),((-6144),18432,false),(29184,16896,false),(51712,5632,false)]
def c160 : CP := small 47 2066 [((-40960),16384,false),((-10752),13824,false),(14520,11448,false),(34792,8824,false),(47477,3861,false),(53590,2252,false),(56593,751,false)]
def c161 : CP := small 47 2079 [((-54428),2916,false),((-47028),5158,true),((-38590),3280,false),((-30390),4920,false),((-15630),9840,false),(8970,14760,false),(40537,16807,false)]
def c162 : CP := small 47 2092 [((-40960),16384,false),((-10752),13824,false),(11658,8586,false),(25677,5433,false),(34547,3437,false),(44262,6541,true),(54073,3270,false)]
def c163 : CP := small 47 2105 [((-52160),5184,false),((-39200),7776,false),((-19760),11664,false),(5026,13122,false),(32846,14698,false),(52444,4900,false)]
def c164 : CP := small 47 2118 [((-40960),16384,false),(0,24576,false),(40960,16384,false)]
def c165 : CP := small 47 2131 [((-40960),16384,false),((-14208),10368,false),(4908,8748,false),(21036,7380,false),(31848,3432,false),(37451,2171,false),(40663,4096,true),(48015,3256,false),(54307,3036,false)]
def c166 : CP := small 47 2144 [((-52160),5184,false),((-39200),7776,false),((-22676),8748,false),((-806),13122,false),(24979,12663,false),(47493,9851,false)]
def c167 : CP := small 47 2157 [((-45056),12288,false),((-24992),7776,false),((-14449),2767,false),((-10370),1312,false),((-7339),4096,true),((-619),2624,false),(5941,3936,false),(17749,7872,false),(37429,11808,false),(53290,4053,false)]
def c168 : CP := small 47 2170 [((-40960),16384,false),((-6144),18432,false),(29184,16896,false),(51712,5632,false)]
def c169 : CP := small 47 2183 [((-40960),16384,false),(0,24576,false),(40960,16384,false)]
def c170 : CP := small 47 2196 [((-40960),16384,false),((-6144),18432,false),(29184,16896,false),(51712,5632,false)]
def c171 : CP := small 47 2209 [((-45056),12288,false),((-24992),7776,false),((-12296),4920,false),((-4263),3113,false),(818,1968,false),(4031,1245,false),(7018,4096,true),(13604,2490,false),(21074,4980,false),(36014,9960,false),(51659,5685,false)]
def c172 : CP := small 47 2222 [((-45056),12288,false),((-18944),13824,false),(6544,11664,false),(32884,14676,false),(52452,4892,false)]
def c173 : CP := small 47 2235 [((-45056),12288,false),((-22400),10368,false),((-7112),4920,false),(921,3113,false),(6384,4096,true),(13981,3501,false),(22733,5251,false),(35860,7876,false),(50540,6804,false)]
def c174 : CP := small 47 2248 [((-45056),12288,false),((-14336),18432,false),(19072,14976,false),(45696,11648,false)]
def c175 : CP := small 47 2261 [((-50432),6912,false),((-39146),4374,false),((-32005),2767,false),((-27926),1312,false),((-24745),4096,true),((-18025),2624,false),((-10153),5248,false),(5591,10496,false),(27690,11603,false),(48318,9025,false)]
def c176 : CP := small 47 2274 [((-40960),16384,false),((-10752),13824,false),(18336,15264,false),(45472,11872,false)]
def c177 : CP := small 47 2287 [((-40960),16384,false),((-14208),10368,false),(2721,6561,false),(12395,3113,false),(22852,8192,true),(37270,6226,false),(50420,6924,false)]
def c178 : CP := small 47 2300 [((-45056),12288,false),((-18944),13824,false),(10432,15552,false),(41664,15680,false)]
def c179 : CP := small 53 2313 [((-40960),16384,false),(0,24576,false),(40960,16384,false)]
def c180 : CP := small 53 2326 [((-40960),16384,false),((-6144),18432,false),(24960,12672,false),(47488,9856,false)]
def c181 : CP := small 53 2339 [((-48128),9216,false),((-35632),3280,false),((-30277),2075,false),((-24447),4096,true),((-18017),2334,false),((-11015),4668,false),(2989,9336,false),(26329,14004,false),(48838,8505,false)]
def c182 : CP := small 53 2352 [((-40960),16384,false),((-10752),13824,false),(14520,11448,false),(32586,6618,false),(44305,5101,false),(51638,2232,false),(55413,1931,true)]
def c183 : CP := small 53 2365 [((-51083),6261,true),((-39638),5184,false),((-26678),7776,false),((-7238),11664,false),(17548,13122,false),(44007,13337,false)]
def c184 : CP := small 53 2378 [((-40960),16384,false),(0,24576,false),(40960,16384,false)]
def c185 : CP := small 53 2391 [((-40960),16384,false),((-10752),13824,false),(14520,11448,false),(37734,11766,false),(53422,3922,false)]
def c186 : CP := small 53 2404 [((-50432),6912,false),((-39146),4374,false),((-32697),2075,false),((-29310),1312,false),((-25753),4096,true),((-19033),2624,false),((-11161),5248,false),(1959,7872,false),(18687,8856,false),(38718,11175,false),(53618,3725,false)]
def c187 : CP := small 53 2417 [((-50432),6912,false),((-37688),5832,false),((-28166),3690,false),((-22726),1750,false),((-17989),4096,true),((-11925),1968,false),((-6021),3936,false),(3819,5904,false),(18579,8856,false),(42389,14954,false)]
def c188 : CP := small 53 2430 [((-40960),16384,false),((-6144),18432,false),(29184,16896,false),(51712,5632,false)]
def c189 : CP := small 53 2443 [((-40960),16384,false),((-10752),13824,false),(11658,8586,false),(25677,5433,false),(34547,3437,false),(39614,1630,false),(44197,3286,true),(49928,2445,false),(54858,2485,false)]
def c190 : CP := small 53 2456 [((-54428),2916,false),((-45680),5832,false),((-28184),11664,false),((-3398),13122,false),(27581,17857,false),(51391,5953,false)]
def c191 : CP := small 53 2469 [((-40960),16384,false),((-6144),18432,false),(34816,22528,false)]
def c192 : CP := small 53 2482 [((-40960),16384,false),((-6144),18432,false),(29184,16896,false),(51712,5632,false)]
def fps1 : List FP := [fp1,fp2,fp3,fp4,fp5,fp6,fp7,fp8]
theorem fp1ok : fineChk fG fp1 = true := by decide +kernel
theorem fp2ok : fineChk fG fp2 = true := by decide +kernel
theorem fp3ok : fineChk fG fp3 = true := by decide +kernel
theorem fp4ok : fineChk fG fp4 = true := by decide +kernel
theorem fp5ok : fineChk fG fp5 = true := by decide +kernel
theorem fp6ok : fineChk fG fp6 = true := by decide +kernel
theorem fp7ok : fineChk fG fp7 = true := by decide +kernel
theorem fp8ok : fineChk fG fp8 = true := by decide +kernel
theorem fps1ok : ∀ x ∈ fps1, fineChk fG x = true :=
  List.forall_mem_cons.mpr ⟨fp1ok,List.forall_mem_cons.mpr ⟨fp2ok,List.forall_mem_cons.mpr ⟨fp3ok,List.forall_mem_cons.mpr ⟨fp4ok,List.forall_mem_cons.mpr ⟨fp5ok,List.forall_mem_cons.mpr ⟨fp6ok,List.forall_mem_cons.mpr ⟨fp7ok,List.forall_mem_cons.mpr ⟨fp8ok,by simp⟩⟩⟩⟩⟩⟩⟩⟩
def fps9 : List FP := [fp9,fp10,fp11,fp12,fp13,fp14,fp15,fp16]
theorem fp9ok : fineChk fG fp9 = true := by decide +kernel
theorem fp10ok : fineChk fG fp10 = true := by decide +kernel
theorem fp11ok : fineChk fG fp11 = true := by decide +kernel
theorem fp12ok : fineChk fG fp12 = true := by decide +kernel
theorem fp13ok : fineChk fG fp13 = true := by decide +kernel
theorem fp14ok : fineChk fG fp14 = true := by decide +kernel
theorem fp15ok : fineChk fG fp15 = true := by decide +kernel
theorem fp16ok : fineChk fG fp16 = true := by decide +kernel
theorem fps9ok : ∀ x ∈ fps9, fineChk fG x = true :=
  List.forall_mem_cons.mpr ⟨fp9ok,List.forall_mem_cons.mpr ⟨fp10ok,List.forall_mem_cons.mpr ⟨fp11ok,List.forall_mem_cons.mpr ⟨fp12ok,List.forall_mem_cons.mpr ⟨fp13ok,List.forall_mem_cons.mpr ⟨fp14ok,List.forall_mem_cons.mpr ⟨fp15ok,List.forall_mem_cons.mpr ⟨fp16ok,by simp⟩⟩⟩⟩⟩⟩⟩⟩
def fps17 : List FP := [fp17,fp18,fp19,fp20,fp21,fp22,fp23,fp24]
theorem fp17ok : fineChk fG fp17 = true := by decide +kernel
theorem fp18ok : fineChk fG fp18 = true := by decide +kernel
theorem fp19ok : fineChk fG fp19 = true := by decide +kernel
theorem fp20ok : fineChk fG fp20 = true := by decide +kernel
theorem fp21ok : fineChk fG fp21 = true := by decide +kernel
theorem fp22ok : fineChk fG fp22 = true := by decide +kernel
theorem fp23ok : fineChk fG fp23 = true := by decide +kernel
theorem fp24ok : fineChk fG fp24 = true := by decide +kernel
theorem fps17ok : ∀ x ∈ fps17, fineChk fG x = true :=
  List.forall_mem_cons.mpr ⟨fp17ok,List.forall_mem_cons.mpr ⟨fp18ok,List.forall_mem_cons.mpr ⟨fp19ok,List.forall_mem_cons.mpr ⟨fp20ok,List.forall_mem_cons.mpr ⟨fp21ok,List.forall_mem_cons.mpr ⟨fp22ok,List.forall_mem_cons.mpr ⟨fp23ok,List.forall_mem_cons.mpr ⟨fp24ok,by simp⟩⟩⟩⟩⟩⟩⟩⟩
def fps25 : List FP := [fp25,fp26,fp27,fp28,fp29,fp30,fp31,fp32]
theorem fp25ok : fineChk fG fp25 = true := by decide +kernel
theorem fp26ok : fineChk fG fp26 = true := by decide +kernel
theorem fp27ok : fineChk fG fp27 = true := by decide +kernel
theorem fp28ok : fineChk fG fp28 = true := by decide +kernel
theorem fp29ok : fineChk fG fp29 = true := by decide +kernel
theorem fp30ok : fineChk fG fp30 = true := by decide +kernel
theorem fp31ok : fineChk fG fp31 = true := by decide +kernel
theorem fp32ok : fineChk fG fp32 = true := by decide +kernel
theorem fps25ok : ∀ x ∈ fps25, fineChk fG x = true :=
  List.forall_mem_cons.mpr ⟨fp25ok,List.forall_mem_cons.mpr ⟨fp26ok,List.forall_mem_cons.mpr ⟨fp27ok,List.forall_mem_cons.mpr ⟨fp28ok,List.forall_mem_cons.mpr ⟨fp29ok,List.forall_mem_cons.mpr ⟨fp30ok,List.forall_mem_cons.mpr ⟨fp31ok,List.forall_mem_cons.mpr ⟨fp32ok,by simp⟩⟩⟩⟩⟩⟩⟩⟩
def fps33 : List FP := [fp33,fp34,fp35,fp36,fp37,fp38,fp39,fp40]
theorem fp33ok : fineChk fG fp33 = true := by decide +kernel
theorem fp34ok : fineChk fG fp34 = true := by decide +kernel
theorem fp35ok : fineChk fG fp35 = true := by decide +kernel
theorem fp36ok : fineChk fG fp36 = true := by decide +kernel
theorem fp37ok : fineChk fG fp37 = true := by decide +kernel
theorem fp38ok : fineChk fG fp38 = true := by decide +kernel
theorem fp39ok : fineChk fG fp39 = true := by decide +kernel
theorem fp40ok : fineChk fG fp40 = true := by decide +kernel
theorem fps33ok : ∀ x ∈ fps33, fineChk fG x = true :=
  List.forall_mem_cons.mpr ⟨fp33ok,List.forall_mem_cons.mpr ⟨fp34ok,List.forall_mem_cons.mpr ⟨fp35ok,List.forall_mem_cons.mpr ⟨fp36ok,List.forall_mem_cons.mpr ⟨fp37ok,List.forall_mem_cons.mpr ⟨fp38ok,List.forall_mem_cons.mpr ⟨fp39ok,List.forall_mem_cons.mpr ⟨fp40ok,by simp⟩⟩⟩⟩⟩⟩⟩⟩
def fps41 : List FP := [fp41,fp42,fp43,fp44,fp45,fp46,fp47,fp48]
theorem fp41ok : fineChk fG fp41 = true := by decide +kernel
theorem fp42ok : fineChk fG fp42 = true := by decide +kernel
theorem fp43ok : fineChk fG fp43 = true := by decide +kernel
theorem fp44ok : fineChk fG fp44 = true := by decide +kernel
theorem fp45ok : fineChk fG fp45 = true := by decide +kernel
theorem fp46ok : fineChk fG fp46 = true := by decide +kernel
theorem fp47ok : fineChk fG fp47 = true := by decide +kernel
theorem fp48ok : fineChk fG fp48 = true := by decide +kernel
theorem fps41ok : ∀ x ∈ fps41, fineChk fG x = true :=
  List.forall_mem_cons.mpr ⟨fp41ok,List.forall_mem_cons.mpr ⟨fp42ok,List.forall_mem_cons.mpr ⟨fp43ok,List.forall_mem_cons.mpr ⟨fp44ok,List.forall_mem_cons.mpr ⟨fp45ok,List.forall_mem_cons.mpr ⟨fp46ok,List.forall_mem_cons.mpr ⟨fp47ok,List.forall_mem_cons.mpr ⟨fp48ok,by simp⟩⟩⟩⟩⟩⟩⟩⟩
def fps49 : List FP := [fp49,fp50,fp51,fp52,fp53,fp54,fp55]
theorem fp49ok : fineChk fG fp49 = true := by decide +kernel
theorem fp50ok : fineChk fG fp50 = true := by decide +kernel
theorem fp51ok : fineChk fG fp51 = true := by decide +kernel
theorem fp52ok : fineChk fG fp52 = true := by decide +kernel
theorem fp53ok : fineChk fG fp53 = true := by decide +kernel
theorem fp54ok : fineChk fG fp54 = true := by decide +kernel
theorem fp55ok : fineChk fG fp55 = true := by decide +kernel
theorem fps49ok : ∀ x ∈ fps49, fineChk fG x = true :=
  List.forall_mem_cons.mpr ⟨fp49ok,List.forall_mem_cons.mpr ⟨fp50ok,List.forall_mem_cons.mpr ⟨fp51ok,List.forall_mem_cons.mpr ⟨fp52ok,List.forall_mem_cons.mpr ⟨fp53ok,List.forall_mem_cons.mpr ⟨fp54ok,List.forall_mem_cons.mpr ⟨fp55ok,by simp⟩⟩⟩⟩⟩⟩⟩
def fps : List FP := fps1 ++ (fps9 ++ (fps17 ++ (fps25 ++ (fps33 ++ (fps41 ++ (fps49))))))
theorem fpsok : ∀ x ∈ fps, fineChk fG x = true :=
  List.forall_mem_append.mpr ⟨fps1ok,List.forall_mem_append.mpr ⟨fps9ok,List.forall_mem_append.mpr ⟨fps17ok,List.forall_mem_append.mpr ⟨fps25ok,List.forall_mem_append.mpr ⟨fps33ok,List.forall_mem_append.mpr ⟨fps41ok,fps49ok⟩⟩⟩⟩⟩⟩
def cells1 : List CP := [c1,c2,c3,c4,c5,c6,c7,c8]
theorem c1ok : coarseChk cD cLogs cBs cBbn cBbd cM c1 = true := by decide +kernel
theorem c2ok : coarseChk cD cLogs cBs cBbn cBbd cM c2 = true := by decide +kernel
theorem c3ok : coarseChk cD cLogs cBs cBbn cBbd cM c3 = true := by decide +kernel
theorem c4ok : coarseChk cD cLogs cBs cBbn cBbd cM c4 = true := by decide +kernel
theorem c5ok : coarseChk cD cLogs cBs cBbn cBbd cM c5 = true := by decide +kernel
theorem c6ok : coarseChk cD cLogs cBs cBbn cBbd cM c6 = true := by decide +kernel
theorem c7ok : coarseChk cD cLogs cBs cBbn cBbd cM c7 = true := by decide +kernel
theorem c8ok : coarseChk cD cLogs cBs cBbn cBbd cM c8 = true := by decide +kernel
theorem cells1ok : ∀ x ∈ cells1, coarseChk cD cLogs cBs cBbn cBbd cM x = true :=
  List.forall_mem_cons.mpr ⟨c1ok,List.forall_mem_cons.mpr ⟨c2ok,List.forall_mem_cons.mpr ⟨c3ok,List.forall_mem_cons.mpr ⟨c4ok,List.forall_mem_cons.mpr ⟨c5ok,List.forall_mem_cons.mpr ⟨c6ok,List.forall_mem_cons.mpr ⟨c7ok,List.forall_mem_cons.mpr ⟨c8ok,by simp⟩⟩⟩⟩⟩⟩⟩⟩
def cells9 : List CP := [c9,c10,c11,c12,c13,c14,c15,c16]
theorem c9ok : coarseChk cD cLogs cBs cBbn cBbd cM c9 = true := by decide +kernel
theorem c10ok : coarseChk cD cLogs cBs cBbn cBbd cM c10 = true := by decide +kernel
theorem c11ok : coarseChk cD cLogs cBs cBbn cBbd cM c11 = true := by decide +kernel
theorem c12ok : coarseChk cD cLogs cBs cBbn cBbd cM c12 = true := by decide +kernel
theorem c13ok : coarseChk cD cLogs cBs cBbn cBbd cM c13 = true := by decide +kernel
theorem c14ok : coarseChk cD cLogs cBs cBbn cBbd cM c14 = true := by decide +kernel
theorem c15ok : coarseChk cD cLogs cBs cBbn cBbd cM c15 = true := by decide +kernel
theorem c16ok : coarseChk cD cLogs cBs cBbn cBbd cM c16 = true := by decide +kernel
theorem cells9ok : ∀ x ∈ cells9, coarseChk cD cLogs cBs cBbn cBbd cM x = true :=
  List.forall_mem_cons.mpr ⟨c9ok,List.forall_mem_cons.mpr ⟨c10ok,List.forall_mem_cons.mpr ⟨c11ok,List.forall_mem_cons.mpr ⟨c12ok,List.forall_mem_cons.mpr ⟨c13ok,List.forall_mem_cons.mpr ⟨c14ok,List.forall_mem_cons.mpr ⟨c15ok,List.forall_mem_cons.mpr ⟨c16ok,by simp⟩⟩⟩⟩⟩⟩⟩⟩
def cells17 : List CP := [c17,c18,c19,c20,c21,c22,c23,c24]
theorem c17ok : coarseChk cD cLogs cBs cBbn cBbd cM c17 = true := by decide +kernel
theorem c18ok : coarseChk cD cLogs cBs cBbn cBbd cM c18 = true := by decide +kernel
theorem c19ok : coarseChk cD cLogs cBs cBbn cBbd cM c19 = true := by decide +kernel
theorem c20ok : coarseChk cD cLogs cBs cBbn cBbd cM c20 = true := by decide +kernel
theorem c21ok : coarseChk cD cLogs cBs cBbn cBbd cM c21 = true := by decide +kernel
theorem c22ok : coarseChk cD cLogs cBs cBbn cBbd cM c22 = true := by decide +kernel
theorem c23ok : coarseChk cD cLogs cBs cBbn cBbd cM c23 = true := by decide +kernel
theorem c24ok : coarseChk cD cLogs cBs cBbn cBbd cM c24 = true := by decide +kernel
theorem cells17ok : ∀ x ∈ cells17, coarseChk cD cLogs cBs cBbn cBbd cM x = true :=
  List.forall_mem_cons.mpr ⟨c17ok,List.forall_mem_cons.mpr ⟨c18ok,List.forall_mem_cons.mpr ⟨c19ok,List.forall_mem_cons.mpr ⟨c20ok,List.forall_mem_cons.mpr ⟨c21ok,List.forall_mem_cons.mpr ⟨c22ok,List.forall_mem_cons.mpr ⟨c23ok,List.forall_mem_cons.mpr ⟨c24ok,by simp⟩⟩⟩⟩⟩⟩⟩⟩
def cells25 : List CP := [c25,c26,c27,c28,c29,c30,c31,c32]
theorem c25ok : coarseChk cD cLogs cBs cBbn cBbd cM c25 = true := by decide +kernel
theorem c26ok : coarseChk cD cLogs cBs cBbn cBbd cM c26 = true := by decide +kernel
theorem c27ok : coarseChk cD cLogs cBs cBbn cBbd cM c27 = true := by decide +kernel
theorem c28ok : coarseChk cD cLogs cBs cBbn cBbd cM c28 = true := by decide +kernel
theorem c29ok : coarseChk cD cLogs cBs cBbn cBbd cM c29 = true := by decide +kernel
theorem c30ok : coarseChk cD cLogs cBs cBbn cBbd cM c30 = true := by decide +kernel
theorem c31ok : coarseChk cD cLogs cBs cBbn cBbd cM c31 = true := by decide +kernel
theorem c32ok : coarseChk cD cLogs cBs cBbn cBbd cM c32 = true := by decide +kernel
theorem cells25ok : ∀ x ∈ cells25, coarseChk cD cLogs cBs cBbn cBbd cM x = true :=
  List.forall_mem_cons.mpr ⟨c25ok,List.forall_mem_cons.mpr ⟨c26ok,List.forall_mem_cons.mpr ⟨c27ok,List.forall_mem_cons.mpr ⟨c28ok,List.forall_mem_cons.mpr ⟨c29ok,List.forall_mem_cons.mpr ⟨c30ok,List.forall_mem_cons.mpr ⟨c31ok,List.forall_mem_cons.mpr ⟨c32ok,by simp⟩⟩⟩⟩⟩⟩⟩⟩
def cells33 : List CP := [c33,c34,c35,c36,c37,c38,c39,c40]
theorem c33ok : coarseChk cD cLogs cBs cBbn cBbd cM c33 = true := by decide +kernel
theorem c34ok : coarseChk cD cLogs cBs cBbn cBbd cM c34 = true := by decide +kernel
theorem c35ok : coarseChk cD cLogs cBs cBbn cBbd cM c35 = true := by decide +kernel
theorem c36ok : coarseChk cD cLogs cBs cBbn cBbd cM c36 = true := by decide +kernel
theorem c37ok : coarseChk cD cLogs cBs cBbn cBbd cM c37 = true := by decide +kernel
theorem c38ok : coarseChk cD cLogs cBs cBbn cBbd cM c38 = true := by decide +kernel
theorem c39ok : coarseChk cD cLogs cBs cBbn cBbd cM c39 = true := by decide +kernel
theorem c40ok : coarseChk cD cLogs cBs cBbn cBbd cM c40 = true := by decide +kernel
theorem cells33ok : ∀ x ∈ cells33, coarseChk cD cLogs cBs cBbn cBbd cM x = true :=
  List.forall_mem_cons.mpr ⟨c33ok,List.forall_mem_cons.mpr ⟨c34ok,List.forall_mem_cons.mpr ⟨c35ok,List.forall_mem_cons.mpr ⟨c36ok,List.forall_mem_cons.mpr ⟨c37ok,List.forall_mem_cons.mpr ⟨c38ok,List.forall_mem_cons.mpr ⟨c39ok,List.forall_mem_cons.mpr ⟨c40ok,by simp⟩⟩⟩⟩⟩⟩⟩⟩
def cells41 : List CP := [c41,c42,c43,c44,c45,c46,c47,c48]
theorem c41ok : coarseChk cD cLogs cBs cBbn cBbd cM c41 = true := by decide +kernel
theorem c42ok : coarseChk cD cLogs cBs cBbn cBbd cM c42 = true := by decide +kernel
theorem c43ok : coarseChk cD cLogs cBs cBbn cBbd cM c43 = true := by decide +kernel
theorem c44ok : coarseChk cD cLogs cBs cBbn cBbd cM c44 = true := by decide +kernel
theorem c45ok : coarseChk cD cLogs cBs cBbn cBbd cM c45 = true := by decide +kernel
theorem c46ok : coarseChk cD cLogs cBs cBbn cBbd cM c46 = true := by decide +kernel
theorem c47ok : coarseChk cD cLogs cBs cBbn cBbd cM c47 = true := by decide +kernel
theorem c48ok : coarseChk cD cLogs cBs cBbn cBbd cM c48 = true := by decide +kernel
theorem cells41ok : ∀ x ∈ cells41, coarseChk cD cLogs cBs cBbn cBbd cM x = true :=
  List.forall_mem_cons.mpr ⟨c41ok,List.forall_mem_cons.mpr ⟨c42ok,List.forall_mem_cons.mpr ⟨c43ok,List.forall_mem_cons.mpr ⟨c44ok,List.forall_mem_cons.mpr ⟨c45ok,List.forall_mem_cons.mpr ⟨c46ok,List.forall_mem_cons.mpr ⟨c47ok,List.forall_mem_cons.mpr ⟨c48ok,by simp⟩⟩⟩⟩⟩⟩⟩⟩
def cells49 : List CP := [c49,c50,c51,c52,c53,c54,c55,c56]
theorem c49ok : coarseChk cD cLogs cBs cBbn cBbd cM c49 = true := by decide +kernel
theorem c50ok : coarseChk cD cLogs cBs cBbn cBbd cM c50 = true := by decide +kernel
theorem c51ok : coarseChk cD cLogs cBs cBbn cBbd cM c51 = true := by decide +kernel
theorem c52ok : coarseChk cD cLogs cBs cBbn cBbd cM c52 = true := by decide +kernel
theorem c53ok : coarseChk cD cLogs cBs cBbn cBbd cM c53 = true := by decide +kernel
theorem c54ok : coarseChk cD cLogs cBs cBbn cBbd cM c54 = true := by decide +kernel
theorem c55ok : coarseChk cD cLogs cBs cBbn cBbd cM c55 = true := by decide +kernel
theorem c56ok : coarseChk cD cLogs cBs cBbn cBbd cM c56 = true := by decide +kernel
theorem cells49ok : ∀ x ∈ cells49, coarseChk cD cLogs cBs cBbn cBbd cM x = true :=
  List.forall_mem_cons.mpr ⟨c49ok,List.forall_mem_cons.mpr ⟨c50ok,List.forall_mem_cons.mpr ⟨c51ok,List.forall_mem_cons.mpr ⟨c52ok,List.forall_mem_cons.mpr ⟨c53ok,List.forall_mem_cons.mpr ⟨c54ok,List.forall_mem_cons.mpr ⟨c55ok,List.forall_mem_cons.mpr ⟨c56ok,by simp⟩⟩⟩⟩⟩⟩⟩⟩
def cells57 : List CP := [c57,c58,c59,c60,c61,c62,c63,c64]
theorem c57ok : coarseChk cD cLogs cBs cBbn cBbd cM c57 = true := by decide +kernel
theorem c58ok : coarseChk cD cLogs cBs cBbn cBbd cM c58 = true := by decide +kernel
theorem c59ok : coarseChk cD cLogs cBs cBbn cBbd cM c59 = true := by decide +kernel
theorem c60ok : coarseChk cD cLogs cBs cBbn cBbd cM c60 = true := by decide +kernel
theorem c61ok : coarseChk cD cLogs cBs cBbn cBbd cM c61 = true := by decide +kernel
theorem c62ok : coarseChk cD cLogs cBs cBbn cBbd cM c62 = true := by decide +kernel
theorem c63ok : coarseChk cD cLogs cBs cBbn cBbd cM c63 = true := by decide +kernel
theorem c64ok : coarseChk cD cLogs cBs cBbn cBbd cM c64 = true := by decide +kernel
theorem cells57ok : ∀ x ∈ cells57, coarseChk cD cLogs cBs cBbn cBbd cM x = true :=
  List.forall_mem_cons.mpr ⟨c57ok,List.forall_mem_cons.mpr ⟨c58ok,List.forall_mem_cons.mpr ⟨c59ok,List.forall_mem_cons.mpr ⟨c60ok,List.forall_mem_cons.mpr ⟨c61ok,List.forall_mem_cons.mpr ⟨c62ok,List.forall_mem_cons.mpr ⟨c63ok,List.forall_mem_cons.mpr ⟨c64ok,by simp⟩⟩⟩⟩⟩⟩⟩⟩
def cells65 : List CP := [c65,c66,c67,c68,c69,c70,c71,c72]
theorem c65ok : coarseChk cD cLogs cBs cBbn cBbd cM c65 = true := by decide +kernel
theorem c66ok : coarseChk cD cLogs cBs cBbn cBbd cM c66 = true := by decide +kernel
theorem c67ok : coarseChk cD cLogs cBs cBbn cBbd cM c67 = true := by decide +kernel
theorem c68ok : coarseChk cD cLogs cBs cBbn cBbd cM c68 = true := by decide +kernel
theorem c69ok : coarseChk cD cLogs cBs cBbn cBbd cM c69 = true := by decide +kernel
theorem c70ok : coarseChk cD cLogs cBs cBbn cBbd cM c70 = true := by decide +kernel
theorem c71ok : coarseChk cD cLogs cBs cBbn cBbd cM c71 = true := by decide +kernel
theorem c72ok : coarseChk cD cLogs cBs cBbn cBbd cM c72 = true := by decide +kernel
theorem cells65ok : ∀ x ∈ cells65, coarseChk cD cLogs cBs cBbn cBbd cM x = true :=
  List.forall_mem_cons.mpr ⟨c65ok,List.forall_mem_cons.mpr ⟨c66ok,List.forall_mem_cons.mpr ⟨c67ok,List.forall_mem_cons.mpr ⟨c68ok,List.forall_mem_cons.mpr ⟨c69ok,List.forall_mem_cons.mpr ⟨c70ok,List.forall_mem_cons.mpr ⟨c71ok,List.forall_mem_cons.mpr ⟨c72ok,by simp⟩⟩⟩⟩⟩⟩⟩⟩
def cells73 : List CP := [c73,c74,c75,c76,c77,c78,c79,c80]
theorem c73ok : coarseChk cD cLogs cBs cBbn cBbd cM c73 = true := by decide +kernel
theorem c74ok : coarseChk cD cLogs cBs cBbn cBbd cM c74 = true := by decide +kernel
theorem c75ok : coarseChk cD cLogs cBs cBbn cBbd cM c75 = true := by decide +kernel
theorem c76ok : coarseChk cD cLogs cBs cBbn cBbd cM c76 = true := by decide +kernel
theorem c77ok : coarseChk cD cLogs cBs cBbn cBbd cM c77 = true := by decide +kernel
theorem c78ok : coarseChk cD cLogs cBs cBbn cBbd cM c78 = true := by decide +kernel
theorem c79ok : coarseChk cD cLogs cBs cBbn cBbd cM c79 = true := by decide +kernel
theorem c80ok : coarseChk cD cLogs cBs cBbn cBbd cM c80 = true := by decide +kernel
theorem cells73ok : ∀ x ∈ cells73, coarseChk cD cLogs cBs cBbn cBbd cM x = true :=
  List.forall_mem_cons.mpr ⟨c73ok,List.forall_mem_cons.mpr ⟨c74ok,List.forall_mem_cons.mpr ⟨c75ok,List.forall_mem_cons.mpr ⟨c76ok,List.forall_mem_cons.mpr ⟨c77ok,List.forall_mem_cons.mpr ⟨c78ok,List.forall_mem_cons.mpr ⟨c79ok,List.forall_mem_cons.mpr ⟨c80ok,by simp⟩⟩⟩⟩⟩⟩⟩⟩
def cells81 : List CP := [c81,c82,c83,c84,c85,c86,c87,c88]
theorem c81ok : coarseChk cD cLogs cBs cBbn cBbd cM c81 = true := by decide +kernel
theorem c82ok : coarseChk cD cLogs cBs cBbn cBbd cM c82 = true := by decide +kernel
theorem c83ok : coarseChk cD cLogs cBs cBbn cBbd cM c83 = true := by decide +kernel
theorem c84ok : coarseChk cD cLogs cBs cBbn cBbd cM c84 = true := by decide +kernel
theorem c85ok : coarseChk cD cLogs cBs cBbn cBbd cM c85 = true := by decide +kernel
theorem c86ok : coarseChk cD cLogs cBs cBbn cBbd cM c86 = true := by decide +kernel
theorem c87ok : coarseChk cD cLogs cBs cBbn cBbd cM c87 = true := by decide +kernel
theorem c88ok : coarseChk cD cLogs cBs cBbn cBbd cM c88 = true := by decide +kernel
theorem cells81ok : ∀ x ∈ cells81, coarseChk cD cLogs cBs cBbn cBbd cM x = true :=
  List.forall_mem_cons.mpr ⟨c81ok,List.forall_mem_cons.mpr ⟨c82ok,List.forall_mem_cons.mpr ⟨c83ok,List.forall_mem_cons.mpr ⟨c84ok,List.forall_mem_cons.mpr ⟨c85ok,List.forall_mem_cons.mpr ⟨c86ok,List.forall_mem_cons.mpr ⟨c87ok,List.forall_mem_cons.mpr ⟨c88ok,by simp⟩⟩⟩⟩⟩⟩⟩⟩
def cells89 : List CP := [c89,c90,c91,c92,c93,c94,c95,c96]
theorem c89ok : coarseChk cD cLogs cBs cBbn cBbd cM c89 = true := by decide +kernel
theorem c90ok : coarseChk cD cLogs cBs cBbn cBbd cM c90 = true := by decide +kernel
theorem c91ok : coarseChk cD cLogs cBs cBbn cBbd cM c91 = true := by decide +kernel
theorem c92ok : coarseChk cD cLogs cBs cBbn cBbd cM c92 = true := by decide +kernel
theorem c93ok : coarseChk cD cLogs cBs cBbn cBbd cM c93 = true := by decide +kernel
theorem c94ok : coarseChk cD cLogs cBs cBbn cBbd cM c94 = true := by decide +kernel
theorem c95ok : coarseChk cD cLogs cBs cBbn cBbd cM c95 = true := by decide +kernel
theorem c96ok : coarseChk cD cLogs cBs cBbn cBbd cM c96 = true := by decide +kernel
theorem cells89ok : ∀ x ∈ cells89, coarseChk cD cLogs cBs cBbn cBbd cM x = true :=
  List.forall_mem_cons.mpr ⟨c89ok,List.forall_mem_cons.mpr ⟨c90ok,List.forall_mem_cons.mpr ⟨c91ok,List.forall_mem_cons.mpr ⟨c92ok,List.forall_mem_cons.mpr ⟨c93ok,List.forall_mem_cons.mpr ⟨c94ok,List.forall_mem_cons.mpr ⟨c95ok,List.forall_mem_cons.mpr ⟨c96ok,by simp⟩⟩⟩⟩⟩⟩⟩⟩
def cells97 : List CP := [c97,c98,c99,c100,c101,c102,c103,c104]
theorem c97ok : coarseChk cD cLogs cBs cBbn cBbd cM c97 = true := by decide +kernel
theorem c98ok : coarseChk cD cLogs cBs cBbn cBbd cM c98 = true := by decide +kernel
theorem c99ok : coarseChk cD cLogs cBs cBbn cBbd cM c99 = true := by decide +kernel
theorem c100ok : coarseChk cD cLogs cBs cBbn cBbd cM c100 = true := by decide +kernel
theorem c101ok : coarseChk cD cLogs cBs cBbn cBbd cM c101 = true := by decide +kernel
theorem c102ok : coarseChk cD cLogs cBs cBbn cBbd cM c102 = true := by decide +kernel
theorem c103ok : coarseChk cD cLogs cBs cBbn cBbd cM c103 = true := by decide +kernel
theorem c104ok : coarseChk cD cLogs cBs cBbn cBbd cM c104 = true := by decide +kernel
theorem cells97ok : ∀ x ∈ cells97, coarseChk cD cLogs cBs cBbn cBbd cM x = true :=
  List.forall_mem_cons.mpr ⟨c97ok,List.forall_mem_cons.mpr ⟨c98ok,List.forall_mem_cons.mpr ⟨c99ok,List.forall_mem_cons.mpr ⟨c100ok,List.forall_mem_cons.mpr ⟨c101ok,List.forall_mem_cons.mpr ⟨c102ok,List.forall_mem_cons.mpr ⟨c103ok,List.forall_mem_cons.mpr ⟨c104ok,by simp⟩⟩⟩⟩⟩⟩⟩⟩
def cells105 : List CP := [c105,c106,c107,c108,c109,c110,c111,c112]
theorem c105ok : coarseChk cD cLogs cBs cBbn cBbd cM c105 = true := by decide +kernel
theorem c106ok : coarseChk cD cLogs cBs cBbn cBbd cM c106 = true := by decide +kernel
theorem c107ok : coarseChk cD cLogs cBs cBbn cBbd cM c107 = true := by decide +kernel
theorem c108ok : coarseChk cD cLogs cBs cBbn cBbd cM c108 = true := by decide +kernel
theorem c109ok : coarseChk cD cLogs cBs cBbn cBbd cM c109 = true := by decide +kernel
theorem c110ok : coarseChk cD cLogs cBs cBbn cBbd cM c110 = true := by decide +kernel
theorem c111ok : coarseChk cD cLogs cBs cBbn cBbd cM c111 = true := by decide +kernel
theorem c112ok : coarseChk cD cLogs cBs cBbn cBbd cM c112 = true := by decide +kernel
theorem cells105ok : ∀ x ∈ cells105, coarseChk cD cLogs cBs cBbn cBbd cM x = true :=
  List.forall_mem_cons.mpr ⟨c105ok,List.forall_mem_cons.mpr ⟨c106ok,List.forall_mem_cons.mpr ⟨c107ok,List.forall_mem_cons.mpr ⟨c108ok,List.forall_mem_cons.mpr ⟨c109ok,List.forall_mem_cons.mpr ⟨c110ok,List.forall_mem_cons.mpr ⟨c111ok,List.forall_mem_cons.mpr ⟨c112ok,by simp⟩⟩⟩⟩⟩⟩⟩⟩
def cells113 : List CP := [c113,c114,c115,c116,c117,c118,c119,c120]
theorem c113ok : coarseChk cD cLogs cBs cBbn cBbd cM c113 = true := by decide +kernel
theorem c114ok : coarseChk cD cLogs cBs cBbn cBbd cM c114 = true := by decide +kernel
theorem c115ok : coarseChk cD cLogs cBs cBbn cBbd cM c115 = true := by decide +kernel
theorem c116ok : coarseChk cD cLogs cBs cBbn cBbd cM c116 = true := by decide +kernel
theorem c117ok : coarseChk cD cLogs cBs cBbn cBbd cM c117 = true := by decide +kernel
theorem c118ok : coarseChk cD cLogs cBs cBbn cBbd cM c118 = true := by decide +kernel
theorem c119ok : coarseChk cD cLogs cBs cBbn cBbd cM c119 = true := by decide +kernel
theorem c120ok : coarseChk cD cLogs cBs cBbn cBbd cM c120 = true := by decide +kernel
theorem cells113ok : ∀ x ∈ cells113, coarseChk cD cLogs cBs cBbn cBbd cM x = true :=
  List.forall_mem_cons.mpr ⟨c113ok,List.forall_mem_cons.mpr ⟨c114ok,List.forall_mem_cons.mpr ⟨c115ok,List.forall_mem_cons.mpr ⟨c116ok,List.forall_mem_cons.mpr ⟨c117ok,List.forall_mem_cons.mpr ⟨c118ok,List.forall_mem_cons.mpr ⟨c119ok,List.forall_mem_cons.mpr ⟨c120ok,by simp⟩⟩⟩⟩⟩⟩⟩⟩
def cells121 : List CP := [c121,c122,c123,c124,c125,c126,c127,c128]
theorem c121ok : coarseChk cD cLogs cBs cBbn cBbd cM c121 = true := by decide +kernel
theorem c122ok : coarseChk cD cLogs cBs cBbn cBbd cM c122 = true := by decide +kernel
theorem c123ok : coarseChk cD cLogs cBs cBbn cBbd cM c123 = true := by decide +kernel
theorem c124ok : coarseChk cD cLogs cBs cBbn cBbd cM c124 = true := by decide +kernel
theorem c125ok : coarseChk cD cLogs cBs cBbn cBbd cM c125 = true := by decide +kernel
theorem c126ok : coarseChk cD cLogs cBs cBbn cBbd cM c126 = true := by decide +kernel
theorem c127ok : coarseChk cD cLogs cBs cBbn cBbd cM c127 = true := by decide +kernel
theorem c128ok : coarseChk cD cLogs cBs cBbn cBbd cM c128 = true := by decide +kernel
theorem cells121ok : ∀ x ∈ cells121, coarseChk cD cLogs cBs cBbn cBbd cM x = true :=
  List.forall_mem_cons.mpr ⟨c121ok,List.forall_mem_cons.mpr ⟨c122ok,List.forall_mem_cons.mpr ⟨c123ok,List.forall_mem_cons.mpr ⟨c124ok,List.forall_mem_cons.mpr ⟨c125ok,List.forall_mem_cons.mpr ⟨c126ok,List.forall_mem_cons.mpr ⟨c127ok,List.forall_mem_cons.mpr ⟨c128ok,by simp⟩⟩⟩⟩⟩⟩⟩⟩
def cells129 : List CP := [c129,c130,c131,c132,c133,c134,c135,c136]
theorem c129ok : coarseChk cD cLogs cBs cBbn cBbd cM c129 = true := by decide +kernel
theorem c130ok : coarseChk cD cLogs cBs cBbn cBbd cM c130 = true := by decide +kernel
theorem c131ok : coarseChk cD cLogs cBs cBbn cBbd cM c131 = true := by decide +kernel
theorem c132ok : coarseChk cD cLogs cBs cBbn cBbd cM c132 = true := by decide +kernel
theorem c133ok : coarseChk cD cLogs cBs cBbn cBbd cM c133 = true := by decide +kernel
theorem c134ok : coarseChk cD cLogs cBs cBbn cBbd cM c134 = true := by decide +kernel
theorem c135ok : coarseChk cD cLogs cBs cBbn cBbd cM c135 = true := by decide +kernel
theorem c136ok : coarseChk cD cLogs cBs cBbn cBbd cM c136 = true := by decide +kernel
theorem cells129ok : ∀ x ∈ cells129, coarseChk cD cLogs cBs cBbn cBbd cM x = true :=
  List.forall_mem_cons.mpr ⟨c129ok,List.forall_mem_cons.mpr ⟨c130ok,List.forall_mem_cons.mpr ⟨c131ok,List.forall_mem_cons.mpr ⟨c132ok,List.forall_mem_cons.mpr ⟨c133ok,List.forall_mem_cons.mpr ⟨c134ok,List.forall_mem_cons.mpr ⟨c135ok,List.forall_mem_cons.mpr ⟨c136ok,by simp⟩⟩⟩⟩⟩⟩⟩⟩
def cells137 : List CP := [c137,c138,c139,c140,c141,c142,c143,c144]
theorem c137ok : coarseChk cD cLogs cBs cBbn cBbd cM c137 = true := by decide +kernel
theorem c138ok : coarseChk cD cLogs cBs cBbn cBbd cM c138 = true := by decide +kernel
theorem c139ok : coarseChk cD cLogs cBs cBbn cBbd cM c139 = true := by decide +kernel
theorem c140ok : coarseChk cD cLogs cBs cBbn cBbd cM c140 = true := by decide +kernel
theorem c141ok : coarseChk cD cLogs cBs cBbn cBbd cM c141 = true := by decide +kernel
theorem c142ok : coarseChk cD cLogs cBs cBbn cBbd cM c142 = true := by decide +kernel
theorem c143ok : coarseChk cD cLogs cBs cBbn cBbd cM c143 = true := by decide +kernel
theorem c144ok : coarseChk cD cLogs cBs cBbn cBbd cM c144 = true := by decide +kernel
theorem cells137ok : ∀ x ∈ cells137, coarseChk cD cLogs cBs cBbn cBbd cM x = true :=
  List.forall_mem_cons.mpr ⟨c137ok,List.forall_mem_cons.mpr ⟨c138ok,List.forall_mem_cons.mpr ⟨c139ok,List.forall_mem_cons.mpr ⟨c140ok,List.forall_mem_cons.mpr ⟨c141ok,List.forall_mem_cons.mpr ⟨c142ok,List.forall_mem_cons.mpr ⟨c143ok,List.forall_mem_cons.mpr ⟨c144ok,by simp⟩⟩⟩⟩⟩⟩⟩⟩
def cells145 : List CP := [c145,c146,c147,c148,c149,c150,c151,c152]
theorem c145ok : coarseChk cD cLogs cBs cBbn cBbd cM c145 = true := by decide +kernel
theorem c146ok : coarseChk cD cLogs cBs cBbn cBbd cM c146 = true := by decide +kernel
theorem c147ok : coarseChk cD cLogs cBs cBbn cBbd cM c147 = true := by decide +kernel
theorem c148ok : coarseChk cD cLogs cBs cBbn cBbd cM c148 = true := by decide +kernel
theorem c149ok : coarseChk cD cLogs cBs cBbn cBbd cM c149 = true := by decide +kernel
theorem c150ok : coarseChk cD cLogs cBs cBbn cBbd cM c150 = true := by decide +kernel
theorem c151ok : coarseChk cD cLogs cBs cBbn cBbd cM c151 = true := by decide +kernel
theorem c152ok : coarseChk cD cLogs cBs cBbn cBbd cM c152 = true := by decide +kernel
theorem cells145ok : ∀ x ∈ cells145, coarseChk cD cLogs cBs cBbn cBbd cM x = true :=
  List.forall_mem_cons.mpr ⟨c145ok,List.forall_mem_cons.mpr ⟨c146ok,List.forall_mem_cons.mpr ⟨c147ok,List.forall_mem_cons.mpr ⟨c148ok,List.forall_mem_cons.mpr ⟨c149ok,List.forall_mem_cons.mpr ⟨c150ok,List.forall_mem_cons.mpr ⟨c151ok,List.forall_mem_cons.mpr ⟨c152ok,by simp⟩⟩⟩⟩⟩⟩⟩⟩
def cells153 : List CP := [c153,c154,c155,c156,c157,c158,c159,c160]
theorem c153ok : coarseChk cD cLogs cBs cBbn cBbd cM c153 = true := by decide +kernel
theorem c154ok : coarseChk cD cLogs cBs cBbn cBbd cM c154 = true := by decide +kernel
theorem c155ok : coarseChk cD cLogs cBs cBbn cBbd cM c155 = true := by decide +kernel
theorem c156ok : coarseChk cD cLogs cBs cBbn cBbd cM c156 = true := by decide +kernel
theorem c157ok : coarseChk cD cLogs cBs cBbn cBbd cM c157 = true := by decide +kernel
theorem c158ok : coarseChk cD cLogs cBs cBbn cBbd cM c158 = true := by decide +kernel
theorem c159ok : coarseChk cD cLogs cBs cBbn cBbd cM c159 = true := by decide +kernel
theorem c160ok : coarseChk cD cLogs cBs cBbn cBbd cM c160 = true := by decide +kernel
theorem cells153ok : ∀ x ∈ cells153, coarseChk cD cLogs cBs cBbn cBbd cM x = true :=
  List.forall_mem_cons.mpr ⟨c153ok,List.forall_mem_cons.mpr ⟨c154ok,List.forall_mem_cons.mpr ⟨c155ok,List.forall_mem_cons.mpr ⟨c156ok,List.forall_mem_cons.mpr ⟨c157ok,List.forall_mem_cons.mpr ⟨c158ok,List.forall_mem_cons.mpr ⟨c159ok,List.forall_mem_cons.mpr ⟨c160ok,by simp⟩⟩⟩⟩⟩⟩⟩⟩
def cells161 : List CP := [c161,c162,c163,c164,c165,c166,c167,c168]
theorem c161ok : coarseChk cD cLogs cBs cBbn cBbd cM c161 = true := by decide +kernel
theorem c162ok : coarseChk cD cLogs cBs cBbn cBbd cM c162 = true := by decide +kernel
theorem c163ok : coarseChk cD cLogs cBs cBbn cBbd cM c163 = true := by decide +kernel
theorem c164ok : coarseChk cD cLogs cBs cBbn cBbd cM c164 = true := by decide +kernel
theorem c165ok : coarseChk cD cLogs cBs cBbn cBbd cM c165 = true := by decide +kernel
theorem c166ok : coarseChk cD cLogs cBs cBbn cBbd cM c166 = true := by decide +kernel
theorem c167ok : coarseChk cD cLogs cBs cBbn cBbd cM c167 = true := by decide +kernel
theorem c168ok : coarseChk cD cLogs cBs cBbn cBbd cM c168 = true := by decide +kernel
theorem cells161ok : ∀ x ∈ cells161, coarseChk cD cLogs cBs cBbn cBbd cM x = true :=
  List.forall_mem_cons.mpr ⟨c161ok,List.forall_mem_cons.mpr ⟨c162ok,List.forall_mem_cons.mpr ⟨c163ok,List.forall_mem_cons.mpr ⟨c164ok,List.forall_mem_cons.mpr ⟨c165ok,List.forall_mem_cons.mpr ⟨c166ok,List.forall_mem_cons.mpr ⟨c167ok,List.forall_mem_cons.mpr ⟨c168ok,by simp⟩⟩⟩⟩⟩⟩⟩⟩
def cells169 : List CP := [c169,c170,c171,c172,c173,c174,c175,c176]
theorem c169ok : coarseChk cD cLogs cBs cBbn cBbd cM c169 = true := by decide +kernel
theorem c170ok : coarseChk cD cLogs cBs cBbn cBbd cM c170 = true := by decide +kernel
theorem c171ok : coarseChk cD cLogs cBs cBbn cBbd cM c171 = true := by decide +kernel
theorem c172ok : coarseChk cD cLogs cBs cBbn cBbd cM c172 = true := by decide +kernel
theorem c173ok : coarseChk cD cLogs cBs cBbn cBbd cM c173 = true := by decide +kernel
theorem c174ok : coarseChk cD cLogs cBs cBbn cBbd cM c174 = true := by decide +kernel
theorem c175ok : coarseChk cD cLogs cBs cBbn cBbd cM c175 = true := by decide +kernel
theorem c176ok : coarseChk cD cLogs cBs cBbn cBbd cM c176 = true := by decide +kernel
theorem cells169ok : ∀ x ∈ cells169, coarseChk cD cLogs cBs cBbn cBbd cM x = true :=
  List.forall_mem_cons.mpr ⟨c169ok,List.forall_mem_cons.mpr ⟨c170ok,List.forall_mem_cons.mpr ⟨c171ok,List.forall_mem_cons.mpr ⟨c172ok,List.forall_mem_cons.mpr ⟨c173ok,List.forall_mem_cons.mpr ⟨c174ok,List.forall_mem_cons.mpr ⟨c175ok,List.forall_mem_cons.mpr ⟨c176ok,by simp⟩⟩⟩⟩⟩⟩⟩⟩
def cells177 : List CP := [c177,c178,c179,c180,c181,c182,c183,c184]
theorem c177ok : coarseChk cD cLogs cBs cBbn cBbd cM c177 = true := by decide +kernel
theorem c178ok : coarseChk cD cLogs cBs cBbn cBbd cM c178 = true := by decide +kernel
theorem c179ok : coarseChk cD cLogs cBs cBbn cBbd cM c179 = true := by decide +kernel
theorem c180ok : coarseChk cD cLogs cBs cBbn cBbd cM c180 = true := by decide +kernel
theorem c181ok : coarseChk cD cLogs cBs cBbn cBbd cM c181 = true := by decide +kernel
theorem c182ok : coarseChk cD cLogs cBs cBbn cBbd cM c182 = true := by decide +kernel
theorem c183ok : coarseChk cD cLogs cBs cBbn cBbd cM c183 = true := by decide +kernel
theorem c184ok : coarseChk cD cLogs cBs cBbn cBbd cM c184 = true := by decide +kernel
theorem cells177ok : ∀ x ∈ cells177, coarseChk cD cLogs cBs cBbn cBbd cM x = true :=
  List.forall_mem_cons.mpr ⟨c177ok,List.forall_mem_cons.mpr ⟨c178ok,List.forall_mem_cons.mpr ⟨c179ok,List.forall_mem_cons.mpr ⟨c180ok,List.forall_mem_cons.mpr ⟨c181ok,List.forall_mem_cons.mpr ⟨c182ok,List.forall_mem_cons.mpr ⟨c183ok,List.forall_mem_cons.mpr ⟨c184ok,by simp⟩⟩⟩⟩⟩⟩⟩⟩
def cells185 : List CP := [c185,c186,c187,c188,c189,c190,c191,c192]
theorem c185ok : coarseChk cD cLogs cBs cBbn cBbd cM c185 = true := by decide +kernel
theorem c186ok : coarseChk cD cLogs cBs cBbn cBbd cM c186 = true := by decide +kernel
theorem c187ok : coarseChk cD cLogs cBs cBbn cBbd cM c187 = true := by decide +kernel
theorem c188ok : coarseChk cD cLogs cBs cBbn cBbd cM c188 = true := by decide +kernel
theorem c189ok : coarseChk cD cLogs cBs cBbn cBbd cM c189 = true := by decide +kernel
theorem c190ok : coarseChk cD cLogs cBs cBbn cBbd cM c190 = true := by decide +kernel
theorem c191ok : coarseChk cD cLogs cBs cBbn cBbd cM c191 = true := by decide +kernel
theorem c192ok : coarseChk cD cLogs cBs cBbn cBbd cM c192 = true := by decide +kernel
theorem cells185ok : ∀ x ∈ cells185, coarseChk cD cLogs cBs cBbn cBbd cM x = true :=
  List.forall_mem_cons.mpr ⟨c185ok,List.forall_mem_cons.mpr ⟨c186ok,List.forall_mem_cons.mpr ⟨c187ok,List.forall_mem_cons.mpr ⟨c188ok,List.forall_mem_cons.mpr ⟨c189ok,List.forall_mem_cons.mpr ⟨c190ok,List.forall_mem_cons.mpr ⟨c191ok,List.forall_mem_cons.mpr ⟨c192ok,by simp⟩⟩⟩⟩⟩⟩⟩⟩
def cells : List CP := cells1 ++ (cells9 ++ (cells17 ++ (cells25 ++ (cells33 ++ (cells41 ++ (cells49 ++ (cells57 ++ (cells65 ++ (cells73 ++ (cells81 ++ (cells89 ++ (cells97 ++ (cells105 ++ (cells113 ++ (cells121 ++ (cells129 ++ (cells137 ++ (cells145 ++ (cells153 ++ (cells161 ++ (cells169 ++ (cells177 ++ (cells185)))))))))))))))))))))))
theorem cellsok : ∀ x ∈ cells, coarseChk cD cLogs cBs cBbn cBbd cM x = true :=
  List.forall_mem_append.mpr ⟨cells1ok,List.forall_mem_append.mpr ⟨cells9ok,List.forall_mem_append.mpr ⟨cells17ok,List.forall_mem_append.mpr ⟨cells25ok,List.forall_mem_append.mpr ⟨cells33ok,List.forall_mem_append.mpr ⟨cells41ok,List.forall_mem_append.mpr ⟨cells49ok,List.forall_mem_append.mpr ⟨cells57ok,List.forall_mem_append.mpr ⟨cells65ok,List.forall_mem_append.mpr ⟨cells73ok,List.forall_mem_append.mpr ⟨cells81ok,List.forall_mem_append.mpr ⟨cells89ok,List.forall_mem_append.mpr ⟨cells97ok,List.forall_mem_append.mpr ⟨cells105ok,List.forall_mem_append.mpr ⟨cells113ok,List.forall_mem_append.mpr ⟨cells121ok,List.forall_mem_append.mpr ⟨cells129ok,List.forall_mem_append.mpr ⟨cells137ok,List.forall_mem_append.mpr ⟨cells145ok,List.forall_mem_append.mpr ⟨cells153ok,List.forall_mem_append.mpr ⟨cells161ok,List.forall_mem_append.mpr ⟨cells169ok,List.forall_mem_append.mpr ⟨cells177ok,cells185ok⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

def halfCheck : Bool :=
  match zetaTM cD 1000000000000 0 17 cM 0 1 10 22 60 cLogs cBs cBbn cBbd [(-2*(cD : ℤ),0)] with
  | none => false
  | some r => decide (1000*((centre r.1 r.2).1.1 + ((centre r.1 r.2).2 : ℤ)) ≤ -1456*(cD : ℤ))
theorem half_ok : halfCheck = true := by decide +kernel
theorem link_ok : cells.all (linkChk fG.Td fG.Dl (fps.map FP.Tn)) = true := by decide +kernel
theorem glue_ok : glueChk fG fps cells (-1,16) 66 100 = true := by decide +kernel

/- 估计中心极点的贡献。 -/
theorem half_bound : (riemannZeta (1/2)).re ≤ -(1456/1000 : ℝ) := by
  have h := half_ok
  unfold halfCheck at h
  split at h
  · cases h
  rename_i r he
  have hr := of_decide_eq_true h
  obtain ⟨hd,_,_,ht⟩ := zetaTM_sound (cs:=r.1) (E:=r.2)
    (logsChk_sound cLogs_ok) (bernChk_sound cBern_ok).1 (bernChk_sound cBern_ok).2.2 he
  have ha := centre_ok ht (v:=0) (by simp)
  simp only [sv,cellS0,Nat.cast_zero,mul_zero,zero_div,add_zero] at ha
  generalize centre r.1 r.2 = b at hr ha
  have hb := (Complex.abs_re_le_norm _).trans ha
  rw [Complex.sub_re, show (gz b.1).re = (b.1.1:ℝ) by simp [gz],Complex.mul_re,
    Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero] at hb
  have hrc : 1000*((b.1.1:ℝ) + b.2) ≤ -1456*(cD : ℝ) := by exact_mod_cast hr
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < cD by exact_mod_cast hd)
  linarith only [(abs_le.mp hb).2,hrc]

theorem bias_bound : -(166/100 : ℝ) ≤ bias := by
  let z := (riemannZeta (1/2)).re
  have hz : z ≤ -(1456/1000 : ℝ) := half_bound
  have he : (z:ℂ) = riemannZeta (1/2) := by
    apply Complex.conj_eq_iff_re.mp
    rw [← riemannZeta_conj, map_div₀, map_one, map_ofNat]
  have hq : reg (1/2) = tw (1/2) / 2 := by norm_num [reg,zeta1]
  let b := Real.exp (-(1/2 * Real.log 2))
  have hb : b*b = 1/2 := by
    unfold b
    rw [← Real.exp_add, show -(1/2 * Real.log 2) + -(1/2 * Real.log 2) = -Real.log 2 by ring,
      Real.exp_neg,Real.exp_log (by norm_num),one_div]
  have hb' : b ≤ 708/1000 := by nlinarith
  have htw : tw (1/2) = ((1 + 2*b:ℝ):ℂ) := by
    unfold tw b
    push_cast
    rfl
  have heq : bias = (1+2*b)/z := by
    apply Complex.ofReal_injective
    rw [bias_eq,hq,htw,← he]
    push_cast
    ring
  rw [heq, le_div_iff_of_neg (by linarith : z < 0)]
  linarith

theorem exceeds :
    ∃ Q : Finset ℝ, ZeroSet 155 Q ∧
      66 / 100 < (Ssum (tri 155) Q ((fG.Yn:ℝ)/fG.Yd)).re := by
  have h := glue (g:=fG) (logsChk_sound fLogs_ok) (bernChk_sound fBern_ok).1
    (bernChk_sound fBern_ok).2.2 (logsChk_sound cLogs_ok) (bernChk_sound cBern_ok).1
    (bernChk_sound cBern_ok).2.2 fpsok cellsok (fun c hc => List.all_eq_true.mp link_ok c hc) glue_ok
  change ∃ Q : Finset ℝ, ZeroSet (((155:ℕ):ℝ)/((1:ℕ):ℝ)) Q ∧
    ((66:ℕ):ℝ) / ((100:ℕ):ℝ) < (Ssum (tri (((155:ℕ):ℝ)/((1:ℕ):ℝ))) Q ((fG.Yn:ℝ)/fG.Yd)).re at h
  simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using h

end Sun212496
open Sun212496

theorem OMA.disproof : ¬ (type_of% @OeisA212496.conjecture_2) := by
  intro H
  obtain ⟨Q,hQ,hS⟩ := exceeds
  have hH : ∀ x : ℝ, 325 ≤ x → 1 * (negSum x : ℝ) ≤ -1 * Real.sqrt x := by
    intro x hx
    have hn : 324 < ⌊x⌋₊ := by
      change 325 ≤ ⌊x⌋₊
      exact (Nat.le_floor (by simpa using hx : ((325 : ℕ) : ℝ) ≤ x))
    have hs := H ⌊x⌋₊ hn
    have hp := (Real.sqrt_nonneg _).trans_lt hs
    have hsq : (⌊x⌋₊:ℝ) < (OeisA212496.a ⌊x⌋₊ : ℝ)^2 := (Real.sqrt_lt' hp).mp hs
    have hz : (⌊x⌋₊:ℤ) < (OeisA212496.a ⌊x⌋₊)^2 := by exact_mod_cast hsq
    have ht : (⌊x⌋₊:ℝ) + 1 ≤ (OeisA212496.a ⌊x⌋₊ : ℝ)^2 := by
      exact_mod_cast (show (⌊x⌋₊:ℤ) + 1 ≤ (OeisA212496.a ⌊x⌋₊)^2 by omega)
    have he : negSum x = -OeisA212496.a ⌊x⌋₊ := by
      simp only [negSum,coeff,OeisA212496.a,Finset.sum_neg_distrib]
    rw [he,Int.cast_neg,one_mul,neg_one_mul,neg_le_neg_iff]
    exact (Real.sqrt_le_iff.mpr ⟨hp.le,(Nat.lt_floor_add_one x).le.trans ht⟩)
  have hu := ingham_negSum_one_sided (fejer_bandKernel (by norm_num : (0:ℝ)<155)) hQ
    (by norm_num : (1:ℝ) ≠ 0) (by norm_num : (1:ℝ) ≤ 325) hH ((fG.Yn:ℝ)/fG.Yd)
  rw [tri_zero] at hu
  linarith only [bias_bound,hS,hu]

/-
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/
