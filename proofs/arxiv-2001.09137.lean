import OMAStatements.S_arxiv_2001_09137
-- Earlier partial proof by: gpt-6.3-astra
open OMA.S_arxiv_2001_09137 renaming boundaryExponent -> Qa, Space -> Qc, OccupationLaw -> Ql, laplace -> Qp, coordDeriv -> Qr
alias Qb := mul_le_mul_of_nonneg_left
alias Qd := mul_le_mul_of_nonneg_right
alias Qk := mul_nonneg
alias Qu := contDiffAt_const
alias Qy := contDiff_const
alias QA := mem_ball_iff_norm
alias QG := mul_assoc
alias QK := sq_nonneg
alias QN := continuous_const
alias QQ := mul_le_mul
alias QR := measurable_const
alias QT := norm_nonneg
alias QX := abs_of_nonneg
alias Q4 := mul_le_of_le_one_right
alias Q8 := measurableSet_ball
alias We := measurable_prodMk_left
alias Wl := mul_pos
alias Wm := le_div_iff₀
alias Wo := lt_of_lt_of_le
alias Ws := pow_le_pow_left₀
alias Wt := norm_pos_iff
alias Wu := le_add_of_nonneg_right
alias Wz := sub_nonneg
alias WA := mem_ball_zero_iff
alias WB := div_mul_cancel₀
alias WD := norm_smul
alias WE := div_eq_mul_inv
alias WG := tendsto_rpow_neg_atTop
alias WM := abs_nonneg
alias WP := add_nonneg
alias WS := neg_nonpos
alias WU := add_le_add
alias WY := div_le_iff₀
alias W9 := mul_le_of_le_one_left
alias Kb := tendsto_iff_norm_sub_tendsto_zero
alias Kj := inv_pos
open Metric renaming ball -> Qe, closedBall -> Qo, ball_subset_ball -> QV, mem_ball_self -> Wg, isOpen_ball -> Wx, ball_subset_closedBall -> WO, mem_ball -> W2, isCompact_of_isClosed_isBounded -> Kf, cobounded_eq_cocompact -> Kt, infEDist -> KR, mem_closedBall -> KT, isBounded_ball -> KU, infEDist_le_edist_of_mem -> Ze, ball_disjoint_ball -> Zq, infEDist_lt_iff -> Zw
open Real renaming exp -> Qf, rpow_pos_of_pos -> Qh, rpow_add -> Qm, rpow_nonneg -> Qt, norm_of_nonneg -> Qx, rpow_le_rpow_of_exponent_ge -> QB, exp_pos -> QF, rpow_le_rpow_of_nonpos -> QH, rpow_neg -> QJ, exp_le_one_iff -> QL, rpow_le_rpow -> QP, sqrt -> QS, rpow_le_rpow_of_exponent_le -> QY, rpow_mul -> Q3, rpow_natCast -> Q5, exp_le_exp -> Q6, norm_eq_abs -> Wa, rpow_two -> Wb, mul_rpow -> Wc, smoothTransition -> Wk, one_le_rpow_of_pos_of_le_one_of_nonpos -> Wn, one_rpow -> WK, exp_add -> WN, rpow_sub -> WV, exp_zero -> WW, div_rpow -> WX, rpow_zero -> W0, rpow_one -> W6, add_one_le_exp -> W8, tendsto_exp_neg_atTop_nhds_zero -> Kk, inv_rpow -> Kl, le_sqrt_of_sq_le -> Kr, rpow_le_one -> Ks, measurable_exp -> KA, sqrt_le_iff -> KO, log -> KP, one_le_rpow -> Zn, zero_rpow -> Zs, sqrt_pos -> Zv, sq_sqrt -> ZC, log_le_iff_le_exp -> ZD, exp_sum -> ZE, exp_log -> ZF, abs_exp -> ZG, exp_lt_one_iff -> ZY, mul_self_sqrt -> Z6
open Finset renaming univ -> Qg, sum_congr -> Qz, mem_univ -> QD, mul_sum -> QM, sum_le_sum_of_subset_of_nonneg -> QW, mem_powerset -> QZ, mem_erase -> Q9, mem_product -> Wj, mem_union -> Wp, mem_filter -> Wq, sum_add_distrib -> Wy, sum_nonneg -> WC, sum_sub_distrib -> WJ, subset_empty -> WL, prod_nonneg -> WZ, disjoint_left -> W3, add_sum_erase -> W4, sum_union -> W7, subset_univ -> Ka, sum_singleton -> Kh, sum_le_sum -> Ko, subset_disjSum -> Kq, toRight_subset_toRight -> Ku, mem_singleton -> Kv, induction_on -> Ky, toLeft_subset_toLeft -> Kz, sum_mul_sum -> KC, sum_eq_zero -> KD, erase_eq_of_notMem -> KE, sum_insert -> KG, sum_filter -> KH, mem_image -> KL, card_univ -> KM, toLeft_disjSum -> KV, prod_singleton -> KW, univ_nonempty -> KZ, single_le_sum -> K3, sum_fiberwise_eq_sum_filter -> Za, sum_const -> Zh, mem_sdiff -> Zi, mem_compl -> Zj, toLeft_disjSum_toRight -> Zm, sum_powerset_insert -> Zo, sum_mul -> Zp, sum_filter_ne_zero -> Zr, mem_powerset_self -> Zt, mem_of_mem_erase -> Zu, univ_subset_iff -> Zx, toRight_disjSum -> Zy, sum_union_inter -> Zz, sum_neg_distrib -> ZA, powerset_univ -> ZH, union_subset -> ZM, sum_product' -> ZN, prod_one_add -> ZO, prod_eq_zero -> ZP, prod_disjSum -> ZQ, notMem_erase -> ZR, sum_product -> ZV, prod_le_one -> ZW, compl_empty -> ZX, union_comm -> ZZ, prod_empty -> Z0, prod_congr -> Z3, mem_insert -> Z4, compl_univ -> Z5, sum_image -> Z7
open MeasureTheory renaming IsProbabilityMeasure -> Qi, Integrable -> Qv, integral_const_mul -> QC, Measure -> QE, integrable_const -> Q2, integral_nonneg_of_ae -> Wf, tendsto_integral_of_dominated_convergence -> Wr, withDensity_apply -> WF, integral_sub -> WI, integral_congr_ae -> WT
open ENNReal renaming ofReal -> Qj, ofReal_le_ofReal -> QU, ofReal_mul -> Ww, ofReal_lt_ofReal_iff -> WQ, tendsto_ofReal -> WR, toReal_ofReal -> Kd, ofReal_ne_top -> Ke, ofReal_eq_zero -> Kn, ofReal_toReal -> Kp, ofReal_one -> KB, tendsto_toReal -> KN, one_ne_top -> K9, tsum_le_tsum -> ZB, toReal_mono -> ZI, toReal_pos -> ZS, toReal_mul -> ZT, ofReal_pos -> ZU
open Bornology renaming cobounded -> Qn, isBounded_def -> W5, IsBounded -> Ki
open Filter renaming Tendsto -> Qq, eventually_ge_atTop -> Q7, eventually_gt_atTop -> Wv
open EuclideanSpace renaming single -> Qs, proj -> Wh, real_norm_sq_eq -> Km, inner_single_right -> KS, basisFun -> Zg
open Function renaming iterate_succ_apply' -> Qw, comp_def -> Kc, uncurry -> Kg, support -> KI, comp_apply -> KY, comp -> K4, iterate_succ_apply -> Zl
open LinearIsometryEquiv renaming refl -> QI
open Set renaming indicator_of_notMem -> QO, indicator_of_mem -> Wi, indicator -> Kw, indicator_nonneg -> Kx, univ -> KF, mem_ofPred_eq -> KJ, Ioc -> KK, inter_subset_right -> KX, not_subset -> K5, mem_iUnion -> K6, inter_eq_self_of_subset_left -> Zk, Ioo -> ZJ, Ioi -> ZK
open Nat renaming cast_nonneg -> Wd, pair -> KQ, cast_zero -> Zb
open MeasureTheory.Measure renaming restrict_apply_univ -> WH, notMem_support_iff_exists -> W1, quasiMeasurePreserving_snd -> K7, quasiMeasurePreserving_fst -> K8, addHaar_real_closedBall -> Zc, mem_support_iff_forall -> Zf, ae_ae_comm -> ZL
open OMA.S_arxiv_2001_09137 Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : QE Ω} {L : Ω -> Qc d -> ℝ}
namespace H1
universe u
theorem Ug (x y a : ℝ) (k : ℕ) (hx : 0 < x) (hy : 0 < y) :
  Qj ((y ^ k) ^ a) = Qj (((y / x) ^ k) ^ a) * Qj ((x ^ k) ^ a) := by
 rw [<- Ww (by positivity), <- Wc (by positivity) (by positivity), <- mul_pow, WB y hx.ne']
theorem zL (V : ℝ -> ℝ≥0∞) (hV : ∀ s t : ℝ, 0 < s -> s <= t -> V t <= V s)
  (a : ℝ) (ha : 0 <= a) (k : ℕ) (hk : 0 < k) (L : ℝ≥0∞)
  (h : Qq (fun n : ℕ => Qj (((n : ℝ) ^ k) ^ a) * V ((n : ℝ) ^ k)) atTop (𝓝 L)) :
  Qq (fun s : ℝ => Qj (s ^ a) * V s) atTop (𝓝 L) := by
 have hkR : (0 : ℝ) < (k : ℝ)⁻¹ := by positivity
 have hN : Qq (fun s : ℝ => ⌊s ^ ((k : ℝ)⁻¹)⌋₊) atTop atTop := tendsto_nat_floor_atTop.comp (tendsto_rpow_atTop hkR)
 have hdown : Qq (fun n : ℕ => (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := tendsto_natCast_div_add_atTop 1
 have hup : Qq (fun n : ℕ => ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 1) := by
  have h1 := hdown.inv₀ one_ne_zero
  simpa only [inv_div, inv_one] using h1
 have key : ∀ q : ℕ -> ℝ, Qq q atTop (𝓝 1) -> Qq (fun n => Qj ((q n ^ k) ^ a)) atTop (𝓝 1) := by
  intro q hq
  have h1 := (hq.pow k).rpow_const (p := a) (Or.inr ha)
  rw [one_pow, WK] at h1
  have h2 := WR h1
  rwa [KB] at h2
 have h' : Qq (fun n : ℕ => Qj ((((n : ℝ) + 1) ^ k) ^ a) * V (((n : ℝ) + 1) ^ k)) atTop (𝓝 L) := by
  have h1 := (tendsto_add_atTop_iff_nat 1).2 h
  simpa only [Nat.cast_add, Nat.cast_one] using h1
 have hU := ENNReal.Tendsto.mul (key _ hup) (Or.inl one_ne_zero) h (Or.inr K9)
 have hL := ENNReal.Tendsto.mul (key _ hdown) (Or.inl one_ne_zero) h' (Or.inr K9)
 rw [one_mul] at hU hL
 have hb : ∀ᶠ s : ℝ in atTop, 0 < ((⌊s ^ ((k : ℝ)⁻¹)⌋₊ : ℕ) : ℝ) /\
   ((⌊s ^ ((k : ℝ)⁻¹)⌋₊ : ℕ) : ℝ) ^ k <= s /\
   s <= (((⌊s ^ ((k : ℝ)⁻¹)⌋₊ : ℕ) : ℝ) + 1) ^ k := by
  filter_upwards [Q7 (1 : ℝ)] with s hs
  have hs0 : 0 <= s := by linarith
  have hr : 1 <= s ^ ((k : ℝ)⁻¹) := Zn hs hkR.le
  have hpow : (s ^ ((k : ℝ)⁻¹)) ^ k = s := Real.rpow_inv_natCast_pow hs0 hk.ne'
  have hf : 1 <= ⌊s ^ ((k : ℝ)⁻¹)⌋₊ := Nat.le_floor (by simpa using hr)
  refine ⟨by exact_mod_cast hf, ?_, ?_⟩
  · exact (Ws (by positivity) (Nat.floor_le (by positivity)) k).trans hpow.le
  · exact hpow.ge.trans (Ws (by positivity) (Nat.lt_floor_add_one _).le k)
 refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hL.comp hN) (hU.comp hN) ?_ ?_
 · filter_upwards [hb] with s hs
   obtain ⟨hn, h1, h2⟩ := hs
   dsimp only [K4]
   rw [<- QG, <- Ug _ _ a k (by positivity) hn]
   exact mul_le_mul' (QU (QP (by positivity) h1 ha)) (hV _ _ (Wo (by positivity) h1) h2)
 · filter_upwards [hb] with s hs
   obtain ⟨hn, h1, h2⟩ := hs
   dsimp only [K4]
   rw [<- QG, <- Ug _ _ a k hn (by positivity)]
   have hs0 : 0 < s := Wo (by positivity) h1
   exact mul_le_mul' (QU (QP hs0.le h2 ha)) (hV _ _ (by positivity) h1)
theorem Xv : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) := by
 have h1 := (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ 2) 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
 simpa only [Nat.cast_add, Nat.cast_one] using h1
theorem Jl {Ω : Type*} [MeasurableSpace Ω] (P : QE Ω)
  (G : ℕ -> Ω -> Prop) (C : ℝ)
  (h : ∀ n : ℕ, P {ω | ¬ G n ω} <= Qj (C * (1 / ((n : ℝ) + 1) ^ 2))) :
  ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, G n ω := by
 have hsum : ∑' n, P {ω | ¬ G n ω} ≠ ∞ := ne_top_of_le_ne_top (Xv.mul_left C).tsum_ofReal_ne_top (ZB h)
 filter_upwards [ae_eventually_notMem hsum] with ω hω
 filter_upwards [hω] with n hn
 exact by_contra fun hc => hn hc
theorem JF (d : ℕ) (hd : d = 2 ∨ d = 3) : 0 <= Qa d - 2 := by
 rcases hd with rfl | rfl
 · have h1 : (1 : ℝ) <= QS 2 := Kr (by norm_num)
   rw [Qa, if_pos rfl]
   linarith
 · have h1 : (3 : ℝ) <= QS 17 := Kr (by norm_num)
   rw [Qa, if_neg (by norm_num)]
   linarith
end H1
namespace H2
lemma YZ {i : Fin d} {F G : Qc d -> ℝ} {x : Qc d} (h : F =ᶠ[𝓝 x] G) : Qr i F x = Qr i G x := by
 unfold Qr
 rw [h.fderiv_eq]
lemma Yc {i : Fin d} {F : Qc d -> ℝ} {x : Qc d}
  {A : Qc d →L[ℝ] ℝ} (h : HasFDerivAt F A x) :
  Qr i F x = A (Qs i 1) := by
 unfold Qr
 rw [h.fderiv]
lemma JK {i : Fin d} {F G : Qc d -> ℝ} {x : Qc d}
  (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
  Qr i (fun y => F y - G y) x = Qr i F x - Qr i G x := by
 have h : HasFDerivAt (fun y => F y - G y) _ x := hF.hasFDerivAt.sub hG.hasFDerivAt
 rw [Yc h]
 rfl
lemma Yz {i : Fin d} {u : Qc d -> ℝ} {x : Qc d} (hu : ContDiffAt ℝ 2 u x) : ContDiffAt ℝ 1 (Qr i u) x := by
 have h : ContDiffAt ℝ 1 (fderiv ℝ u) x := hu.fderiv_right (by norm_num)
 exact h.clm_apply Qu
lemma JG {i : Fin d} {F : Qc d -> ℝ} {x : Qc d} {t : ℝ}
  (hF : DifferentiableAt ℝ F (x + t • Qs i (1 : ℝ))) :
  HasDerivAt (fun s : ℝ => F (x + s • Qs i (1 : ℝ))) (Qr i F (x + t • Qs i (1 : ℝ))) t := by
 have h1 : HasDerivAt (fun s : ℝ => x + s • Qs i (1 : ℝ)) (Qs i (1 : ℝ)) t := by simpa using ((hasDerivAt_id t).smul_const (Qs i (1 : ℝ))).const_add x
 exact hF.hasFDerivAt.comp_hasDerivAt t h1
lemma X6 (i : Fin d) {u : Qc d -> ℝ} {x0 : Qc d}
  (hu : ContDiffAt ℝ 2 u x0) (hmax : IsLocalMax u x0) :
  Qr i (Qr i u) x0 <= 0 := by
 by_contra hcon
 have hpos : 0 < Qr i (Qr i u) x0 := not_le.1 hcon
 obtain ⟨g, hg⟩ : ∃ g : ℝ -> ℝ, g = fun s : ℝ => u (x0 + s • Qs i (1 : ℝ)) := ⟨_, rfl⟩
 have hline : Qq (fun s : ℝ => x0 + s • Qs i (1 : ℝ)) (𝓝 0) (𝓝 x0) := by
  have hc : Continuous (fun s : ℝ => x0 + s • Qs i (1 : ℝ)) := by fun_prop
  simpa using hc.tendsto 0
 have hd : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt g (Qr i u (x0 + t • Qs i (1 : ℝ))) t := by
  filter_upwards [hline.eventually (hu.eventually (by simp))] with t ht
  rw [hg]
  exact JG (ht.differentiableAt (by norm_num))
 have hderiv : deriv g =ᶠ[𝓝 0] fun t => Qr i u (x0 + t • Qs i (1 : ℝ)) := hd.mono fun t ht => ht.deriv
 have hdd : deriv (deriv g) 0 = Qr i (Qr i u) x0 := by
  rw [hderiv.deriv_eq]
  have h0 : DifferentiableAt ℝ (Qr i u) (x0 + (0 : ℝ) • Qs i (1 : ℝ)) := by simpa using (Yz (i := i) hu).differentiableAt (by norm_num)
  have h1 := (JG h0).deriv
  simpa using h1
 have hg0 : g 0 = u x0 := by simp [hg]
 have hgmax : IsLocalMax g 0 := by
  have h2 : ∀ᶠ t in 𝓝 (0 : ℝ), u (x0 + t • Qs i (1 : ℝ)) <= u x0 := hline.eventually hmax
  filter_upwards [h2] with t ht
  rw [hg0, hg]
  exact ht
 have hgmin : IsLocalMin g 0 :=
  isLocalMin_of_deriv_deriv_pos (by rw [hdd]; exact hpos) hgmax.deriv_eq_zero hd.self_of_nhds.continuousAt
 have hconst : g =ᶠ[𝓝 0] fun _ => g 0 := by
  filter_upwards [hgmax, hgmin] with t h1 h2
  exact le_antisymm h1 h2
 have hz : deriv (deriv g) 0 = 0 := by
  rw [hconst.deriv.deriv_eq]
  simp
 rw [hdd] at hz
 exact hpos.ne' hz
lemma Yh {u : Qc d -> ℝ} {x0 : Qc d} (hu : ContDiffAt ℝ 2 u x0) (hmax : IsLocalMax u x0) : Qp u x0 <= 0 := Finset.sum_nonpos fun i _ => X6 i hu hmax
lemma Yt {v w : Qc d -> ℝ} {x : Qc d}
  (hv : ContDiffAt ℝ 2 v x) (hw : ContDiffAt ℝ 2 w x) :
  Qp (fun y => v y - w y) x = Qp v x - Qp w x := by
 unfold Qp
 rw [<- WJ]
 refine Qz rfl fun i _ => ?_
 have h1 : Qr i (fun y => v y - w y) =ᶠ[𝓝 x] fun y => Qr i v y - Qr i w y := by
  filter_upwards [hv.eventually (by simp), hw.eventually (by simp)] with y hvy hwy
  exact JK (hvy.differentiableAt (by norm_num)) (hwy.differentiableAt (by norm_num))
 rw [YZ h1]
 exact JK ((Yz hv).differentiableAt (by norm_num)) ((Yz hw).differentiableAt (by norm_num))
lemma Jz {U : Set (Qc d)} (hU : IsOpen U) {v w g : Qc d -> ℝ}
  (hv : ContDiffOn ℝ 2 v U) (hw : ContDiffOn ℝ 2 w U) (hw0 : ∀ x ∈ U, 0 <= w x)
  (hLv : ∀ x ∈ U, (v x)^2 - g x <= Qp v x) (hLw : ∀ x ∈ U, Qp w x <= (w x)^2 - g x)
  (hbd : ∀ ε : ℝ, 0 < ε -> ∃ K : Set (Qc d), K ⊆ U /\ IsCompact K /\ ∀ x ∈ U, x ∉ K -> v x <= w x + ε) :
  ∀ x ∈ U, v x <= w x := by
 intro x1 hx1
 by_contra hcon
 have hlt : w x1 < v x1 := not_le.1 hcon
 obtain ⟨K, hKU, hKc, hK⟩ := hbd ((v x1 - w x1) / 2) (by linarith)
 have hx1K : x1 ∈ K := by
  by_contra hn
  have := hK x1 hx1 hn
  linarith
 have hcont : ContinuousOn (fun y => v y - w y) K := (hv.continuousOn.sub hw.continuousOn).mono hKU
 obtain ⟨x0, hx0K, hx0⟩ := hKc.exists_isMaxOn ⟨x1, hx1K⟩ hcont
 have hle : ∀ y ∈ K, v y - w y <= v x0 - w x0 := fun y hy => hx0 hy
 have hge := hle x1 hx1K
 have hx0U := hKU hx0K
 have hmax : IsLocalMax (fun y => v y - w y) x0 := by
  filter_upwards [hU.mem_nhds hx0U] with y hy
  by_cases hyK : y ∈ K
  · exact hle y hyK
  · have := hK y hy hyK
    linarith
 have hva := hv.contDiffAt (hU.mem_nhds hx0U)
 have hwa := hw.contDiffAt (hU.mem_nhds hx0U)
 have h1 := Yh (u := fun y => v y - w y) (hva.sub hwa) hmax
 rw [Yt hva hwa] at h1
 have h2 := hLv x0 hx0U
 have h3 := hLw x0 hx0U
 have h4 := hw0 x0 hx0U
 have h5 : 0 < v x0 - w x0 := by linarith
 have h6 : 0 < v x0 + w x0 := by linarith
 nlinarith [Wl h5 h6]
lemma UK {D r q s p : ℝ} (hD : D <= 6) (hr : r = q + s) (hq : 0 < q) (hs : 0 <= s)
  (hp : p * q = 1) :
  96 * r * (D * p^3 + 6 * s * p^4) <= (24 * r * p^2)^2 := by
 have h3 : p^3 = p^4 * q := by
  calc p^3 = p^3 * (p * q) := by rw [hp, mul_one]
      _ = p^4 * q := by ring
 have h4 : (24 * r * p^2)^2 - 96 * r * (D * p^3 + 6 * s * p^4) = 96 * r * p^4 * ((6 - D) * q) := by
  rw [h3, hr]
  ring
 have h5 : 0 <= 96 * r * p^4 * ((6 - D) * q) := by
  have h6 : 0 <= r := by linarith
  have h7 : 0 <= (6 - D) * q := Qk (by linarith) hq.le
  positivity
 linarith
lemma JY (a x : Qc d) (R : ℝ) : HasFDerivAt (fun y : Qc d => R^2 - ‖y - a‖^2) (-(2 • innerSL ℝ (x - a))) x := by
 have h := (((hasFDerivAt_id x).sub_const a).norm_sq).const_sub (R^2)
 refine h.congr_fderiv ?_
 ext z
 simp
lemma V6 (a x : Qc d) (i : Fin d) : (-(2 • innerSL ℝ (x - a))) (Qs i (1 : ℝ)) = -2 * (x i - a i) := by simp [KS]
lemma Jh {t : ℝ} (ht : t ≠ 0) (n : ℕ) : HasDerivAt (fun s : ℝ => (s⁻¹)^(n+1)) (-((n:ℝ)+1) * (t⁻¹)^(n+2)) t := by
 have h := (hasDerivAt_inv ht).pow (n+1)
 refine h.congr_deriv ?_
 simp only [Nat.add_sub_cancel]
 push_cast
 rw [<- inv_pow]
 ring
def bar (a : Qc d) (R : ℝ) (x : Qc d) : ℝ := 24 * R^2 * ((R^2 - ‖x - a‖^2)⁻¹)^2
lemma XH (a : Qc d) (R : ℝ) (i : Fin d) {x : Qc d}
  (hx : R^2 - ‖x - a‖^2 ≠ 0) :
  Qr i (bar a R) x = 96 * R^2 * ((x i - a i) * ((R^2 - ‖x - a‖^2)⁻¹)^3) := by
 have h1 := ((Jh hx 1).const_mul (24 * R^2)).comp_hasFDerivAt x (JY a x R)
 have h2 : HasFDerivAt (bar a R) _ x := h1
 rw [Yc h2, smul_apply, V6, smul_eq_mul]
 push_cast
 ring
lemma Xy (a : Qc d) (R : ℝ) (i : Fin d) {x : Qc d}
  (hx : R^2 - ‖x - a‖^2 ≠ 0) :
  Qr i (Qr i (bar a R)) x =
      96 * R^2 * (((R^2 - ‖x - a‖^2)⁻¹)^3 + 6 * (x i - a i)^2 * ((R^2 - ‖x - a‖^2)⁻¹)^4) := by
 have hcont : Continuous (fun y : Qc d => R^2 - ‖y - a‖^2) := by fun_prop
 have hev : Qr i (bar a R) =ᶠ[𝓝 x] fun y => 96 * R^2 * ((y i - a i) * ((R^2 - ‖y - a‖^2)⁻¹)^3) := by
  filter_upwards [hcont.continuousAt.eventually_ne hx] with y hy
  exact XH a R i hy
 rw [YZ hev]
 have h1 := (Jh hx 2).comp_hasFDerivAt x (JY a x R)
 have h2 : HasFDerivAt (fun y : Qc d => y i - a i) (Wh i : Qc d →L[ℝ] ℝ) x := (Wh i : Qc d →L[ℝ] ℝ).hasFDerivAt.sub_const (a i)
 have h3 : HasFDerivAt (fun y : Qc d => 96 * R^2 * ((y i - a i) * ((R^2 - ‖y - a‖^2)⁻¹)^3)) _ x := (h2.mul h1).const_mul (96 * R^2)
 rw [Yc h3, smul_apply, add_apply, smul_apply, smul_apply, smul_apply, V6]
 have hp : (Wh i : Qc d →L[ℝ] ℝ) (Qs i (1 : ℝ)) = 1 := by simp
 simp only [smul_eq_mul, KY, hp]
 push_cast
 ring
lemma JM (hd : d <= 6) (a : Qc d) {R : ℝ} {x : Qc d} (hx : 0 < R^2 - ‖x - a‖^2) : Qp (bar a R) x <= (bar a R x)^2 := by
 have hsum : Qp (bar a R) x = 96 * R^2 * ((d:ℝ) * ((R^2 - ‖x - a‖^2)⁻¹)^3 + 6 * ‖x - a‖^2 * ((R^2 - ‖x - a‖^2)⁻¹)^4) := by
  unfold Qp
  rw [Qz rfl fun i _ => Xy a R i hx.ne', <- QM, Wy, <- Zp, <- QM]
  have hn : ∑ i, (x i - a i)^2 = ‖x - a‖^2 := by
      rw [Km]
      rfl
  rw [hn]
  simp
 rw [hsum]
 exact UK (by exact_mod_cast hd) (by ring) hx (QK _) (inv_mul_cancel₀ hx.ne')
lemma Y5 (hd : d <= 6) {R : ℝ} (hR : 0 < R) {a : Qc d}
  {v : Qc d -> ℝ} (hv : ContDiff ℝ 2 v)
  (h : ∀ x ∈ Qe a R, (v x)^2 <= Qp v x) : v a <= 24 / R^2 := by
 have hcont : Continuous (fun y : Qc d => R^2 - ‖y - a‖^2) := by fun_prop
 have hq : ∀ x ∈ Qe a R, 0 < R^2 - ‖x - a‖^2 := by
  intro x hx
  rw [QA] at hx
  have := QT (x - a)
  nlinarith
 have hsm : ContDiffOn ℝ 2 (bar a R) (Qe a R) := by
  have h1 : ContDiff ℝ 2 (fun y : Qc d => R^2 - ‖y - a‖^2) := Qy.sub ((contDiff_id.sub Qy).norm_sq ℝ)
  exact contDiffOn_const.mul ((h1.contDiffOn.inv fun x hx => (hq x hx).ne').pow 2)
 have key := Jz (U := Qe a R) Wx (v := v) (w := bar a R)
  (g := fun _ => 0) hv.contDiffOn hsm (fun x _ => by unfold bar; positivity)
  (fun x hx => by simpa using h x hx)
  (fun x hx => by simpa using JM hd a (hq x hx)) ?_ a (Wg hR)
 · have h0 : bar a R a = 24 / R^2 := by
      unfold bar
      simp only [sub_self, norm_zero]
      field_simp
      norm_num
      ring
   rwa [h0] at key
 · intro ε hε
   obtain ⟨M, hM⟩ := (isCompact_closedBall a R).exists_bound_of_continuousOn hv.continuous.continuousOn
   refine ⟨Qo a R ∩ {x | 24 * R^2 <= (|M| + 1) * (R^2 - ‖x - a‖^2)^2}, ?_, ?_, ?_⟩
   · rintro x ⟨hx1, hx2⟩
     rw [mem_closedBall_iff_norm] at hx1
     rw [QA]
     refine lt_of_le_of_ne hx1 fun he => ?_
     have hx3 : 24 * R^2 <= (|M| + 1) * (R^2 - ‖x - a‖^2)^2 := hx2
     rw [he] at hx3
     have : 0 < R^2 := by positivity
     simp at hx3
     linarith
   · exact (isCompact_closedBall a R).inter_right (isClosed_le QN (QN.mul (hcont.pow 2)))
   · intro x hx hxK
     have hx1 : x ∈ Qo a R := WO hx
     have hx2 : (|M| + 1) * (R^2 - ‖x - a‖^2)^2 < 24 * R^2 := by
       by_contra hc
       exact hxK ⟨hx1, not_lt.1 hc⟩
     have hx3 : v x <= |M| := (le_abs_self _).trans ((hM x hx1).trans (le_abs_self M))
     have hq0 := hq x hx
     have hx4 : |M| + 1 <= bar a R x := by
       unfold bar
       rw [inv_pow, <- WE, Wm (by positivity)]
       exact hx2.le
     linarith
lemma zK (hd : d <= 6) {Ω : Type*} [MeasurableSpace Ω] {P : QE Ω}
  [Qi P] {L : Ω -> Qc d -> ℝ} (h : Ql P L) {R : ℝ} (hR : 0 < R)
  {O : Set (Qc d)} (hO : IsOpen O) (hb : Ki O)
  (hdisj : ∀ x ∈ O, R <= ‖x‖) :
  P {ω | volume.withDensity (fun x => Qj (L ω x)) O ≠ 0}
    <= Qj (1 - Qf (-(24 / R^2))) := by
 obtain ⟨f, hfs, hfc', hfr⟩ := hO.exists_contDiff_support_eq (n := 2)
 have hfc : ContDiff ℝ 2 f := by exact_mod_cast hfc'
 have hf0 : ∀ x, 0 <= f x := fun x => (hfr ⟨x, rfl⟩).1
 have hf1 : ∀ x, f x <= 1 := fun x => (hfr ⟨x, rfl⟩).2
 have hcs : HasCompactSupport f := by
  unfold HasCompactSupport tsupport
  rw [hfs]
  exact hb.isCompact_closure
 obtain ⟨hm, hae, hlaw⟩ := h
 obtain ⟨X, hX⟩ : ∃ X : Ω -> ℝ, X = fun ω => ∫ x, f x * L ω x := ⟨_, rfl⟩
 have hXm : Measurable X := by
  have h1 : Measurable (fun q : Ω × Qc d => f q.2 * L q.1 q.2) := (hfc.continuous.measurable.comp measurable_snd).mul hm
  rw [hX]
  exact (h1.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
 have hX0 : ∀ᵐ ω ∂P, 0 <= X ω := by
  filter_upwards [hae] with ω hω
  rw [hX]
  exact Wf (hω.2.mono fun x hx => Qk (hf0 x) hx)
 have hn : ∀ n : ℕ, Qf (-(24 / R^2)) <= ∫ ω, Qf (-((n:ℝ) * X ω)) ∂P := by
  intro n
  obtain ⟨v, hv, -, -, hlap, hint⟩ := hlaw (fun x => (n:ℝ) * f x) (Qy.mul hfc)
      (hcs.mul_left (f := fun _ => (n:ℝ)))
      (fun x => Qk (Wd n) (hf0 x))
  have e : (fun ω => Qf (-((n:ℝ) * X ω))) = fun ω => Qf (-(∫ x, ((n:ℝ) * f x) * L ω x)) := by
      funext ω
      rw [hX]
      simp only [QG]
      rw [QC]
  rw [e, hint]
  refine Q6.2 ?_
  have hko := Y5 hd hR (a := 0) hv (fun x hx => ?_)
  · linarith
  · have hfx : f x = 0 := by
       by_contra hne
       have hxO : x ∈ O := hfs ▸ (show x ∈ KI f from hne)
       have h1 := hdisj x hxO
       rw [WA] at hx
       linarith
    rw [hlap, hfx]
    simp
 have hms : MeasurableSet {ω | X ω = 0} := hXm (measurableSet_singleton 0)
 have hlim : Qq (fun n : ℕ => ∫ ω, Qf (-((n:ℝ) * X ω)) ∂P) atTop (𝓝 (∫ ω, Kw {ω | X ω = 0} (1 : Ω -> ℝ) ω ∂P)) := by
  refine Wr (fun _ => 1) ?_ (Q2 1) ?_ ?_
  · intro n
    exact (KA.comp ((hXm.const_mul (n:ℝ)).neg)).aestronglyMeasurable
  · intro n
    filter_upwards [hX0] with ω hω
    rw [Wa, ZG]
    have h1 : 0 <= (n:ℝ) * X ω := Qk (Wd n) hω
    exact QL.2 (by linarith)
  · filter_upwards [hX0] with ω hω
    by_cases h0 : X ω = 0
    · simp [Kw, h0]
    · have hp : 0 < X ω := lt_of_le_of_ne hω (Ne.symm h0)
      rw [QO (by simpa using h0)]
      exact Kk.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hp)
 rw [integral_indicator_one hms] at hlim
 have hreal : Qf (-(24 / R^2)) <= P.real {ω | X ω = 0} := ge_of_tendsto' hlim hn
 have hsub : ∀ᵐ ω ∂P, volume.withDensity (fun x => Qj (L ω x)) O ≠ 0 -> ω ∈ {ω | X ω = 0}ᶜ := by
  filter_upwards [hae] with ω hω h1 h2
  refine h1 ?_
  have h2' : ∫ x, f x * L ω x = 0 := by
      have h3 : X ω = 0 := h2
      rwa [hX] at h3
  have hint : Qv (fun x => f x * L ω x) :=
      hω.1.bdd_mul (c := 1) hfc.continuous.aestronglyMeasurable
       (Eventually.of_forall fun x => by
         rw [Wa, QX (hf0 x)]
         exact hf1 x)
  have h3 := (integral_eq_zero_iff_of_nonneg_ae (hω.2.mono fun x hx => Qk (hf0 x) hx) hint).1 h2'
  rw [WF _ hO.measurableSet]
  refine lintegral_eq_zero_of_ae_eq_zero ((ae_restrict_iff' hO.measurableSet).2 (h3.mono fun x hx hxO => ?_))
  have h4 : f x ≠ 0 := by
      have h5 : x ∈ KI f := hfs ▸ hxO
      exact h5
  have h6 : L ω x = 0 := (mul_eq_zero.1 hx).resolve_left h4
  simp [h6]
 calc P {ω | volume.withDensity (fun x => Qj (L ω x)) O ≠ 0} <= P {ω | X ω = 0}ᶜ := measure_mono_ae hsub
  _ = 1 - P {ω | X ω = 0} := prob_compl_eq_one_sub hms
  _ <= 1 - Qj (Qf (-(24 / R^2))) :=
      tsub_le_tsub_left (ENNReal.ofReal_le_of_le_toReal hreal) 1
  _ = Qj (1 - Qf (-(24 / R^2))) := by
      rw [ENNReal.ofReal_sub _ (QF _).le, KB]
lemma XR (hd : d <= 6) {Ω : Type*} [MeasurableSpace Ω] {P : QE Ω}
  [Qi P] {L : Ω -> Qc d -> ℝ} (h : Ql P L) {R : ℝ}
  (hR : 0 < R) :
  P {ω | volume.withDensity (fun x => Qj (L ω x)) (Qo 0 R)ᶜ ≠ 0}
    <= Qj (1 - Qf (-(24 / R^2))) := by
 have hU : (Qo (0 : Qc d) R)ᶜ = ⋃ k : ℕ, (Qo (0 : Qc d) R)ᶜ ∩ Qe 0 (k:ℝ) := by rw [<- Set.inter_iUnion, Metric.iUnion_ball_nat, Set.inter_univ]
 have hS : {ω | volume.withDensity (fun x => Qj (L ω x)) (Qo 0 R)ᶜ ≠ 0}
      = ⋃ k : ℕ, {ω | volume.withDensity (fun x => Qj (L ω x))
        ((Qo 0 R)ᶜ ∩ Qe 0 (k:ℝ)) ≠ 0} := by
  ext ω
  have h1 := congrArg (volume.withDensity (fun x => Qj (L ω x))) hU
  rw [K6]
  change (volume.withDensity (fun x => Qj (L ω x)) (Qo 0 R)ᶜ ≠ 0) ↔ _
  rw [h1, Ne, measure_iUnion_null_iff, not_forall]
  rfl
 have hmono : Monotone fun k : ℕ => {ω | volume.withDensity (fun x => Qj (L ω x)) ((Qo 0 R)ᶜ ∩ Qe 0 (k:ℝ)) ≠ 0} := by
  intro j k hjk ω hω h0
  exact hω (measure_mono_null (Set.inter_subset_inter_right _ (QV (by exact_mod_cast hjk))) h0)
 rw [hS, hmono.measure_iUnion]
 refine iSup_le fun k => zK hd h hR
  (Metric.isClosed_closedBall.isOpen_compl.inter Wx)
  (KU.subset KX) fun x hx => ?_
 have h1 := hx.1
 rw [Set.mem_compl_iff, mem_closedBall_zero_iff, not_le] at h1
 exact h1.le
lemma Jc (hd : d <= 6) {Ω : Type*} [MeasurableSpace Ω] {P : QE Ω}
  [Qi P] {L : Ω -> Qc d -> ℝ} (h : Ql P L) :
  ∀ᵐ ω ∂P, ∃ n : ℕ, volume.withDensity (fun x => Qj (L ω x)) (Qo 0 ((n:ℝ) + 1))ᶜ = 0 := by
 have hlim : Qq (fun n : ℕ => Qj (1 - Qf (-(24 / ((n:ℝ) + 1)^2)))) atTop (𝓝 0) := by
  have h1 : Qq (fun n : ℕ => ((n:ℝ) + 1)^2) atTop atTop :=
      (tendsto_pow_atTop two_ne_zero).comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have h2 := ((h1.const_div_atTop 24).neg.rexp).const_sub 1
  have h3 := WR h2
  simpa using h3
 have hz : P {ω | ∀ n : ℕ, volume.withDensity (fun x => Qj (L ω x)) (Qo 0 ((n:ℝ) + 1))ᶜ ≠ 0} = 0 := by
  refine le_antisymm (ge_of_tendsto' hlim fun n => ?_) bot_le
  refine (measure_mono ?_).trans (XR hd h (R := (n:ℝ) + 1) (by positivity))
  intro ω hω
  exact hω n
 filter_upwards [measure_eq_zero_iff_ae_notMem.1 hz] with ω hω
 by_contra hc
 exact hω fun n hn => hc ⟨n, hn⟩
end H2
namespace H3
open H2 (Jz)
lemma Z9 (hd : d = 2 ∨ d = 3) :
  Qa d * (Qa d + 2 - (d : ℝ)) = 4 * (4 - (d : ℝ)) /\ 2 < Qa d /\ Qa d < 3 := by
 rcases hd with rfl | rfl
 · have h : Qa 2 = 2 * QS 2 := by simp [Qa]
   have h2 : QS 2 * QS 2 = 2 := Z6 (by norm_num)
   have h0 := Real.sqrt_nonneg (2 : ℝ)
   rw [h]
   push_cast
   refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
 · have h : Qa 3 = (1 + QS 17) / 2 := by simp [Qa]
   have h2 : QS 17 * QS 17 = 17 := Z6 (by norm_num)
   have h0 := Real.sqrt_nonneg (17 : ℝ)
   rw [h]
   push_cast
   refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
lemma Jr (a : Qc d) (t : ℝ) {y : Qc d} (hy : y ≠ a) :
  HasFDerivAt (fun z : Qc d => ‖z - a‖ ^ t) ((t * ‖y - a‖ ^ (t - 2)) • innerSL ℝ (y - a)) y := by
 have hpos : 0 < ‖y - a‖ := Wt.mpr (sub_ne_zero.mpr hy)
 have h1 : HasFDerivAt (fun z : Qc d => ‖z - a‖ ^ 2) ((2 : ℝ) • innerSL ℝ (y - a)) y := by
  refine (((hasFDerivAt_id y).sub_const a).norm_sq).congr_fderiv ?_
  ext v
  simp [two_smul]
 have h2 := h1.rpow_const (p := t / 2) (Or.inl (by positivity))
 have e1 : (fun z : Qc d => (‖z - a‖ ^ 2) ^ (t / 2)) = fun z => ‖z - a‖ ^ t := by
  funext z
  rw [<- Q5, <- Q3 (QT _)]
  congr 1
  push_cast
  ring
 have e2 : (‖y - a‖ ^ 2) ^ (t / 2 - 1) = ‖y - a‖ ^ (t - 2) := by
  rw [<- Q5, <- Q3 (QT _)]
  congr 1
  push_cast
  ring
 rw [e1, e2] at h2
 refine h2.congr_fderiv ?_
 rw [smul_smul]
 congr 1
 ring
lemma YG (u : Qc d) (i : Fin d) : innerSL ℝ u (Qs i 1) = u i := by
 rw [innerSL_apply_apply, KS]
 simp
lemma JE (a : Qc d) (t : ℝ) {y : Qc d} (hy : y ≠ a) (i : Fin d) :
  Qr i (fun z : Qc d => ‖z - a‖ ^ t) y = t * ‖y - a‖ ^ (t - 2) * (y i - a i) := by
 have e : Qr i (fun z : Qc d => ‖z - a‖ ^ t) y = t * ‖y - a‖ ^ (t - 2) * innerSL ℝ (y - a) (Qs i 1) := by
  unfold Qr
  rw [(Jr a t hy).fderiv]
  rfl
 rw [e, YG]
 rfl
lemma Xg (a : Qc d) (t : ℝ) {x : Qc d} (hx : x ≠ a) (i : Fin d) :
  Qr i (Qr i (fun z : Qc d => ‖z - a‖ ^ t)) x = t * ‖x - a‖ ^ (t - 2) + t * (t - 2) * ‖x - a‖ ^ (t - 4) * (x i - a i) ^ 2 := by
 have hev : Qr i (fun z : Qc d => ‖z - a‖ ^ t) =ᶠ[𝓝 x] fun y => t * ‖y - a‖ ^ (t - 2) * (y i - a i) := by filter_upwards [isOpen_ne.mem_nhds hx] with y hy using JE a t hy i
 have hc : HasFDerivAt (fun y : Qc d => y i - a i) (Wh i : Qc d →L[ℝ] ℝ) x := (Wh i : Qc d →L[ℝ] ℝ).hasFDerivAt.sub_const (a i)
 have hm : HasFDerivAt (fun y : Qc d => t * ‖y - a‖ ^ (t - 2) * (y i - a i))
      ((t * ‖x - a‖ ^ (t - 2)) • (Wh i : Qc d →L[ℝ] ℝ)
        + (x i - a i) • (t • (((t - 2) * ‖x - a‖ ^ (t - 2 - 2)) • innerSL ℝ (x - a)))) x :=
  ((Jr a (t - 2) hx).const_mul t).mul hc
 have e : Qr i (Qr i (fun z : Qc d => ‖z - a‖ ^ t)) x
      = (t * ‖x - a‖ ^ (t - 2)) * (Wh i : Qc d →L[ℝ] ℝ) (Qs i 1)
        + (x i - a i) * (t * (((t - 2) * ‖x - a‖ ^ (t - 2 - 2)) *
          innerSL ℝ (x - a) (Qs i 1))) := by
  change fderiv ℝ (Qr i (fun z : Qc d => ‖z - a‖ ^ t)) x (Qs i 1) = _
  rw [(hm.congr_of_eventuallyEq hev).fderiv]
  rfl
 have hp : (Wh i : Qc d →L[ℝ] ℝ) (Qs i 1) = 1 := by simp
 have hs : (x - a) i = x i - a i := rfl
 rw [e, YG, hp, hs, show t - 2 - 2 = t - 4 by ring]
 ring
lemma YD (a : Qc d) (t : ℝ) {x : Qc d} (hx : x ≠ a) :
  Qp (fun z : Qc d => ‖z - a‖ ^ t) x = t * (t + (d : ℝ) - 2) * ‖x - a‖ ^ (t - 2) := by
 have hpos : 0 < ‖x - a‖ := Wt.mpr (sub_ne_zero.mpr hx)
 have hs : ∑ i, (x i - a i) ^ 2 = ‖x - a‖ ^ 2 := by
  rw [Km]
  rfl
 have hN : ‖x - a‖ ^ (t - 4) * ‖x - a‖ ^ 2 = ‖x - a‖ ^ (t - 2) := by
  rw [<- Q5, <- Qm hpos]
  congr 1
  push_cast
  ring
 unfold Qp
 rw [Qz rfl fun i _ => Xg a t hx i, Wy,
  Zh, KM, Fintype.card_fin, nsmul_eq_mul, <- QM, hs,
  QG (t * (t - 2)), hN]
 ring
lemma Yb (a : Qc d) (q : ℝ) {x : Qc d} (hx : x ≠ a) :
  Qp (fun y : Qc d => ‖y - a‖ ^ (-q)) x = q * (q + 2 - (d : ℝ)) * ‖x - a‖ ^ (-q - 2) := by
 rw [YD a (-q) hx]
 ring
lemma Z8 (a : Qc d) (t : ℝ) {y : Qc d} (hy : y ≠ a) : ContDiffAt ℝ 2 (fun z : Qc d => ‖z - a‖ ^ t) y := by
 have h0 : y - a ≠ 0 := sub_ne_zero.mpr hy
 have h1 : ContDiffAt ℝ 2 (fun z : Qc d => z - a) y := (contDiff_id.sub Qy).contDiffAt
 exact (h1.norm ℝ h0).rpow_const_of_ne (norm_ne_zero_iff.mpr h0)
lemma Jf {f g : Qc d -> ℝ} {x : Qc d} (A B : ℝ)
  (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin d) :
  Qr i (fun y => A * f y + B * g y) x = A * Qr i f x + B * Qr i g x := by
 have h : HasFDerivAt (fun y => A * f y + B * g y) (A • fderiv ℝ f x + B • fderiv ℝ g x) x := (hf.hasFDerivAt.const_mul A).add (hg.hasFDerivAt.const_mul B)
 unfold Qr
 rw [h.fderiv]
 rfl
lemma Yl {f : Qc d -> ℝ} {x : Qc d} (hf : ContDiffAt ℝ 2 f x) (i : Fin d) : DifferentiableAt ℝ (Qr i f) x := by
 have h1 : ContDiffAt ℝ 1 (fderiv ℝ f) x := hf.fderiv_right (by norm_num)
 exact (h1.differentiableAt (by norm_num)).clm_apply (differentiableAt_const (Qs i (1 : ℝ)))
lemma Yd {f g : Qc d -> ℝ} {x : Qc d}
  (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (A B : ℝ) :
  Qp (fun y => A * f y + B * g y) x = A * Qp f x + B * Qp g x := by
 unfold Qp
 rw [QM, QM, <- Wy]
 refine Qz rfl fun i _ => ?_
 have hev : Qr i (fun y => A * f y + B * g y) =ᶠ[𝓝 x] fun y => A * Qr i f y + B * Qr i g y := by
  filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with y h1 h2
  exact Jf A B (h1.differentiableAt (by norm_num)) (h2.differentiableAt (by norm_num)) i
 have e : Qr i (Qr i (fun y => A * f y + B * g y)) x = Qr i (fun y => A * Qr i f y + B * Qr i g y) x := by
  change fderiv ℝ (Qr i (fun y => A * f y + B * g y)) x _ = fderiv ℝ _ x _
  rw [hev.fderiv_eq]
 rw [e, Jf A B (Yl hf i) (Yl hg i) i]
lemma Yj {f : Qc d -> ℝ} {x : Qc d}
  (hf : ContDiffAt ℝ 2 f x) (A : ℝ) :
  Qp (fun y => A * f y) x = A * Qp f x := by
 have h := Yd hf hf A 0
 simpa only [zero_mul, add_zero] using h
lemma Yi (a : Qc d) {ρ : ℝ} {v w g : Qc d -> ℝ}
  (hv : ∀ x, ρ <= ‖x - a‖ -> ContDiffAt ℝ 2 v x)
  (hw : ∀ x, ρ <= ‖x - a‖ -> ContDiffAt ℝ 2 w x)
  (hw0 : ∀ x, ρ < ‖x - a‖ -> 0 <= w x)
  (hLv : ∀ x, ρ < ‖x - a‖ -> (v x) ^ 2 - g x <= Qp v x)
  (hLw : ∀ x, ρ < ‖x - a‖ -> Qp w x <= (w x) ^ 2 - g x)
  (hs : ∀ x, ‖x - a‖ = ρ -> v x <= w x)
  (hinf : ∀ ε : ℝ, 0 < ε -> ∀ᶠ x in Qn (Qc d), v x <= w x + ε) :
  ∀ x, ρ <= ‖x - a‖ -> v x <= w x := by
 have hcont : Continuous fun x : Qc d => ‖x - a‖ := by fun_prop
 have hU : IsOpen {x : Qc d | ρ < ‖x - a‖} := isOpen_lt QN hcont
 have hF : IsClosed {x : Qc d | ρ <= ‖x - a‖} := isClosed_le QN hcont
 have hbd : ∀ ε : ℝ, 0 < ε -> ∃ K : Set (Qc d), K ⊆ {x : Qc d | ρ < ‖x - a‖} /\ IsCompact K /\ ∀ x ∈ {x : Qc d | ρ < ‖x - a‖}, x ∉ K -> v x <= w x + ε := by
  intro ε hε
  refine ⟨{x ∈ {x : Qc d | ρ <= ‖x - a‖} | w x + ε <= v x}, ?_, ?_, ?_⟩
  · rintro x ⟨hx, hx2⟩
    rcases (show ρ <= ‖x - a‖ from hx).lt_or_eq with h | h
    · exact h
    · exfalso
      have h3 := hs x h.symm
      linarith
  · refine Kf (hF.isClosed_le ?_ ?_) ?_
    · exact fun x hx => ((hw x hx).continuousAt.add continuousAt_const).continuousWithinAt
    · exact fun x hx => (hv x hx).continuousAt.continuousWithinAt
    · rw [W5]
      filter_upwards [hinf (ε / 2) (by linarith)] with x hx hx2
      have h3 := hx2.2
      linarith
  · intro x hx hxK
    by_contra hlt
    exact hxK ⟨(show ρ < ‖x - a‖ from hx).le, (not_le.mp hlt).le⟩
 have key := Jz (v := v) (w := w) (g := g) hU
  (fun x hx => (hv x (le_of_lt hx)).contDiffWithinAt)
  (fun x hx => (hw x (le_of_lt hx)).contDiffWithinAt) hw0 hLv hLw hbd
 intro x hx
 rcases hx.lt_or_eq with h | h
 · exact key x h
 · exact hs x h.symm
lemma Ye (a : Qc d) : Qq (fun x : Qc d => ‖x - a‖) (Qn (Qc d)) atTop := by
 have h : Qq (fun x : Qc d => ‖x‖ + -‖a‖) (Qn (Qc d)) atTop := tendsto_atTop_add_const_right _ _ tendsto_norm_cobounded_atTop
 refine tendsto_atTop_mono (fun x => ?_) h
 have := norm_sub_norm_le x a
 linarith
lemma Yr (A N : ℝ) (hN : 0 <= N) : A / N ^ 2 = A * N ^ (-2 : ℝ) := by rw [QJ hN, Wb, WE]
lemma Ya {a x : Qc d} {ρ : ℝ} (hρ : 0 < ρ) (hx : ρ <= ‖x - a‖) : x ≠ a := by
 rintro rfl
 rw [sub_self, norm_zero] at hx
 linarith
lemma Jq (hd : d = 2 ∨ d = 3) (a : Qc d) {r M : ℝ} (hr : 0 < r)
  (hM : 0 <= M) {v : Qc d -> ℝ} (hv : ContDiff ℝ 2 v)
  (hinf : Qq v (Qn (Qc d)) (𝓝 0))
  (hL : ∀ x, r < ‖x - a‖ -> Qp v x = (v x) ^ 2)
  (hb : ∀ x, ‖x - a‖ = 2 * r -> v x <= M / r ^ 2) :
  ∀ x, 2 * r <= ‖x - a‖ ->
    v x <= 2 * (4 - (d : ℝ)) / ‖x - a‖ ^ 2
      + (M * 2 ^ Qa d) * r ^ (Qa d - 2)
        * ‖x - a‖ ^ (-Qa d) := by
 obtain ⟨hp, -, -⟩ := Z9 hd
 have hlam : 0 <= 2 * (4 - (d : ℝ)) := by rcases hd with rfl | rfl <;> norm_num
 generalize Qa d = p at hp ⊢
 obtain ⟨lam, hlamdef⟩ : ∃ lam : ℝ, lam = 2 * (4 - (d : ℝ)) := ⟨_, rfl⟩
 obtain ⟨D, hDdef⟩ : ∃ D : ℝ, D = (M * 2 ^ p) * r ^ (p - 2) := ⟨_, rfl⟩
 have hD : 0 <= D := by rw [hDdef]; positivity
 rw [<- hlamdef] at hlam ⊢
 rw [<- hDdef]
 have h2r : 0 < 2 * r := by linarith
 have hw0 : ∀ x : Qc d, 0 <= lam * ‖x - a‖ ^ (-2 : ℝ) + D * ‖x - a‖ ^ (-p) := by
  intro x
  positivity
 have main := Yi a (ρ := 2 * r) (v := v)
  (w := fun x => lam * ‖x - a‖ ^ (-2 : ℝ) + D * ‖x - a‖ ^ (-p)) (g := fun _ => 0)
  (fun x _ => hv.contDiffAt) ?_ (fun x _ => hw0 x) ?_ ?_ ?_ ?_
 · intro x hx
   rw [Yr _ _ (QT _)]
   exact main x hx
 · intro x hx
   have hne := Ya h2r hx
   exact (Qu.mul (Z8 a (-2) hne)).add (Qu.mul (Z8 a (-p) hne))
 · intro x hx
   rw [hL x (by linarith)]
   linarith
 · intro x hx
   have hne := Ya h2r hx.le
   have hpos : 0 < ‖x - a‖ := by linarith
   have e1 : ‖x - a‖ ^ ((-2 : ℝ) - 2) = ‖x - a‖ ^ (-2 : ℝ) * ‖x - a‖ ^ (-2 : ℝ) := by
      rw [<- Qm hpos]
      norm_num
   have e2 : ‖x - a‖ ^ (-p - 2) = ‖x - a‖ ^ (-p) * ‖x - a‖ ^ (-2 : ℝ) := by
      rw [<- Qm hpos]
      congr 1
   have e3 : -p * (-p + (d : ℝ) - 2) = 2 * lam := by
      rw [hlamdef]
      linear_combination hp
   have e4 : -2 * (-2 + (d : ℝ) - 2) = lam := by
      rw [hlamdef]
      ring
   rw [Yd (Z8 a (-2) hne) (Z8 a (-p) hne) lam D, YD a (-2) hne, YD a (-p) hne, e1, e2, e3, e4]
   have := QK (D * ‖x - a‖ ^ (-p))
   nlinarith
 · intro x hx
   have a1 : (2 : ℝ) ^ p * 2 ^ (-p) = 1 := by
      rw [<- Qm (by norm_num)]
      simp
   have a2 : r ^ (p - 2) * r ^ (-p) = (r ^ 2)⁻¹ := by
      rw [<- Qm hr, show p - 2 + -p = -(2 : ℝ) by ring, QJ hr.le, Wb]
   have a3 : D * ‖x - a‖ ^ (-p) = M / r ^ 2 := by
      rw [hx, hDdef, Wc (by norm_num) hr.le]
      calc M * 2 ^ p * r ^ (p - 2) * (2 ^ (-p) * r ^ (-p)) = M * (2 ^ p * 2 ^ (-p)) * (r ^ (p - 2) * r ^ (-p)) := by ring
       _ = M / r ^ 2 := by rw [a1, a2, mul_one, WE]
   have a4 : 0 <= lam * ‖x - a‖ ^ (-2 : ℝ) := by positivity
   have a5 := hb x hx
   change v x <= lam * ‖x - a‖ ^ (-2 : ℝ) + D * ‖x - a‖ ^ (-p)
   linarith
 · intro ε hε
   filter_upwards [hinf.eventually_lt_const hε] with x hx
   have := hw0 x
   linarith
lemma JZ (a : Qc d) {e : ℝ} (he : 0 < e) {v g : Qc d -> ℝ}
  (hv : ContDiff ℝ 2 v) (hv0 : ∀ x, 0 <= v x) (hg : ∀ x, 0 <= g x)
  (hL : ∀ x, (v x) ^ 2 - g x = Qp v x)
  (hb : ∀ x, ‖x - a‖ = e -> 2 * (4 - (d : ℝ)) / e ^ 2 <= v x) :
  ∀ x, e <= ‖x - a‖ -> 2 * (4 - (d : ℝ)) / ‖x - a‖ ^ 2 <= v x := by
 obtain ⟨lam, hlamdef⟩ : ∃ lam : ℝ, lam = 2 * (4 - (d : ℝ)) := ⟨_, rfl⟩
 rw [<- hlamdef] at hb ⊢
 have main := Yi a (ρ := e)
  (v := fun x => lam * ‖x - a‖ ^ (-2 : ℝ)) (w := v) (g := g)
  ?_ (fun x _ => hv.contDiffAt) (fun x _ => hv0 x) ?_ (fun x _ => (hL x).ge) ?_ ?_
 · intro x hx
   rw [Yr _ _ (QT _)]
   exact main x hx
 · intro x hx
   exact Qu.mul (Z8 a (-2) (Ya he hx))
 · intro x hx
   have hne := Ya he hx.le
   have hpos : 0 < ‖x - a‖ := by linarith
   have e1 : ‖x - a‖ ^ ((-2 : ℝ) - 2) = ‖x - a‖ ^ (-2 : ℝ) * ‖x - a‖ ^ (-2 : ℝ) := by
      rw [<- Qm hpos]
      norm_num
   have e4 : -2 * (-2 + (d : ℝ) - 2) = lam := by
      rw [hlamdef]
      ring
   rw [Yj (Z8 a (-2) hne) lam, YD a (-2) hne, e1, e4]
   have := hg x
   nlinarith
 · intro x hx
   rw [<- Yr _ _ (QT _), hx]
   exact hb x hx
 · intro ε hε
   have ht : Qq (fun x : Qc d => lam * ‖x - a‖ ^ (-2 : ℝ)) (Qn (Qc d)) (𝓝 0) := by
      have h := ((WG (y := 2) (by norm_num)).comp (Ye a)).const_mul lam
      simpa using h
   filter_upwards [ht.eventually_lt_const hε] with x hx
   have := hv0 x
   linarith
end H3
namespace Cap
def Yf (f : Qc d -> ℝ) : Prop := ContDiff ℝ 2 f /\ HasCompactSupport f /\ ∀ x, 0 <= f x
def Sol (f v : Qc d -> ℝ) : Prop :=
 ContDiff ℝ 2 v /\ (∀ x, 0 <= v x) /\ Qq v (Qn (Qc d)) (𝓝 0) /\ ∀ x, Qp v x = (v x)^2 - 2 * f x
def cap (O : Set (Qc d)) (y : Qc d) : ℝ := sSup {t : ℝ | ∃ f v : Qc d -> ℝ, Yf f /\ (∀ x, x ∉ O -> f x = 0) /\ Sol f v /\ t = v y}
end Cap
namespace H4
open Cap
def occ {Ω : Type*} (L : Ω -> Qc d -> ℝ) (ω : Ω) : QE (Qc d) := volume.withDensity (fun x => Qj (L ω x))
lemma YJ {f g v w : Qc d -> ℝ} (hv : Sol f v) (hw : Sol g w) (hfg : ∀ x, f x <= g x) : ∀ x, v x <= w x := by
 intro x
 refine H2.Jz (g := fun x => 2 * f x) isOpen_univ hv.1.contDiffOn hw.1.contDiffOn
  (fun x _ => hw.2.1 x) (fun x _ => (hv.2.2.2 x).ge) (fun x _ => ?_) (fun ε hε => ?_)
  x (Set.mem_univ x)
 · rw [hw.2.2.2 x]
   linarith [hfg x]
 · have h1 : {x | v x < ε} ∈ Qn (Qc d) := hv.2.2.1.eventually (gt_mem_nhds hε)
   have h2 : Ki {x | v x < ε}ᶜ := by
      rw [W5, compl_compl]
      exact h1
   refine ⟨closure {x | v x < ε}ᶜ, Set.subset_univ _, h2.isCompact_closure, fun y _ hy => ?_⟩
   have h3 : v y < ε := by
      by_contra hc
      exact hy (subset_closure hc)
   linarith [hw.2.1 y]
lemma JD {f v w : Qc d -> ℝ} (hv : Sol f v) (hw : Sol f w) : v = w :=
 funext fun x => le_antisymm (YJ hv hw (fun _ => le_rfl) x) (YJ hw hv (fun _ => le_rfl) x)
lemma Ym (h : Ql P L) (f : Qc d -> ℝ) (hf : Yf f) :
  ∃ v, Sol f v := by
 obtain ⟨v, h1, h2, h3, h4, -⟩ := h.2.2 f hf.1 hf.2.1 hf.2.2
 exact ⟨v, h1, h2, h3, h4⟩
lemma laplace_exp (h : Ql P L) {f v : Qc d -> ℝ} (hf : Yf f)
  (hv : Sol f v) :
  ∫ ω, Qf (-(∫ x, f x * L ω x)) ∂P = Qf (-v 0) := by
 obtain ⟨w, h1, h2, h3, h4, h5⟩ := h.2.2 f hf.1 hf.2.1 hf.2.2
 rw [h5, JD hv ⟨h1, h2, h3, h4⟩]
lemma JQ (hd : d <= 6) {O : Set (Qc d)} {y : Qc d} {R : ℝ} (hR : 0 < R)
  (hdisj : Disjoint (Qe y R) O) {f v : Qc d -> ℝ}
  (hf : ∀ x, x ∉ O -> f x = 0) (hv : Sol f v) : v y <= 24 / R ^ 2 := by
 refine H2.Y5 hd hR hv.1 fun x hx => ?_
 rw [hv.2.2.2 x, hf x (Set.disjoint_left.1 hdisj hx)]
 simp
lemma Uk (hd : d <= 6) {O : Set (Qc d)} {y : Qc d} {R : ℝ} (hR : 0 < R)
  (hdisj : Disjoint (Qe y R) O) :
  BddAbove {t : ℝ | ∃ f v : Qc d -> ℝ, Yf f /\ (∀ x, x ∉ O -> f x = 0) /\ Sol f v /\ t = v y} := by
 refine ⟨24 / R ^ 2, ?_⟩
 rintro t ⟨f, v, -, hf, hv, rfl⟩
 exact JQ hd hR hdisj hf hv
lemma Ui : Yf (fun _ : Qc d => (0 : ℝ)) := ⟨Qy, HasCompactSupport.zero, fun _ => le_rfl⟩
lemma XZ : Sol (fun _ : Qc d => (0 : ℝ)) (fun _ => 0) := by
 refine ⟨Qy, fun _ => le_rfl, tendsto_const_nhds, fun x => ?_⟩
 have h1 : ∀ i : Fin d, Qr i (fun _ : Qc d => (0 : ℝ)) = fun _ => 0 := by
  intro i
  funext y
  simp [Qr]
 simp [Qp, h1]
lemma Ul (O : Set (Qc d)) (y : Qc d) :
  {t : ℝ | ∃ f v : Qc d -> ℝ, Yf f /\ (∀ x, x ∉ O -> f x = 0) /\ Sol f v /\ t = v y}.Nonempty :=
 ⟨0, _, _, Ui, fun _ _ => rfl, XZ, rfl⟩
lemma zO (hd : d <= 6) {O : Set (Qc d)} {y : Qc d} {R : ℝ} (hR : 0 < R)
  (hdisj : Disjoint (Qe y R) O) {f v : Qc d -> ℝ} (hf : Yf f)
  (hfO : ∀ x, x ∉ O -> f x = 0) (hv : Sol f v) : v y <= cap O y :=
 le_csSup (Uk hd hR hdisj) ⟨f, v, hf, hfO, hv, rfl⟩
lemma XL (h : Ql P L) {O : Set (Qc d)} (hO : MeasurableSet O) :
  Measurable (fun ω => occ L ω O) := by
 have h1 : (fun ω => occ L ω O) = fun ω => ∫⁻ x in O, Qj (L ω x) := by
  funext ω
  exact WF _ hO
 rw [h1]
 exact (h.1.ennreal_ofReal).lintegral_prod_right' (ν := volume.restrict O)
lemma measurableSet_avoid (h : Ql P L) {O : Set (Qc d)} (hO : MeasurableSet O) :
  MeasurableSet {ω | occ L ω O = 0} :=
 XL h hO (measurableSet_singleton 0)
lemma YN (h : Ql P L) {f : Qc d -> ℝ} (hf : Yf f) :
  Measurable (fun ω => ∫ x, f x * L ω x) := by
 have h1 : Measurable (fun q : Ω × Qc d => f q.2 * L q.1 q.2) := (hf.1.continuous.measurable.comp measurable_snd).mul h.1
 exact (h1.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
lemma qL [Qi P] (h : Ql P L)
  {O : Set (Qc d)} (hO : MeasurableSet O) {f v : Qc d -> ℝ} (hf : Yf f)
  (hfO : ∀ x, x ∉ O -> f x = 0) (hv : Sol f v) :
  P.real {ω | occ L ω O = 0} <= Qf (-v 0) := by
 have hS := measurableSet_avoid h hO
 rw [<- laplace_exp h hf hv, <- integral_indicator_one hS]
 have hX0 : ∀ᵐ ω ∂P, 0 <= ∫ x, f x * L ω x := by
  filter_upwards [h.2.1] with ω hω
  exact Wf (hω.2.mono fun x hx => Qk (hf.2.2 x) hx)
 refine integral_mono_ae ((Q2 (1 : ℝ)).indicator hS) ?_ ?_
 · refine Integrable.of_bound (KA.comp (YN h hf).neg).aestronglyMeasurable 1 ?_
   filter_upwards [hX0] with ω hω
   rw [Wa, ZG]
   exact QL.2 (by linarith)
 · filter_upwards [h.2.1] with ω hω
   by_cases h0 : occ L ω O = 0
   · have h1 : ∫⁻ x in O, Qj (L ω x) = 0 := by
       rw [<- WF _ hO]
       exact h0
     have hLm : Measurable (fun x => Qj (L ω x)) := (h.1.comp We).ennreal_ofReal
     have h2 := (ae_restrict_iff' hO).1 ((lintegral_eq_zero_iff hLm).1 h1)
     have h3 : ∫ x, f x * L ω x = 0 := by
       refine integral_eq_zero_of_ae ?_
       filter_upwards [h2, hω.2] with x hx hx0
       by_cases hxO : x ∈ O
       · have h4 : L ω x <= 0 := Kn.1 (hx hxO)
         simp [le_antisymm h4 hx0]
       · simp [hfO x hxO]
     rw [Wi (show ω ∈ {ω | occ L ω O = 0} from h0), h3]
     simp
   · rw [QO (show ω ∉ {ω | occ L ω O = 0} from h0)]
     exact (QF _).le
lemma q7 (hd : d <= 6) {Ω : Type*} [MeasurableSpace Ω] {P : QE Ω}
  [Qi P] {L : Ω -> Qc d -> ℝ} (h : Ql P L) {R : ℝ} (hR : 0 < R)
  {O : Set (Qc d)} (hO : IsOpen O) (hb : Ki O)
  (hdisj : Disjoint (Qe 0 R) O) :
  Qf (-(cap O 0)) <= P.real {ω | occ L ω O = 0} := by
 obtain ⟨f, hfs, hfc', hfr⟩ := hO.exists_contDiff_support_eq (n := 2)
 have hfc : ContDiff ℝ 2 f := by exact_mod_cast hfc'
 have hf0 : ∀ x, 0 <= f x := fun x => (hfr ⟨x, rfl⟩).1
 have hf1 : ∀ x, f x <= 1 := fun x => (hfr ⟨x, rfl⟩).2
 have hcs : HasCompactSupport f := by
  unfold HasCompactSupport tsupport
  rw [hfs]
  exact hb.isCompact_closure
 have hfO : ∀ x, x ∉ O -> f x = 0 := by
  intro x hx
  by_contra hne
  exact hx (hfs ▸ (show x ∈ KI f from hne))
 obtain ⟨X, hX⟩ : ∃ X : Ω -> ℝ, X = fun ω => ∫ x, f x * L ω x := ⟨_, rfl⟩
 have hXm : Measurable X := by
  rw [hX]
  exact YN h ⟨hfc, hcs, hf0⟩
 have hX0 : ∀ᵐ ω ∂P, 0 <= X ω := by
  filter_upwards [h.2.1] with ω hω
  rw [hX]
  exact Wf (hω.2.mono fun x hx => Qk (hf0 x) hx)
 have hn : ∀ n : ℕ, Qf (-(cap O 0)) <= ∫ ω, Qf (-((n:ℝ) * X ω)) ∂P := by
  intro n
  have hT : Yf (fun x => (n:ℝ) * f x) := ⟨Qy.mul hfc, hcs.mul_left (f := fun _ => (n:ℝ)), fun x => Qk (Wd n) (hf0 x)⟩
  obtain ⟨v, hv⟩ := Ym h _ hT
  have e : (fun ω => Qf (-((n:ℝ) * X ω))) = fun ω => Qf (-(∫ x, ((n:ℝ) * f x) * L ω x)) := by
      funext ω
      rw [hX]
      simp only [QG]
      rw [QC]
  rw [e, laplace_exp h hT hv]
  have h1 := zO hd hR hdisj hT (fun x hx => by rw [hfO x hx, mul_zero]) hv
  exact Q6.2 (by linarith)
 have hms : MeasurableSet {ω | X ω = 0} := hXm (measurableSet_singleton 0)
 have hlim : Qq (fun n : ℕ => ∫ ω, Qf (-((n:ℝ) * X ω)) ∂P) atTop (𝓝 (∫ ω, Kw {ω | X ω = 0} (1 : Ω -> ℝ) ω ∂P)) := by
  refine Wr (fun _ => 1) ?_ (Q2 1) ?_ ?_
  · intro n
    exact (KA.comp ((hXm.const_mul (n:ℝ)).neg)).aestronglyMeasurable
  · intro n
    filter_upwards [hX0] with ω hω
    rw [Wa, ZG]
    have h1 : 0 <= (n:ℝ) * X ω := Qk (Wd n) hω
    exact QL.2 (by linarith)
  · filter_upwards [hX0] with ω hω
    by_cases h0 : X ω = 0
    · simp [Kw, h0]
    · have hp : 0 < X ω := lt_of_le_of_ne hω (Ne.symm h0)
      rw [QO (by simpa using h0)]
      exact Kk.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hp)
 rw [integral_indicator_one hms] at hlim
 refine (ge_of_tendsto' hlim hn).trans ?_
 refine ZI (measure_ne_top _ _) (measure_mono_ae ?_)
 filter_upwards [h.2.1] with ω hω h2
 have h2' : ∫ x, f x * L ω x = 0 := by
  have h3 : X ω = 0 := h2
  rwa [hX] at h3
 have hint : Qv (fun x => f x * L ω x) :=
  hω.1.bdd_mul (c := 1) hfc.continuous.aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Wa, QX (hf0 x)]
        exact hf1 x)
 have h3 := (integral_eq_zero_iff_of_nonneg_ae (hω.2.mono fun x hx => Qk (hf0 x) hx) hint).1 h2'
 change volume.withDensity (fun x => Qj (L ω x)) O = 0
 rw [WF _ hO.measurableSet]
 refine lintegral_eq_zero_of_ae_eq_zero ((ae_restrict_iff' hO.measurableSet).2 (h3.mono fun x hx hxO => ?_))
 have h4 : f x ≠ 0 := by
  have h5 : x ∈ KI f := hfs ▸ hxO
  exact h5
 have h6 : L ω x = 0 := (mul_eq_zero.1 hx).resolve_left h4
 simp [h6]
lemma XE (hd : d <= 6) {Ω : Type*} [MeasurableSpace Ω] {P : QE Ω}
  [Qi P] {L : Ω -> Qc d -> ℝ} (h : Ql P L) {R : ℝ} (hR : 0 < R)
  {O : Set (Qc d)} (hO : IsOpen O) (hb : Ki O)
  (hdisj : Disjoint (Qe 0 R) O) :
  P {ω | occ L ω O = 0} = Qj (Qf (-(cap O 0))) := by
 have h1 := q7 hd h hR hO hb hdisj
 have hp : 0 < P.real {ω | occ L ω O = 0} := (QF _).trans_le h1
 have h2 : cap O 0 <= -KP (P.real {ω | occ L ω O = 0}) := by
  refine csSup_le (Ul O 0) ?_
  rintro t ⟨f, v, hf, hfO, hv, rfl⟩
  have h3 := (ZD hp).2 (qL h hO.measurableSet hf hfO hv)
  linarith
 have h3 : P.real {ω | occ L ω O = 0} <= Qf (-(cap O 0)) := (ZD hp).1 (by linarith)
 rw [<- le_antisymm h3 h1, ofReal_measureReal]
lemma YI {Ω : Type*} (L : Ω -> Qc d -> ℝ) (ω : Ω) (x : Qc d) : x ∉ (occ L ω).support ↔ ∃ n : ℕ, occ L ω (Qe x (1 / ((n:ℝ) + 1))) = 0 := by
 rw [Metric.nhds_basis_ball_inv_nat_succ.notMem_measureSupport]
 simp
lemma JP {Ω : Type*} (L : Ω -> Qc d -> ℝ) (x : Qc d) :
  {ω | x ∉ (occ L ω).support} = ⋃ n : ℕ, {ω | occ L ω (Qe x (1 / ((n:ℝ) + 1))) = 0} := by
 ext ω
 rw [K6]
 exact YI L ω x
lemma Jg {x : Qc d} {r R : ℝ} (hr : R + r <= ‖x‖) : Disjoint (Qe (0 : Qc d) R) (Qe x r) := Zq (by rwa [dist_zero_left])
lemma UJ (hd : d <= 6) {Ω : Type*} [MeasurableSpace Ω] {P : QE Ω}
  [Qi P] {L : Ω -> Qc d -> ℝ} (h : Ql P L) {x : Qc d}
  (hx : x ≠ 0) {ℓ : ℝ}
  (hℓ : Qq (fun n : ℕ => cap (Qe x (1 / ((n:ℝ) + 1))) 0) atTop (𝓝 ℓ)) :
  P {ω | x ∉ (occ L ω).support} = Qj (Qf (-ℓ)) := by
 have hmono : Monotone fun n : ℕ => {ω | occ L ω (Qe x (1 / ((n:ℝ) + 1))) = 0} := by
  intro m n hmn ω hω
  exact measure_mono_null (QV (Nat.one_div_le_one_div hmn)) hω
 have h1 := tendsto_measure_iUnion_atTop (μ := P) hmono
 rw [<- JP] at h1
 have h2 : Qq (fun n : ℕ =>
      Qj (Qf (-(cap (Qe x (1 / ((n:ℝ) + 1))) 0)))) atTop
      (𝓝 (Qj (Qf (-ℓ)))) := WR hℓ.neg.rexp
 have hpos : 0 < ‖x‖ := Wt.2 hx
 refine tendsto_nhds_unique h1 (h2.congr' ?_)
 have h3 : ∀ᶠ n : ℕ in atTop, 1 / ((n:ℝ) + 1) < ‖x‖ / 2 := tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds (half_pos hpos))
 filter_upwards [h3] with n hn
 exact (XE hd h (half_pos hpos) Wx KU (Jg (by linarith))).symm
end H4
namespace H5
open Cap
lemma XG {U : Set (Qc d)} (hU : IsOpen U) {v w g : Qc d -> ℝ}
  (hv : ContDiffOn ℝ 2 v U) (hw : ContDiffOn ℝ 2 w U) (hw0 : ∀ x ∈ U, 0 <= w x)
  (hLv : ∀ x ∈ U, 0 < v x -> (v x)^2 - g x <= Qp v x)
  (hLw : ∀ x ∈ U, Qp w x <= (w x)^2 - g x)
  (hbd : ∀ ε : ℝ, 0 < ε -> ∃ K : Set (Qc d), K ⊆ U /\ IsCompact K /\ ∀ x ∈ U, x ∉ K -> v x <= w x + ε) :
  ∀ x ∈ U, v x <= w x := by
 intro x1 hx1
 by_contra hcon
 have hlt : w x1 < v x1 := not_le.1 hcon
 obtain ⟨K, hKU, hKc, hK⟩ := hbd ((v x1 - w x1) / 2) (by linarith)
 have hx1K : x1 ∈ K := by
  by_contra hn
  have := hK x1 hx1 hn
  linarith
 have hcont : ContinuousOn (fun y => v y - w y) K := (hv.continuousOn.sub hw.continuousOn).mono hKU
 obtain ⟨x0, hx0K, hx0⟩ := hKc.exists_isMaxOn ⟨x1, hx1K⟩ hcont
 have hle : ∀ y ∈ K, v y - w y <= v x0 - w x0 := fun y hy => hx0 hy
 have hge := hle x1 hx1K
 have hx0U := hKU hx0K
 have hmax : IsLocalMax (fun y => v y - w y) x0 := by
  filter_upwards [hU.mem_nhds hx0U] with y hy
  by_cases hyK : y ∈ K
  · exact hle y hyK
  · have := hK y hy hyK
    linarith
 have hva := hv.contDiffAt (hU.mem_nhds hx0U)
 have hwa := hw.contDiffAt (hU.mem_nhds hx0U)
 have h1 := H2.Yh (u := fun y => v y - w y) (hva.sub hwa) hmax
 rw [H2.Yt hva hwa] at h1
 have h3 := hLw x0 hx0U
 have h4 := hw0 x0 hx0U
 have h5 : 0 < v x0 - w x0 := by linarith
 have h2 := hLv x0 hx0U (by linarith)
 have h6 : 0 < v x0 + w x0 := by linarith
 nlinarith [Wl h5 h6]
lemma zN (hd : d <= 6) {R : ℝ} (hR : 0 < R) {a : Qc d}
  {v : Qc d -> ℝ} (hv : ContDiff ℝ 2 v)
  (h : ∀ x ∈ Qe a R, 0 < v x -> (v x)^2 <= Qp v x) : v a <= 24 / R^2 := by
 have hcont : Continuous (fun y : Qc d => R^2 - ‖y - a‖^2) := by fun_prop
 have hq : ∀ x ∈ Qe a R, 0 < R^2 - ‖x - a‖^2 := by
  intro x hx
  rw [QA] at hx
  have := QT (x - a)
  nlinarith
 have hsm : ContDiffOn ℝ 2 (H2.bar a R) (Qe a R) := by
  have h1 : ContDiff ℝ 2 (fun y : Qc d => R^2 - ‖y - a‖^2) := Qy.sub ((contDiff_id.sub Qy).norm_sq ℝ)
  exact contDiffOn_const.mul ((h1.contDiffOn.inv fun x hx => (hq x hx).ne').pow 2)
 have key := XG (U := Qe a R) Wx (v := v) (w := H2.bar a R)
  (g := fun _ => 0) hv.contDiffOn hsm (fun x _ => by unfold H2.bar; positivity)
  (fun x hx hp => by simpa using h x hx hp)
  (fun x hx => by simpa using H2.JM hd a (hq x hx)) ?_ a (Wg hR)
 · have h0 : H2.bar a R a = 24 / R^2 := by
      unfold H2.bar
      simp only [sub_self, norm_zero]
      field_simp
      norm_num
      ring
   rwa [h0] at key
 · intro ε hε
   obtain ⟨M, hM⟩ := (isCompact_closedBall a R).exists_bound_of_continuousOn hv.continuous.continuousOn
   refine ⟨Qo a R ∩ {x | 24 * R^2 <= (|M| + 1) * (R^2 - ‖x - a‖^2)^2}, ?_, ?_, ?_⟩
   · rintro x ⟨hx1, hx2⟩
     rw [mem_closedBall_iff_norm] at hx1
     rw [QA]
     refine lt_of_le_of_ne hx1 fun he => ?_
     have hx3 : 24 * R^2 <= (|M| + 1) * (R^2 - ‖x - a‖^2)^2 := hx2
     rw [he] at hx3
     have : 0 < R^2 := by positivity
     simp at hx3
     linarith
   · exact (isCompact_closedBall a R).inter_right (isClosed_le QN (QN.mul (hcont.pow 2)))
   · intro x hx hxK
     have hx1 : x ∈ Qo a R := WO hx
     have hx2 : (|M| + 1) * (R^2 - ‖x - a‖^2)^2 < 24 * R^2 := by
       by_contra hc
       exact hxK ⟨hx1, not_lt.1 hc⟩
     have hx3 : v x <= |M| := (le_abs_self _).trans ((hM x hx1).trans (le_abs_self M))
     have hq0 := hq x hx
     have hx4 : |M| + 1 <= H2.bar a R x := by
       unfold H2.bar
       rw [inv_pow, <- WE, Wm (by positivity)]
       exact hx2.le
     linarith
lemma YL (s : ℝ) (x : Qc d) : Qp (fun _ => s) x = 0 := by
 have h : ∀ i : Fin d, Qr i (fun _ : Qc d => s) = fun _ => 0 := by
  intro i
  funext y
  simp [Qr]
 simp [Qp, h, Qr]
lemma UX (hd : d <= 6) {f v : Qc d -> ℝ} (hv : Sol f v) {a : Qc d} {R s : ℝ}
  (hR : 0 < R) (hf : ∀ x ∈ Qe a R, s ^ 2 <= 2 * f x) :
  s - 24 / R ^ 2 <= v a := by
 obtain ⟨hv2, hv0, -, hL⟩ := hv
 have key := zN hd hR (a := a) (v := fun y => s - v y) (Qy.sub hv2) ?_
 · have key' : s - v a <= 24 / R ^ 2 := key
   linarith
 · intro x hx hp
   have hp' : 0 < s - v x := hp
   rw [H2.Yt Qu hv2.contDiffAt, YL, hL x]
   have h1 := hf x hx
   have h2 := hv0 x
   nlinarith [Qk hp'.le h2]
lemma YT (hd : d = 2 ∨ d = 3) : d <= 6 := by omega
lemma kx (O : Set (Qc d)) (y : Qc d) :
  (0 : ℝ) ∈ {t : ℝ | ∃ f v : Qc d -> ℝ, Yf f /\ (∀ x, x ∉ O -> f x = 0) /\ Sol f v /\ t = v y} := by
 refine ⟨fun _ => 0, fun _ => 0, ⟨Qy, HasCompactSupport.zero, fun _ => le_rfl⟩, fun _ _ => rfl, ⟨Qy, fun _ => le_rfl, tendsto_const_nhds, fun x => ?_⟩, rfl⟩
 rw [YL]
 norm_num
lemma JQ (hd : d <= 6) {f v : Qc d -> ℝ} {a x : Qc d} {r R : ℝ}
  (hf : ∀ x, x ∉ Qe a r -> f x = 0) (hv : Sol f v) (hR : 0 < R)
  (hx : r + R <= ‖x - a‖) : v x <= 24 / R ^ 2 := by
 refine H2.Y5 hd hR hv.1 fun z hz => ?_
 rw [hv.2.2.2 z, hf z, mul_zero, sub_zero]
 intro hza
 rw [QA] at hz hza
 have h1 : ‖x - a‖ <= ‖z - x‖ + ‖z - a‖ := by
  have h2 := norm_sub_le (z - a) (z - x)
  rw [sub_sub_sub_cancel_left] at h2
  linarith
 linarith
lemma Je (hd : d = 2 ∨ d = 3) (a y : Qc d) {r : ℝ} (hr : 0 < r)
  (hy : 2 * r <= ‖y - a‖) :
  cap (Qe a r) y <= 2 * (4 - (d : ℝ)) / ‖y - a‖ ^ 2
      + (24 * 2 ^ Qa d) * r ^ (Qa d - 2)
        * ‖y - a‖ ^ (-Qa d) := by
 refine csSup_le ⟨0, kx _ _⟩ ?_
 rintro t ⟨f, v, -, hf, hv, rfl⟩
 refine H3.Jq hd a hr (by norm_num) hv.1 hv.2.2.1 ?_ ?_ y hy
 · intro x hx
   rw [hv.2.2.2 x, hf x, mul_zero, sub_zero]
   rw [QA]
   exact not_lt.2 hx.le
 · intro x hx
   exact JQ (YT hd) hf hv hr (by linarith)
lemma YH (hd : d <= 6) {f v : Qc d -> ℝ} {a y : Qc d} {r : ℝ}
  (hT : Yf f) (hf : ∀ x, x ∉ Qe a r -> f x = 0) (hv : Sol f v)
  (hy : r < ‖y - a‖) : v y <= cap (Qe a r) y := by
 refine le_csSup ⟨24 / (‖y - a‖ - r) ^ 2, ?_⟩ ⟨f, v, hT, hf, hv, rfl⟩
 rintro t ⟨f', v', -, hf', hv', rfl⟩
 exact JQ hd hf' hv' (by linarith) (by linarith)
lemma J9 (hd : d <= 6) (hex : ∀ f : Qc d -> ℝ, Yf f -> ∃ v, Sol f v)
  (a : Qc d) {r : ℝ} (hr : 0 < r) (N : ℝ) :
  ∃ f v : Qc d -> ℝ, Yf f /\ (∀ x, x ∉ Qe a r -> f x = 0) /\ Sol f v /\
    ∀ x, ‖x - a‖ <= r / 4 -> N <= v x := by
 let b : ContDiffBump a := ⟨r / 2, r, by linarith, by linarith⟩
 obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = |N| + 24 / (r / 4) ^ 2 := ⟨_, rfl⟩
 have hT : Yf (fun x => s ^ 2 * b x) :=
  ⟨Qy.mul b.contDiff, b.hasCompactSupport.mul_left, fun x => Qk (QK s) b.nonneg⟩
 obtain ⟨v, hv⟩ := hex _ hT
 refine ⟨_, v, hT, ?_, hv, ?_⟩
 · intro x hx
   have h0 : b x = 0 := b.zero_of_le_dist (not_lt.1 hx)
   change s ^ 2 * b x = 0
   rw [h0, mul_zero]
 · intro x hx
   have key := UX hd hv (a := x) (R := r / 4) (s := s) (by linarith) ?_
   · have := le_abs_self N
     linarith
   · intro z hz
     have h1 : b z = 1 := by
       refine b.one_of_mem_closedBall ?_
       change z ∈ Qo a (r / 2)
       rw [mem_closedBall_iff_norm]
       rw [QA] at hz
       have := norm_add_le (z - x) (x - a)
       rw [sub_add_sub_cancel] at this
       linarith
     change s ^ 2 <= 2 * (s ^ 2 * b z)
     rw [h1]
     nlinarith [QK s]
lemma JJ (hd : d <= 6) (hex : ∀ f : Qc d -> ℝ, Yf f -> ∃ v, Sol f v)
  (a y : Qc d) {r : ℝ} (hr : 0 < r) (hy : r < ‖y - a‖) :
  2 * (4 - (d : ℝ)) / ‖y - a‖ ^ 2 <= cap (Qe a r) y := by
 obtain ⟨f, v, hT, hf, hv, hN⟩ := J9 hd hex a hr (2 * (4 - (d : ℝ)) / (r / 4) ^ 2)
 refine le_trans ?_ (YH hd hT hf hv hy)
 exact H3.JZ a (e := r / 4) (by linarith) (g := fun x => 2 * f x) hv.1 hv.2.1
  (fun x => Qk (by norm_num) (hT.2.2 x)) (fun x => (hv.2.2.2 x).symm)
  (fun x hx => hN x hx.le) y (by linarith)
lemma VL {lam c k E A B G : ℝ} (hc : 0 <= c) (hck : 4 * c <= k) (hE : 0 <= E)
  (hG : 0 <= G) (hGA : G * A = B ^ 2) (hEG : E * G <= B) :
  (lam * A + c * E * B + c * E ^ 2 * G) ^ 2 <= lam * (lam * A ^ 2) + c * E * (2 * lam * (B * A)) + c * E ^ 2 * ((2 * lam + k) * (G * A)) := by
 have hEG0 : 0 <= E * G := Qk hE hG
 have h1 : (B + E * G) ^ 2 <= 4 * B ^ 2 := by nlinarith
 have h2 : (c * E) ^ 2 * (B + E * G) ^ 2 <= (c * E) ^ 2 * (4 * B ^ 2) := Qb h1 (QK _)
 have h3 : 0 <= (k - 4 * c) * (c * E ^ 2 * B ^ 2) := by
  apply Qk (by linarith)
  positivity
 have h4 : lam * (lam * A ^ 2) + c * E * (2 * lam * (B * A)) + c * E ^ 2 * ((2 * lam + k) * (G * A))
      - (lam * A + c * E * B + c * E ^ 2 * G) ^ 2
      = c * E ^ 2 * k * (G * A) - (c * E) ^ 2 * (B + E * G) ^ 2 := by ring
 rw [hGA] at h4 ⊢
 nlinarith
lemma X0 (hd : d = 2 ∨ d = 3) {c : ℝ} (hc : 0 <= c)
  (hck : 4 * c <= (Qa d - 2) * (3 * Qa d - (d : ℝ)))
  (a : Qc d) {e : ℝ} (he : 0 < e) {v g : Qc d -> ℝ}
  (hv : ContDiff ℝ 2 v) (hv0 : ∀ x, 0 <= v x) (hg : ∀ x, 0 <= g x)
  (hL : ∀ x, Qp v x = (v x) ^ 2 - g x)
  (hb : ∀ x, ‖x - a‖ = e -> (2 * (4 - (d : ℝ)) + 2 * c) / e ^ 2 <= v x) :
  ∀ x, e <= ‖x - a‖ ->
    2 * (4 - (d : ℝ)) / ‖x - a‖ ^ 2
      + c * e ^ (Qa d - 2) * ‖x - a‖ ^ (-Qa d) <= v x := by
 obtain ⟨hp, hp2, -⟩ := H3.Z9 hd
 have hlam : 0 <= 2 * (4 - (d : ℝ)) := by rcases hd with rfl | rfl <;> norm_num
 generalize Qa d = p at hp hp2 hck ⊢
 obtain ⟨lam, hlamdef⟩ : ∃ lam : ℝ, lam = 2 * (4 - (d : ℝ)) := ⟨_, rfl⟩
 obtain ⟨E, hEdef⟩ : ∃ E : ℝ, E = e ^ (p - 2) := ⟨_, rfl⟩
 have hE : 0 <= E := by rw [hEdef]; positivity
 rw [<- hlamdef] at hlam hb ⊢
 rw [<- hEdef]
 have hcA : ∀ x : Qc d, e <= ‖x - a‖ -> ContDiffAt ℝ 2 (fun x : Qc d => ‖x - a‖ ^ (-(2 : ℝ))) x := fun x hx => H3.Z8 a _ (H3.Ya he hx)
 have hcB : ∀ x : Qc d, e <= ‖x - a‖ -> ContDiffAt ℝ 2 (fun x : Qc d => ‖x - a‖ ^ (-p)) x := fun x hx => H3.Z8 a _ (H3.Ya he hx)
 have hcG : ∀ x : Qc d, e <= ‖x - a‖ -> ContDiffAt ℝ 2 (fun x : Qc d => ‖x - a‖ ^ (-(2 * p - 2))) x := fun x hx => H3.Z8 a _ (H3.Ya he hx)
 have hcS : ∀ x : Qc d, e <= ‖x - a‖ -> ContDiffAt ℝ 2 (fun x : Qc d => lam * ‖x - a‖ ^ (-(2 : ℝ)) + c * E * ‖x - a‖ ^ (-p)) x := fun x hx => (Qu.mul (hcA x hx)).add (Qu.mul (hcB x hx))
 have main := H3.Yi a (ρ := e)
  (v := fun x => 1 * (lam * ‖x - a‖ ^ (-(2 : ℝ)) + c * E * ‖x - a‖ ^ (-p)) + c * E ^ 2 * ‖x - a‖ ^ (-(2 * p - 2))) (w := v) (g := g)
  ?_ (fun x _ => hv.contDiffAt) (fun x _ => hv0 x) ?_ (fun x _ => (hL x).le) ?_ ?_
 · intro x hx
   have h1 : 1 * (lam * ‖x - a‖ ^ (-(2 : ℝ)) + c * E * ‖x - a‖ ^ (-p)) + c * E ^ 2 * ‖x - a‖ ^ (-(2 * p - 2)) <= v x := main x hx
   have h2 : 0 <= c * E ^ 2 * ‖x - a‖ ^ (-(2 * p - 2)) := by positivity
   rw [H3.Yr _ _ (QT _)]
   linarith
 · intro x hx
   exact (Qu.mul (hcS x hx)).add (Qu.mul (hcG x hx))
 · intro x hx
   have hne := H3.Ya he hx.le
   have hpos : 0 < ‖x - a‖ := by linarith
   have e1 : ‖x - a‖ ^ (-(2 : ℝ) - 2) = (‖x - a‖ ^ (-(2 : ℝ))) ^ 2 := by
      rw [sq, <- Qm hpos]
      norm_num
   have e2 : ‖x - a‖ ^ (-p - 2) = ‖x - a‖ ^ (-p) * ‖x - a‖ ^ (-(2 : ℝ)) := by
      rw [<- Qm hpos]
      congr 1
   have e3 : ‖x - a‖ ^ (-(2 * p - 2) - 2) = ‖x - a‖ ^ (-(2 * p - 2)) * ‖x - a‖ ^ (-(2 : ℝ)) := by
      rw [<- Qm hpos]
      congr 1
   have e4 : ‖x - a‖ ^ (-(2 * p - 2)) * ‖x - a‖ ^ (-(2 : ℝ)) = (‖x - a‖ ^ (-p)) ^ 2 := by
      rw [sq, <- Qm hpos, <- Qm hpos]
      congr 1
      ring
   have e5 : E * ‖x - a‖ ^ (-(2 * p - 2)) <= ‖x - a‖ ^ (-p) := by
      have h1 : E <= ‖x - a‖ ^ (p - 2) := by
       rw [hEdef]
       exact QP he.le hx.le (by linarith)
      calc E * ‖x - a‖ ^ (-(2 * p - 2))
         <= ‖x - a‖ ^ (p - 2) * ‖x - a‖ ^ (-(2 * p - 2)) :=
           Qd h1 (by positivity)
       _ = ‖x - a‖ ^ (-p) := by
           rw [<- Qm hpos]
           congr 1
           ring
   have c1 : 2 * (2 + 2 - (d : ℝ)) = lam := by rw [hlamdef]; ring
   have c2 : p * (p + 2 - (d : ℝ)) = 2 * lam := by rw [hp, hlamdef]; ring
   have c3 : (2 * p - 2) * (2 * p - 2 + 2 - (d : ℝ)) = 2 * lam + (p - 2) * (3 * p - (d : ℝ)) := by rw [<- c2]; ring
   rw [H3.Yd (hcS x hx.le) (hcG x hx.le) 1 (c * E ^ 2), H3.Yd (hcA x hx.le) (hcB x hx.le) lam (c * E), H3.Yb a 2 hne, H3.Yb a p hne, H3.Yb a (2 * p - 2) hne, e1, e2, e3, c1, c2, c3]
   have key := VL (lam := lam) (A := ‖x - a‖ ^ (-(2 : ℝ))) hc hck hE (by positivity) e4 e5
   have := hg x
   simp only [one_mul]
   linarith
 · intro x hx
   have b1 : E * e ^ (-p) = e ^ (-(2 : ℝ)) := by
      rw [hEdef, <- Qm he]
      congr 1
      ring
   have b2 : E ^ 2 * e ^ (-(2 * p - 2)) = e ^ (-(2 : ℝ)) := by
      rw [hEdef, sq, <- Qm he, <- Qm he]
      congr 1
      ring
   have b3 := hb x hx
   rw [H3.Yr _ _ he.le] at b3
   change 1 * (lam * ‖x - a‖ ^ (-(2 : ℝ)) + c * E * ‖x - a‖ ^ (-p)) + c * E ^ 2 * ‖x - a‖ ^ (-(2 * p - 2)) <= v x
   rw [hx]
   calc 1 * (lam * e ^ (-(2 : ℝ)) + c * E * e ^ (-p)) + c * E ^ 2 * e ^ (-(2 * p - 2)) = lam * e ^ (-(2 : ℝ)) + c * (E * e ^ (-p)) + c * (E ^ 2 * e ^ (-(2 * p - 2))) := by ring
      _ = (lam + 2 * c) * e ^ (-(2 : ℝ)) := by rw [b1, b2]; ring
      _ <= v x := b3
 · intro ε hε
   have ht : ∀ q : ℝ, 0 < q -> Qq (fun x : Qc d => ‖x - a‖ ^ (-q)) (Qn (Qc d)) (𝓝 0) := fun q hq => (WG hq).comp (H3.Ye a)
   have h := ((((ht 2 (by norm_num)).const_mul lam).add ((ht p (by linarith)).const_mul (c * E))).const_mul 1).add ((ht (2 * p - 2) (by linarith)).const_mul (c * E ^ 2))
   simp only [mul_zero, add_zero] at h
   filter_upwards [h.eventually_lt_const hε] with x hx
   have := hv0 x
   linarith
lemma JH (hd : d = 2 ∨ d = 3) :
  ∃ κ : ℝ, 0 < κ /\ ∀ (a : Qc d) (r : ℝ) (y : Qc d),
    (∀ f : Qc d -> ℝ, Yf f -> ∃ v, Sol f v) -> 0 < r -> r < ‖y - a‖ ->
    2 * (4 - (d : ℝ)) / ‖y - a‖ ^ 2
      + κ * r ^ (Qa d - 2) * ‖y - a‖ ^ (-Qa d)
        <= cap (Qe a r) y := by
 obtain ⟨-, hp2, -⟩ := H3.Z9 hd
 have hd3 : (d : ℝ) <= 3 := by rcases hd with rfl | rfl <;> norm_num
 obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = (Qa d - 2) * (3 * Qa d - (d : ℝ)) / 4 := ⟨_, rfl⟩
 have hc : 0 < c := by
  rw [hcdef]
  have h1 : 0 < Qa d - 2 := by linarith
  have h2 : 0 < 3 * Qa d - (d : ℝ) := by linarith
  positivity
 refine ⟨c * (1 / 4) ^ (Qa d - 2), by positivity, ?_⟩
 intro a r y hex hr hy
 obtain ⟨f, v, hT, hf, hv, hN⟩ := J9 (YT hd) hex a hr ((2 * (4 - (d : ℝ)) + 2 * c) / (r / 4) ^ 2)
 refine le_trans ?_ (YH (YT hd) hT hf hv hy)
 have key := X0 hd hc.le (by rw [hcdef]; linarith) a (e := r / 4) (by linarith)
  (g := fun x => 2 * f x) hv.1 hv.2.1
  (fun x => Qk (by norm_num) (hT.2.2 x)) hv.2.2.2
  (fun x hx => hN x hx.le) y (by linarith)
 have h4 : (r / 4) ^ (Qa d - 2) = (1 / 4) ^ (Qa d - 2) * r ^ (Qa d - 2) := by
  rw [<- Wc (by norm_num) hr.le]
  congr 1
  ring
 rw [h4, <- QG c] at key
 exact key
end H5
namespace H6
open Cap
lemma JW {v : Qc d -> ℝ} {x : Qc d} (hv : ContDiffAt ℝ 2 v x) :
  Qp v x = ∑ i, fderiv ℝ (fderiv ℝ v) x (Qs i 1) (Qs i 1) := by
 have hd : DifferentiableAt ℝ (fderiv ℝ v) x := (hv.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
 unfold Qp
 refine Qz rfl fun i _ => ?_
 have h := hd.hasFDerivAt.clm_apply (hasFDerivAt_const (Qs i (1 : ℝ)) x)
 have h2 := H2.Yc (i := i) (F := Qr i v) h
 rw [h2]
 simp
lemma X4 (v : Qc d -> ℝ) (x : Qc d) (T : Qc d ≃ₗᵢ[ℝ] Qc d) :
  ∑ i, fderiv ℝ (fderiv ℝ v) x (T (Qs i 1)) (T (Qs i 1))
    = ∑ i, fderiv ℝ (fderiv ℝ v) x (Qs i 1)
        (Qs i 1) := by
 have h1 := congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis v (Zg (Fin d) ℝ)) x
 have h2 := congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis v ((Zg (Fin d) ℝ).map T)) x
 have h3 := h2.symm.trans h1
 simpa [iteratedFDeriv_two_apply] using h3
lemma Ji {v : Qc d -> ℝ} (hv : ContDiff ℝ 2 v)
  (T : Qc d ≃ₗᵢ[ℝ] Qc d) (s : ℝ) (a x : Qc d) :
  Qp (fun x => v (s • T (x - a))) x = s ^ 2 * Qp v (s • T (x - a)) := by
 obtain ⟨A, hA⟩ : ∃ A : Qc d →L[ℝ] Qc d, ∀ z, A z = s • T z := ⟨s • (T.toContinuousLinearEquiv : Qc d →L[ℝ] Qc d), fun z => by simp⟩
 have hg : ∀ x : Qc d, HasFDerivAt (fun x => s • T (x - a)) A x := by
  intro x
  have h := A.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const a)
  have e : (fun x => s • T (x - a)) = A ∘ fun x => id x - a := by
      funext z
      simp [hA]
  rw [e]
  simpa using h
 have hd1 : Differentiable ℝ v := hv.differentiable (by norm_num)
 have hd2 : Differentiable ℝ (fderiv ℝ v) := (hv.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
 have c1 : ∀ i : Fin d, Qr i (fun x => v (s • T (x - a))) = fun x => fderiv ℝ v (s • T (x - a)) (A (Qs i 1)) := by
  intro i
  funext x
  have h := (hd1 (s • T (x - a))).hasFDerivAt.comp x (hg x)
  exact H2.Yc (i := i) (F := fun x => v (s • T (x - a))) h
 have c2 : ∀ i : Fin d, Qr i (Qr i (fun x => v (s • T (x - a)))) x
      = s ^ 2 * fderiv ℝ (fderiv ℝ v) (s • T (x - a)) (T (Qs i 1))
          (T (Qs i 1)) := by
  intro i
  rw [c1 i]
  have h0 : HasFDerivAt (fun x => fderiv ℝ v (s • T (x - a))) ((fderiv ℝ (fderiv ℝ v) (s • T (x - a))).comp A) x := (hd2 (s • T (x - a))).hasFDerivAt.comp x (hg x)
  have h := h0.clm_apply (hasFDerivAt_const (A (Qs i (1 : ℝ))) x)
  rw [H2.Yc (i := i) h]
  simp [hA]
  ring
 rw [JW hv.contDiffAt, <- X4 v _ T, QM]
 exact Qz rfl fun i _ => c2 i
lemma Yp {v : Qc d -> ℝ} (hv : ContDiff ℝ 2 v)
  (T : Qc d ≃ₗᵢ[ℝ] Qc d) (s : ℝ) (a : Qc d) :
  ContDiff ℝ 2 (fun x => v (s • T (x - a))) :=
 hv.comp ((T.contDiff.comp (contDiff_id.sub Qy)).const_smul s)
lemma YU (T : Qc d ≃ₗᵢ[ℝ] Qc d) {s : ℝ} (hs : 0 < s) (a : Qc d) : Topology.IsClosedEmbedding (fun x : Qc d => s • T (x - a)) :=
 (((Homeomorph.subRight a).trans T.toHomeomorph).trans
   (Homeomorph.smulOfNeZero s hs.ne')).isClosedEmbedding
lemma Yq {f : Qc d -> ℝ} (hf : Yf f) (T : Qc d ≃ₗᵢ[ℝ] Qc d) {s : ℝ} (hs : 0 < s) (a : Qc d) : Yf (fun x => s ^ 4 * f (s • T (x - a))) := by
 refine ⟨Qy.mul (Yp hf.1 T s a), ?_, fun x => ?_⟩
 · exact (hf.2.1.comp_isClosedEmbedding (YU T hs a)).mul_left
 · exact Qk (by positivity) (hf.2.2 _)
lemma Yy {f v : Qc d -> ℝ} (h : Sol f v) (T : Qc d ≃ₗᵢ[ℝ] Qc d)
  {s : ℝ} (hs : 0 < s) (a : Qc d) :
  Sol (fun x => s ^ 4 * f (s • T (x - a))) (fun x => s ^ 2 * v (s • T (x - a))) := by
 obtain ⟨h1, h2, h3, h4⟩ := h
 refine ⟨Qy.mul (Yp h1 T s a), fun x => Qk (by positivity) (h2 _), ?_, fun x => ?_⟩
 · have ht : Qq (fun x : Qc d => s • T (x - a)) (Qn (Qc d)) (Qn (Qc d)) := by
      rw [Kt]
      exact (YU T hs a).tendsto_cocompact
   simpa using (h3.comp ht).const_mul (s ^ 2)
 · rw [H3.Yj (Yp h1 T s a).contDiffAt, Ji h1, h4]
   ring
lemma Jd (T : Qc d ≃ₗᵢ[ℝ] Qc d) {s : ℝ} (hs : 0 < s) (a : Qc d)
  {O O' : Set (Qc d)} (hO : ∀ x, x ∈ O' ↔ s • T (x - a) ∈ O) (y : Qc d) :
  cap O' y = s ^ 2 * cap O (s • T (y - a)) := by
 unfold cap
 rw [<- smul_eq_mul, <- Real.sSup_smul_of_nonneg (by positivity)]
 congr 1
 ext t
 rw [Set.mem_smul_set]
 constructor
 · rintro ⟨f, v, hf, hfO, hv, rfl⟩
   have hs' : 0 < s⁻¹ := Kj.mpr hs
   have inv1 : ∀ x : Qc d, s⁻¹ • T.symm (s • T (x - a) - s • T (0 - a)) = x := by
      intro x
      rw [<- smul_sub, <- map_sub, T.symm.map_smul, smul_smul, inv_mul_cancel₀ hs.ne']
      simp
   have inv2 : ∀ x : Qc d, s • T (s⁻¹ • T.symm (x - s • T (0 - a)) - a) = x := by
      intro x
      rw [map_sub, T.map_smul, smul_sub, smul_smul, mul_inv_cancel₀ hs.ne']
      simp
   refine ⟨s⁻¹ ^ 2 * v y, ⟨_, _, Yq hf T.symm hs' (s • T (0 - a)), ?_, Yy hv T.symm hs' (s • T (0 - a)), ?_⟩, ?_⟩
   · intro x hx
     have : s⁻¹ • T.symm (x - s • T (0 - a)) ∉ O' := by
       rw [hO, inv2]
       exact hx
     simp only [hfO _ this, mul_zero]
   · simp only [inv1]
   · rw [smul_eq_mul]
     field_simp
 · rintro ⟨t, ⟨f, v, hf, hfO, hv, rfl⟩, rfl⟩
   refine ⟨_, _, Yq hf T hs a, ?_, Yy hv T hs a, rfl⟩
   intro x hx
   simp only [hfO _ (fun h => hx ((hO x).2 h)), mul_zero]
lemma XF (a : Qc d) {r : ℝ} (hr : 0 < r) (y : Qc d) : cap (Qe a r) y = r⁻¹ ^ 2 * cap (Qe 0 1) (r⁻¹ • (y - a)) := by
 refine Jd (QI ℝ (Qc d)) (Kj.mpr hr) a ?_ y
 intro x
 rw [WA, QA, WD, Qx (Kj.mpr hr).le, inv_mul_lt_one₀ hr]
 rfl
lemma UL (hd : d = 2 ∨ d = 3) (a : Qc d) {ρ D : ℝ} (hρ : 0 < ρ)
  (hD : 0 <= D) {v : Qc d -> ℝ} (hv : ContDiff ℝ 2 v)
  (hinf : Qq v (Qn (Qc d)) (𝓝 0))
  (hL : ∀ x, ρ < ‖x - a‖ -> Qp v x = (v x) ^ 2)
  (hb : ∀ x, ‖x - a‖ = ρ -> v x <= 2 * (4 - (d : ℝ)) / ρ ^ 2 + D * ρ ^ (-Qa d)) :
  ∀ x, ρ <= ‖x - a‖ ->
    v x <= 2 * (4 - (d : ℝ)) / ‖x - a‖ ^ 2 + D * ‖x - a‖ ^ (-Qa d) := by
 obtain ⟨hp, -, -⟩ := H3.Z9 hd
 have hlam : 0 <= 2 * (4 - (d : ℝ)) := by rcases hd with rfl | rfl <;> norm_num
 generalize Qa d = p at hp hb ⊢
 obtain ⟨lam, hlamdef⟩ : ∃ lam : ℝ, lam = 2 * (4 - (d : ℝ)) := ⟨_, rfl⟩
 rw [<- hlamdef] at hlam hb ⊢
 have hw0 : ∀ x : Qc d, 0 <= lam * ‖x - a‖ ^ (-2 : ℝ) + D * ‖x - a‖ ^ (-p) := by
  intro x
  positivity
 have main := H3.Yi a (ρ := ρ) (v := v)
  (w := fun x => lam * ‖x - a‖ ^ (-2 : ℝ) + D * ‖x - a‖ ^ (-p)) (g := fun _ => 0)
  (fun x _ => hv.contDiffAt) ?_ (fun x _ => hw0 x) ?_ ?_ ?_ ?_
 · intro x hx
   rw [H3.Yr _ _ (QT _)]
   exact main x hx
 · intro x hx
   have hne := H3.Ya hρ hx
   exact (Qu.mul (H3.Z8 a (-2) hne)).add (Qu.mul (H3.Z8 a (-p) hne))
 · intro x hx
   rw [hL x hx]
   linarith
 · intro x hx
   have hne := H3.Ya hρ hx.le
   have hpos : 0 < ‖x - a‖ := by linarith
   have e1 : ‖x - a‖ ^ ((-2 : ℝ) - 2) = ‖x - a‖ ^ (-2 : ℝ) * ‖x - a‖ ^ (-2 : ℝ) := by
      rw [<- Qm hpos]
      norm_num
   have e2 : ‖x - a‖ ^ (-p - 2) = ‖x - a‖ ^ (-p) * ‖x - a‖ ^ (-2 : ℝ) := by
      rw [<- Qm hpos]
      congr 1
   have e3 : -p * (-p + (d : ℝ) - 2) = 2 * lam := by
      rw [hlamdef]
      linear_combination hp
   have e4 : -2 * (-2 + (d : ℝ) - 2) = lam := by
      rw [hlamdef]
      ring
   rw [H3.Yd (H3.Z8 a (-2) hne) (H3.Z8 a (-p) hne) lam D, H3.YD a (-2) hne, H3.YD a (-p) hne, e1, e2, e3, e4]
   have := QK (D * ‖x - a‖ ^ (-p))
   nlinarith
 · intro x hx
   have h := hb x hx
   rw [H3.Yr _ _ hρ.le] at h
   simpa only [hx] using h
 · intro ε hε
   filter_upwards [hinf.eventually_lt_const hε] with x hx
   have := hw0 x
   linarith
end H6
namespace T
open Cap
def lam (d : ℕ) : ℝ := 2 * (4 - (d : ℝ))
def ss (d : ℕ) : ℝ := Qa d - 2
def YW (C r : ℝ) (x : Qc d) (f v : Qc d -> ℝ) : Prop :=
 Yf f /\ (∀ y, y ∉ Qe x r -> f y = 0) /\ Sol f v /\
    ∀ y, 2 * r <= ‖y - x‖ ->
      |v y - lam d / ‖y - x‖ ^ 2| <= C * r ^ ss d * ‖y - x‖ ^ (-Qa d)
def Xx (C r H : ℝ) (x : Qc d) (f g v w : Qc d -> ℝ) : Prop :=
 YW C r x f v /\ YW C r x g w /\ (∀ y, f y <= g y) /\ 0 <= H /\ H <= C /\
    ∀ y, 2 * r <= ‖y - x‖ ->
      |w y - v y - H * r ^ ss d * ‖y - x‖ ^ (-Qa d)|
       <= C * r ^ (2 * ss d) * ‖y - x‖ ^ (-Qa d - ss d)
def NN (d : ℕ) (R : ℝ) (x y : Qc d) : ℝ := 2 * ‖y - x‖ ^ (-Qa d) - R ^ (ss d / 2) * ‖y - x‖ ^ (-Qa d - ss d / 2)
end T
namespace T7
open Cap T
lemma Xa {U : Set (Qc d)} (hU : IsOpen U) {G B W S : Qc d -> ℝ}
  (hG : ContDiffOn ℝ 2 G U) (hB : ContDiffOn ℝ 2 B U) (hW : ∀ x ∈ U, 0 < W x)
  (hLG : ∀ x ∈ U, B x < G x -> W x * G x - S x <= Qp G x)
  (hLB : ∀ x ∈ U, Qp B x <= W x * B x - S x)
  (hbd : ∀ ε : ℝ, 0 < ε -> ∃ K : Set (Qc d), K ⊆ U /\ IsCompact K /\ ∀ x ∈ U, x ∉ K -> G x <= B x + ε) :
  ∀ x ∈ U, G x <= B x := by
 intro x1 hx1
 by_contra hcon
 have hlt : B x1 < G x1 := not_le.1 hcon
 obtain ⟨K, hKU, hKc, hK⟩ := hbd ((G x1 - B x1) / 2) (by linarith)
 have hx1K : x1 ∈ K := by
  by_contra hn
  have := hK x1 hx1 hn
  linarith
 have hcont : ContinuousOn (fun y => G y - B y) K := (hG.continuousOn.sub hB.continuousOn).mono hKU
 obtain ⟨x0, hx0K, hx0⟩ := hKc.exists_isMaxOn ⟨x1, hx1K⟩ hcont
 have hle : ∀ y ∈ K, G y - B y <= G x0 - B x0 := fun y hy => hx0 hy
 have hge := hle x1 hx1K
 have hx0U := hKU hx0K
 have hmax : IsLocalMax (fun y => G y - B y) x0 := by
  filter_upwards [hU.mem_nhds hx0U] with y hy
  by_cases hyK : y ∈ K
  · exact hle y hyK
  · have := hK y hy hyK
    linarith
 have hva := hG.contDiffAt (hU.mem_nhds hx0U)
 have hwa := hB.contDiffAt (hU.mem_nhds hx0U)
 have h1 := H2.Yh (u := fun y => G y - B y) (hva.sub hwa) hmax
 rw [H2.Yt hva hwa] at h1
 have h2 := hLG x0 hx0U (by linarith)
 have h3 := hLB x0 hx0U
 have h5 : 0 < G x0 - B x0 := by linarith
 nlinarith [Wl (hW x0 hx0U) h5]
lemma Y6 {U F : Set (Qc d)} (hU : IsOpen U) (hF : IsClosed F)
  (hUF : U ⊆ F) {G B W S : Qc d -> ℝ}
  (hG : ∀ x ∈ F, ContDiffAt ℝ 2 G x) (hB : ∀ x ∈ F, ContDiffAt ℝ 2 B x)
  (hW : ∀ x ∈ U, 0 < W x)
  (hLG : ∀ x ∈ U, B x < G x -> W x * G x - S x <= Qp G x)
  (hLB : ∀ x ∈ U, Qp B x <= W x * B x - S x)
  (hs : ∀ x ∈ F, x ∉ U -> G x <= B x)
  (hinf : ∀ ε : ℝ, 0 < ε -> ∀ᶠ x in Qn (Qc d), x ∈ F -> G x <= B x + ε) :
  ∀ x ∈ F, G x <= B x := by
 have hbd : ∀ ε : ℝ, 0 < ε -> ∃ K : Set (Qc d), K ⊆ U /\ IsCompact K /\ ∀ x ∈ U, x ∉ K -> G x <= B x + ε := by
  intro ε hε
  refine ⟨{x ∈ F | B x + ε <= G x}, ?_, ?_, ?_⟩
  · rintro x ⟨hx, hx2⟩
    by_contra h
    have h3 := hs x hx h
    linarith
  · refine Kf (hF.isClosed_le ?_ ?_) ?_
    · exact fun x hx => ((hB x hx).continuousAt.add continuousAt_const).continuousWithinAt
    · exact fun x hx => (hG x hx).continuousAt.continuousWithinAt
    · rw [W5]
      filter_upwards [hinf (ε / 2) (by linarith)] with x hx hx2
      have h3 := hx2.2
      have h4 := hx hx2.1
      linarith
  · intro x hx hxK
    by_contra hlt
    exact hxK ⟨hUF hx, (not_le.mp hlt).le⟩
 have key := T7.Xa hU (fun x hx => (hG x (hUF hx)).contDiffWithinAt) (fun x hx => (hB x (hUF hx)).contDiffWithinAt) hW hLG hLB hbd
 intro x hx
 by_cases h : x ∈ U
 · exact key x h
 · exact hs x hx h
lemma JB {x1 : Qc d} {R1 R2 : ℝ} {G B W S : Qc d -> ℝ}
  (hG : ∀ x, R1 <= ‖x - x1‖ -> ‖x - x1‖ <= R2 -> ContDiffAt ℝ 2 G x)
  (hB : ∀ x, R1 <= ‖x - x1‖ -> ‖x - x1‖ <= R2 -> ContDiffAt ℝ 2 B x)
  (hW : ∀ x, R1 < ‖x - x1‖ -> ‖x - x1‖ < R2 -> 0 < W x)
  (hLG : ∀ x, R1 < ‖x - x1‖ -> ‖x - x1‖ < R2 -> B x < G x -> W x * G x - S x <= Qp G x)
  (hLB : ∀ x, R1 < ‖x - x1‖ -> ‖x - x1‖ < R2 -> Qp B x <= W x * B x - S x)
  (hs : ∀ x, (‖x - x1‖ = R1 ∨ ‖x - x1‖ = R2) -> G x <= B x) :
  ∀ x, R1 <= ‖x - x1‖ -> ‖x - x1‖ <= R2 -> G x <= B x := by
 have hcont : Continuous fun x : Qc d => ‖x - x1‖ := by fun_prop
 have hU : IsOpen {x : Qc d | R1 < ‖x - x1‖ /\ ‖x - x1‖ < R2} := (isOpen_lt QN hcont).inter (isOpen_lt hcont QN)
 have hF : IsClosed {x : Qc d | R1 <= ‖x - x1‖ /\ ‖x - x1‖ <= R2} := (isClosed_le QN hcont).inter (isClosed_le hcont QN)
 have key := Y6 hU hF (fun x hx => ⟨hx.1.le, hx.2.le⟩)
  (fun x hx => hG x hx.1 hx.2) (fun x hx => hB x hx.1 hx.2) (fun x hx => hW x hx.1 hx.2)
  (fun x hx => hLG x hx.1 hx.2) (fun x hx => hLB x hx.1 hx.2) ?_ ?_
 · exact fun x h1 h2 => key x ⟨h1, h2⟩
 · rintro x ⟨h1, h2⟩ hx
   rcases h1.lt_or_eq with h | h
   · rcases h2.lt_or_eq with h' | h'
     · exact absurd ⟨h, h'⟩ hx
     · exact hs x (Or.inr h')
   · exact hs x (Or.inl h.symm)
 · intro ε hε
   filter_upwards [(H3.Ye x1).eventually_gt_atTop R2] with x hx hx2
   exact absurd hx2.2 (not_le.2 hx)
lemma Js {x1 x2 : Qc d} {R1 R2 : ℝ} {G B W S : Qc d -> ℝ}
  (hG : ∀ x, R1 <= ‖x - x1‖ -> R2 <= ‖x - x2‖ -> ContDiffAt ℝ 2 G x)
  (hB : ∀ x, R1 <= ‖x - x1‖ -> R2 <= ‖x - x2‖ -> ContDiffAt ℝ 2 B x)
  (hW : ∀ x, R1 < ‖x - x1‖ -> R2 < ‖x - x2‖ -> 0 < W x)
  (hLG : ∀ x, R1 < ‖x - x1‖ -> R2 < ‖x - x2‖ -> B x < G x -> W x * G x - S x <= Qp G x)
  (hLB : ∀ x, R1 < ‖x - x1‖ -> R2 < ‖x - x2‖ -> Qp B x <= W x * B x - S x)
  (hs1 : ∀ x, ‖x - x1‖ = R1 -> R2 <= ‖x - x2‖ -> G x <= B x)
  (hs2 : ∀ x, R1 <= ‖x - x1‖ -> ‖x - x2‖ = R2 -> G x <= B x)
  (hinf : ∀ ε : ℝ, 0 < ε -> ∀ᶠ x in Qn (Qc d), G x <= B x + ε) :
  ∀ x, R1 <= ‖x - x1‖ -> R2 <= ‖x - x2‖ -> G x <= B x := by
 have hc1 : Continuous fun x : Qc d => ‖x - x1‖ := by fun_prop
 have hc2 : Continuous fun x : Qc d => ‖x - x2‖ := by fun_prop
 have hU : IsOpen {x : Qc d | R1 < ‖x - x1‖ /\ R2 < ‖x - x2‖} := (isOpen_lt QN hc1).inter (isOpen_lt QN hc2)
 have hF : IsClosed {x : Qc d | R1 <= ‖x - x1‖ /\ R2 <= ‖x - x2‖} := (isClosed_le QN hc1).inter (isClosed_le QN hc2)
 have key := Y6 hU hF (fun x hx => ⟨hx.1.le, hx.2.le⟩)
  (fun x hx => hG x hx.1 hx.2) (fun x hx => hB x hx.1 hx.2) (fun x hx => hW x hx.1 hx.2)
  (fun x hx => hLG x hx.1 hx.2) (fun x hx => hLB x hx.1 hx.2) ?_
  (fun ε hε => (hinf ε hε).mono fun x hx _ => hx)
 · exact fun x h1 h2 => key x ⟨h1, h2⟩
 · rintro x ⟨h1, h2⟩ hx
   rcases h1.lt_or_eq with h | h
   · rcases h2.lt_or_eq with h' | h'
     · exact absurd ⟨h, h'⟩ hx
     · exact hs2 x h1 h'.symm
   · exact hs1 x h.symm h2
lemma jV (hd : d = 2 ∨ d = 3) {p : ℝ} (hp2 : 2 < p) (hp3 : p < 3) :
  ∃ m : ℝ, 0 < m /\ m <= p * (p + 2 - (d : ℝ)) /\
    (p - 2) * ((p - 2) + 2 - (d : ℝ)) + m <= p * (p + 2 - (d : ℝ)) /\
    (2 * (p - 2)) * (2 * (p - 2) + 2 - (d : ℝ)) + m <= p * (p + 2 - (d : ℝ)) /\
    p * (p + 2 - (d : ℝ)) + m <= (p + (p - 2) / 2) * (p + (p - 2) / 2 + 2 - (d : ℝ)) := by
 have hD : (2 : ℝ) <= d /\ (d : ℝ) <= 3 := by rcases hd with rfl | rfl <;> norm_num
 obtain ⟨h1, h2⟩ := hD
 generalize (d : ℝ) = D at h1 h2 ⊢
 have a0 : 0 < p * (p + 2 - D) := Wl (by linarith) (by linarith)
 have a1 : 0 < 2 * (2 * p - D) := by linarith
 have a2 : 0 < (4 - p) * (3 * p - 2 - D) := Wl (by linarith) (by linarith)
 have a3 : 0 < (p - 2) / 2 * (2 * p + (p - 2) / 2 + 2 - D) := Wl (by linarith) (by linarith)
 refine ⟨min (min (p * (p + 2 - D)) (2 * (2 * p - D))) (min ((4 - p) * (3 * p - 2 - D)) ((p - 2) / 2 * (2 * p + (p - 2) / 2 + 2 - D))), lt_min (lt_min a0 a1) (lt_min a2 a3), ?_, ?_, ?_, ?_⟩
 · exact (min_le_left _ _).trans (min_le_left _ _)
 · have := (min_le_left (min (p * (p + 2 - D)) (2 * (2 * p - D))) (min ((4 - p) * (3 * p - 2 - D)) ((p - 2) / 2 * (2 * p + (p - 2) / 2 + 2 - D)))).trans (min_le_right _ _)
   nlinarith
 · have := (min_le_right (min (p * (p + 2 - D)) (2 * (2 * p - D))) (min ((4 - p) * (3 * p - 2 - D)) ((p - 2) / 2 * (2 * p + (p - 2) / 2 + 2 - D)))).trans (min_le_left _ _)
   nlinarith
 · have := (min_le_right (min (p * (p + 2 - D)) (2 * (2 * p - D))) (min ((4 - p) * (3 * p - 2 - D)) ((p - 2) / 2 * (2 * p + (p - 2) / 2 + 2 - D)))).trans (min_le_right _ _)
   nlinarith
lemma qV {s Λ r R ρ : ℝ} (hs : 0 < s) (hΛ : 0 < Λ) (hr : 0 < r) (hR : Λ * r <= R)
  (hρ : R <= ρ) :
  0 < R ^ (s / 2) * ρ ^ (-(s / 2)) /\ R ^ (s / 2) * ρ ^ (-(s / 2)) <= 1 /\
    r ^ s * ρ ^ (-s) <= Λ ^ (-s) * (R ^ (s / 2) * ρ ^ (-(s / 2))) := by
 have hR0 : 0 < R := Wo (Wl hΛ hr) hR
 have hρ0 : 0 < ρ := Wo hR0 hρ
 have h1 : 0 < R ^ (s / 2) * ρ ^ (-(s / 2)) := by positivity
 have h2 : R ^ (s / 2) * ρ ^ (-(s / 2)) <= 1 := by
  calc R ^ (s / 2) * ρ ^ (-(s / 2)) <= ρ ^ (s / 2) * ρ ^ (-(s / 2)) := by gcongr
      _ = 1 := by rw [<- Qm hρ0]; simp
 refine ⟨h1, h2, ?_⟩
 have h3 : r ^ s <= Λ ^ (-s) * R ^ s := by
  have h4 : (Λ * r) ^ s <= R ^ s := QP (by positivity) hR hs.le
  rw [Wc hΛ.le hr.le] at h4
  have h5 : Λ ^ (-s) * Λ ^ s = 1 := by rw [<- Qm hΛ]; simp
  calc r ^ s = Λ ^ (-s) * (Λ ^ s * r ^ s) := by rw [<- QG, h5, one_mul]
      _ <= Λ ^ (-s) * R ^ s := by gcongr
 have e1 : R ^ s = R ^ (s / 2) * R ^ (s / 2) := by rw [<- Qm hR0]; congr 1; ring
 have e2 : ρ ^ (-s) = ρ ^ (-(s / 2)) * ρ ^ (-(s / 2)) := by rw [<- Qm hρ0]; congr 1; ring
 have h0 : 0 <= Λ ^ (-s) := by positivity
 calc r ^ s * ρ ^ (-s) <= Λ ^ (-s) * R ^ s * ρ ^ (-s) := by gcongr
  _ = Λ ^ (-s) * ((R ^ (s / 2) * ρ ^ (-(s / 2))) * (R ^ (s / 2) * ρ ^ (-(s / 2)))) := by
      rw [e1, e2]; ring
  _ <= Λ ^ (-s) * ((R ^ (s / 2) * ρ ^ (-(s / 2))) * 1) := by gcongr
  _ = _ := by rw [mul_one]
lemma qf {A B W a b e t m : ℝ} (ha : 0 < a) (hb : 0 < b) (hm : 0 < m) (t0 : 0 < t)
  (t1 : t <= 1) (g3 : A + m <= B) (ht3 : e <= m / 4 * t) (hW1 : (A - e) * b <= W) :
  (2 * A - t * B) * (a * b) <= W * (a * (2 - t)) - m / 2 * t * (a * b) := by
 have h1 : (A - e) * b * (a * (2 - t)) <= W * (a * (2 - t)) := Qd hW1 (Qk ha.le (by linarith))
 have h2 : e * (2 - t) <= m / 2 * t := by
  have h3 : e * (2 - t) <= m / 4 * t * (2 - t) := Qd ht3 (by linarith)
  have h4 : 0 <= m * t * t := by positivity
  linarith
 have h5 : t * (A + m) <= t * B := Qb g3 t0.le
 have h6 : 0 <= ((A - e) * (2 - t) - m / 2 * t - (2 * A - t * B)) * (a * b) := Qk (by linarith) (Wl ha hb).le
 linear_combination h1 + h6
lemma Ub (hd : d = 2 ∨ d = 3) {C : ℝ} (hC : 0 <= C) :
  ∃ Λ c : ℝ, 2 <= Λ /\ 0 < c /\ ∀ (x y : Qc d) (r W : ℝ), 0 < r -> Λ * r <= ‖y - x‖ ->
    2 * lam d / ‖y - x‖ ^ 2 - 4 * C * r ^ ss d * ‖y - x‖ ^ (-Qa d) <= W ->
    0 < W /\
    (Qp (fun z => ‖z - x‖ ^ (-ss d)) y <= W * ‖y - x‖ ^ (-ss d) - c * ‖y - x‖ ^ (-Qa d)) /\
    (Qp (fun z => ‖z - x‖ ^ (-(2 * ss d))) y <= W * ‖y - x‖ ^ (-(2 * ss d)) - c * ‖y - x‖ ^ (-(2 * ss d) - 2)) /\
    ∀ R : ℝ, Λ * r <= R -> R <= ‖y - x‖ ->
      Qp (NN d R x) y <= W * NN d R x y - c * R ^ (ss d / 2) * ‖y - x‖ ^ (-Qa d - ss d / 2 - 2) /\
        ‖y - x‖ ^ (-Qa d) <= NN d R x y /\
        NN d R x y <= 2 * ‖y - x‖ ^ (-Qa d) := by
 obtain ⟨hp, hp2, hp3⟩ := H3.Z9 hd
 have hNN : ∀ (R : ℝ) (x : Qc d), NN d R x = fun z => 2 * ‖z - x‖ ^ (-Qa d) + (-(R ^ (ss d / 2))) * ‖z - x‖ ^ (-(Qa d + ss d / 2)) := by
  intro R x
  funext z
  unfold NN
  rw [show -Qa d - ss d / 2 = -(Qa d + ss d / 2) by ring]
  ring
 have hlam : 2 * lam d = Qa d * (Qa d + 2 - (d : ℝ)) := by
  unfold lam
  linarith
 obtain ⟨m, hm, g0, g1, g2, g3⟩ := jV hd hp2 hp3
 have hss : ss d = Qa d - 2 := rfl
 rw [<- hss] at g1 g2 g3
 have hs : 0 < ss d := by rw [hss]; linarith
 simp only [hNN]
 rw [hlam]
 have hps : Qa d = ss d + 2 := by rw [hss]; ring
 clear hNN hlam hss hp
 generalize Qa d = p at *
 generalize ss d = s at *
 obtain ⟨A, hA⟩ : ∃ A : ℝ, A = p * (p + 2 - (d : ℝ)) := ⟨_, rfl⟩
 rw [<- hA] at g0 g1 g2 g3 ⊢
 have hlim : Qq (fun Λ : ℝ => 4 * C * Λ ^ (-s)) atTop (𝓝 0) := by simpa using (WG hs).const_mul (4 * C)
 obtain ⟨Λ, hΛm, hΛ2⟩ := ((hlim.eventually_lt_const (show 0 < m / 4 by linarith)).and (Q7 2)).exists
 have hΛ0 : 0 < Λ := by linarith
 refine ⟨Λ, m / 2, hΛ2, by linarith, ?_⟩
 intro x y r W hr hy hW
 have hρ : 0 < ‖y - x‖ := Wo (Wl hΛ0 hr) hy
 have hne : y ≠ x := H3.Ya hρ le_rfl
 have hadd : ∀ a b : ℝ, ‖y - x‖ ^ (a + b) = ‖y - x‖ ^ a * ‖y - x‖ ^ b := fun a b => Qm hρ a b
 have hb : 0 < ‖y - x‖ ^ (-2 : ℝ) := by positivity
 have e2 : ∀ q : ℝ, ‖y - x‖ ^ (-q - 2) = ‖y - x‖ ^ (-q) * ‖y - x‖ ^ (-2 : ℝ) := by
  intro q
  rw [<- hadd]
  congr 1
 have ep : ‖y - x‖ ^ (-p) = ‖y - x‖ ^ (-s) * ‖y - x‖ ^ (-2 : ℝ) := by
  rw [<- hadd, hps]
  congr 1
  ring
 have hE : r ^ s * ‖y - x‖ ^ (-s) <= Λ ^ (-s) := by
  obtain ⟨h1, h2, h3⟩ := qV hs hΛ0 hr hy le_rfl
  have h0 : 0 <= Λ ^ (-s) := by positivity
  nlinarith
 rw [H3.Yr _ _ hρ.le] at hW
 have hW1 : (A - 4 * C * (r ^ s * ‖y - x‖ ^ (-s))) * ‖y - x‖ ^ (-2 : ℝ) <= W := by
  refine le_trans (le_of_eq ?_) hW
  rw [ep]
  ring
 have hW2 : (A - m / 4) * ‖y - x‖ ^ (-2 : ℝ) <= W := by
  refine le_trans ?_ hW1
  have : 4 * C * (r ^ s * ‖y - x‖ ^ (-s)) <= 4 * C * Λ ^ (-s) := by gcongr
  exact Qd (by linarith) hb.le
 have hpow : ∀ q : ℝ, q * (q + 2 - (d : ℝ)) + m <= A ->
      Qp (fun z : Qc d => ‖z - x‖ ^ (-q)) y <= W * ‖y - x‖ ^ (-q) - m / 2 * ‖y - x‖ ^ (-q - 2) := by
  intro q hq
  rw [H3.Yb x q hne, e2 q]
  have hq0 : 0 < ‖y - x‖ ^ (-q) := by positivity
  have h1 := Qd hW2 hq0.le
  have h2 : 0 <= (A - q * (q + 2 - (d : ℝ)) - 3 * m / 4) * (‖y - x‖ ^ (-q) * ‖y - x‖ ^ (-2 : ℝ)) := Qk (by linarith) (by positivity)
  nlinarith
 refine ⟨Wo (Wl (by linarith) hb) hW2, ?_, hpow _ g2, ?_⟩
 · have h := hpow s g1
   rwa [e2 s, <- ep] at h
 · intro R hR1 hR2
   obtain ⟨t0, t1, t2⟩ := qV hs hΛ0 hr hR1 hR2
   have eq1 : ‖y - x‖ ^ (-(p + s / 2)) = ‖y - x‖ ^ (-p) * ‖y - x‖ ^ (-(s / 2)) := by
      rw [<- hadd]
      congr 1
      ring
   rw [show -p - s / 2 - 2 = -(p + s / 2) - 2 by ring,
      H3.Yd (H3.Z8 x (-p) hne) (H3.Z8 x (-(p + s / 2)) hne),
      H3.Yb x p hne, H3.Yb x (p + s / 2) hne, e2 p,
      e2 (p + s / 2), eq1, <- hA]
   have ha : 0 < ‖y - x‖ ^ (-p) := by positivity
   have ht3 : 4 * C * (r ^ s * ‖y - x‖ ^ (-s)) <= m / 4 * (R ^ (s / 2) * ‖y - x‖ ^ (-(s / 2))) := by
      calc 4 * C * (r ^ s * ‖y - x‖ ^ (-s)) <= 4 * C * (Λ ^ (-s) * (R ^ (s / 2) * ‖y - x‖ ^ (-(s / 2)))) := by gcongr
       _ = (4 * C * Λ ^ (-s)) * (R ^ (s / 2) * ‖y - x‖ ^ (-(s / 2))) := by ring
       _ <= _ := by gcongr
   clear ep hE hW hW2 hpow hadd e2 eq1 hlim t2
   generalize (p + s / 2) * (p + s / 2 + 2 - (d : ℝ)) = B at *
   generalize 4 * C * (r ^ s * ‖y - x‖ ^ (-s)) = e at *
   generalize ‖y - x‖ ^ (-p) = a at *
   generalize ‖y - x‖ ^ (-2 : ℝ) = b at *
   obtain ⟨t, ht⟩ : ∃ t : ℝ, t = R ^ (s / 2) * ‖y - x‖ ^ (-(s / 2)) := ⟨_, rfl⟩
   rw [<- ht] at t0 t1 ht3
   have f1 : 2 * a + -R ^ (s / 2) * (a * ‖y - x‖ ^ (-(s / 2))) = a * (2 - t) := by rw [ht]; ring
   have f2 : 2 * (A * (a * b)) + -R ^ (s / 2) * (B * (a * ‖y - x‖ ^ (-(s / 2)) * b)) = (2 * A - t * B) * (a * b) := by rw [ht]; ring
   have f3 : m / 2 * R ^ (s / 2) * (a * ‖y - x‖ ^ (-(s / 2)) * b) = m / 2 * t * (a * b) := by rw [ht]; ring
   rw [f1, f2, f3]
   have hta : t * a <= 1 * a := Qd t1 ha.le
   have hta0 : 0 < t * a := Wl t0 ha
   refine ⟨?_, by linarith, by linarith⟩
   exact qf ha hb hm t0 t1 g3 ht3 hW1
end T7
namespace T
open Cap
lemma Xa {U : Set (Qc d)} (hU : IsOpen U) {G B W S : Qc d -> ℝ}
 (hG : ContDiffOn ℝ 2 G U) (hB : ContDiffOn ℝ 2 B U) (hW : ∀ x ∈ U, 0 < W x)
 (hLG : ∀ x ∈ U, B x < G x -> W x * G x - S x <= Qp G x)
 (hLB : ∀ x ∈ U, Qp B x <= W x * B x - S x)
 (hbd : ∀ ε : ℝ, 0 < ε -> ∃ K : Set (Qc d), K ⊆ U /\ IsCompact K /\ ∀ x ∈ U, x ∉ K -> G x <= B x + ε) :
 ∀ x ∈ U, G x <= B x := T7.Xa hU hG hB hW hLG hLB hbd
lemma JB {x1 : Qc d} {R1 R2 : ℝ} {G B W S : Qc d -> ℝ}
 (hG : ∀ x, R1 <= ‖x - x1‖ -> ‖x - x1‖ <= R2 -> ContDiffAt ℝ 2 G x)
 (hB : ∀ x, R1 <= ‖x - x1‖ -> ‖x - x1‖ <= R2 -> ContDiffAt ℝ 2 B x)
 (hW : ∀ x, R1 < ‖x - x1‖ -> ‖x - x1‖ < R2 -> 0 < W x)
 (hLG : ∀ x, R1 < ‖x - x1‖ -> ‖x - x1‖ < R2 -> B x < G x -> W x * G x - S x <= Qp G x)
 (hLB : ∀ x, R1 < ‖x - x1‖ -> ‖x - x1‖ < R2 -> Qp B x <= W x * B x - S x)
 (hs : ∀ x, (‖x - x1‖ = R1 ∨ ‖x - x1‖ = R2) -> G x <= B x) :
 ∀ x, R1 <= ‖x - x1‖ -> ‖x - x1‖ <= R2 -> G x <= B x := T7.JB hG hB hW hLG hLB hs
lemma Js {x1 x2 : Qc d} {R1 R2 : ℝ} {G B W S : Qc d -> ℝ}
 (hG : ∀ x, R1 <= ‖x - x1‖ -> R2 <= ‖x - x2‖ -> ContDiffAt ℝ 2 G x)
 (hB : ∀ x, R1 <= ‖x - x1‖ -> R2 <= ‖x - x2‖ -> ContDiffAt ℝ 2 B x)
 (hW : ∀ x, R1 < ‖x - x1‖ -> R2 < ‖x - x2‖ -> 0 < W x)
 (hLG : ∀ x, R1 < ‖x - x1‖ -> R2 < ‖x - x2‖ -> B x < G x -> W x * G x - S x <= Qp G x)
 (hLB : ∀ x, R1 < ‖x - x1‖ -> R2 < ‖x - x2‖ -> Qp B x <= W x * B x - S x)
 (hs1 : ∀ x, ‖x - x1‖ = R1 -> R2 <= ‖x - x2‖ -> G x <= B x)
 (hs2 : ∀ x, R1 <= ‖x - x1‖ -> ‖x - x2‖ = R2 -> G x <= B x)
 (hinf : ∀ ε : ℝ, 0 < ε -> ∀ᶠ x in Qn (Qc d), G x <= B x + ε) :
 ∀ x, R1 <= ‖x - x1‖ -> R2 <= ‖x - x2‖ -> G x <= B x := T7.Js hG hB hW hLG hLB hs1 hs2 hinf
lemma Ub (hd : d = 2 ∨ d = 3) {C : ℝ} (hC : 0 <= C) :
 ∃ Λ c : ℝ, 2 <= Λ /\ 0 < c /\ ∀ (x y : Qc d) (r W : ℝ), 0 < r -> Λ * r <= ‖y - x‖ ->
   2 * lam d / ‖y - x‖ ^ 2 - 4 * C * r ^ ss d * ‖y - x‖ ^ (-Qa d) <= W ->
   0 < W /\
   (Qp (fun z => ‖z - x‖ ^ (-ss d)) y <= W * ‖y - x‖ ^ (-ss d) - c * ‖y - x‖ ^ (-Qa d)) /\
   (Qp (fun z => ‖z - x‖ ^ (-(2 * ss d))) y <= W * ‖y - x‖ ^ (-(2 * ss d)) - c * ‖y - x‖ ^ (-(2 * ss d) - 2)) /\
   ∀ R : ℝ, Λ * r <= R -> R <= ‖y - x‖ ->
     Qp (NN d R x) y <= W * NN d R x y - c * R ^ (ss d / 2) * ‖y - x‖ ^ (-Qa d - ss d / 2 - 2) /\
       ‖y - x‖ ^ (-Qa d) <= NN d R x y /\
       NN d R x y <= 2 * ‖y - x‖ ^ (-Qa d) := T7.Ub hd hC
end T
namespace T8
open Cap T
lemma Xk {u : Qc d -> ℝ} {ε : ℝ}
  (h : ∀ᶠ x in Qn (Qc d), u x <= ε) :
  ∃ K : Set (Qc d), IsCompact K /\ ∀ x, x ∉ K -> u x <= ε := by
 have h2 : Ki {x | u x <= ε}ᶜ := by
  rw [W5, compl_compl]
  exact h
 refine ⟨closure {x | u x <= ε}ᶜ, h2.isCompact_closure, fun y hy => ?_⟩
 by_contra hc
 exact hy (subset_closure hc)
lemma VB {u : Qc d -> ℝ} (hu : ContDiff ℝ 2 u)
  (hinf : ∀ ε : ℝ, 0 < ε -> ∀ᶠ x in Qn (Qc d), u x <= ε)
  (hL : ∀ x, 0 < u x -> 0 < Qp u x) : ∀ x, u x <= 0 := by
 intro x1
 by_contra hcon
 have hlt : 0 < u x1 := not_le.1 hcon
 obtain ⟨K, hKc, hK⟩ := Xk (hinf (u x1 / 2) (by linarith))
 have hx1K : x1 ∈ K := by
  by_contra hn
  have := hK x1 hn
  linarith
 obtain ⟨x0, hx0K, hx0⟩ := hKc.exists_isMaxOn ⟨x1, hx1K⟩ hu.continuous.continuousOn
 have hge : u x1 <= u x0 := hx0 hx1K
 have hmax : IsLocalMax u x0 := by
  refine Filter.Eventually.of_forall fun y => ?_
  by_cases hyK : y ∈ K
  · exact hx0 hyK
  · have := hK y hyK
    linarith
 have h1 := H2.Yh hu.contDiffAt hmax
 have h2 := hL x0 (by linarith)
 linarith
lemma Xr {f g : Qc d -> ℝ} {x : Qc d}
  (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
  Qp (fun y => f y + g y) x = Qp f x + Qp g x := by
 have h := H3.Yd hf hg 1 1
 simpa using h
lemma UC {f1 f2 v1 v2 v : Qc d -> ℝ} (h1 : ∀ x, 0 <= f1 x) (h2 : ∀ x, 0 <= f2 x)
  (hv1 : Sol f1 v1) (hv2 : Sol f2 v2) (hv : Sol (fun x => f1 x + f2 x) v) :
  ∀ x, v1 x <= v x /\ v2 x <= v x /\ v x <= v1 x + v2 x := by
 intro x
 refine ⟨H4.YJ hv1 hv (fun x => by linarith [h2 x]) x, H4.YJ hv2 hv (fun x => by linarith [h1 x]) x, ?_⟩
 refine H2.Jz (g := fun x => 2 * (f1 x + f2 x)) (w := fun x => v1 x + v2 x) isOpen_univ
  hv.1.contDiffOn (hv1.1.add hv2.1).contDiffOn
  (fun x _ => WP (hv1.2.1 x) (hv2.2.1 x)) (fun x _ => (hv.2.2.2 x).ge) (fun x _ => ?_)
  (fun ε hε => ?_) x (Set.mem_univ x)
 · rw [Xr hv1.1.contDiffAt hv2.1.contDiffAt, hv1.2.2.2 x, hv2.2.2.2 x]
   nlinarith [Qk (hv1.2.1 x) (hv2.2.1 x)]
 · obtain ⟨K, hKc, hK⟩ := Xk ((hv.2.2.1.eventually (gt_mem_nhds hε)).mono fun _ h => le_of_lt h)
   refine ⟨K, Set.subset_univ _, hKc, fun y _ hy => ?_⟩
   linarith [hK y hy, hv1.2.1 y, hv2.2.1 y]
lemma Yv {C r : ℝ} {x y : Qc d} {f v : Qc d -> ℝ} (h : YW C r x f v)
  (hy : 2 * r <= ‖y - x‖) :
  lam d / ‖y - x‖ ^ 2 - C * r ^ ss d * ‖y - x‖ ^ (-Qa d) <= v y /\
  v y <= lam d / ‖y - x‖ ^ 2 + C * r ^ ss d * ‖y - x‖ ^ (-Qa d) := by
 have := abs_le.1 (h.2.2.2 y hy)
 constructor <;> linarith
lemma ka (hd : d = 2 ∨ d = 3) {C r R : ℝ} {x y : Qc d} {f v : Qc d -> ℝ} (h : YW C r x f v) (hR : 0 < R) (hy : R + r <= ‖y - x‖) : v y <= 24 / R ^ 2 := by
 refine H4.JQ (by omega) hR (O := Qe x r) ?_ h.2.1 h.2.2.1
 refine Zq ?_
 rwa [dist_eq_norm]
lemma Jm (hd : d = 2 ∨ d = 3) : 0 < lam d := by rcases hd with rfl | rfl <;> norm_num [lam]
lemma Y7 (hd : d = 2 ∨ d = 3) : 0 < ss d := by
 have := (H3.Z9 hd).2.1
 simp only [ss]; linarith
lemma J8 (x : Qc d) (A t : ℝ) {y : Qc d} (hy : y ≠ x) : Qp (fun z => A * ‖z - x‖ ^ t) y = A * Qp (fun z => ‖z - x‖ ^ t) y := H3.Yj (H3.Z8 x t hy) A
lemma Yw {x y : Qc d} (h : 0 < ‖y - x‖) : y ≠ x := sub_ne_zero.1 (Wt.1 h)
lemma Xb (hd : d = 2 ∨ d = 3) {C : ℝ} (hC : 0 <= C)
  (r : ℝ) (x1 : Qc d) (f v1 f' v1' k vk v v' : Qc d -> ℝ) (hr : 0 < r)
  (h : YW C r x1 f v1) (h' : YW C r x1 f' v1') (hk : ∀ x, 0 <= k x) (hvk : Sol k vk)
  (hv : Sol (fun x => f x + k x) v) (hv' : Sol (fun x => f' x + k x) v') :
  ∀ y, 2 * r <= ‖y - x1‖ ->
    v y - v' y <= (2 * C + 2 ^ ss d * lam d + 1) * r ^ ss d
      * ‖y - x1‖ ^ (-Qa d) := by
 obtain ⟨hp1, hp2, hp3⟩ := H3.Z9 hd
 have hl := Jm hd
 set C' := 2 * C + 2 ^ ss d * lam d + 1 with hC'
 have h2s : (0:ℝ) < 2 ^ ss d := Qh (by norm_num) _
 have hrs : 0 < r ^ ss d := Qh hr _
 have hC2 : 2 * C <= C' := by rw [hC']; nlinarith [Wl h2s hl]
 have hZ : ∀ x : Qc d, 0 <= C' * r ^ ss d * ‖x - x1‖ ^ (-Qa d) := fun x => Qk (Qk (by linarith) hrs.le) (Qt (QT _) _)
 have main := H3.Yi x1 (ρ := 2 * r) (v := v) (g := fun x => 2 * k x)
  (w := fun x => v' x + C' * r ^ ss d * ‖x - x1‖ ^ (-Qa d))
  (fun x _ => hv.1.contDiffAt)
  (fun x hx => hv'.1.contDiffAt.add (Qu.mul (H3.Z8 x1 _ (Yw (by linarith)))))
  (fun x _ => WP (hv'.2.1 x) (hZ x))
  (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_) (fun ε hε => ?_)
 · intro y hy
   have := main y hy
   linarith
 · have hf0 : f x = 0 := h.2.1 x (by rw [W2, dist_eq_norm]; linarith)
   rw [hv.2.2.2 x]; simp only [hf0]; linarith
 · have hx0 : 0 < ‖x - x1‖ := by linarith
   have hf0 : f' x = 0 := h'.2.1 x (by rw [W2, dist_eq_norm]; linarith)
   rw [Xr hv'.1.contDiffAt (Qu.mul (H3.Z8 x1 _ (Yw hx0))), J8 x1 _ _ (Yw hx0), H3.Yb x1 _ (Yw hx0), hp1, hv'.2.2.2 x]
   simp only [hf0]
   have hb := (Yv h' hx.le).1
   have hm := (UC h'.1.2.2 hk h'.2.2.1 hvk hv' x).1
   have hZx := hZ x
   have e1 : ‖x - x1‖ ^ (-Qa d - 2) = ‖x - x1‖ ^ (-Qa d) / ‖x - x1‖ ^ 2 := by rw [WV hx0, Wb]
   rw [e1]
   have hq : 0 <= r ^ ss d * ‖x - x1‖ ^ (-Qa d) := Qk hrs.le (Qt hx0.le _)
   have key : 0 <= 2 * v' x + C' * r ^ ss d * ‖x - x1‖ ^ (-Qa d) - 2 * (lam d / ‖x - x1‖ ^ 2) := by nlinarith [Qd hC2 hq]
   have e2 : C' * r ^ ss d * (4 * (4 - (d:ℝ)) * (‖x - x1‖ ^ (-Qa d) / ‖x - x1‖ ^ 2)) = 2 * (lam d / ‖x - x1‖ ^ 2) * (C' * r ^ ss d * ‖x - x1‖ ^ (-Qa d)) := by simp only [lam]; ring
   rw [e2]
   nlinarith [Qk key hZx]
 · have hv1 := (Yv h hx.ge).2
   have a1 := (UC h.1.2.2 hk h.2.2.1 hvk hv x).2.2
   have a2 := (UC h'.1.2.2 hk h'.2.2.1 hvk hv' x).2.1
   rw [hx] at hv1 ⊢
   have hR : 0 < 2 * r := by linarith
   have e1 : lam d / (2 * r) ^ 2 = 2 ^ ss d * lam d * r ^ ss d * (2 * r) ^ (-Qa d) := by
      have : (2 * r) ^ (-(2:ℝ)) = 2 ^ ss d * r ^ ss d * (2 * r) ^ (-Qa d) := by
       rw [<- Wc (by norm_num) hr.le, <- Qm hR]
       congr 1; simp only [ss]; ring
      rw [H3.Yr _ _ hR.le, this]; ring
   rw [e1] at hv1
   have hq : 0 <= r ^ ss d * (2 * r) ^ (-Qa d) := Qk hrs.le (Qt hR.le _)
   rw [hC']
   nlinarith [Qk hC hq]
 · refine (hv.2.2.1.eventually (gt_mem_nhds hε)).mono fun x hx => ?_
   have := hv'.2.1 x
   have := hZ x
   linarith
lemma JN (hd : d = 2 ∨ d = 3) {C : ℝ} (hC : 0 <= C) :
  ∃ C' : ℝ, 0 < C' /\ ∀ (r : ℝ) (x1 : Qc d) (f v1 f' v1' k vk v v' : Qc d -> ℝ), 0 < r ->
    YW C r x1 f v1 -> YW C r x1 f' v1' -> (∀ x, 0 <= k x) -> Sol k vk ->
    Sol (fun x => f x + k x) v -> Sol (fun x => f' x + k x) v' ->
    ∀ y, 2 * r <= ‖y - x1‖ ->
      |v y - v' y| <= C' * r ^ ss d * ‖y - x1‖ ^ (-Qa d) := by
 refine ⟨2 * C + 2 ^ ss d * lam d + 1, ?_, ?_⟩
 · have := Wl (Qh (by norm_num : (0:ℝ) < 2) (ss d)) (Jm hd)
   linarith
 · intro r x1 f v1 f' v1' k vk v v' hr h h' hk hvk hv hv' y hy
   refine abs_le.2 ⟨?_, Xb hd hC r x1 f v1 f' v1' k vk v v' hr h h' hk hvk hv hv' y hy⟩
   have := Xb hd hC r x1 f' v1' f v1 k vk v' v hr h' h hk hvk hv' hv y hy
   linarith
lemma qq {C r : ℝ} {x y : Qc d} {f g v w : Qc d -> ℝ} (h : YW C r x f v)
  (h' : YW C r x g w) (hy : 2 * r <= ‖y - x‖) :
  w y - v y <= 2 * C * r ^ ss d * ‖y - x‖ ^ (-Qa d) := by
 have h1 := (Yv h hy).1
 have h2 := (Yv h' hy).2
 linarith
lemma U9 {ρ : ℝ} (hρ : 0 < ρ) : ρ ^ (-Qa d) = ρ ^ (-(2:ℝ)) * ρ ^ (-ss d) := by
 rw [<- Qm hρ]
 congr 1; simp only [ss]; ring
lemma U6 {δ : ℝ} (hδ : 0 < δ) : (δ / 4) ^ (-(2:ℝ)) = 16 * δ ^ (-(2:ℝ)) := by
 rw [QJ (by linarith), QJ hδ.le, Wb, Wb]
 field_simp; norm_num
lemma YV {δ : ℝ} (hδ : 0 < δ) : (δ / 2) ^ (-(2:ℝ)) = 4 * δ ^ (-(2:ℝ)) := by
 rw [QJ (by linarith), QJ hδ.le, Wb, Wb]
 field_simp; norm_num
lemma tri (x1 x2 y : Qc d) : ‖x1 - x2‖ <= ‖y - x1‖ + ‖y - x2‖ := by
 have := norm_sub_le (y - x2) (y - x1)
 have e : (y - x2) - (y - x1) = x1 - x2 := by abel
 rw [e] at this; linarith
lemma zn (hd : d = 2 ∨ d = 3) {C r : ℝ} {x1 x2 : Qc d} {f2 v2 : Qc d -> ℝ}
  (hN2 : YW C r x2 f2 v2) (h4 : 4 * r <= ‖x1 - x2‖) (hδ : 0 < ‖x1 - x2‖) (y : Qc d)
  (hy : ‖y - x1‖ <= ‖x1 - x2‖ / 2) : v2 y <= 384 * ‖x1 - x2‖ ^ (-(2:ℝ)) := by
 have htri := tri x1 x2 y
 have := ka hd (y := y) (R := ‖x1 - x2‖ / 4) hN2 (by linarith) (by linarith)
 rw [H3.Yr _ _ (by linarith), U6 hδ] at this
 linarith
lemma kG {C C' c D R P L W q : ℝ} (hD : 0 <= D) (hR : 0 <= R) (hP : 0 <= P) (hC' : 0 <= C')
  (hc : 1536 * C <= C' * c) (h : L <= W * q - c * P) :
  (C' * D * R) * L <= W * ((C' * D * R) * q) - 2 * (384 * D) * (2 * C * R * P) := by
 have h1 := Qb h (Qk (Qk hC' hD) hR)
 have h2 := Qd hc (Qk (Qk hD hR) hP)
 linarith
lemma kR {s Λ r ρ : ℝ} (hΛ : 0 < Λ) (hr : 0 < r) (hρ : ρ = Λ * r) : r ^ s * ρ ^ (-s) * Λ ^ s = 1 := by
 have h1 : 0 < Λ ^ s := Qh hΛ _
 have h2 : 0 < r ^ s := Qh hr _
 rw [hρ, Wc hΛ.le hr.le, QJ hΛ.le, QJ hr.le]
 field_simp
lemma q5 {s Λ r ρ A K : ℝ} (hΛ : 0 < Λ) (hr : 0 < r) (hρ : ρ = Λ * r) (hK : A * Λ ^ s <= K) : A <= K * (r ^ s * ρ ^ (-s)) := by
 have hρ0 : 0 < ρ := by rw [hρ]; positivity
 have h1 := kR (s := s) hΛ hr hρ
 have h2 : 0 <= r ^ s * ρ ^ (-s) := Qk (Qt hr.le _) (Qt hρ0.le _)
 calc A = (A * Λ ^ s) * (r ^ s * ρ ^ (-s)) := by linear_combination (-A) * h1
  _ <= _ := Qd hK h2
lemma V7 {s r δ R : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hR : 0 < R) (h : R ^ 2 = r * δ) : r ^ s = (r / δ) ^ (s / 2) * R ^ s := by
 have e1 : R ^ s = (R ^ 2) ^ (s / 2) := by
  rw [<- Q5, <- Q3 hR.le]
  congr 1; push_cast; ring
 have e2 : r ^ s = (r ^ 2) ^ (s / 2) := by
  rw [<- Q5, <- Q3 hr.le]
  congr 1; push_cast; ring
 rw [e1, e2, <- Wc (div_pos hr hδ).le (by positivity), h]
 congr 1
 field_simp
lemma VK {s p r δ R ρ : ℝ} (hs : 0 < s) (hp : p = s + 2) (hr : 0 < r) (hδ : 0 < δ)
  (hR : 0 < R) (h : R ^ 2 = r * δ) (hρ : R <= ρ) :
  r ^ s * ρ ^ (-p) * ρ ^ (-p) <= (r / δ) ^ (s / 2) * (R ^ (s / 2) * ρ ^ (-p - s / 2 - 2)) := by
 have hρ0 : 0 < ρ := Wo hR hρ
 have e1 : ρ ^ (-p) * ρ ^ (-p) = ρ ^ (-p - s / 2 - 2) * ρ ^ (-(s / 2)) := by
  rw [<- Qm hρ0, <- Qm hρ0]
  congr 1; rw [hp]; ring
 have e2 : R ^ s = R ^ (s / 2) * R ^ (s / 2) := by rw [<- Qm hR]; congr 1; ring
 have h1 : R ^ (s / 2) * ρ ^ (-(s / 2)) <= 1 := by
  rw [QJ hρ0.le, <- WE]
  exact (div_le_one (Qh hρ0 _)).2 (QP hR.le hρ (by linarith))
 have hX : 0 <= (r / δ) ^ (s / 2) * (R ^ (s / 2) * ρ ^ (-p - s / 2 - 2)) := by positivity
 calc r ^ s * ρ ^ (-p) * ρ ^ (-p) = r ^ s * (ρ ^ (-p) * ρ ^ (-p)) := by ring
  _ = ((r / δ) ^ (s / 2) * (R ^ (s / 2) * ρ ^ (-p - s / 2 - 2)))
      * (R ^ (s / 2) * ρ ^ (-(s / 2))) := by
    rw [e1, V7 hr hδ hR h, e2]; ring
  _ <= _ := Q4 hX h1
lemma qX {Λa Λb r δ : ℝ} (ha : 2 <= Λa) (hb : 2 <= Λb) (hr : 0 < r)
  (hδ : (Λa + Λb) ^ 2 * r <= δ) :
  0 < δ /\ 16 * r <= δ /\ 2 * (Λb * r) <= δ /\ Λa * r <= δ /\ Λa * r <= QS (r * δ) /\
    Λb * r <= QS (r * δ) /\ QS (r * δ) <= δ / 2 /\ 0 < QS (r * δ) /\
    QS (r * δ) ^ 2 = r * δ /\ Λb * r <= (Λa + Λb) ^ 2 * r := by
 have h4 : 4 <= Λa + Λb := by linarith
 have h1 : 4 * (Λa + Λb) <= (Λa + Λb) ^ 2 := by nlinarith
 have h2 : 4 * (Λa + Λb) * r <= (Λa + Λb) ^ 2 * r := Qd h1 hr.le
 have h3 : 2 * r <= Λa * r := Qd ha hr.le
 have h3' : 2 * r <= Λb * r := Qd hb hr.le
 have hδ0 : 0 < δ := by linarith
 have h16 : 16 * r <= δ := by linarith
 have hR : (Λa + Λb) * r <= QS (r * δ) := by
  refine Kr ?_
  have := Qb hδ hr.le
  linarith
 refine ⟨hδ0, h16, by linarith, by linarith, by linarith, by linarith, ?_, Zv.2 (Wl hr hδ0), ZC (Wl hr hδ0).le, by linarith⟩
 refine KO.2 ⟨by linarith, ?_⟩
 have := Qd h16 hδ0.le
 have h5 : 0 < δ * δ := Wl hδ0 hδ0
 linarith
lemma qZ {p δ t : ℝ} (hp : 0 <= p) (hδ : 0 < δ) (ht : δ / 2 <= t) : t ^ (-p) <= 2 ^ p * δ ^ (-p) := by
 have h1 := QH (by linarith : 0 < δ / 2) ht (by linarith : -p <= 0)
 have e : (δ / 2) ^ (-p) = 2 ^ p * δ ^ (-p) := by
  rw [WX hδ.le (by norm_num), QJ (by norm_num : (0:ℝ) <= 2)]
  field_simp
 linarith
lemma zm {C C1 K c rs P1 P2 X Y T : ℝ} (hrs : 0 <= rs) (hC : 0 <= C) (hC1 : 0 <= C1)
  (hX : 0 <= X) (hY : 0 <= Y) (hT : 0 <= T)
  (sa : rs * P1 * P1 <= X) (sb : rs * P1 * P2 <= X + T * Y)
  (hK : 4 * C ^ 2 * C1 * (2 + T) <= K * c) :
  (2 * C1 * rs * (P1 + P2)) * (C * (2 * C * rs * P1)) <= K * c * rs * (X + Y) := by
 have hM : 0 <= 4 * C ^ 2 * C1 := by positivity
 have h1 := Qb (WU sa sb) (Qk hM hrs)
 have h2 := Qd hK (Qk hrs (WP hX hY))
 have h3 : 0 <= 4 * C ^ 2 * C1 * rs * (T * X) := by positivity
 have h4 : 0 <= 4 * C ^ 2 * C1 * rs * Y := by positivity
 linarith
lemma jH {p rs δ ρ1 ρ2 X : ℝ} (hp : 0 <= p) (hδ : 0 < δ) (hrs : 0 <= rs) (h1 : 0 < ρ1)
  (h2 : 0 < ρ2) (ht : δ <= ρ1 + ρ2) (hX : 0 <= X) (sa : rs * ρ1 ^ (-p) * ρ1 ^ (-p) <= X) :
  rs * ρ1 ^ (-p) * ρ2 ^ (-p) <= X + 2 ^ p * (rs * δ ^ (-p) * ρ2 ^ (-p)) := by
 have hP1 : 0 < ρ1 ^ (-p) := Qh h1 _
 have hP2 : 0 < ρ2 ^ (-p) := Qh h2 _
 have hδp : 0 < δ ^ (-p) := Qh hδ _
 have h2p : (0:ℝ) < 2 ^ p := Qh (by norm_num) _
 rcases le_total (δ / 2) ρ1 with hc1 | hc1
 · have := Qb (qZ hp hδ hc1) (Qk hrs hP2.le)
   linarith
 · have h3 : ρ2 ^ (-p) <= ρ1 ^ (-p) := QH h1 (by linarith) (by linarith)
   have h4 := Qb h3 (Qk hrs hP1.le)
   have h5 : 0 <= 2 ^ p * (rs * δ ^ (-p) * ρ2 ^ (-p)) := by positivity
   linarith
lemma qN {W c A1 A2 N1 L1 N2 L2 X' Y' : ℝ} (hA1 : 0 <= A1) (hA2 : 0 <= A2)
  (h1 : L1 <= W * N1 - X') (h2 : L2 <= W * N2 - c * Y') :
  A1 * L1 + A2 * L2 <= W * (A1 * N1 + A2 * N2) - (A1 * X' + A2 * (c * Y')) := by
 have h3 := Qb h1 hA1
 have h4 := Qb h2 hA2
 linarith
lemma kn {C C2 H H' a a' b' E E2 F K V : ℝ} (hC : 0 <= C) (hC2 : 0 <= C2) (hH : 0 <= H)
  (hHC : H <= C) (hH' : 0 <= H') (hHC' : H' <= C) (hE : 0 <= E)
  (u1 : a <= H * F + C * E) (d2 : H' * F - C * E <= b') (d3 : b' - a' <= C2 * E2) (hE2 : E2 <= E)
  (hK : 2 * C * (C + C2) <= K) (hV : K * E <= V) : H' * a - H * a' <= V := by
 have w1 := Qb hE2 hC2
 have u2 : H' * F - (C + C2) * E <= a' := by linarith
 have u3 := Qb u1 hH'
 have u4 := Qb u2 hH
 have u5 := Qd hHC' (Qk hC hE)
 have u6 := Qd hHC (Qk (WP hC hC2) hE)
 have u7 := Qd hK hE
 have u8 : 0 <= C * C2 * E := by positivity
 linarith
end T8
namespace T
open Cap
lemma JN (hd : d = 2 ∨ d = 3) {C : ℝ} (hC : 0 <= C) :
 ∃ C' : ℝ, 0 < C' /\ ∀ (r : ℝ) (x1 : Qc d) (f v1 f' v1' k vk v v' : Qc d -> ℝ), 0 < r ->
   YW C r x1 f v1 -> YW C r x1 f' v1' -> (∀ x, 0 <= k x) -> Sol k vk ->
   Sol (fun x => f x + k x) v -> Sol (fun x => f' x + k x) v' ->
   ∀ y, 2 * r <= ‖y - x1‖ ->
     |v y - v' y| <= C' * r ^ ss d * ‖y - x1‖ ^ (-Qa d) := T8.JN hd hC
end T
namespace T9
open Cap T
lemma YV {δ a p : ℝ} (hδ : 0 < δ) (hp0 : 0 <= p) (hp : p <= 3) (h : δ / 2 <= a) : a ^ (-p) <= 8 * δ ^ (-p) := by
 have h1 : a ^ (-p) <= (δ / 2) ^ (-p) := QH (by positivity) h (by linarith)
 have h2 : (δ / 2) ^ (-p) = δ ^ (-p) * 2 ^ p := by
  rw [WX hδ.le (by norm_num), QJ (by norm_num : (0:ℝ) <= 2), div_inv_eq_mul]
 have h3 : (2:ℝ) ^ p <= 8 := by
  calc (2:ℝ) ^ p <= 2 ^ (3:ℝ) := QY (by norm_num) hp
      _ = 8 := by norm_num
 have h4 := Qh hδ (-p)
 rw [h2] at h1
 nlinarith
lemma U5 {δ a b p : ℝ} (hδ : 0 < δ) (ha : 0 < a) (hb : 0 < b) (hp0 : 0 <= p) (hp : p <= 3)
  (h : δ <= a + b) :
  a ^ (-p) * b ^ (-p) <= 8 * δ ^ (-p) * (a ^ (-p) + b ^ (-p)) := by
 have hA := Qh ha (-p)
 have hB := Qh hb (-p)
 have hD := Qh hδ (-p)
 have hDA := Wl hD hA
 have hDB := Wl hD hB
 rcases le_total a b with hab | hab
 · have h1 := Qb (YV hδ hp0 hp (by linarith : δ / 2 <= b)) hA.le
   nlinarith
 · have h1 := Qb (YV hδ hp0 hp (by linarith : δ / 2 <= a)) hB.le
   nlinarith
lemma J3 {r s : ℝ} (hr : 0 < r) : r ^ (2 * s) = r ^ s * r ^ s := by rw [two_mul, Qm hr]
lemma qo {r Λ s : ℝ} (hr : 0 < r) (hΛ : 1 <= Λ) (hs : s <= 1) : r ^ s <= Λ * (r ^ (2 * s) * (Λ * r) ^ (-s)) := by
 have hL : 0 < Λ := by linarith
 have h1 : r ^ (2 * s) * (Λ * r) ^ (-s) = r ^ s * Λ ^ (-s) := by
  rw [Wc hL.le hr.le, mul_comm (Λ ^ (-s)), <- QG, <- Qm hr]
  congr 2; ring
 have h2 : 1 <= Λ * Λ ^ (-s) := by
  calc (1:ℝ) = Λ ^ (0:ℝ) := (W0 _).symm
      _ <= Λ ^ (1 + -s) := QY hΛ (by linarith)
      _ = Λ * Λ ^ (-s) := by rw [Qm hL, W6]
 have h3 := Qh hr s
 rw [h1]
 nlinarith
lemma kU {r δ s : ℝ} (hr : 0 < r) (hδ : 0 < δ) :
  r ^ s * QS (r * δ) ^ (-s) = (r / δ) ^ (s / 2) /\
    (r * δ) ^ (s / 2) * QS (r * δ) ^ (-(2 * s)) = QS (r * δ) ^ (-s) := by
 have hrd : 0 < r * δ := Wl hr hδ
 have e : ∀ t : ℝ, QS (r * δ) ^ t = (r * δ) ^ (t / 2) := by
  intro t
  rw [Real.sqrt_eq_rpow, <- Q3 hrd.le]
  congr 1; ring
 constructor
 · have e1 : r ^ s * r ^ (-s / 2) = r ^ (s / 2) := by rw [<- Qm hr]; congr 1; ring
   have e2 : δ ^ (-s / 2) = (δ ^ (s / 2))⁻¹ := by rw [<- QJ hδ.le]; congr 1; ring
   rw [e, Wc hr.le hδ.le, <- QG, e1, e2, WX hr.le hδ.le, WE (r ^ (s / 2))]
 · rw [e, e, <- Qm hrd]
   congr 1; ring
def Blk (d : ℕ) (C Λ c : ℝ) : Prop :=
 ∀ (x y : Qc d) (r W : ℝ), 0 < r -> Λ * r <= ‖y - x‖ ->
     2 * lam d / ‖y - x‖ ^ 2 - 4 * C * r ^ ss d * ‖y - x‖ ^ (-Qa d) <= W ->
     0 < W /\
     (Qp (fun z => ‖z - x‖ ^ (-ss d)) y <= W * ‖y - x‖ ^ (-ss d) - c * ‖y - x‖ ^ (-Qa d)) /\
     (Qp (fun z => ‖z - x‖ ^ (-(2 * ss d))) y <= W * ‖y - x‖ ^ (-(2 * ss d)) - c * ‖y - x‖ ^ (-(2 * ss d) - 2)) /\
     ∀ R : ℝ, Λ * r <= R -> R <= ‖y - x‖ ->
       Qp (NN d R x) y <= W * NN d R x y - c * R ^ (ss d / 2) * ‖y - x‖ ^ (-Qa d - ss d / 2 - 2) /\
          ‖y - x‖ ^ (-Qa d) <= NN d R x y /\
          NN d R x y <= 2 * ‖y - x‖ ^ (-Qa d)
lemma jq {C Λ c M1 M2 r R : ℝ} (hΛ : 2 <= Λ) (hc : 0 < c) (hb : Blk d C Λ c)
  (hr : 0 < r) (hR : Λ * r <= R) (hM1 : 0 <= M1) (hM2 : 0 <= M2) {x1 x2 : Qc d}
  {G W : Qc d -> ℝ} (hG : ContDiff ℝ 2 G)
  (hlim : Qq G (Qn (Qc d)) (𝓝 0))
  (hW1 : ∀ y, R <= ‖y - x1‖ -> R <= ‖y - x2‖ -> 2 * lam d / ‖y - x1‖ ^ 2 - 4 * C * r ^ ss d * ‖y - x1‖ ^ (-Qa d) <= W y)
  (hW2 : ∀ y, R <= ‖y - x1‖ -> R <= ‖y - x2‖ -> 2 * lam d / ‖y - x2‖ ^ 2 - 4 * C * r ^ ss d * ‖y - x2‖ ^ (-Qa d) <= W y)
  (hS : ∀ y, R <= ‖y - x1‖ -> R <= ‖y - x2‖ -> W y * G y - Qp G y <= c * M1 * (‖y - x1‖ ^ (-Qa d) + ‖y - x2‖ ^ (-Qa d)))
  (hbd : ∀ y, R <= ‖y - x1‖ -> R <= ‖y - x2‖ -> (‖y - x1‖ = R ∨ ‖y - x2‖ = R) ->
      G y <= M1 * (‖y - x1‖ ^ (-ss d) + ‖y - x2‖ ^ (-ss d))
        + M2 * (‖y - x1‖ ^ (-(2 * ss d)) + ‖y - x2‖ ^ (-(2 * ss d)))) :
  ∀ y, R <= ‖y - x1‖ -> R <= ‖y - x2‖ ->
    G y <= M1 * (‖y - x1‖ ^ (-ss d) + ‖y - x2‖ ^ (-ss d))
      + M2 * (‖y - x1‖ ^ (-(2 * ss d)) + ‖y - x2‖ ^ (-(2 * ss d))) := by
 have hR0 : 0 < R := Wo (by positivity) hR
 set B : Qc d -> ℝ := fun y => 1 * (M1 * ‖y - x1‖ ^ (-ss d) + M1 * ‖y - x2‖ ^ (-ss d))
       + 1 * (M2 * ‖y - x1‖ ^ (-(2 * ss d)) + M2 * ‖y - x2‖ ^ (-(2 * ss d))) with hBdef
 have hBe : ∀ y, B y = M1 * (‖y - x1‖ ^ (-ss d) + ‖y - x2‖ ^ (-ss d)) + M2 * (‖y - x1‖ ^ (-(2 * ss d)) + ‖y - x2‖ ^ (-(2 * ss d))) := by intro y; simp only [hBdef]; ring
 have c1 : ∀ (t M : ℝ) (y : Qc d), R <= ‖y - x1‖ -> R <= ‖y - x2‖ -> ContDiffAt ℝ 2 (fun z : Qc d => M * ‖z - x1‖ ^ t + M * ‖z - x2‖ ^ t) y := by
  intro t M y h1 h2
  exact (Qu.mul (H3.Z8 x1 t (H3.Ya hR0 h1))).add (Qu.mul (H3.Z8 x2 t (H3.Ya hR0 h2)))
 have hBnn : ∀ y, 0 <= B y := by intro y; rw [hBe]; positivity
 have key := T.Js (x1 := x1) (x2 := x2) (R1 := R) (R2 := R) (G := G) (B := B) (W := W)
  (S := fun y => W y * G y - Qp G y) (fun x _ _ => hG.contDiffAt)
  (fun x h1 h2 => (Qu.mul (c1 _ _ x h1 h2)).add (Qu.mul (c1 _ _ x h1 h2)))
  (fun x h1 h2 => (hb x1 x r (W x) hr (hR.trans h1.le) (hW1 x h1.le h2.le)).1)
  (fun x h1 h2 _ => by simp)
  ?_ ?_ ?_ ?_
 · intro y h1 h2
   rw [<- hBe]; exact key y h1 h2
 · intro y h1 h2
   have hy1 := H3.Ya hR0 h1.le
   have hy2 := H3.Ya hR0 h2.le
   obtain ⟨-, p1, q1, -⟩ := hb x1 y r (W y) hr (hR.trans h1.le) (hW1 y h1.le h2.le)
   obtain ⟨-, p2, q2, -⟩ := hb x2 y r (W y) hr (hR.trans h2.le) (hW2 y h1.le h2.le)
   have hlap : Qp B y = 1 * (M1 * Qp (fun z => ‖z - x1‖ ^ (-ss d)) y + M1 * Qp (fun z => ‖z - x2‖ ^ (-ss d)) y)
       + 1 * (M2 * Qp (fun z => ‖z - x1‖ ^ (-(2 * ss d))) y
         + M2 * Qp (fun z => ‖z - x2‖ ^ (-(2 * ss d))) y) := by
      rw [hBdef, H3.Yd (c1 _ _ y h1.le h2.le) (c1 _ _ y h1.le h2.le) 1 1, H3.Yd (H3.Z8 x1 _ hy1) (H3.Z8 x2 _ hy2) M1 M1, H3.Yd (H3.Z8 x1 _ hy1) (H3.Z8 x2 _ hy2) M2 M2]
   have hs := hS y h1.le h2.le
   have k1 : 0 <= M2 * (c * ‖y - x1‖ ^ (-(2 * ss d) - 2)) := by positivity
   have k2 : 0 <= M2 * (c * ‖y - x2‖ ^ (-(2 * ss d) - 2)) := by positivity
   have m1 := Qb p1 hM1
   have m2 := Qb p2 hM1
   have m3 := Qb q1 hM2
   have m4 := Qb q2 hM2
   rw [hlap, hBe]
   linarith
 · intro x h1 h2
   rw [hBe]; exact hbd x h1.ge h2 (Or.inl h1)
 · intro x h1 h2
   rw [hBe]; exact hbd x h1 h2.ge (Or.inr h2)
 · intro ε hε
   filter_upwards [hlim.eventually (gt_mem_nhds hε)] with x hx
   linarith [hBnn x]
lemma kP {δ a s p : ℝ} (hδ : 0 < δ) (hs : 0 <= s) (hp : p = s + 2) (h : δ <= a) : a ^ (-p) * a ^ (-p) <= δ ^ (-s) * ((4 * δ) ^ (s / 2) * a ^ (-p - s / 2 - 2)) := by
 have ha : 0 < a := hδ.trans_le h
 have h1 : a ^ (-p) * a ^ (-p) = a ^ (-(s / 2)) * a ^ (-p - s / 2 - 2) := by rw [<- Qm ha, <- Qm ha]; congr 1; rw [hp]; ring
 have h2 : a ^ (-(s / 2)) <= δ ^ (-(s / 2)) := QH hδ h (by linarith)
 have h3 : δ ^ (-(s / 2)) = δ ^ (-s) * δ ^ (s / 2) := by rw [<- Qm hδ]; congr 1; ring
 have h4 : δ ^ (s / 2) <= (4 * δ) ^ (s / 2) := QP hδ.le (by linarith) (by linarith)
 have h5 := Qb h4 (Qh hδ (-s)).le
 rw [h1, <- QG]
 exact Qd (by linarith) (Qh ha _).le
lemma X3 {f g : Qc d -> ℝ} (hf : Yf f) (hg : Yf g) : Yf (fun x => f x + g x) := ⟨hf.1.add hg.1, hf.2.1.add hg.2.1, fun x => WP (hf.2.2 x) (hg.2.2 x)⟩
lemma XY {f g v : Qc d -> ℝ} (h : Sol (fun x => f x + g x) v) : Sol (fun x => g x + f x) v := by
 have : (fun x => g x + f x) = fun x => f x + g x := funext fun x => add_comm _ _
 rw [this]; exact h
def NL (d : ℕ) (C N : ℝ) : Prop :=
 ∀ (r : ℝ) (x1 : Qc d) (f v1 f' v1' k vk v v' : Qc d -> ℝ), 0 < r ->
     YW C r x1 f v1 -> YW C r x1 f' v1' -> (∀ x, 0 <= k x) -> Sol k vk ->
     Sol (fun x => f x + k x) v -> Sol (fun x => f' x + k x) v' ->
     ∀ y, 2 * r <= ‖y - x1‖ ->
       |v y - v' y| <= N * r ^ ss d * ‖y - x1‖ ^ (-Qa d)
lemma jY {C N r : ℝ} (hL : NL d C N)
  (hex : ∀ f : Qc d -> ℝ, Yf f -> ∃ v, Sol f v) (hr : 0 < r) {x1 x2 : Qc d}
  {f1 a1 f1' a1' f2 a2 f2' a2' v v' : Qc d -> ℝ}
  (N1 : YW C r x1 f1 a1) (N1' : YW C r x1 f1' a1')
  (N2 : YW C r x2 f2 a2) (N2' : YW C r x2 f2' a2')
  (hv : Sol (fun x => f1 x + f2 x) v) (hv' : Sol (fun x => f1' x + f2' x) v') {y : Qc d}
  (h1 : 2 * r <= ‖y - x1‖) (h2 : 2 * r <= ‖y - x2‖) :
  |v y - v' y| <= N * r ^ ss d * (‖y - x1‖ ^ (-Qa d)
      + ‖y - x2‖ ^ (-Qa d)) := by
 obtain ⟨u, hu⟩ := hex _ (X3 N1'.1 N2.1)
 have e1 := hL r x1 f1 a1 f1' a1' f2 a2 v u hr N1 N1' N2.1.2.2 N2.2.2.1 hv hu y h1
 have e2 := hL r x2 f2 a2 f2' a2' f1' a1' u v' hr N2 N2' N1'.1.2.2 N1'.2.2.1 (XY hu) (XY hv') y h2
 calc |v y - v' y| <= |v y - u y| + |u y - v' y| := abs_sub_le _ _ _
  _ <= _ := WU e1 e2
  _ = _ := by ring
lemma JC {x z m n : ℝ} (hx : |x| <= m) (hz : |z| <= n) : x * z <= m * n /\ -(x * z) <= m * n := by
 have h : |x * z| <= m * n := by
  rw [abs_mul]
  exact QQ hx hz (WM _) ((WM _).trans hx)
 have := abs_le.1 h
 constructor <;> linarith [this.1, this.2]
lemma jS {C N U E q Δ X1 X2 Y1 Y2 L P D w : ℝ} (hU : 0 <= U)
  (hE : 0 < E) (hΔ : 0 < Δ) (hq : E * L = q)
  (hY1 : Y1 <= L) (hY2 : Y2 <= L) (hP0 : 0 <= P) (hP : P <= C ^ 2)
  (hD0 : 0 <= D) (hD : D <= U * (E * E) * Δ * (Y1 + Y2)) (hw : |w| <= 2 * (N * E * (X1 + X2))) :
  -(P * D * w) <= 4 * C ^ 2 * U * N * (E * E * Δ * q * (X1 + X2)) := by
 have h1 : D <= 2 * U * (E * E) * Δ * L := by
  have := Qb (WU hY1 hY2) (by positivity : 0 <= U * (E * E) * Δ)
  linarith
 have h2 : |P * D| <= C ^ 2 * (2 * U * (E * E) * Δ * L) := by
  rw [QX (Qk hP0 hD0)]
  exact QQ hP h1 hD0 (QK C)
 refine (JC h2 hw).2.trans (le_of_eq ?_)
 rw [<- hq]; ring
lemma kA {C F E q Δ X1 X2 Y1 Y2 L H1 H2 H1' H2' a b e a' b' e' : ℝ} (hC : 0 <= C) (hF : 0 <= F)
  (hE : 0 < E) (hΔ : 0 < Δ) (hX1 : 0 < X1) (hX2 : 0 < X2) (hq : E * L = q) (hq0 : 0 < q)
  (hY1 : Y1 <= L) (hY2 : Y2 <= L) (hXX : X1 * X2 <= 8 * Δ * (X1 + X2))
  (hH1' : 0 <= H1') (hH1C' : H1' <= C) (hH2 : 0 <= H2) (hH2C : H2 <= C)
  (he : 0 <= e) (he1 : e <= 2 * C * E * X1)
  (ha : 0 <= a') (ha1 : a' <= 2 * C * E * X2) (hb : 0 <= b') (hb1 : b' <= 2 * C * E * X2)
  (d1 : |H1' * e - H1 * e'| <= F * E * (q * X1 + E * Δ * Y2))
  (d2 : |H2' * a - H2 * a'| <= F * E * (q * X2 + E * Δ * Y1))
  (d3 : |H2' * b - H2 * b'| <= F * E * (q * X2 + E * Δ * Y1)) :
  H1' * H2' * ((a + b) * e) - H1 * H2 * ((a' + b') * e') <= 68 * C ^ 2 * F * (E * E * Δ * q * (X1 + X2)) := by
 have hEY1 : E * Y1 <= q := hq ▸ Qb hY1 hE.le
 have hEY2 : E * Y2 <= q := hq ▸ Qb hY2 hE.le
 have k1 : |H1' * e| <= C * (2 * C * E * X1) := by
  rw [QX (Qk hH1' he)]
  exact QQ hH1C' he1 he hC
 have k2 : |H2 * (a' + b')| <= C * (2 * C * E * X2 + 2 * C * E * X2) := by
  rw [QX (Qk hH2 (WP ha hb))]
  exact QQ hH2C (WU ha1 hb1) (WP ha hb) hC
 have m1 := (JC k1 d2).1
 have m2 := (JC k1 d3).1
 have m3 := (JC k2 d1).1
 have n1 := Qb hXX (by positivity : 0 <= 8 * C ^ 2 * F * (E * E) * q)
 have n2 := Qb hEY1 (by positivity : 0 <= 4 * C ^ 2 * F * (E * E) * Δ * X1)
 have n3 := Qb hEY2 (by positivity : 0 <= 4 * C ^ 2 * F * (E * E) * Δ * X2)
 linarith
end T9
namespace T
open Cap
def Out {Ω : Type*} (L : Ω -> Qc d -> ℝ) (t : ℝ) (x : Qc d) (ω : Ω) : Prop := x ∉ (H4.occ L ω).support /\ H4.occ L ω (Qe x t) ≠ 0
end T
namespace T10
open Cap T
lemma kH (hd : d = 2 ∨ d = 3)
  (hex : ∀ f : Qc d -> ℝ, Yf f -> ∃ v, Sol f v) {x : Qc d} (hx : x ≠ 0) :
  Qq (fun n : ℕ => cap (Qe x (1 / ((n:ℝ) + 1))) 0) atTop (𝓝 (2 * (4 - (d : ℝ)) / ‖x‖ ^ 2)) := by
 have hx0 : 0 < ‖x‖ := Wt.mpr hx
 have h0 : Qq (fun n : ℕ => 1 / ((n:ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
 have hs : 0 < Qa d - 2 := T8.Y7 hd
 have hn : ‖(0 : Qc d) - x‖ = ‖x‖ := by rw [zero_sub, norm_neg]
 have h2 : Qq (fun n : ℕ => (1 / ((n:ℝ) + 1)) ^ (Qa d - 2)) atTop (𝓝 0) := by
  have := h0.rpow_const (p := Qa d - 2) (Or.inr hs.le)
  rwa [Zs hs.ne'] at this
 have h3 := ((h2.const_mul (24 * 2 ^ Qa d)).mul_const (‖x‖ ^ (-Qa d))).const_add (2 * (4 - (d : ℝ)) / ‖x‖ ^ 2)
 rw [mul_zero, zero_mul, add_zero] at h3
 refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3 ?_ ?_
 · filter_upwards [h0.eventually (Iio_mem_nhds hx0)] with n hn'
   have hn'' : 1 / ((n:ℝ) + 1) < ‖x‖ := hn'
   have := H5.JJ (H5.YT hd) hex x 0 (r := 1 / ((n:ℝ) + 1)) (by positivity) (by rw [hn]; exact hn'')
   rwa [hn] at this
 · filter_upwards [h0.eventually (Iio_mem_nhds (half_pos hx0))] with n hn'
   have hn'' : 1 / ((n:ℝ) + 1) < ‖x‖ / 2 := hn'
   have := H5.Je hd x 0 (r := 1 / ((n:ℝ) + 1)) (by positivity) (by rw [hn]; linarith)
   rwa [hn] at this
lemma J7 {c l : ℝ} (hl : 0 <= l) (hlc : l <= c) : Qf (-l) - Qf (-c) <= c - l := by
 have e1 : Qf (-c) = Qf (-l) * Qf (-(c - l)) := by rw [<- WN]; congr 1; ring
 have e2 := W8 (-(c - l))
 have e3 : Qf (-l) <= 1 := QL.mpr (by linarith)
 have e4 := QF (-l)
 rw [e1]
 nlinarith [Qb e2 e4.le, Qk (Wz.2 e3) (Wz.2 hlc)]
lemma kM {u u' : ℝ} (hu : 0 <= u) (hu' : 0 <= u') :
  |Qf (-u) - Qf (-u')| <= |u - u'| := by
 rcases le_total u u' with h | h
 · have h1 := J7 hu h
   have h2 := Q6.mpr (neg_le_neg h)
   rw [QX (by linarith), abs_of_nonpos (by linarith)]
   linarith
 · have h1 := J7 hu' h
   have h2 := Q6.mpr (neg_le_neg h)
   rw [abs_of_nonpos (by linarith), QX (by linarith)]
   linarith
lemma XD {a X q : ℝ} (ha : 0 < a) (ha1 : a <= 1) (hX : a <= X) (hq : 0 <= q) (hq4 : q <= 4) : X ^ (-q) <= a ^ (-4 : ℝ) :=
 (QH ha hX (by linarith)).trans (QB ha ha1 (by linarith))
lemma qk {a δ q b : ℝ} (ha : 0 < a) (ha1 : a <= 1) (hδ : 0 < δ) (hδa : δ <= 2 / a)
  (hq : 0 <= q) (hqb : q <= b) (hb : b <= 4) :
  δ ^ (-q) <= 16 * a ^ (-4 : ℝ) * δ ^ (-b) := by
 have h1 : δ ^ (-q) = δ ^ (b - q) * δ ^ (-b) := by rw [<- Qm hδ]; congr 1; ring
 have h2 : δ ^ (b - q) <= (2 / a) ^ (b - q) := QP hδ.le hδa (by linarith)
 have h3 : (1:ℝ) <= 2 / a := by rw [Wm ha]; linarith
 have h4 : (2 / a) ^ (b - q) <= (2 / a) ^ (4:ℝ) := QY h3 (by linarith)
 have h6 : (2:ℝ) ^ (4:ℝ) = 16 := by rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Q5]; norm_num
 have h5 : (2 / a) ^ (4:ℝ) = 16 * a ^ (-4 : ℝ) := by rw [WX (by norm_num) ha.le, QJ ha.le, WE, h6]
 rw [h1]
 exact Qd (h2.trans (h4.trans h5.le)) (Qt hδ.le _)
lemma zH {F E q u w X Y z P : ℝ} (hF : 0 <= F) (hE : 0 < E) (hq : 0 < q) (hz : 0 < z)
  (hP : 0 < P) (hX0 : 0 <= X) (hY0 : 0 <= Y) (hX : X <= z) (hY : Y <= z)
  (h2 : u <= 16 * z * P) (h3 : w <= 16 * z * P) (h4 : E <= q) :
  F * E * (q * u * X + E * w * Y) <= F * E * q * (32 * z ^ 2 * P) := by
 have m1 : u * X <= 16 * z * P * z := QQ h2 hX hX0 (by positivity)
 have m2 : w * Y <= 16 * z * P * z := QQ h3 hY hY0 (by positivity)
 have m3 := Qb m1 hq.le
 have m4 := Qb m2 hE.le
 have m5 := Qd h4 (show 0 <= 16 * z * P * z by positivity)
 have m6 : q * u * X + E * w * Y <= q * (32 * z ^ 2 * P) := by linarith
 have := Qb m6 (Qk hF hE.le)
 linarith
lemma z8 {S G q u u' w X Y z P : ℝ} (hS : 0 <= S) (hG : 0 <= G) (hq : 0 < q) (hz : 0 < z)
  (hP : 0 < P) (hX0 : 0 <= X) (hY0 : 0 <= Y) (hX : X <= 2 * z) (hY : Y <= 2 * z)
  (h2 : w * u <= 16 * z * P) (h3 : w * u' <= 16 * z * P) :
  S * G * w * (q * u * X + q * u' * Y) <= S * G * q * (64 * z ^ 2 * P) := by
 have m1 : w * u * X <= 16 * z * P * (2 * z) := QQ h2 hX hX0 (by positivity)
 have m2 : w * u' * Y <= 16 * z * P * (2 * z) := QQ h3 hY hY0 (by positivity)
 have m6 : w * u * X + w * u' * Y <= 64 * z ^ 2 * P := by linarith
 have := Qb m6 (Qk (Qk hS hG) hq.le)
 linarith
lemma qb {C U E z P A B D : ℝ} (hC : 0 <= C) (hU : 0 <= U) (hE : 0 <= E) (hz : 1 <= z)
  (hP : 0 <= P) (hzP : 1 <= 16 * z * P) (hA0 : 0 <= A) (hA : A <= 2 * C * E * z) (hB0 : 0 <= B)
  (hB : B <= 2 * C * E * z) (hD0 : 0 <= D) (hD : D <= U * (E * E) * (32 * z ^ 2 * P)) :
  0 <= A * B + D /\ A * B + D <= (64 * C ^ 2 + 32 * U) * (E * E * P * z ^ 3) := by
 have hz0 : 0 <= z := by linarith
 have m1 := QQ hA hB hB0 (show 0 <= 2 * C * E * z by positivity)
 have m2 := Qb hzP (show 0 <= 4 * C ^ 2 * (E * E) * z ^ 2 by positivity)
 have m3 := Qb hz (show 0 <= 32 * U * (E * E) * P * z ^ 2 by positivity)
 exact ⟨by positivity, by linarith⟩
lemma er {C K E q z P e A B Q H1 H2 X : ℝ} (hC : 0 <= C) (hK : 0 <= K) (hE : 0 <= E)
  (hEq : E <= q) (hz : 0 <= z) (hP : 0 <= P)
  (hH1 : 0 <= H1) (hH1C : H1 <= C) (hH2 : 0 <= H2) (hH2C : H2 <= C)
  (hA0 : 0 <= A) (hA : A <= 2 * C * E * z) (hB0 : 0 <= B) (hB : B <= 2 * C * E * z)
  (hQ0 : 0 <= Q) (hQ : Q <= K * (E * E * P * z ^ 3)) (hX : |X - e * Q| <= (A + B) * Q) :
  |H1 * H2 * (X - e * Q)| <= 4 * C ^ 3 * K * (E * E * q * P * z ^ 4) := by
 have m1 := QQ hH1C hH2C hH2 hC
 have m2 := QQ (show A + B <= 4 * C * E * z by linarith) hQ hQ0 (by positivity)
 have m3 := QQ m1 (hX.trans m2) (WM _) (by positivity)
 have m4 := Qb hEq (show 0 <= 4 * C ^ 3 * K * (E * E * P * z ^ 4) by positivity)
 rw [abs_mul, QX (Qk hH1 hH2)]
 linarith
lemma qd {C F E q z P A B A' B' H1 H2 H1' H2' : ℝ} (hC : 0 <= C) (hF : 0 <= F)
  (hE : 0 <= E) (hq : 0 <= q) (hz : 1 <= z) (hP : 0 <= P)
  (hH1 : 0 <= H1) (hH1C : H1 <= C) (hH2 : 0 <= H2') (hH2C : H2' <= C)
  (hA0 : 0 <= A') (hA : A' <= 2 * C * E * z) (hB0 : 0 <= B) (hB : B <= 2 * C * E * z)
  (d1 : |H1' * A - H1 * A'| <= F * E * q * (32 * z ^ 2 * P))
  (d2 : |H2' * B - H2 * B'| <= F * E * q * (32 * z ^ 2 * P)) :
  |H1' * H2' * (A * B) - H1 * H2 * (A' * B')| <= 128 * C ^ 2 * F * (E * E * q * P * z ^ 4) := by
 have hz0 : 0 <= z := by linarith
 have e : H1' * H2' * (A * B) - H1 * H2 * (A' * B') = (H1' * A - H1 * A') * (H2' * B) + (H1 * A') * (H2' * B - H2 * B') := by ring
 have b1 := QQ hH2C hB hB0 hC
 have b2 := QQ hH1C hA hA0 hC
 have m1 := QQ d1 b1 (Qk hH2 hB0) (by positivity)
 have m2 := QQ b2 d2 (WM _) (by positivity)
 have m3 := Qb hz (show 0 <= 128 * C ^ 2 * F * (E * E * q * P * z ^ 3) by positivity)
 rw [e]
 refine (abs_add_le _ _).trans ?_
 rw [abs_mul (H1' * A - H1 * A') (H2' * B), abs_mul (H1 * A') (H2' * B - H2 * B'), QX (Qk hH2 hB0), QX (Qk hH1 hA0)]
 linarith
lemma n0 (x : Qc d) : ‖(0 : Qc d) - x‖ = ‖x‖ := by rw [zero_sub, norm_neg]
lemma jf {C U E z w A B D V X : ℝ} (hC : 0 <= C) (hU : 0 <= U) (hE : 0 <= E) (hz : 1 <= z)
  (hw : 1 <= w) (hA : A <= 2 * C * E * z) (hB0 : 0 <= B)
  (hB : B <= 2 * C * E * z) (hD : D <= U * (E * E) * w * X) (hX : X <= z)
  (hV : V <= A * B + D) : V <= (4 * C ^ 2 + U) * (E * E) * w * (z * z) := by
 have hz0 : 0 <= z := by linarith
 have hw0 : 0 <= w := by linarith
 have m1 := QQ hA hB hB0 (show 0 <= 2 * C * E * z by positivity)
 have m2 := Qb hw (show 0 <= 4 * C ^ 2 * (E * E) * z ^ 2 by positivity)
 have m3 := Qb hX (show 0 <= U * (E * E) * w by positivity)
 have m4 := Qb hz (show 0 <= U * (E * E) * w * z by positivity)
 linarith
lemma jv {U G w X Y z P : ℝ} (hU : 0 <= U) (hG : 0 <= G) (hz : 0 <= z) (hP : 0 <= P)
  (hX0 : 0 <= X) (hY0 : 0 <= Y) (hX : X <= z) (hY : Y <= z) (hw : w <= 16 * z * P) :
  U * G * w * (X + Y) <= U * G * (32 * z ^ 2 * P) := by
 have m1 : w * (X + Y) <= 16 * z * P * (2 * z) := QQ hw (by linarith) (by linarith) (by positivity)
 have := Qb m1 (Qk hU hG)
 linarith
lemma zl {r a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδa : δ <= 2 / a) (h : 2 * r <= a ^ 3) : QS (r * δ) <= a := by
 refine KO.mpr ⟨ha.le, ?_⟩
 calc r * δ <= (a ^ 3 / 2) * (2 / a) := QQ (by linarith) hδa hδ.le (by positivity)
  _ = a ^ 2 := by field_simp
end T10
namespace T11
open Cap T
lemma rad {x : Qc d} {f v : Qc d -> ℝ} (hv : Sol f v)
  (hf : ∀ y z, ‖y - x‖ = ‖z - x‖ -> f y = f z) :
  ∀ y z, ‖y - x‖ = ‖z - x‖ -> v y = v z := by
 intro y z hyz
 obtain ⟨T, hT⟩ : ∃ T : Qc d ≃ₗᵢ[ℝ] Qc d, T (y - x) = z - x := ⟨(ℝ ∙ ((y - x) - (z - x)))ᗮ.reflection, Submodule.reflection_sub hyz⟩
 have key : ∀ w : Qc d, (1:ℝ) • T (w - (x - T.symm x)) = x + T (w - x) := by
  intro w
  rw [one_smul, show w - (x - T.symm x) = (w - x) + T.symm x by abel, map_add, LinearIsometryEquiv.apply_symm_apply, add_comm]
 have h1 := H6.Yy hv T one_pos (x - T.symm x)
 have h2 : (fun w => (1:ℝ) ^ 4 * f ((1:ℝ) • T (w - (x - T.symm x)))) = f := by
  funext w
  rw [key, one_pow, one_mul]
  apply hf
  rw [add_sub_cancel_left, LinearIsometryEquiv.norm_map]
 rw [h2] at h1
 have h3 := congrFun (H4.JD hv h1) y
 simp only [key, hT] at h3
 rw [h3, one_pow, one_mul, add_sub_cancel]
def bt (x : Qc d) (t : ℝ) (y : Qc d) : ℝ := Wk (2 * (1 - ‖y - x‖ ^ 2 / t ^ 2))
lemma YE (x : Qc d) (t : ℝ) (y : Qc d) : 0 <= bt x t y := Wk.nonneg _
lemma Y4 {x : Qc d} {t : ℝ} (ht : 0 < t) (y : Qc d) (hy : y ∉ Qe x t) : bt x t y = 0 := by
 rw [QA, not_lt] at hy
 apply Wk.zero_of_nonpos
 have : 1 <= ‖y - x‖ ^ 2 / t ^ 2 := by
  rw [Wm (by positivity)]
  nlinarith
 linarith
lemma qO {x : Qc d} {t : ℝ} (ht : 0 < t) (y : Qc d) (hy : y ∈ Qe x t) : 0 < bt x t y := by
 rw [QA] at hy
 apply Wk.pos_of_pos
 have : ‖y - x‖ ^ 2 / t ^ 2 < 1 := by
  rw [div_lt_one (by positivity)]
  nlinarith [QT (y - x)]
 linarith
lemma Vp {x : Qc d} {t : ℝ} (ht : 0 < t) (y : Qc d) (hy : ‖y - x‖ <= t / 2) : bt x t y = 1 := by
 apply Wk.one_of_one_le
 have : ‖y - x‖ ^ 2 / t ^ 2 <= 1 / 2 := by
  rw [WY (by positivity)]
  nlinarith [QT (y - x)]
 linarith
lemma YB (x : Qc d) {t : ℝ} (ht : 0 < t) : Yf (bt x t) := by
 refine ⟨?_, ?_, YE x t⟩
 · have h1 : ContDiff ℝ 2 (fun y : Qc d => 2 * (1 - ‖y - x‖ ^ 2 / t ^ 2)) :=
      Qy.mul (Qy.sub (((contDiff_id.sub Qy).norm_sq ℝ).div_const _))
   exact (Wk.contDiff (n := 2)).comp h1
 · refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x t) ?_
   intro y hy
   by_contra h
   exact hy (Y4 ht y (fun h' => h (WO h')))
lemma Yx {f : Qc d -> ℝ} (hf : Yf f) {c : ℝ} (hc : 0 <= c) : Yf (fun y => c * f y) := ⟨Qy.mul hf.1, hf.2.1.mul_left, fun y => Qk hc (hf.2.2 y)⟩
lemma k_pos (hd : d = 2 ∨ d = 3) : 0 < ss d * (3 * Qa d - (d : ℝ)) := by
 obtain ⟨-, h2, -⟩ := H3.Z9 hd
 have : (d : ℝ) <= 3 := by rcases hd with rfl | rfl <;> norm_num
 exact Wl (T8.Y7 hd) (by linarith)
def C0 (d : ℕ) : ℝ := 24 * 2 ^ Qa d
lemma C0_pos (d : ℕ) : 0 < C0 d := by
 unfold C0
 positivity
lemma Xf (hd : d = 2 ∨ d = 3) : ∃ e : Qc d, ‖e‖ = 1 := by
 have h0 : 0 < d := by rcases hd with rfl | rfl <;> norm_num
 exact ⟨Qs ⟨0, h0⟩ 1, by simp⟩
lemma XS (hd : d = 2 ∨ d = 3) (x : Qc d) {ρ : ℝ} (hρ : 0 <= ρ) : ∃ y : Qc d, ‖y - x‖ = ρ := by
 obtain ⟨e, he⟩ := Xf hd
 refine ⟨x + ρ • e, ?_⟩
 rw [add_sub_cancel_left, WD, he, mul_one, Qx hρ]
lemma JI (h : Ql P L) {f : Qc d -> ℝ} (hf : ∀ x, 0 <= f x) :
  ∀ᵐ ω ∂P, 0 <= ∫ x, f x * L ω x := by
 filter_upwards [h.2.1] with ω hω
 exact Wf (hω.2.mono fun x hx => Qk (hf x) hx)
lemma XC (h : Ql P L) {O : Set (Qc d)} (hO : MeasurableSet O) :
  ∀ᵐ ω ∂P, H4.occ L ω O = 0 -> ∀ f : Qc d -> ℝ, (∀ x, x ∉ O -> f x = 0) -> ∫ x, f x * L ω x = 0 := by
 filter_upwards [h.2.1] with ω hω h0 f hfO
 have h1 : ∫⁻ x in O, Qj (L ω x) = 0 := by
  rw [<- WF _ hO]
  exact h0
 have hLm : Measurable (fun x => Qj (L ω x)) := (h.1.comp We).ennreal_ofReal
 have h2 := (ae_restrict_iff' hO).1 ((lintegral_eq_zero_iff hLm).1 h1)
 refine integral_eq_zero_of_ae ?_
 filter_upwards [h2, hω.2] with x hx hx0
 by_cases hxO : x ∈ O
 · have h4 : L ω x <= 0 := Kn.1 (hx hxO)
   simp [le_antisymm h4 hx0]
 · simp [hfO x hxO]
lemma YM {f l : Qc d -> ℝ} (hf : Yf f) (hl : Qv l) : Qv (fun x => f x * l x) := by
 obtain ⟨C, hC⟩ := hf.2.1.exists_bound_of_continuous hf.1.continuous
 exact hl.bdd_mul (c := C) hf.1.continuous.aestronglyMeasurable (Eventually.of_forall hC)
lemma ji (h : Ql P L) {O : Set (Qc d)} (hO : MeasurableSet O)
  {f : Qc d -> ℝ} (hf : Yf f) (hpos : ∀ x ∈ O, 0 < f x) :
  ∀ᵐ ω ∂P, ∫ x, f x * L ω x = 0 -> H4.occ L ω O = 0 := by
 filter_upwards [h.2.1] with ω hω h2
 have h3 := (integral_eq_zero_iff_of_nonneg_ae (hω.2.mono fun x hx => Qk (hf.2.2 x) hx) (YM hf hω.1)).1 h2
 change volume.withDensity (fun x => Qj (L ω x)) O = 0
 rw [WF _ hO]
 refine lintegral_eq_zero_of_ae_eq_zero ((ae_restrict_iff' hO).2 (h3.mono fun x hx hxO => ?_))
 have h6 : L ω x = 0 := (mul_eq_zero.1 hx).resolve_left (hpos x hxO).ne'
 simp [h6]
open Classical in
lemma jy [Qi P] (h : Ql P L) {x : Qc d} {t : ℝ} (ht : 0 < t)
  {G : ℕ -> Qc d -> ℝ} (hG : ∀ n, Yf (G n)) (hG0 : ∀ n y, y ∉ Qe x t -> G n y = 0)
  (hGb : ∀ (n : ℕ) y, (n : ℝ) * bt x t y <= G n y) :
  Qq (fun n => ∫ ω, |Qf (-(∫ y, G n y * L ω y)) - (if H4.occ L ω (Qe x t) = 0 then (1:ℝ) else 0)| ∂P) atTop (𝓝 0) := by
 have hO : MeasurableSet (Qe x t) := Q8
 have hI : ∀ᵐ ω ∂P, ∀ n, 0 <= ∫ y, G n y * L ω y := ae_all_iff.2 fun n => JI h (hG n).2.2
 have key := Wr (μ := P)
  (F := fun n ω => |Qf (-(∫ y, G n y * L ω y)) - (if H4.occ L ω (Qe x t) = 0 then (1:ℝ) else 0)|) (f := fun _ => 0)
  (fun _ => (1:ℝ)) ?_ (Q2 1) ?_ ?_
 · simpa using key
 · intro n
   have m1 : Measurable (fun ω => Qf (-(∫ y, G n y * L ω y))) := KA.comp (H4.YN h (hG n)).neg
   have m2 : Measurable (fun ω => if H4.occ L ω (Qe x t) = 0 then (1:ℝ) else 0) := Measurable.ite (H4.measurableSet_avoid h hO) QR QR
   exact (continuous_abs.measurable.comp (m1.sub m2)).aestronglyMeasurable
 · intro n
   filter_upwards [hI] with ω hω
   have h1 := QF (-(∫ y, G n y * L ω y))
   have h2 : Qf (-(∫ y, G n y * L ω y)) <= 1 := QL.2 (by linarith [hω n])
   rw [Wa, abs_abs, abs_le]
   split_ifs <;> constructor <;> linarith
 · filter_upwards [hI, XC h hO, ji h hO (YB x ht) (fun y hy => qO ht y hy), JI h (YE x t), h.2.1] with ω hω h0 h1 h2 h3
   by_cases hz : H4.occ L ω (Qe x t) = 0
   · have h4 : ∀ n, ∫ y, G n y * L ω y = 0 := fun n => h0 hz (G n) (hG0 n)
     simp [hz, h4]
   · have hp : 0 < ∫ y, bt x t y * L ω y := lt_of_le_of_ne h2 fun h5 => hz (h1 h5.symm)
     have h6 : ∀ n : ℕ, (n : ℝ) * ∫ y, bt x t y * L ω y <= ∫ y, G n y * L ω y := by
       intro n
       rw [<- QC]
       refine integral_mono_ae ((YM (YB x ht) h3.1).const_mul _) (YM (hG n) h3.1) ?_
       filter_upwards [h3.2] with y hy
       have := Qd (hGb n y) hy
       change (n : ℝ) * (bt x t y * L ω y) <= G n y * L ω y
       linarith
     have h7 : Qq (fun n => ∫ y, G n y * L ω y) atTop atTop := tendsto_atTop_mono h6 (tendsto_natCast_atTop_atTop.atTop_mul_const hp)
     have h8 := Kk.comp h7
     have h9 := h8.abs
     rw [abs_zero] at h9
     simpa [hz, Kc] using h9
lemma Yn (h : Ql P L) {f v : Qc d -> ℝ} (hf : Yf f)
  (hv : Sol f v) : Qv (fun ω => Qf (-(∫ x, f x * L ω x))) P := by
 by_contra hn
 have h1 := H4.laplace_exp h hf hv
 rw [integral_undef hn] at h1
 exact (QF _).ne h1
lemma Jx (hd : d = 2 ∨ d = 3) {Ω : Type*} [MeasurableSpace Ω] {P : QE Ω}
  [Qi P] {L : Ω -> Qc d -> ℝ} (h : Ql P L) {x : Qc d} {t : ℝ}
  (htx : t < ‖x‖) :
  P.real {ω | H4.occ L ω (Qe x t) = 0} = Qf (-(cap (Qe x t) 0)) := by
 have h1 := H4.XE (H5.YT hd) h (R := ‖x‖ - t) (by linarith) (O := Qe x t) Wx KU (H4.Jg (by linarith))
 rw [measureReal_def, h1, Kd (QF _).le]
lemma gv0 (hd : d = 2 ∨ d = 3) {Ω : Type*} [MeasurableSpace Ω] {P : QE Ω}
  [Qi P] {L : Ω -> Qc d -> ℝ} (h : Ql P L) {x : Qc d} {t : ℝ}
  (ht : 0 < t) (htx : t < ‖x‖) {G V : ℕ -> Qc d -> ℝ} (hG : ∀ n, Yf (G n))
  (hG0 : ∀ n y, y ∉ Qe x t -> G n y = 0) (hGb : ∀ (n : ℕ) y, (n : ℝ) * bt x t y <= G n y)
  (hV : ∀ n, Sol (G n) (V n)) :
  Qq (fun n => V n 0) atTop (𝓝 (cap (Qe x t) 0)) := by
 classical
 have hS : MeasurableSet {ω | H4.occ L ω (Qe x t) = 0} := H4.measurableSet_avoid h Q8
 have h3 : (fun ω => if H4.occ L ω (Qe x t) = 0 then (1:ℝ) else 0) = Kw {ω | H4.occ L ω (Qe x t) = 0} (1 : Ω -> ℝ) := by
  funext ω
  by_cases hz : H4.occ L ω (Qe x t) = 0 <;> simp [Kw, hz]
 have h4 : ∫ ω, (if H4.occ L ω (Qe x t) = 0 then (1:ℝ) else 0) ∂P = Qf (-(cap (Qe x t) 0)) := by rw [h3, integral_indicator_one hS, Jx hd h htx]
 have h5 : Qv (fun ω => if H4.occ L ω (Qe x t) = 0 then (1:ℝ) else 0) P := by
  rw [h3]
  exact (Q2 (1:ℝ)).indicator hS
 have h6 : Qq (fun n => Qf (-V n 0)) atTop (𝓝 (Qf (-(cap (Qe x t) 0)))) := by
  rw [Kb]
  refine squeeze_zero (fun n => QT _) (fun n => ?_) (jy h ht hG hG0 hGb)
  rw [<- H4.laplace_exp h (hG n) (hV n), <- h4, <- WI (Yn h (hG n) (hV n)) h5]
  exact norm_integral_le_integral_norm _
 have h7 := (h6.log (QF _).ne').neg
 simpa only [Real.log_exp, neg_neg] using h7
lemma gvy (hd : d = 2 ∨ d = 3) {Ω : Type*} [MeasurableSpace Ω] {P : QE Ω}
  [Qi P] {L : Ω -> Qc d -> ℝ} (h : Ql P L) {x y : Qc d} {t : ℝ}
  (ht : 0 < t) (hy : t < ‖y - x‖) {G V : ℕ -> Qc d -> ℝ} (hG : ∀ n, Yf (G n))
  (hG0 : ∀ n y, y ∉ Qe x t -> G n y = 0) (hGb : ∀ (n : ℕ) y, (n : ℝ) * bt x t y <= G n y)
  (hV : ∀ n, Sol (G n) (V n)) :
  Qq (fun n => V n y) atTop (𝓝 (cap (Qe x t) y)) := by
 have e0 : ∀ z : Qc d, z - (x - y) = z + y - x := fun z => by abel
 have key := gv0 hd h (x := x - y) ht (by rw [norm_sub_rev]; exact hy) (G := fun n z => G n (z + y)) (V := fun n z => V n (z + y)) ?_ ?_ ?_ ?_
 · have h1 : cap (Qe (x - y) t) 0 = cap (Qe x t) y := by
      rw [H6.XF (x - y) ht, H6.XF x ht, show (0 : Qc d) - (x - y) = y - x by abel]
   rw [h1] at key
   simpa only [zero_add] using key
 · intro n
   have h1 := H6.Yq (hG n) (QI ℝ (Qc d)) one_pos (-y)
   simpa [sub_neg_eq_add] using h1
 · intro n z hz
   refine hG0 n _ fun h' => hz ?_
   rw [QA] at h' ⊢
   rwa [e0]
 · intro n z
   have h1 := hGb n (z + y)
   unfold bt at h1 ⊢
   rwa [e0]
 · intro n
   have h1 := H6.Yy (hV n) (QI ℝ (Qc d)) one_pos (-y)
   simpa [sub_neg_eq_add] using h1
lemma XW (hd : d = 2 ∨ d = 3) : Qq (fun e : ℝ => e ^ ss d) (𝓝[>] 0) (𝓝 0) := by
 have hs := T8.Y7 hd
 have h1 := (Real.continuousAt_rpow_const 0 (ss d) (Or.inr hs.le)).tendsto
 rw [Zs hs.ne'] at h1
 exact h1.mono_left nhdsWithin_le_nhds
lemma src (hd : d = 2 ∨ d = 3) (x : Qc d) {e : ℝ} (he : 0 < e) :
  ∃ N : ℝ, 0 <= N /\ ∀ v : Qc d -> ℝ, Sol (fun y => N * bt x e y) v ->
    ∀ y, e / 4 <= ‖y - x‖ -> lam d / ‖y - x‖ ^ 2 <= v y := by
 obtain ⟨s, hs⟩ : ∃ s : ℝ, s = lam d / (e / 4) ^ 2 + 24 / (e / 4) ^ 2 := ⟨_, rfl⟩
 refine ⟨s ^ 2, QK s, fun v hv => ?_⟩
 refine H3.JZ x (e := e / 4) (by linarith) (g := fun y => 2 * (s ^ 2 * bt x e y)) hv.1
  hv.2.1 (fun y => Qk (by norm_num) (Qk (QK s) (YE x e y)))
  (fun y => (hv.2.2.2 y).symm) ?_
 intro w hw
 have key := H5.UX (H5.YT hd) hv (a := w) (R := e / 4) (s := s) (by linarith) ?_
 · have h1 : lam d / (e / 4) ^ 2 <= v w := by linarith
   exact h1
 · intro z hz
   rw [QA] at hz
   have h1 : bt x e z = 1 := by
      refine Vp he z ?_
      have h2 := norm_add_le (z - w) (w - x)
      rw [sub_add_sub_cancel] at h2
      linarith
   change s ^ 2 <= 2 * (s ^ 2 * bt x e z)
   rw [h1]
   nlinarith [QK s]
lemma up (hd : d = 2 ∨ d = 3) {x : Qc d} {r : ℝ} (hr : 0 < r) {f v : Qc d -> ℝ}
  (hf0 : ∀ y, y ∉ Qe x r -> f y = 0) (hv : Sol f v) :
  ∀ y, 2 * r <= ‖y - x‖ ->
    v y <= lam d / ‖y - x‖ ^ 2 + C0 d * r ^ ss d * ‖y - x‖ ^ (-Qa d) := by
 refine H3.Jq hd x hr (M := 24) (by norm_num) hv.1 hv.2.2.1 ?_ ?_
 · intro w hw
   rw [hv.2.2.2 w, hf0 w, mul_zero, sub_zero]
   rw [QA]
   exact not_lt.2 hw.le
 · intro w hw
   exact H5.JQ (H5.YT hd) hf0 hv hr (by linarith)
end T11
namespace T12
open Cap T
lemma Vs {Ω : Type*} [MeasurableSpace Ω] {P : QE Ω} [Qi P]
  (Y : ℕ -> Ω -> ℝ) (K : ℝ) (N : ℕ)
  (h : ∀ n : ℕ, N <= n -> Qv (fun ω => (Y n ω - Y (n + 1) ω) ^ 2) P /\ ∫ ω, (Y n ω - Y (n + 1) ω) ^ 2 ∂P <= K / ((n : ℝ) + 1) ^ 6) :
  ∀ᵐ ω ∂P, ∃ m : ℝ, Qq (fun n => Y n ω) atTop (𝓝 m) := by
 have key := H1.Jl P
  (fun n ω => N <= n -> |Y n ω - Y (n + 1) ω| <= 1 / ((n : ℝ) + 1) ^ 2) K (by
      intro n
      by_cases hn : N <= n
      · obtain ⟨hi, hb⟩ := h n hn
        have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hm := mul_meas_ge_le_integral_of_nonneg
         (Eventually.of_forall fun ω => QK (Y n ω - Y (n + 1) ω)) hi
         (1 / ((n : ℝ) + 1) ^ 4)
        have hsub : {ω | ¬ (N <= n -> |Y n ω - Y (n + 1) ω| <= 1 / ((n : ℝ) + 1) ^ 2)} ⊆ {ω | 1 / ((n : ℝ) + 1) ^ 4 <= (Y n ω - Y (n + 1) ω) ^ 2} := by
         intro ω hω
         simp only [KJ, not_forall, not_le, exists_prop] at hω
         have h2 := hω.2
         have h3 : (1 / ((n : ℝ) + 1) ^ 2) ^ 2 <= |Y n ω - Y (n + 1) ω| ^ 2 := Ws (by positivity) h2.le 2
         rw [sq_abs] at h3
         have h4 : (1 / ((n : ℝ) + 1) ^ 2) ^ 2 = 1 / ((n : ℝ) + 1) ^ 4 := by rw [div_pow, one_pow, <- pow_mul]
         rw [h4] at h3
         exact h3
        refine (measure_mono hsub).trans ?_
        rw [<- Kp (measure_ne_top P {ω | 1 / ((n : ℝ) + 1) ^ 4 <= (Y n ω - Y (n + 1) ω) ^ 2})]
        apply QU
        have h5 : 1 / ((n : ℝ) + 1) ^ 4 * (P {ω | 1 / ((n : ℝ) + 1) ^ 4 <= (Y n ω - Y (n + 1) ω) ^ 2}).toReal <= K / ((n : ℝ) + 1) ^ 6 := hm.trans hb
        have h6 := Qb h5 (by positivity : (0:ℝ) <= ((n : ℝ) + 1) ^ 4)
        have h7 : ((n : ℝ) + 1) ^ 4 * (1 / ((n : ℝ) + 1) ^ 4 * (P {ω | 1 / ((n : ℝ) + 1) ^ 4 <=
           (Y n ω - Y (n + 1) ω) ^ 2}).toReal) = (P {ω | 1 / ((n : ℝ) + 1) ^ 4 <=
           (Y n ω - Y (n + 1) ω) ^ 2}).toReal := by
         field_simp
        have h8 : ((n : ℝ) + 1) ^ 4 * (K / ((n : ℝ) + 1) ^ 6) = K * (1 / ((n : ℝ) + 1) ^ 2) := by field_simp
        rw [h7, h8] at h6
        exact h6
      · have : {ω | ¬ (N <= n -> |Y n ω - Y (n + 1) ω| <= 1 / ((n : ℝ) + 1) ^ 2)} = ∅ := by
         ext ω
         simp [hn]
        rw [this, measure_empty]
        exact zero_le)
 filter_upwards [key] with ω hω
 have hsum : Summable (fun n : ℕ => dist (Y n ω) (Y n.succ ω)) := by
  refine Summable.of_norm_bounded_eventually_nat H1.Xv ?_
  filter_upwards [hω, Q7 N] with n h1 h2
  rw [Qx dist_nonneg, Real.dist_eq]
  exact h1 h2
 exact cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist hsum)
lemma Vd {η : ℝ} {k n : ℕ} (hk : 6 <= (k : ℝ) * η) (hn : 1 <= n) : (1 / (n : ℝ) ^ k) ^ η <= 64 / ((n : ℝ) + 1) ^ 6 := by
 have h1 : (1 : ℝ) <= n := by exact_mod_cast hn
 have h0 : (0 : ℝ) <= n := by linarith
 have e : (1 / (n : ℝ) ^ k) ^ η = ((n : ℝ) ^ ((k : ℝ) * η))⁻¹ := by rw [one_div, Kl (by positivity), Q3 h0, Q5]
 have h6 : (n : ℝ) ^ 6 <= (n : ℝ) ^ ((k : ℝ) * η) := by
  have := QY h1 hk
  have e6 : (n : ℝ) ^ (6 : ℝ) = (n : ℝ) ^ 6 := by rw [<- Q5]; norm_num
  rwa [e6] at this
 have h7 : ((n : ℝ) + 1) ^ 6 <= 64 * (n : ℝ) ^ 6 := by
  have := Ws (by positivity : (0:ℝ) <= (n : ℝ) + 1) (by linarith : (n : ℝ) + 1 <= 2 * n) 6
  calc ((n : ℝ) + 1) ^ 6 <= (2 * (n : ℝ)) ^ 6 := this
      _ = 64 * (n : ℝ) ^ 6 := by ring
 have hp : (0 : ℝ) < (n : ℝ) ^ 6 := by positivity
 rw [e]
 calc ((n : ℝ) ^ ((k : ℝ) * η))⁻¹ <= ((n : ℝ) ^ 6)⁻¹ := inv_anti₀ hp h6
  _ <= 64 / ((n : ℝ) + 1) ^ 6 := by
    rw [inv_eq_one_div, div_le_div_iff₀ hp (by positivity)]
    linarith
lemma Jb (hd : d = 2 ∨ d = 3) : ss d <= 1 := by
 unfold ss Qa
 rcases hd with rfl | rfl
 · rw [if_pos rfl]
   have : QS 2 <= 3 / 2 := KO.mpr ⟨by norm_num, by norm_num⟩
   linarith
 · rw [if_neg (by norm_num)]
   have : QS 17 <= 5 := KO.mpr ⟨by norm_num, by norm_num⟩
   linarith
def ff (s R c0 y : ℝ) : ℝ := if y < R then (if y = 0 then c0 else y ^ (-s)) else 0
lemma Xh {s R c0 y : ℝ} (hc : 0 <= c0) (hy : 0 <= y) : 0 <= ff s R c0 y := by
 unfold ff
 split_ifs
 · exact hc
 · exact Qt hy _
 · exact le_rfl
lemma VV (s R c0 : ℝ) : Measurable (ff s R c0) := by
 unfold ff
 refine Measurable.ite (measurableSet_lt measurable_id QR) ?_ QR
 exact Measurable.ite (measurableSet_singleton 0) QR (by fun_prop)
lemma Ue (hd : d = 2 ∨ d = 3) {s R c0 y : ℝ} (hs1 : s <= 1) (hR : R <= 1)
  (hy : 0 < y) : 0 <= y ^ (d - 1) • ff s R c0 y /\ y ^ (d - 1) • ff s R c0 y <= (ZJ 0 R).indicator (fun _ => (1 : ℝ)) y := by
 unfold ff
 rw [smul_eq_mul]
 by_cases h : y < R
 · rw [if_pos h, if_neg hy.ne', Wi (Set.mem_Ioo.mpr ⟨hy, h⟩)]
   refine ⟨by positivity, ?_⟩
   have hy1 : y <= 1 := h.le.trans hR
   have h1 : y ^ (d - 1) <= y := by
      rcases hd with rfl | rfl
      · simp
      · have : y ^ (3 - 1) = y * y := by norm_num [sq]
        rw [this]; nlinarith
   have h2 : y ^ (-s) <= y ^ (-(1:ℝ)) := QB hy hy1 (by linarith)
   rw [Real.rpow_neg_one] at h2
   calc y ^ (d - 1) * y ^ (-s) <= y * y⁻¹ := QQ h1 h2 (by positivity) hy.le
      _ = 1 := mul_inv_cancel₀ hy.ne'
 · rw [if_neg h, mul_zero]
   exact ⟨le_rfl, Kx (fun _ _ => zero_le_one) _⟩
lemma z0 (hd : d = 2 ∨ d = 3) {s R c0 : ℝ} (hs1 : s <= 1) (hR0 : 0 < R) (hR : R <= 1)
  (hc : 0 <= c0) : ∫⁻ z : Qc d, Qj (ff s R c0 ‖z‖) <= Qj ((d : ℝ) * (volume : QE (Qc d)).real (Qe 0 1) * R) := by
 have : Nontrivial (Qc d) := by rcases hd with rfl | rfl <;> infer_instance
 have hdim : Module.finrank ℝ (Qc d) = d := by simp
 have hind : Qv ((ZJ 0 R).indicator (fun _ => (1 : ℝ))) volume :=
  (integrable_indicator_iff measurableSet_Ioo).mpr (by exact integrableOn_const (by simp))
 have hint : IntegrableOn (fun y : ℝ => y ^ (d - 1) • ff s R c0 y) (ZK 0) := by
  refine Integrable.mono' (hind.integrableOn (s := ZK 0)) ?_ ?_
  · exact ((measurable_id.pow_const _).smul (VV s R c0)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have := Ue hd (c0 := c0) hs1 hR hy
    rw [Qx this.1]
    exact this.2
 have hI : Qv (fun z : Qc d => ff s R c0 ‖z‖) volume := by
  rw [integrable_fun_norm_addHaar (volume : QE (Qc d)) (f := ff s R c0), hdim]
  exact hint
 rw [<- ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun z => Xh hc (QT z))]
 apply QU
 rw [integral_fun_norm_addHaar (volume : QE (Qc d)) (ff s R c0), hdim]
 have hle : ∫ y in ZK (0 : ℝ), y ^ (d - 1) • ff s R c0 y <= R := by
  calc ∫ y in ZK (0 : ℝ), y ^ (d - 1) • ff s R c0 y
       <= ∫ y in ZK (0 : ℝ), (ZJ 0 R).indicator (fun _ => (1 : ℝ)) y := by
         refine setIntegral_mono_on hint hind.integrableOn measurableSet_Ioi ?_
         intro y hy
         exact (Ue hd hs1 hR hy).2
      _ <= ∫ y, (ZJ 0 R).indicator (fun _ => (1 : ℝ)) y := by
          refine setIntegral_le_integral hind (Eventually.of_forall fun y => ?_)
          exact Kx (fun _ _ => zero_le_one) _
      _ = R := by
          rw [integral_indicator measurableSet_Ioo]
          simp [hR0.le]
 rw [nsmul_eq_mul, smul_eq_mul, <- QG]
 exact Qb hle (by positivity)
lemma Jo {Ω : Type*} [MeasurableSpace Ω] {L : Ω -> Qc d -> ℝ}
  (hL : Measurable (fun q : Ω × Qc d => L q.1 q.2)) (t : ℝ) :
  Measurable (fun q : Ω × Qc d => H4.occ L q.1 (Qe q.2 t)) := by
 have e : (fun q : Ω × Qc d => H4.occ L q.1 (Qe q.2 t)) = fun q : Ω × Qc d =>
      ∫⁻ y, ({z : (Ω × Qc d) × Qc d | dist z.2 z.1.2 < t}.indicator (fun z => Qj (L z.1.1 z.2))) (q, y) := by
  funext q
  unfold H4.occ
  rw [WF _ Q8, <- lintegral_indicator Q8]
  rfl
 rw [e]
 refine Measurable.lintegral_prod_right' ?_
 refine Measurable.indicator ?_ (measurableSet_lt (by fun_prop) QR)
 exact (hL.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).ennreal_ofReal
lemma Vg {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {P : QE Ω}
  [Qi P] {μ : QE E} [IsFiniteMeasure μ] {F : Ω -> E -> ℝ}
  (hF : Measurable (fun q : Ω × E => F q.1 q.2)) {B : ℝ} (hB : ∀ ω x, |F ω x| <= B)
  {g : E × E -> ℝ} (hg : Qv g (μ.prod μ))
  (hle : ∀ᵐ z ∂(μ.prod μ), ∫ ω, F ω z.1 * F ω z.2 ∂P <= g z) :
  Qv (fun ω => (∫ x, F ω x ∂μ) ^ 2) P /\ ∫ ω, (∫ x, F ω x ∂μ) ^ 2 ∂P <= ∫ z, g z ∂(μ.prod μ) := by
 have hΦ : Qv (fun q : Ω × (E × E) => F q.1 q.2.1 * F q.1 q.2.2) (P.prod (μ.prod μ)) := by
  refine Integrable.of_bound (C := B * B) ?_ (Eventually.of_forall fun q => ?_)
  · refine Measurable.aestronglyMeasurable ?_
    exact (hF.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul (hF.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  · rw [Wa, abs_mul]
    exact QQ (hB _ _) (hB _ _) (WM _) ((WM _).trans (hB q.1 q.2.1))
 have e : (fun ω => (∫ x, F ω x ∂μ) ^ 2) = fun ω => ∫ z : E × E, F ω z.1 * F ω z.2 ∂(μ.prod μ) := by
  funext ω
  rw [sq, integral_prod_mul]
 rw [e]
 refine ⟨hΦ.integral_prod_left, ?_⟩
 rw [integral_integral_swap (f := fun ω (z : E × E) => F ω z.1 * F ω z.2) hΦ]
 exact integral_mono_ae hΦ.integral_prod_right hg hle
lemma z7 {r a Λ κ : ℝ} (hr : 0 < r) (hr1 : r <= 1) (ha : 0 < a) (ha1 : a <= 1) (hΛ : 2 <= Λ)
  (hκ : κ <= 1 / 2) (hR : r ^ κ <= a ^ 3 / (4 * Λ)) :
  Λ * r <= r ^ κ /\ Λ * r <= a ^ 3 /\ 4 * r ^ κ <= a /\ 2 * r <= a := by
 have hRp : 0 < r ^ κ := Qh hr κ
 have h1 : r ^ (1 / 2 : ℝ) <= r ^ κ := QB hr hr1 hκ
 have h2 : r = r ^ (1 / 2 : ℝ) * r ^ (1 / 2 : ℝ) := by rw [<- Qm hr]; norm_num
 have h0 : 0 <= r ^ (1 / 2 : ℝ) := Qt hr.le _
 have h3 : r <= r ^ κ * r ^ κ := by
  calc r = r ^ (1 / 2 : ℝ) * r ^ (1 / 2 : ℝ) := h2
      _ <= r ^ κ * r ^ κ := QQ h1 h1 h0 hRp.le
 rw [Wm (by linarith)] at hR
 have ha2 : a ^ 2 <= 1 := pow_le_one₀ ha.le ha1
 have ha3 : a ^ 3 <= a := by nlinarith
 have hΛR : Λ * r ^ κ <= 1 := by nlinarith
 have h8 : 8 * r ^ κ <= a ^ 3 := by nlinarith
 have k1 : Λ * r <= r ^ κ := by
  calc Λ * r <= Λ * (r ^ κ * r ^ κ) := Qb h3 (by linarith)
      _ = (Λ * r ^ κ) * r ^ κ := by ring
      _ <= 1 * r ^ κ := Qd hΛR hRp.le
      _ = r ^ κ := one_mul _
 have k2 : 2 * r <= Λ * r := Qd hΛ hr.le
 exact ⟨k1, by linarith, by linarith, by linarith⟩
lemma Vr (hd : d = 2 ∨ d = 3) {s R c0 : ℝ} (hs1 : s <= 1) (hR0 : 0 < R)
  (hR : R <= 1) (hc : 0 <= c0) {μ : QE (Qc d)} [IsFiniteMeasure μ] (hμ : μ <= volume) :
  Qv (fun z : Qc d × Qc d => ff s R c0 ‖z.1 - z.2‖) (μ.prod μ) /\
      ∫ z : Qc d × Qc d, ff s R c0 ‖z.1 - z.2‖ ∂(μ.prod μ) <=
        (d : ℝ) * (volume : QE (Qc d)).real (Qe 0 1) * R * μ.real KF := by
 have hmeas : Measurable (fun z : Qc d × Qc d => ff s R c0 ‖z.1 - z.2‖) := (VV s R c0).comp (by fun_prop)
 have hnn : ∀ z : Qc d × Qc d, 0 <= ff s R c0 ‖z.1 - z.2‖ := fun z => Xh hc (QT _)
 set J : ℝ := (d : ℝ) * (volume : QE (Qc d)).real (Qe 0 1) * R with hJ
 have hJ0 : 0 <= J := Qk (Qk (Wd _) measureReal_nonneg) hR0.le
 have hL : ∫⁻ z : Qc d × Qc d, Qj (ff s R c0 ‖z.1 - z.2‖) ∂(μ.prod μ) <= Qj (J * μ.real KF) := by
  rw [lintegral_prod _ hmeas.ennreal_ofReal.aemeasurable]
  calc ∫⁻ x, ∫⁻ y, Qj (ff s R c0 ‖x - y‖) ∂μ ∂μ
       <= ∫⁻ _, Qj J ∂μ := by
         refine lintegral_mono fun x => ?_
         calc ∫⁻ y, Qj (ff s R c0 ‖x - y‖) ∂μ <= ∫⁻ y, Qj (ff s R c0 ‖x - y‖) := lintegral_mono' hμ le_rfl
           _ = ∫⁻ z : Qc d, Qj (ff s R c0 ‖z‖) :=
               lintegral_sub_left_eq_self (fun z : Qc d => Qj (ff s R c0 ‖z‖)) x
           _ <= Qj J := z0 hd hs1 hR0 hR hc
      _ = Qj (J * μ.real KF) := by
          rw [lintegral_const, Ww hJ0, measureReal_def, Kp (measure_ne_top μ _)]
 have hint : Qv (fun z : Qc d × Qc d => ff s R c0 ‖z.1 - z.2‖) (μ.prod μ) := by
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hnn)]
  exact lt_of_le_of_lt hL ENNReal.ofReal_lt_top
 refine ⟨hint, ?_⟩
 rw [<- ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hnn)] at hL
 exact (ENNReal.ofReal_le_ofReal_iff (Qk hJ0 measureReal_nonneg)).mp hL
lemma zc {s r : ℝ} (hr : 0 < r) : r ^ (-s) * r ^ s = 1 := by rw [<- Qm hr]; simp
lemma zY {s κ p r δ : ℝ} (hr : 0 < r) (hr1 : r <= 1) (hp : 0 <= p + 1)
  (hκ : κ * (p + 1) = s / 4) (hκ2 : κ <= s / 4) (hδ : r ^ κ <= δ) :
  r ^ (s / 2) * δ ^ (-(p + 1)) <= r ^ κ := by
 have h1 : δ ^ (-(p + 1)) <= (r ^ κ) ^ (-(p + 1)) := QH (Qh hr κ) hδ (by linarith)
 have h2 : (r ^ κ) ^ (-(p + 1)) = r ^ (-(s / 4)) := by
  rw [<- Q3 hr.le]
  congr 1
  linarith
 calc r ^ (s / 2) * δ ^ (-(p + 1)) <= r ^ (s / 2) * r ^ (-(s / 4)) := Qb (h1.trans h2.le) (Qt hr.le _)
  _ = r ^ (s / 4) := by
      rw [<- Qm hr]
      congr 1
      ring
  _ <= r ^ κ := QB hr hr1 hκ2
lemma zb {s r δ Λ : ℝ} (hs0 : 0 <= s) (hs1 : s <= 1) (hr : 0 < r) (hΛ : 1 <= Λ) (hδ : 0 < δ) (h : δ <= Λ * r) : r ^ (-s) <= Λ * δ ^ (-s) := by
 have hΛ0 : 0 < Λ := by linarith
 have h1 : (Λ * r) ^ (-s) <= δ ^ (-s) := QH hδ h (by linarith)
 rw [Wc hΛ0.le hr.le] at h1
 have h2 : Λ ^ s <= Λ := by
  calc Λ ^ s <= Λ ^ (1 : ℝ) := QY hΛ hs1
      _ = Λ := W6 Λ
 have h3 : 0 <= Λ ^ s := Qt hΛ0.le _
 have h4 : 0 <= δ ^ (-s) := Qt hδ.le _
 calc r ^ (-s) = Λ ^ s * (Λ ^ (-s) * r ^ (-s)) := by rw [<- QG, mul_comm (Λ ^ s), zc hΛ0, one_mul]
  _ <= Λ ^ s * δ ^ (-s) := Qb h1 h3
  _ <= Λ * δ ^ (-s) := Qd h2 h4
end T12
namespace T13
open Cap T
lemma kj {Ω : Type*} [MeasurableSpace Ω] {P : QE Ω} {X Y : Ω -> ℝ}
  (hX : Qv X P) (hY : Qv Y P) (hX1 : ∀ᵐ ω ∂P, |X ω| <= 1) :
  Qv (fun ω => X ω * Y ω) P := by
 refine Integrable.mono' hY.norm (hX.aestronglyMeasurable.mul hY.aestronglyMeasurable) ?_
 filter_upwards [hX1] with ω h1
 rw [Wa, Wa, abs_mul]
 exact W9 (WM _) h1
lemma kL (h : Ql P L) {f : Qc d -> ℝ} (hf : Yf f) :
  ∀ᵐ ω ∂P, |Qf (-(∫ x, f x * L ω x))| <= 1 := by
 filter_upwards [h.2.1] with ω hω
 rw [abs_of_pos (QF _)]
 have h0 : 0 <= ∫ x, f x * L ω x := by
  refine Wf ?_
  filter_upwards [hω.2] with x hx
  exact Qk (hf.2.2 x) hx
 exact QL.2 (by linarith)
lemma ke {C r H : ℝ} {x : Qc d} {f g v w : Qc d -> ℝ} (p : Xx C r H x f g v w) : Yf f /\ Sol f v := ⟨p.1.1, p.1.2.2.1⟩
lemma kf {C r H : ℝ} {x : Qc d} {f g v w : Qc d -> ℝ} (p : Xx C r H x f g v w) : Yf g /\ Sol g w := ⟨p.2.1.1, p.2.1.2.2.1⟩
lemma qJ {a M M' : ℝ} (ha : 0 < a) (ha1 : a <= 1) (hM : M <= M') : a ^ (-M) <= a ^ (-M') := QB ha ha1 (by linarith)
end T13
namespace T14
open Cap T
lemma jt (A : Set (Qc d)) {x y : Qc d} (hx : x ∈ A) (hy : y ∉ A) : ∃ z ∈ segment ℝ x y, z ∈ frontier A := by
 by_contra h
 have hn : ∀ z ∈ segment ℝ x y, z ∉ frontier A := fun z hz hf => h ⟨z, hz, hf⟩
 have hin : ∀ z ∈ segment ℝ x y, z ∈ A -> z ∈ interior A := by
  intro z hz hA
  by_contra hi
  exact hn z hz ⟨subset_closure hA, hi⟩
 have hout : ∀ z ∈ segment ℝ x y, z ∉ A -> z ∈ interior Aᶜ := by
  intro z hz hA
  by_contra hi
  refine hn z hz ?_
  rw [<- frontier_compl]
  exact ⟨subset_closure hA, hi⟩
 have hs : IsPreconnected (segment ℝ x y) := (convex_segment x y).isPreconnected
 obtain ⟨z, _, hz1, hz2⟩ := hs (interior A) (interior Aᶜ) isOpen_interior isOpen_interior
  (fun z hz => by
      by_cases hA : z ∈ A
      · exact Or.inl (hin z hz hA)
      · exact Or.inr (hout z hz hA))
  ⟨x, left_mem_segment ℝ x y, hin x (left_mem_segment ℝ x y) hx⟩
  ⟨y, right_mem_segment ℝ x y, hout y (right_mem_segment ℝ x y) hy⟩
 exact interior_subset hz2 (interior_subset hz1)
lemma zB {Ω : Type*} (L : Ω -> Qc d -> ℝ) (ω : Ω) (s : ℝ) :
 boundaryNeighborhoodVolume (L ω) s = volume {x : Qc d | KR x (frontier (H4.occ L ω).support) <= Qj s⁻¹} := rfl
end T14
namespace T15
open Cap T
universe u
lemma XV {s : ℝ} (hs : 0 < s) : Qq (fun t : ℝ => t ^ s) (𝓝[>] 0) (𝓝 0) := by
 have h0 : Qq (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
 have h1 := h0.rpow_const (p := s) (Or.inr hs.le)
 rwa [Zs hs.ne'] at h1
end T15
namespace T18
open Cap T
lemma Vm (hd : d = 2 ∨ d = 3) : ∀ᵐ x : Qc d ∂volume, x ≠ 0 := by
 have hn : Nontrivial (Qc d) := by rcases hd with rfl | rfl <;> infer_instance
 have h0 : (volume : QE (Qc d)) {0} = 0 := measure_singleton 0
 exact compl_mem_ae_iff.mpr h0
end T18
namespace Outer
open T T12
lemma zD {s κ M Λ l R : ℝ} (hκ : 0 < κ) (hM : 0 <= M) (hΛ : 2 <= Λ)
  (hl : 0 < l) (hR : 0 < R) :
  ∃ η r0 : ℝ, 0 < η /\ 0 < r0 /\ r0 <= 1 /\ ∀ r : ℝ, 0 < r -> r <= r0 ->
    ∃ a : ℝ, 0 < a /\ a <= 1 /\ R <= 1 / a /\ r ^ κ <= a ^ 3 / (4 * Λ) /\
      a ^ (-M) * r ^ κ <= r ^ η /\
      8 * (r ^ (-s)) ^ 2 * Qf (-(l / a ^ 2)) <= r ^ κ := by
 set η := κ / (M + 4) with hη
 have hη0 : 0 < η := by rw [hη]; positivity
 have he : η * (M + 4) = κ := WB _ (by positivity)
 have h3 : 4 * η <= κ := by nlinarith
 have hΛ0 : 0 < Λ := by linarith
 have hvan := T15.XV hη0
 have hu := tendsto_rpow_neg_nhdsGT_zero (show -(2 * η) < 0 by linarith)
 have hevan := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((2 * s + κ) / (2 * η)) l hl).comp hu
 have hev : ∀ᶠ r : ℝ in 𝓝[>] 0, r ^ η < 1 / R /\ r ^ η < 1 / (4 * Λ) /\ (r ^ (-(2 * η))) ^ ((2 * s + κ) / (2 * η)) * Qf (-l * r ^ (-(2 * η))) < 1 / 8 :=
  (hvan.eventually_lt_const (by positivity)).and ((hvan.eventually_lt_const (by positivity)).and (hevan.eventually_lt_const (by norm_num)))
 obtain ⟨b, hb, H⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
 change 0 < b at hb
 refine ⟨η, min (b / 2) 1, hη0, by positivity, min_le_right _ _, ?_⟩
 intro r hr hr'
 obtain ⟨h1,h2⟩ := le_min_iff.mp hr'
 obtain ⟨h4,h5,h6⟩ := H (show r ∈ ZJ 0 b from ⟨hr, by linarith⟩)
 have ha : 0 < r ^ η := by positivity
 refine ⟨r ^ η, ha, Ks hr.le h2 hη0.le, ?_, ?_, ?_, ?_⟩
 · rw [Wm ha, mul_comm]
   exact (lt_div_iff₀ hR).mp h4 |>.le
 · calc r ^ κ <= r ^ (η * 4) := QB hr h2 (by linarith)
      _ = (r ^ η) ^ 3 * r ^ η := by
        rw [Q3 hr.le, show (4:ℝ) = ((4 : ℕ) : ℝ) by norm_num, Q5, pow_succ]
      _ <= _ := by rw [div_eq_mul_one_div]; exact Qb h5.le (by positivity)
 · rw [<- Q3 hr.le, <- Qm hr]
   exact QB hr h2 (by nlinarith)
 · have hp : -(2 * η) * ((2 * s + κ) / (2 * η)) = -s + -s + -κ := by
      field_simp
      ring
   have hu' : r ^ (-(2 * η)) = ((r ^ η) ^ 2)⁻¹ := by rw [QJ hr.le, mul_comm (2:ℝ), Q3 hr.le, Wb]
   rw [<- Q3 hr.le, hp, hu', neg_mul, <- WE, Qm hr, Qm hr, QJ hr.le κ] at h6
   rw [<- div_le_one (Qh hr κ), WE]
   linarith
end Outer
namespace Outer
open T
lemma UO {a : ℝ} (ha : 0 <= a) {U V : ℝ -> ℝ≥0∞} {m : ℝ}
  (hU : Qq (fun s : ℝ => Qj (s ^ a) * U s) atTop (𝓝 (Qj m)))
  (hUV : ∀ s : ℝ, 1 < s -> U s <= V s /\ V s <= U (s - 1)) :
  Qq (fun s : ℝ => Qj (s ^ a) * V s) atTop (𝓝 (Qj m)) := by
 have ht : Qq (fun s : ℝ => s - 1) atTop atTop := by
  simp only [sub_eq_add_neg]
  exact tendsto_atTop_add_const_right _ _ tendsto_id
 have hq : Qq (fun s : ℝ => s / (s - 1)) atTop (𝓝 1) := by
  have h1 := (ht.const_div_atTop 1).const_add 1
  rw [add_zero] at h1
  refine h1.congr' ?_
  filter_upwards [Wv (1 : ℝ)] with s hs
  field_simp
  ring
 have hq' := WR (hq.rpow_const (p := a) (Or.inr ha))
 rw [WK, KB] at hq'
 have hB := ENNReal.Tendsto.mul hq' (Or.inl one_ne_zero) (hU.comp ht) (Or.inr K9)
 rw [one_mul] at hB
 refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hU hB ?_ ?_
 · filter_upwards [Wv (1 : ℝ)] with s hs
   exact mul_le_mul' le_rfl (hUV s hs).1
 · filter_upwards [Wv (1 : ℝ)] with s hs
   have h0 : 0 < s - 1 := by linarith
   dsimp only [K4]
   rw [<- QG, <- Ww (Qt (by positivity) _), <- Wc (by positivity) h0.le, WB _ h0.ne']
   exact mul_le_mul' le_rfl (hUV s hs).2
end Outer
namespace T16
open Cap T
lemma gen (a : Qc d) {ρ : ℝ} (hρ : 0 < ρ) {f v : Qc d -> ℝ}
  (hf : ∀ x, 0 <= f x) (hv : Sol f v) (c1 c2 c3 q1 q2 q3 : ℝ)
  (h1 : 0 < q1) (h2 : 0 < q2) (h3 : 0 < q3)
  (halg : ∀ N : ℝ, ρ < N -> (c1 * N ^ (-q1) + c2 * N ^ (-q2) + c3 * N ^ (-q3)) ^ 2
      <= c1 * (q1 * (q1 + 2 - (d : ℝ)) * N ^ (-q1 - 2))
        + c2 * (q2 * (q2 + 2 - (d : ℝ)) * N ^ (-q2 - 2))
        + c3 * (q3 * (q3 + 2 - (d : ℝ)) * N ^ (-q3 - 2)))
  (hb : ∀ x, ‖x - a‖ = ρ -> c1 * ρ ^ (-q1) + c2 * ρ ^ (-q2) + c3 * ρ ^ (-q3) <= v x) :
  ∀ x, ρ <= ‖x - a‖ ->
    c1 * ‖x - a‖ ^ (-q1) + c2 * ‖x - a‖ ^ (-q2) + c3 * ‖x - a‖ ^ (-q3) <= v x := by
 have hc : ∀ q : ℝ, ∀ x : Qc d, ρ <= ‖x - a‖ -> ContDiffAt ℝ 2 (fun x : Qc d => ‖x - a‖ ^ (-q)) x := fun q x hx => H3.Z8 a _ (H3.Ya hρ hx)
 have hcS : ∀ x : Qc d, ρ <= ‖x - a‖ -> ContDiffAt ℝ 2 (fun x : Qc d => c1 * ‖x - a‖ ^ (-q1) + c2 * ‖x - a‖ ^ (-q2)) x := fun x hx => (Qu.mul (hc q1 x hx)).add (Qu.mul (hc q2 x hx))
 have main := H3.Yi a (ρ := ρ)
  (v := fun x => 1 * (c1 * ‖x - a‖ ^ (-q1) + c2 * ‖x - a‖ ^ (-q2)) + c3 * ‖x - a‖ ^ (-q3))
  (w := v) (g := fun x => 2 * f x)
  (fun x hx => (Qu.mul (hcS x hx)).add (Qu.mul (hc q3 x hx)))
  (fun x _ => hv.1.contDiffAt) (fun x _ => hv.2.1 x) ?_ (fun x _ => (hv.2.2.2 x).le) ?_ ?_
 · intro x hx
   have h := main x hx
   simp only [one_mul] at h
   exact h
 · intro x hx
   have hne := H3.Ya hρ hx.le
   rw [H3.Yd (hcS x hx.le) (hc q3 x hx.le) 1 c3, H3.Yd (hc q1 x hx.le) (hc q2 x hx.le) c1 c2, H3.Yb a q1 hne, H3.Yb a q2 hne, H3.Yb a q3 hne]
   have key := halg ‖x - a‖ hx
   have := hf x
   simp only [one_mul]
   linarith
 · intro x hx
   have h := hb x hx
   simp only [hx, one_mul]
   exact h
 · intro ε hε
   have t0 := H3.Ye a
   have tz : ∀ u : ℝ, 0 < u -> Qq (fun x : Qc d => ‖x - a‖ ^ (-u)) (Qn (Qc d)) (𝓝 0) := fun u hu => (WG hu).comp t0
   have t1 := ((((tz q1 h1).const_mul c1).add ((tz q2 h2).const_mul c2)).const_mul 1).add ((tz q3 h3).const_mul c3)
   simp only [mul_zero, add_zero] at t1
   filter_upwards [t1.eventually_lt_const hε] with x hx
   have := hv.2.1 x
   linarith
lemma kA {l μ τ δ A E S Z Z' : ℝ} (hμ : μ <= l) (hl : l = 2 * (4 - δ))
  (h : τ * (6 - δ) + τ ^ 2 <= μ) (h0 : 0 <= E * S) (h1 : E * S <= 1) :
  (l * A + -((l - μ) * E) * (A * S) + 0 * Z) ^ 2
      <= l * (2 * (2 + 2 - δ) * A ^ 2)
        + -((l - μ) * E) * ((2 + τ) * (2 + τ + 2 - δ) * (A ^ 2 * S)) + 0 * Z' := by
 have hm0 : 0 <= (l - μ) * (E * S) := Qk (by linarith) h0
 have hm1 : (l - μ) * (E * S) <= l - μ := Q4 (by linarith) h1
 have h5 : 0 <= A ^ 2 * ((l - μ) * (E * S) * (l - τ * (6 - δ) - τ ^ 2 - (l - μ) * (E * S))) := Qk (QK _) (Qk hm0 (by linarith))
 have h6 : l * (2 * (2 + 2 - δ) * A ^ 2) + -((l - μ) * E) * ((2 + τ) * (2 + τ + 2 - δ) * (A ^ 2 * S)) + 0 * Z'
      - (l * A + -((l - μ) * E) * (A * S) + 0 * Z) ^ 2
      = A ^ 2 * ((l - μ) * (E * S) * (l - τ * (6 - δ) - τ ^ 2 - (l - μ) * (E * S))) := by
  subst hl
  ring
 linarith
lemma kr (a : Qc d) {r μ τ : ℝ} (hr : 0 < r) (hμ : μ <= lam d) (hτ : 0 < τ)
  (hτμ : τ * (6 - (d : ℝ)) + τ ^ 2 <= μ) {f v : Qc d -> ℝ} (hf : ∀ x, 0 <= f x) (hv : Sol f v)
  (hb : ∀ x, ‖x - a‖ = 2 * r -> μ * (2 * r) ^ (-(2 : ℝ)) <= v x) :
  ∀ x, 2 * r <= ‖x - a‖ ->
    (lam d - (lam d - μ) * ((2 * r) ^ τ * ‖x - a‖ ^ (-τ))) * ‖x - a‖ ^ (-(2 : ℝ)) <= v x := by
 have h2r : 0 < 2 * r := by linarith
 have e2 : ∀ N : ℝ, 0 < N -> N ^ (-(2 + τ)) = N ^ (-(2 : ℝ)) * N ^ (-τ) := by
  intro N hN
  rw [<- Qm hN]
  congr 1
  ring
 intro x hx
 have key := gen a h2r hf hv (lam d) (-((lam d - μ) * (2 * r) ^ τ)) 0 2 (2 + τ) 1 (by norm_num) (by linarith) one_pos ?_ ?_ x hx
 · rw [e2 _ (by linarith)] at key
   refine le_trans (le_of_eq ?_) key
   ring
 · intro N hN
   have hpos : 0 < N := by linarith
   have e1 : N ^ (-(2 : ℝ) - 2) = (N ^ (-(2 : ℝ))) ^ 2 := by
      rw [sq, <- Qm hpos]
      norm_num
   have e3 : N ^ (-(2 + τ) - 2) = (N ^ (-(2 : ℝ))) ^ 2 * N ^ (-τ) := by
      rw [sq, <- Qm hpos, <- Qm hpos]
      congr 1
      ring
   have m0 : N ^ τ * N ^ (-τ) = 1 := by rw [<- Qm hpos, add_neg_cancel, W0]
   have m1 : (2 * r) ^ τ * N ^ (-τ) <= 1 := by
      rw [<- m0]
      exact Qd (QP h2r.le hN.le hτ.le) (by positivity)
   rw [e1, e2 N hpos, e3]
   exact kA hμ rfl hτμ (by positivity) m1
 · intro y hy
   have m0 : (2 * r) ^ τ * (2 * r) ^ (-τ) = 1 := by rw [<- Qm h2r, add_neg_cancel, W0]
   refine le_trans (le_of_eq ?_) (hb y hy)
   rw [e2 _ h2r]
   linear_combination (-(lam d - μ) * (2 * r) ^ (-(2 : ℝ))) * m0
lemma jp {l k D B E A P G : ℝ} (hGA : G * A = P ^ 2) (hEG : E * G <= P) (hE : 0 <= E)
  (hG : 0 <= G) (hP : 0 <= P) (hB0 : 0 <= B) (hBD : B <= D) (hBk : B * k = D ^ 2) :
  (l * A + -(D * E) * P + B * E ^ 2 * G) ^ 2 <= l * (l * A ^ 2) + -(D * E) * (2 * l * (P * A)) + B * E ^ 2 * ((2 * l + k) * (G * A)) := by
 have hY0 : 0 <= D * E * P - B * E ^ 2 * G := by
  have h1 : B * E * (E * G) <= B * E * P := Qb hEG (by positivity)
  have h2 : B * (E * P) <= D * (E * P) := Qd hBD (by positivity)
  linarith
 have hY1 : D * E * P - B * E ^ 2 * G <= D * E * P := by
  have : 0 <= B * E ^ 2 * G := by positivity
  linarith
 have hY2 := Ws hY0 hY1 2
 have h4 : l * (l * A ^ 2) + -(D * E) * (2 * l * (P * A)) + B * E ^ 2 * ((2 * l + k) * (G * A))
      - (l * A + -(D * E) * P + B * E ^ 2 * G) ^ 2
      = B * k * E ^ 2 * (G * A) - (D * E * P - B * E ^ 2 * G) ^ 2 := by ring
 have h5 : B * k * E ^ 2 * (G * A) = (D * E * P) ^ 2 := by
  rw [hGA, hBk]
  ring
 linarith
lemma ks (hd : d = 2 ∨ d = 3) (a : Qc d) {ρ κ : ℝ} (hρ : 0 < ρ) (hκ0 : 0 <= κ)
  (hκ : κ <= ss d * (3 * Qa d - (d : ℝ)) / 4)
  {f v : Qc d -> ℝ} (hf : ∀ x, 0 <= f x) (hv : Sol f v)
  (hb : ∀ x, ‖x - a‖ = ρ -> (lam d - κ) * ρ ^ (-(2 : ℝ)) <= v x) :
  ∀ x, ρ <= ‖x - a‖ ->
    lam d * ‖x - a‖ ^ (-(2 : ℝ)) - 2 * κ * ρ ^ ss d * ‖x - a‖ ^ (-Qa d) <= v x := by
 have hk := T11.k_pos hd
 obtain ⟨hp, hp2, -⟩ := H3.Z9 hd
 obtain ⟨k, hkdef⟩ : ∃ k, k = ss d * (3 * Qa d - (d : ℝ)) := ⟨_, rfl⟩
 rw [<- hkdef] at hk hκ
 have hss : ss d = Qa d - 2 := rfl
 have hlam : lam d = 2 * (4 - (d : ℝ)) := rfl
 generalize Qa d = p at *
 generalize ss d = s at *
 generalize lam d = l at *
 obtain ⟨B, hB⟩ : ∃ B, B = (2 * κ) ^ 2 / k := ⟨_, rfl⟩
 have hB0 : 0 <= B := by rw [hB]; positivity
 have hBk : B * k = (2 * κ) ^ 2 := by rw [hB]; field_simp
 have hBκ : B <= κ := by
  rw [hB, WY hk]
  nlinarith
 obtain ⟨E, hE⟩ : ∃ E, E = ρ ^ s := ⟨_, rfl⟩
 have hE0 : 0 <= E := by rw [hE]; positivity
 rw [<- hE]
 intro x hx
 have key := gen a hρ hf hv l (-(2 * κ * E)) (B * E ^ 2) 2 p (2 * p - 2) (by norm_num) (by linarith) (by linarith) ?_ ?_ x hx
 · have h2 : 0 <= B * E ^ 2 * ‖x - a‖ ^ (-(2 * p - 2)) := by positivity
   linarith
 · intro N hN
   have hpos : 0 < N := by linarith
   have e1 : N ^ (-(2 : ℝ) - 2) = (N ^ (-(2 : ℝ))) ^ 2 := by
      rw [sq, <- Qm hpos]
      norm_num
   have e2 : N ^ (-p - 2) = N ^ (-p) * N ^ (-(2 : ℝ)) := by
      rw [<- Qm hpos]
      congr 1
   have e3 : N ^ (-(2 * p - 2) - 2) = N ^ (-(2 * p - 2)) * N ^ (-(2 : ℝ)) := by
      rw [<- Qm hpos]
      congr 1
   have e4 : N ^ (-(2 * p - 2)) * N ^ (-(2 : ℝ)) = (N ^ (-p)) ^ 2 := by
      rw [sq, <- Qm hpos, <- Qm hpos]
      congr 1
      ring
   have e5 : E * N ^ (-(2 * p - 2)) <= N ^ (-p) := by
      have h1 : E <= N ^ s := by
       rw [hE]
       exact QP hρ.le hN.le (by linarith)
      calc E * N ^ (-(2 * p - 2)) <= N ^ s * N ^ (-(2 * p - 2)) := Qd h1 (by positivity)
       _ = N ^ (-p) := by
           rw [<- Qm hpos]
           congr 1
           rw [hss]
           ring
   have c1' : 2 * (2 + 2 - (d : ℝ)) = l := by rw [hlam]; ring
   have c2 : p * (p + 2 - (d : ℝ)) = 2 * l := by rw [hp, hlam]; ring
   have c3 : (2 * p - 2) * (2 * p - 2 + 2 - (d : ℝ)) = 2 * l + k := by rw [<- c2, hkdef, hss]; ring
   rw [e1, e2, e3, c1', c2, c3]
   exact jp e4 e5 hE0 (by positivity) (by positivity) hB0 (by linarith) hBk
 · intro y hy
   have b1 : E * ρ ^ (-p) = ρ ^ (-(2 : ℝ)) := by
      rw [hE, <- Qm hρ]
      congr 1
      rw [hss]
      ring
   have b2 : E ^ 2 * ρ ^ (-(2 * p - 2)) = ρ ^ (-(2 : ℝ)) := by
      rw [hE, sq, <- Qm hρ, <- Qm hρ]
      congr 1
      rw [hss]
      ring
   have b3 : B * ρ ^ (-(2 : ℝ)) <= κ * ρ ^ (-(2 : ℝ)) := Qd hBκ (by positivity)
   have b4 : l * ρ ^ (-(2 : ℝ)) + -(2 * κ * E) * ρ ^ (-p) + B * E ^ 2 * ρ ^ (-(2 * p - 2)) = (l - 2 * κ + B) * ρ ^ (-(2 : ℝ)) := by linear_combination (-(2 * κ)) * b1 + B * b2
   have b5 := hb y hy
   rw [b4]
   linarith
lemma UT {l μ τ k : ℝ} (hl : 0 < l) (hμ0 : 0 <= μ) (hτ : 0 < τ) (hk : 0 < k) : ∃ K : ℝ, 2 <= K /\ (l - μ) * (2 / K) ^ τ <= k / 4 := by
 obtain ⟨u, hu⟩ : ∃ u : ℝ, u = (k / (4 * l)) ^ (1 / τ) := ⟨_, rfl⟩
 have hu0 : 0 < u := by rw [hu]; positivity
 have huτ : u ^ τ = k / (4 * l) := by rw [hu, <- Q3 (by positivity), one_div_mul_cancel hτ.ne', W6]
 obtain ⟨m, hm⟩ : ∃ m : ℝ, m = min 1 u := ⟨_, rfl⟩
 have hm0 : 0 < m := by rw [hm]; exact lt_min one_pos hu0
 have hm1 : m <= 1 := by rw [hm]; exact min_le_left _ _
 have hmu : m <= u := by rw [hm]; exact min_le_right _ _
 refine ⟨2 / m, ?_, ?_⟩
 · rw [Wm hm0]
   linarith
 · have e : 2 / (2 / m) = m := by field_simp
   rw [e]
   have h1 : m ^ τ <= k / (4 * l) := by
      rw [<- huτ]
      exact QP hm0.le hmu hτ.le
   calc (l - μ) * m ^ τ <= l * m ^ τ :=
         Qd (by linarith) (by positivity)
      _ <= l * (k / (4 * l)) := Qb h1 hl.le
      _ = k / 4 := by field_simp
lemma JO (hd : d = 2 ∨ d = 3) {c : ℝ} (hc : 0 < c) :
  ∃ C : ℝ, 0 < C /\ ∀ (r : ℝ) (x : Qc d) (f v : Qc d -> ℝ), 0 < r -> Yf f ->
    (∀ y, y ∉ Qe x r -> f y = 0) -> Sol f v ->
    (∀ y, ‖y - x‖ = 2 * r -> c / r ^ 2 <= v y) -> YW C r x f v := by
 have hd2 : (2 : ℝ) <= d := by rcases hd with rfl | rfl <;> norm_num
 have hd3 : (d : ℝ) <= 3 := by rcases hd with rfl | rfl <;> norm_num
 have hlam : 0 < lam d := by unfold lam; linarith
 have hlam4 : lam d <= 4 := by unfold lam; linarith
 have hk := T11.k_pos hd
 have hs := T8.Y7 hd
 obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = min (4 * c) (lam d) := ⟨_, rfl⟩
 have hμ0 : 0 < μ := by rw [hμ]; exact lt_min (by linarith) hlam
 have hμ1 : μ <= 4 * c := by rw [hμ]; exact min_le_left _ _
 have hμ2 : μ <= lam d := by rw [hμ]; exact min_le_right _ _
 obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = μ / 5 := ⟨_, rfl⟩
 have hτ0 : 0 < τ := by rw [hτ]; positivity
 have hτ1 : τ <= 1 := by linarith
 have hτμ : τ * (6 - (d : ℝ)) + τ ^ 2 <= μ := by nlinarith
 obtain ⟨K, hK2, hK⟩ := UT hlam hμ0.le hτ0 hk
 have hK0 : 0 < K := by linarith
 obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = (lam d - μ) * (2 / K) ^ τ := ⟨_, rfl⟩
 rw [<- hκ] at hK
 have hκ0 : 0 <= κ := by
  rw [hκ]
  exact Qk (by linarith) (by positivity)
 have hKs : 0 < K ^ ss d := by positivity
 refine ⟨24 * 2 ^ Qa d + (lam d + 2 * κ) * K ^ ss d + 1, by positivity, ?_⟩
 intro r x f v hr hT hf0 hv hsph
 refine ⟨hT, hf0, hv, ?_⟩
 intro y hy
 have hpos : 0 < ‖y - x‖ := by linarith
 have hKr : 0 < K * r := by positivity
 have hX : 0 <= r ^ ss d * ‖y - x‖ ^ (-Qa d) := by positivity
 have hKrs : (K * r) ^ ss d = K ^ ss d * r ^ ss d := Wc hK0.le hr.le
 have hup : v y <= lam d / ‖y - x‖ ^ 2 + (24 * 2 ^ Qa d) * r ^ ss d * ‖y - x‖ ^ (-Qa d) :=
  H3.Jq hd x hr (M := 24) (by norm_num) hv.1 hv.2.2.1
      (fun w hw => by
        rw [hv.2.2.2 w, hf0 w, mul_zero, sub_zero]
        rw [QA]
        exact not_lt.2 hw.le)
      (fun w hw => H5.JQ (H5.YT hd) hf0 hv hr (by linarith)) y hy
 have hlow2 := kr x hr hμ2 hτ0 hτμ hT.2.2 hv (fun z hz => by
  refine le_trans ?_ (hsph z hz)
  rw [<- H3.Yr _ _ (by linarith), div_le_div_iff₀ (by positivity) (by positivity)]
  have : μ * r ^ 2 <= 4 * c * r ^ 2 := Qd hμ1 (by positivity)
  linarith)
 have hlo : lam d / ‖y - x‖ ^ 2 - (lam d + 2 * κ) * K ^ ss d * (r ^ ss d * ‖y - x‖ ^ (-Qa d)) <= v y := by
  rw [H3.Yr _ _ hpos.le]
  have h1 : 0 <= lam d * K ^ ss d * (r ^ ss d * ‖y - x‖ ^ (-Qa d)) := by positivity
  have h2 : 0 <= 2 * κ * K ^ ss d * (r ^ ss d * ‖y - x‖ ^ (-Qa d)) := by positivity
  rcases le_total (K * r) ‖y - x‖ with h | h
  · have h3 := ks hd x hKr hκ0 hK hT.2.2 hv (fun z hz => by
       have h4 := hlow2 z (by rw [hz]; nlinarith)
       rw [hz] at h4
       have h5 : (2 * r) ^ τ * (K * r) ^ (-τ) = (2 / K) ^ τ := by
        rw [QJ hKr.le, <- WE, <- WX (by linarith) hKr.le, mul_div_mul_right _ _ hr.ne']
       rw [h5, <- hκ] at h4
       exact h4) y h
    rw [hKrs] at h3
    linarith
  · have h3 := hv.2.1 y
    have h4 : ‖y - x‖ ^ (-(2 : ℝ)) = ‖y - x‖ ^ ss d * ‖y - x‖ ^ (-Qa d) := by
       rw [<- Qm hpos]
       congr 1
       unfold ss
       ring
    have h5 : ‖y - x‖ ^ ss d <= K ^ ss d * r ^ ss d := by
       rw [<- hKrs]
       exact QP hpos.le h hs.le
    have h6 : ‖y - x‖ ^ (-(2 : ℝ)) <= K ^ ss d * r ^ ss d * ‖y - x‖ ^ (-Qa d) := by
       rw [h4]
       exact Qd h5 (by positivity)
    have h7 := Qb h6 hlam.le
    change lam d * ‖y - x‖ ^ (-(2 : ℝ)) - _ <= v y
    linarith
 have hA : 0 <= (24 * 2 ^ Qa d : ℝ) * (r ^ ss d * ‖y - x‖ ^ (-Qa d)) := by positivity
 have hB : 0 <= (lam d + 2 * κ) * K ^ ss d * (r ^ ss d * ‖y - x‖ ^ (-Qa d)) := by positivity
 rw [abs_le]
 constructor <;> linarith
end T16
namespace Mass
open Cap T T11
def XP (d : ℕ) : ℝ := ∫ y : Qc d, bt 0 1 y
def YC (x : Qc d) (b : ℝ) (y : Qc d) : ℝ := b ^ d / XP d * bt 0 1 (b • (y - x))
lemma zM (d : ℕ) : 0 < XP d := by
 have ht := YB (0 : Qc d) one_pos
 exact ht.1.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero ht.2.1 ht.2.2 (qO one_pos 0 (Wg one_pos)).ne'
lemma JL (x : Qc d) {b : ℝ} (hb : 0 < b) : Yf (YC x b) := by
 have hf := YB (0 : Qc d) one_pos
 have hi := zM d
 let T := QI ℝ (Qc d)
 refine ⟨Qy.mul (H6.Yp hf.1 T b x),
  (hf.2.1.comp_isClosedEmbedding (H6.YU T hb x)).mul_left, fun y => Qk (by positivity) (YE _ _ _)⟩
lemma JA (x : Qc d) (b : ℝ) (y z : Qc d) (hyz : ‖y - x‖ = ‖z - x‖) : YC x b y = YC x b z := by simp only [YC,bt,sub_zero,WD,hyz]
lemma Xq (x : Qc d) {b : ℝ} (hb : 0 < b) (y : Qc d) (hy : 1 / b <= ‖y - x‖) : YC x b y = 0 := by
 unfold YC
 rw [Y4 one_pos _ ?_,mul_zero]
 rw [QA,sub_zero,WD,Qx hb.le,not_lt,mul_comm]
 exact (WY hb).mp hy
lemma Vz (x : Qc d) {b : ℝ} (hb : 0 < b) : (∫ y, YC x b y) = 1 := by
 unfold YC
 rw [QC, integral_sub_right_eq_self (fun y : Qc d => bt 0 1 (b • y)) x, Measure.integral_comp_smul_of_nonneg volume (bt (0 : Qc d) 1) b (hR := hb.le), smul_eq_mul, finrank_euclideanSpace, Fintype.card_fin]
 change b ^ d / XP d * ((b ^ d)⁻¹ * XP d) = 1
 have hi := zM d
 field_simp
lemma Uq (x : Qc d) {b : ℝ} (hb : 0 < b) (y : Qc d) :
  |YC x b y| <= ((volume : QE (Qc d)).real (Qe 0 1) / XP d) /
      (volume : QE (Qc d)).real (Qo x (1 / b)) := by
 have hI := zM d
 have hV : 0 < (volume : QE (Qc d)).real (Qe 0 1) := ZS (Wx.measure_pos volume ⟨0, Wg one_pos⟩).ne' measure_ball_lt_top.ne
 rw [QX ((JL x hb).2.2 y), Zc volume x (by positivity), finrank_euclideanSpace,Fintype.card_fin]
 refine (Q4 (by positivity : 0 <= b ^ d / XP d) (show bt (0 : Qc d) 1 (b • (y - x)) <= 1 from Wk.le_one _)).trans ?_
 rw [div_pow,one_pow]
 exact le_of_eq (by field_simp)
lemma Ur {l : Qc d -> ℝ} (hl : Qv l)
  {b : ℕ -> ℝ} (hb : Qq b atTop atTop) :
  ∀ᵐ x ∂volume, Qq (fun n => ∫ y, YC x (b n) y * l y) atTop (𝓝 (l x)) := by
 have hv : Qq (fun n => 1 / b n) atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨hb.const_div_atTop 1, (hb.eventually (Wv 0)).mono fun n hn => one_div_pos.mpr hn⟩
 filter_upwards [(Besicovitch.vitaliFamily volume).ae_tendsto_average_norm_sub hl.locallyIntegrable] with x hx
 have hh := (hx.comp (Besicovitch.tendsto_filterAt volume x)).comp hv
 refine tendsto_integral_smul_of_tendsto_average_norm_sub
  (g := fun n => YC x (b n)) ((volume : QE (Qc d)).real (Qe 0 1) / XP d)
  hh (Eventually.of_forall fun n => hl.integrableOn) ?_ ?_ ?_
 · exact tendsto_const_nhds.congr' ((hb.eventually (Wv 0)).mono fun n hn => (Vz x hn).symm)
 · filter_upwards [hb.eventually (Wv 0)] with n hn y hy
   rw [KT,dist_eq_norm]
   exact le_of_not_ge fun h => hy (Xq x hn y h)
 · exact (hb.eventually (Wv 0)).mono fun n hn => Uq x hn
lemma Uh [Qi P] (h : Ql P L)
  {b : ℕ -> ℝ} (hb : Qq b atTop atTop) :
  ∀ᵐ x ∂volume, ∀ᵐ ω ∂P, Qq (fun n => ∫ y, YC x (b n) y * L ω y) atTop (𝓝 (L ω x)) /\ 0 <= L ω x := by
 refine (ZL ?_).mp ?_
 · refine MeasurableSet.inter (measurableSet_tendsto_fun ?_ h.1) (measurableSet_le QR h.1)
   intro n
   have hk : Continuous (fun q : Qc d × Qc d => YC q.1 (b n) q.2) := by
      unfold YC
      have hh : Continuous (fun q : Qc d × Qc d => b n • (q.2 - q.1)) := by fun_prop
      exact QN.mul ((YB (0 : Qc d) one_pos).1.continuous.comp hh)
   have m1 := hk.measurable.comp (show Measurable (fun q : (Ω × Qc d) × Qc d => (q.1.2,q.2)) by fun_prop)
   have m2 := h.1.comp (show Measurable (fun q : (Ω × Qc d) × Qc d => (q.1.1,q.2)) by fun_prop)
   have ht := (m1.mul m2).stronglyMeasurable.integral_prod_right' (ν := (volume : QE (Qc d)))
   simp only [Kc] at ht
   exact ht.measurable
 · filter_upwards [h.2.1] with ω hω
   exact (Ur hω.1 hb).and hω.2
end Mass
namespace Mass
open T Cap
def Yk (x : Qc d) (b m : ℝ) (y : Qc d) : ℝ := m * YC x b y
lemma VM (x : Qc d) {b m : ℝ} (hb : 0 < b) (hm : 0 <= m) : Yf (Yk x b m) := T11.Yx (JL x hb) hm
lemma Up (hd : d = 2 ∨ d = 3) {Ω : Type*} [MeasurableSpace Ω]
  {P : QE Ω} [Qi P] {L : Ω -> Qc d -> ℝ} (h : Ql P L)
  {b : ℕ -> ℝ} (hb : Qq b atTop atTop) :
  ∃ x : Qc d, x ≠ 0 /\ (¬ ∀ᵐ ω ∂P, L ω x = 0) /\
    (∀ᵐ ω ∂P, Qq (fun n => ∫ y, YC x (b n) y * L ω y) atTop (𝓝 (L ω x)) /\ 0 <= L ω x) := by
 by_contra H
 have hz : ∀ᵐ x ∂volume, ∀ᵐ ω ∂P, L ω x = 0 := by
  filter_upwards [T18.Vm hd,Uh h hb] with x hx hx'
  exact by_contra fun hc => H ⟨x,hx,hc,hx'⟩
 have hz' : ∀ᵐ ω ∂P, ∀ᵐ x ∂volume, L ω x = 0 := (ZL (p := fun ω x => L ω x = 0) (measurableSet_eq_fun h.1 QR)).mpr hz
 obtain ⟨z,hz1⟩ := T11.Xf hd
 have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz1]; norm_num)
 have he : ∀ᵐ ω ∂P, z ∉ (H4.occ L ω).support := by
  filter_upwards [hz'] with ω hω
  refine W1.mpr ⟨KF,Filter.univ_mem,?_⟩
  unfold H4.occ
  rw [WF _ MeasurableSet.univ, Measure.restrict_univ]
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [hω] with x hx
  simp [hx]
 have hp := H4.UJ (H5.YT hd) h hz0 (T10.kH hd (H4.Ym h) hz0)
 have hp' : P {ω | z ∉ (H4.occ L ω).support} = 1 := by
  rw [<- show P KF = 1 by simp]
  apply measure_congr
  filter_upwards [he] with ω hω
  exact propext ⟨fun _ => trivial,fun _ => hω⟩
 have hv : Qf (-(lam d / ‖z‖ ^ 2)) < 1 := by
  have hl := T8.Jm hd
  rw [hz1,ZY]
  exact neg_neg_of_pos (by positivity)
 rw [hp] at hp'
 exact (ne_of_lt (show Qj (Qf (-(lam d / ‖z‖ ^ 2))) < 1 by rw [<- KB]; exact (WQ one_pos).mpr hv)) hp'
def E (m z : ℝ) : ℝ := Qf (-(m * max z 0))
lemma Ebd {m : ℝ} (hm : 0 <= m) (z : ℝ) : |E m z| <= 1 := by
 unfold E
 rw [abs_of_pos (QF _)]
 exact QL.mpr (WS.mpr (Qk hm (le_max_right _ _)))
lemma UF {Ω : Type*} [MeasurableSpace Ω] {X : Ω -> ℝ} (h : Measurable X) (m : ℝ) : Measurable (fun ω => E m (X ω)) := (QR.mul (h.max QR)).neg.exp
lemma qD {Ω : Type*} [MeasurableSpace Ω] {P : QE Ω} [Qi P]
  {X : Ω -> ℝ} (h : Measurable X) {m : ℝ} (hm : 0 <= m) :
  Qv (fun ω => E m (X ω)) P :=
 Integrable.of_bound (UF h m).aestronglyMeasurable 1 (Eventually.of_forall fun ω => by rw [Wa]; exact Ebd hm _)
lemma Xt {Ω : Type*} [MeasurableSpace Ω] {P : QE Ω} [Qi P]
  {X : Ω -> ℝ} (h : Measurable X) (hx : ¬ ∀ᵐ ω ∂P, X ω = 0)
  (hx0 : ∀ᵐ ω ∂P, 0 <= X ω) {m m' : ℝ} (hm : 0 <= m) (hm' : m < m') :
  (∫ ω, E m' (X ω) ∂P) < ∫ ω, E m (X ω) ∂P := by
 have hi := qD (P := P) h hm
 have hi' := qD (P := P) h (hm.trans hm'.le)
 have hn : ∀ᵐ ω ∂P, 0 <= E m (X ω) - E m' (X ω) := by
  filter_upwards with ω
  exact Wz.mpr (Q6.mpr (neg_le_neg (Qd hm'.le (le_max_right _ _))))
 rw [<- sub_pos, <- WI hi hi']
 refine lt_of_le_of_ne (Wf hn) fun hz => hx ?_
 have he := (integral_eq_zero_iff_of_nonneg_ae hn (hi.sub hi')).mp hz.symm
 filter_upwards [he,hx0] with ω hω hω0
 have hh := Real.exp_injective (sub_eq_zero.mp hω)
 rw [max_eq_left hω0] at hh
 exact (mul_eq_mul_right_iff.mp (neg_inj.mp hh)).resolve_left hm'.ne
lemma qS {Ω : Type*} [MeasurableSpace Ω] {P : QE Ω} [Qi P]
  {X : Ω -> ℝ} (h : Measurable X) {l : ℝ} (hl : 0 < l) :
  ∃ m : ℝ, 0 < m /\ Qf (-l) < ∫ ω, E (2 * m) (X ω) ∂P := by
 have H := Wr (μ := P)
  (F := fun (n : ℕ) ω => E (2 * (1 / ((n:ℝ) + 1))) (X ω))
  (f := fun _ => (1:ℝ)) (fun _ => (1:ℝ)) (fun n => (UF h _).aestronglyMeasurable)
  (Q2 1) (fun n => Eventually.of_forall fun ω => by
      rw [Wa]; exact Ebd (by positivity) _) (by
      filter_upwards with ω
      have hh := (((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2).mul_const (max (X ω) 0)).neg.rexp
      simpa only [E,mul_zero,zero_mul,neg_zero,WW] using hh)
 rw [integral_const,probReal_univ,one_smul] at H
 obtain ⟨n,hn⟩ := (H.eventually_const_lt (ZY.mpr (by linarith : -l < 0))).exists
 exact ⟨_, by positivity, hn⟩
lemma XX [Qi P] (h : Ql P L)
  {b : ℕ -> ℝ} (hb : ∀ n, 0 < b n) {x : Qc d}
  (hx : ∀ᵐ ω ∂P, Qq (fun n => ∫ y, YC x (b n) y * L ω y) atTop (𝓝 (L ω x)) /\ 0 <= L ω x) {m : ℝ} (hm : 0 <= m) :
  Qq (fun n => ∫ ω, |Qf (-(∫ y, Yk x (b n) m y * L ω y)) - E m (L ω x)| ∂P) atTop (𝓝 0) := by
 have hic := fun n => VM x (hb n) hm
 have hxM : Measurable (fun ω => L ω x) := h.1.comp measurable_prodMk_right
 have hh := Wr (μ := P)
  (F := fun n ω => |Qf (-(∫ y, Yk x (b n) m y * L ω y)) - E m (L ω x)|)
  (f := fun _ => (0:ℝ)) (fun _ => (2:ℝ)) ?_ (Q2 _) ?_ ?_
 · simpa using hh
 · exact fun n => (((H4.YN h (hic n)).neg.exp.sub (UF hxM m)).abs).aestronglyMeasurable
 · intro n
   filter_upwards [T13.kL h (hic n)] with ω hω
   rw [Wa,abs_abs]
   exact (abs_sub _ _).trans (WU hω (Ebd hm _) |>.trans (by norm_num))
 · filter_upwards [hx] with ω hω
   have h1 := ((hω.1.const_mul m).neg.rexp.sub_const (E m (L ω x))).abs
   simp only [E,max_eq_left hω.2,sub_self,abs_zero] at h1
   simp only [Yk,QG,QC,E,max_eq_left hω.2]
   exact h1
end Mass
namespace Mass
open Cap T
lemma Ja (x z : Qc d) (b m : ℝ) {s : ℝ} (hs : 0 < s) :
  (fun y => s ^ 4 * Yk x b m (s • (y - (z - s⁻¹ • x)))) = Yk z (b * s) (m * s ^ (4 - (d:ℝ))) := by
 funext y
 have he : s • (y - (z - s⁻¹ • x)) - x = s • (y - z) := by
  rw [show y - (z - s⁻¹ • x) = y - z + s⁻¹ • x by abel, smul_add,smul_inv_smul₀ hs.ne',add_sub_cancel_right]
 have hp : s ^ (4 - (d:ℝ)) = s ^ (4:ℕ) / s ^ d := by rw [WV hs,Q5,<- Q5 s 4]; norm_num
 unfold Yk YC
 rw [he, mul_smul, hp, mul_pow]
 field_simp
lemma Xl {x : Qc d} {b m : ℝ} {v : Qc d -> ℝ}
  (hv : Sol (Yk x b m) v) (z : Qc d) {s : ℝ} (hs : 0 < s) :
  Sol (Yk z (b * s) (m * s ^ (4 - (d:ℝ)))) (fun y => s ^ 2 * v (s • (y - (z - s⁻¹ • x)))) := by
 have H := H6.Yy hv (QI ℝ (Qc d)) hs (z - s⁻¹ • x)
 rw [<- Ja x z b m hs]
 exact H
lemma VS [Qi P] (h : Ql P L)
  {b : ℕ -> ℝ} (hb : ∀ n, 0 < b n) {x : Qc d}
  (hx : ∀ᵐ ω ∂P, Qq (fun n => ∫ y, YC x (b n) y * L ω y) atTop (𝓝 (L ω x)) /\ 0 <= L ω x) {m : ℝ} (hm : 0 <= m)
  {v : ℕ -> Qc d -> ℝ} (hv : ∀ n, Sol (Yk x (b n) m) (v n)) :
  Qq (fun n => Qf (-v n 0)) atTop (𝓝 (∫ ω, E m (L ω x) ∂P)) := by
 rw [Kb]
 refine squeeze_zero (fun _ => QT _) (fun n => ?_) (XX h hb hx hm)
 have h1 := VM x (hb n) hm
 have h2 : Measurable (fun ω => L ω x) := h.1.comp measurable_prodMk_right
 rw [<- H4.laplace_exp h h1 (hv n),<- WI (T11.Yn h h1 (hv n)) (qD h2 hm)]
 exact norm_integral_le_integral_norm _
lemma Vq (hd : d = 2 ∨ d = 3) {Ω : Type*} [MeasurableSpace Ω]
  {P : QE Ω} [Qi P] {L : Ω -> Qc d -> ℝ} (h : Ql P L) :
  ∃ (m c : ℝ) (b : ℕ -> ℝ) (v w : ℕ -> Qc d -> ℝ),
    0 < m /\ 0 < c /\ Qq b atTop atTop /\ ∀ n, 1 <= b n /\
    Sol (Yk 0 (b n) m) (v n) /\ Sol (Yk 0 (b n) (2*m)) (w n) /\
    ∀ y : Qc d, ‖y‖ = 2 -> c <= v n y /\ c <= w n y - v n y /\ w n y <= lam d / 4 := by
 set b : ℕ -> ℝ := fun n => (n:ℝ) + 1
 have hb : Qq b atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
 have hb0 : ∀ n, 0 < b n := fun n => by unfold b; positivity
 obtain ⟨x,hx,hx',hg⟩ := Up hd h hb
 have hX : Measurable (fun ω => L ω x) := h.1.comp measurable_prodMk_right
 have hX0 := hg.mono fun ω hω => hω.2
 have hl := T8.Jm hd
 have hx0 : 0 < ‖x‖ := Wt.mpr hx
 obtain ⟨m, hm, hml⟩ := qS (P := P) hX (l := lam d / ‖x‖ ^ 2) (by positivity)
 have h1 := Xt hX hx' hX0 (le_refl 0) hm
 have h2 := Xt hX hx' hX0 hm.le (show m < 2*m by linarith)
 have e0 : (∫ ω, E 0 (L ω x) ∂P) = 1 := by simp [E]
 rw [e0] at h1
 choose v hv using fun n => H4.Ym h _ (VM x (hb0 n) hm.le)
 choose w hw using fun n => H4.Ym h _ (VM x (hb0 n) (by positivity : 0 <= 2*m))
 have hv0 := VS h hb0 hg hm.le hv
 have hw0 := VS h hb0 hg (by positivity : 0 <= 2*m) hw
 obtain ⟨c,hc,hc'⟩ := exists_between (lt_min (sub_pos.mpr h1) (sub_pos.mpr h2))
 have A := ((hv0.const_sub 1).eventually_const_lt (lt_min_iff.mp hc').1).and (((hv0.sub hw0).eventually_const_lt (lt_min_iff.mp hc').2).and (hw0.eventually_const_lt hml))
 set s := ‖x‖ / 2 with hs
 have hs0 : 0 < s := by rw [hs]; positivity
 have hb' := hb.atTop_mul_const hs0
 obtain ⟨N,hN⟩ := eventually_atTop.mp (A.and (hb'.eventually (Q7 1)))
 let tr := fun y : Qc d => s • (y - ((0:Qc d) - s⁻¹ • x))
 refine ⟨m * s ^ (4 - (d:ℝ)),s ^ 2 * c,fun n => b (n + N) * s,
  fun n y => s ^ 2 * v (n+N) (tr y), fun n y => s ^ 2 * w (n+N) (tr y), by positivity,
  by positivity, (tendsto_add_atTop_iff_nat N).mpr hb', ?_⟩
 intro n
 obtain ⟨⟨h3,h4,h5⟩,hb1⟩ := hN (n+N) (Nat.le_add_left _ _)
 refine ⟨hb1, Xl (hv _) 0 hs0, by rw [<- QG]; exact Xl (hw _) 0 hs0, ?_⟩
 intro y hy
 have ht : ‖tr y - x‖ = ‖(0:Qc d) - x‖ := by
  unfold tr
  rw [show y - ((0:Qc d) - s⁻¹ • x) = y + s⁻¹ • x by abel,
      smul_add,smul_inv_smul₀ hs0.ne',add_sub_cancel_right,WD,
      Qx hs0.le,hy,zero_sub,norm_neg,hs]
  ring
 have he1 := T11.rad (x := x) (hv (n+N)) (fun y z h => by unfold Yk; rw [JA x _ y z h]) _ _ ht
 have he2 := T11.rad (x := x) (hw (n+N)) (fun y z h => by unfold Yk; rw [JA x _ y z h]) _ _ ht
 have hvn := (hv (n+N)).2.1 0
 have he3 : c <= v (n+N) 0 := by
  have := T10.J7 (le_refl 0) hvn
  rw [neg_zero,WW] at this
  linarith
 have hwe : v (n+N) 0 <= w (n+N) 0 := by exact neg_le_neg_iff.mp (Q6.mp (by linarith))
 have he4 : c <= w (n+N) 0 - v (n+N) 0 := h4.le.trans (T10.J7 hvn hwe)
 have he5 := neg_le_neg_iff.mp (Q6.mp h5.le)
 dsimp only
 rw [he1,he2,<- mul_sub]
 refine ⟨Qb he3 (QK _), Qb he4 (QK _), (Qb he5 (QK _)).trans (le_of_eq ?_)⟩
 rw [hs]
 field_simp
 <;> ring
def pot (x : Qc d) : ℝ := 2 * (lam d / ‖x‖ ^ 2)
def gap (d : ℕ) : ℝ := ss d * (3 * Qa d - (d:ℝ))
def bar (A B : ℝ) (x : Qc d) : ℝ := A * ‖x‖ ^ (-Qa d) + B * ‖x‖ ^ (-(Qa d + ss d))
lemma Jy {x : Qc d} (hx : x ≠ 0) (A B : ℝ) : ContDiffAt ℝ 2 (bar A B) x := by
 have h : ∀ t : ℝ, ContDiffAt ℝ 2 (fun y : Qc d => ‖y‖ ^ t) x := by
  intro t
  simpa only [sub_zero] using H3.Z8 0 t hx
 exact (Qu.mul (h _)).add (Qu.mul (h _))
lemma JR (hd : d = 2 ∨ d = 3) (A B : ℝ) : Qq (bar A B : Qc d -> ℝ) (Qn (Qc d)) (𝓝 0) := by
 have hp := (H3.Z9 hd).2.1
 have hs := T8.Y7 hd
 have ht : ∀ t : ℝ, 0 < t -> Qq (fun y : Qc d => ‖y‖ ^ (-t)) (Qn (Qc d)) (𝓝 0) := fun t ht => (WG ht).comp tendsto_norm_cobounded_atTop
 have h := ((ht (Qa d) (by linarith)).const_mul A).add ((ht (Qa d + ss d) (by linarith)).const_mul B)
 rw [mul_zero,mul_zero,zero_add] at h
 exact h
lemma Xz (hd : d = 2 ∨ d = 3) (A B : ℝ) {x : Qc d} (hx : x ≠ 0) : Qp (bar A B) x = pot x * bar A B x + B * gap d * (‖x‖ ^ (-Qa d)) ^ 2 := by
 have hcs : ∀ t : ℝ, ContDiffAt ℝ 2 (fun y : Qc d => ‖y‖ ^ t) x := by
  intro t
  simpa only [sub_zero] using H3.Z8 0 t hx
 have hr := Wt.mpr hx
 have he : ∀ t : ℝ, Qp (fun y : Qc d => ‖y‖ ^ (-t)) x = t * (t + 2 - (d:ℝ)) * (‖x‖ ^ (-t) * ‖x‖ ^ (-2 : ℝ)) := by
  intro t
  rw [<- Qm hr]
  simpa only [sub_zero,sub_eq_add_neg,neg_zero,add_zero] using H3.Yb 0 t hx
 have h1 : Qa d * (Qa d + 2 - (d:ℝ)) = 2 * lam d := by rw [(H3.Z9 hd).1]; unfold lam; ring
 have h2 : (Qa d + ss d) * (Qa d + ss d + 2 - (d:ℝ)) = 2 * lam d + gap d := by
  unfold gap ss
  linear_combination h1
 have h3 : ‖x‖ ^ (-(Qa d + ss d)) * ‖x‖ ^ (-2 : ℝ) = (‖x‖ ^ (-Qa d)) ^ 2 := by
  rw [sq,<- Qm hr,<- Qm hr]
  congr 1
  unfold ss
  ring
 unfold bar pot
 rw [H3.Yd (hcs _) (hcs _) A B,he,he,h1,h2,H3.Yr _ _ hr.le]
 linear_combination B * gap d * h3
lemma XB (hd : d = 2 ∨ d = 3) {ρ : ℝ} (hρ : 0 < ρ)
  {G B : Qc d -> ℝ} (hG : ∀ x, ρ <= ‖x‖ -> ContDiffAt ℝ 2 G x)
  (hB : ∀ x, ρ <= ‖x‖ -> ContDiffAt ℝ 2 B x)
  (hiG : Qq G (Qn _) (𝓝 0))
  (hiB : Qq B (Qn _) (𝓝 0))
  (hΔ : ∀ x, ρ < ‖x‖ -> Qp B x - pot x * B x <= Qp G x - pot x * G x)
  (hb : ∀ x, ‖x‖ = ρ -> G x <= B x) : ∀ x, ρ <= ‖x‖ -> G x <= B x := by
 have hU : IsOpen {x : Qc d | ρ < ‖x‖} := isOpen_lt QN continuous_norm
 have hF : IsClosed {x : Qc d | ρ <= ‖x‖} := isClosed_le QN continuous_norm
 refine T7.Y6 hU hF (fun x hx => (show ρ < ‖x‖ from hx).le) hG hB (W := pot) (S := fun x => pot x * B x - Qp B x) ?_ ?_ ?_ ?_ ?_
 · intro x hx
   have h0 : 0 < ‖x‖ := hρ.trans hx
   have hl := T8.Jm hd
   unfold pot; positivity
 · intro x hx _
   linarith [hΔ x hx]
 · intro x _
   linarith
 · intro x hx hx'
   exact hb x (le_antisymm (le_of_not_gt hx') hx)
 · intro ε hε
   have h := hiG.sub hiB
   rw [sub_zero] at h
   filter_upwards [h.eventually_lt_const hε] with x hx _
   linarith
lemma J1 (A B : ℝ) {x : Qc d} (hx : 0 < ‖x‖) : bar A B x = (A + B * ‖x‖ ^ (-ss d)) * ‖x‖ ^ (-Qa d) := by
 unfold bar
 rw [neg_add, Qm hx]; ring
lemma Vc (hd : d = 2 ∨ d = 3) {D : Qc d -> ℝ} {Q : ℝ} (hQ : 0 <= Q)
  (hc : ContDiff ℝ 2 D) (hi : Qq D (Qn _) (𝓝 0))
  (hl : ∀ x, 2 < ‖x‖ -> -Q * gap d * (‖x‖ ^ (-Qa d)) ^ 2 <= Qp D x - pot x * D x /\ Qp D x - pot x * D x <= 0)
  (hr : ∀ x y, ‖x‖ = ‖y‖ -> D x = D y) {x y : Qc d} (hx : 2 <= ‖x‖) (hy : ‖x‖ <= ‖y‖) :
  let Z := fun z => D z / ‖z‖ ^ (-Qa d)
  Z x <= Z y /\ Z y <= Z x + Q * ‖x‖ ^ (-ss d) := by
 intro Z
 have hx0 : 0 < ‖x‖ := by linarith
 have hy0 : 0 < ‖y‖ := hx0.trans_le hy
 have hZ : Z x * ‖x‖ ^ (-Qa d) = D x := WB _ (Qh hx0 _).ne'
 have hbd : ∀ (A B : ℝ), A + B * ‖x‖ ^ (-ss d) = Z x -> ∀ z : Qc d, ‖z‖ = ‖x‖ -> bar A B z = D z := by
  intro A B h z hz
  rw [J1 _ _ (by linarith),hz,h,hZ,hr z x hz]
 constructor
 · have h := XB hd hx0 (G := bar (Z x) 0) (B := D)
      (fun z hz => Jy (Wt.mp (hx0.trans_le hz)) _ _) (fun _ _ => hc.contDiffAt)
      (JR hd _ _) hi ?_ (fun z hz => (hbd _ _ (by ring) z hz).le) y hy
   · rw [J1 _ _ hy0,zero_mul,add_zero] at h
     exact (Wm (Qh hy0 _)).mpr h
   · intro z hz
     rw [Xz hd _ _ (Wt.mp (hx0.trans hz)),zero_mul,zero_mul,add_zero,sub_self]
     exact (hl z (hx.trans_lt hz)).2
 · let A := Z x + Q * ‖x‖ ^ (-ss d)
   have h := XB hd hx0 (G := D) (B := bar A (-Q))
      (fun _ _ => hc.contDiffAt) (fun z hz => Jy (Wt.mp (hx0.trans_le hz)) _ _)
      hi (JR hd _ _) ?_ (fun z hz => (hbd A (-Q) (by unfold A; ring) z hz).ge) y hy
   · rw [J1 _ _ hy0] at h
     exact (WY (Qh hy0 _)).mpr (h.trans
       (Qd (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg (WS.mpr hQ) (by positivity))) (by positivity)))
   · intro z hz
     rw [Xz hd _ _ (Wt.mp (hx0.trans hz)),add_sub_cancel_left]
     exact (hl z (hx.trans_lt hz)).1
lemma UP (hd : d = 2 ∨ d = 3) {D : Qc d -> ℝ} {Q C c : ℝ} (hQ : 0 <= Q)
  (hc : ContDiff ℝ 2 D) (hi : Qq D (Qn _) (𝓝 0))
  (hl : ∀ x, 2 < ‖x‖ -> -Q * gap d * (‖x‖ ^ (-Qa d)) ^ 2 <= Qp D x - pot x * D x /\ Qp D x - pot x * D x <= 0)
  (hr : ∀ x y, ‖x‖ = ‖y‖ -> D x = D y)
  (hu : ∀ x, 2 <= ‖x‖ -> D x <= C * ‖x‖ ^ (-Qa d))
  (h0 : ∀ x, ‖x‖ = 2 -> c <= D x) :
  ∃ H : ℝ, c / 2 ^ (-Qa d) <= H /\ H <= C /\ ∀ x, 2 <= ‖x‖ ->
    |D x - H * ‖x‖ ^ (-Qa d)| <= Q * ‖x‖ ^ (-Qa d - ss d) := by
 let Z := fun z => D z / ‖z‖ ^ (-Qa d)
 let S := Z '' {x | 2 <= ‖x‖}
 obtain ⟨y,hy⟩ := T11.XS hd (0 : Qc d) (by norm_num : (0:ℝ) <= 2)
 rw [sub_zero] at hy
 have hyS : Z y ∈ S := ⟨y,hy.ge,rfl⟩
 have hcS : ∀ z ∈ S, z <= C := by
  rintro _ ⟨x,hx,rfl⟩
  have hx2 : 2 <= ‖x‖ := hx
  exact (WY (Qh (by linarith) _)).mpr (hu x hx)
 have hb : BddAbove S := ⟨C,hcS⟩
 refine ⟨sSup S, le_trans ?_ (le_csSup hb hyS), csSup_le ⟨_,hyS⟩ hcS, ?_⟩
 · unfold Z
   rw [hy]
   exact div_le_div_of_nonneg_right (h0 y hy) (by positivity)
 intro x hx
 have hx0 : 0 < ‖x‖ := by linarith
 have hp := Qh hx0 (-Qa d)
 have h1 : Z x <= sSup S := le_csSup hb ⟨x,hx,rfl⟩
 have h2 : sSup S <= Z x + Q * ‖x‖ ^ (-ss d) := by
  refine csSup_le ⟨_,hyS⟩ ?_
  rintro _ ⟨z,hz,rfl⟩
  rcases le_total ‖x‖ ‖z‖ with h | h
  · exact (Vc hd hQ hc hi hl hr hx h).2
  · exact (Vc hd hQ hc hi hl hr hz h).1.trans (Wu (by positivity))
 have h3 := (WY hp).mp h1
 have h4 := Qd h2 hp.le
 rw [add_mul,show Z x * ‖x‖ ^ (-Qa d) = D x from WB _ hp.ne'] at h4
 rw [abs_of_nonpos (sub_nonpos.mpr h3), sub_eq_add_neg (-Qa d), Qm hx0]
 linarith
lemma widen {x : Qc d} {C C' r : ℝ} {f v : Qc d -> ℝ} (h : YW C r x f v) (hr : 0 <= r) (hC : C <= C') : YW C' r x f v :=
 ⟨h.1,h.2.1,h.2.2.1,fun y hy => (h.2.2.2 y hy).trans
   (Qd (Qd hC (Qt hr _)) (by positivity))⟩
lemma VF {x : Qc d} {C C' r H : ℝ} {f g v w : Qc d -> ℝ} (h : Xx C r H x f g v w) (hr : 0 <= r) (hC : C <= C') : Xx C' r H x f g v w := by
 obtain ⟨u,v',hf,hh,hb,he⟩ := h
 exact ⟨widen u hr hC,widen v' hr hC,hf,hh,hb.trans hC,fun y hy =>
  (he y hy).trans (Qd (Qd hC (Qt hr _)) (by positivity))⟩
lemma qs (hd : d = 2 ∨ d = 3) {C c : ℝ} (hC : 0 < C) (hc : 0 < c)
  {f g v w : Qc d -> ℝ} (hv : YW C 1 0 f v) (hw : YW C 1 0 g w)
  (hfg : ∀ x, f x <= g x) (hr : ∀ x y, ‖x‖ = ‖y‖ -> w x - v x = w y - v y)
  (h0 : ∀ x, ‖x‖ = 2 -> c <= w x - v x /\ w x <= lam d / 4) :
  ∃ H, c / 2 ^ (-Qa d) <= H /\ H <= 2 * C /\
    Xx (2 * C + (2*C)^2 / gap d) 1 H 0 f g v w := by
 have hg : 0 < gap d := T11.k_pos hd
 set Q := (2*C)^2 / gap d with hQ
 have hQ0 : 0 < Q := by rw [hQ]; positivity
 have hq : Q * gap d = (2*C)^2 := WB _ hg.ne'
 have hv' := hv.2.2.1
 have hw' := hw.2.2.1
 have h12 : ∀ x, v x <= w x := H4.YJ hv' hw' hfg
 have h3 : ∀ x, 2 < ‖x‖ -> Qp w x = w x ^ 2 := by
  intro x hx
  rw [hw'.2.2.2, hw.2.1 x (by simp; linarith),mul_zero,sub_zero]
 have h4 : ∀ x, 2 <= ‖x‖ -> w x <= lam d / ‖x‖ ^ 2 := by
  have ht := H6.UL hd (0 : Qc d) (ρ := 2) (D := 0) (by norm_num) le_rfl
      hw'.1 hw'.2.2.1 (fun x hx => h3 x (by simpa using hx)) (by
       intro x hx
       rw [sub_zero] at hx
       rw [zero_mul,add_zero,show (2:ℝ)^2 = 4 by norm_num]
       exact (h0 x hx).2)
  simpa only [lam,sub_zero,zero_mul,add_zero] using ht
 have hu : ∀ x, 2 <= ‖x‖ -> w x - v x <= 2*C * ‖x‖ ^ (-Qa d) := by
  intro x hx
  simpa only [sub_zero,WK,mul_one] using T8.qq hv hw (y := x) (by simpa using hx)
 let D := fun x => w x - v x
 have hl : ∀ x, 2 < ‖x‖ ->
      -Q * gap d * (‖x‖ ^ (-Qa d)) ^ 2 <= Qp D x - pot x * D x /\
      Qp D x - pot x * D x <= 0 := by
  intro x hx
  have h5 : Qp v x = v x ^ 2 := by rw [hv'.2.2.2,hv.2.1 x (by simp; linarith),mul_zero,sub_zero]
  have hlv := (T8.Yv hv (y := x) (by simpa using hx.le)).1
  simp only [sub_zero,WK,mul_one] at hlv
  have hb : 0 <= pot x - (w x + v x) := by unfold pot; linarith [h4 x hx.le,h12 x]
  have hb' : pot x - (w x + v x) <= 2*C * ‖x‖ ^ (-Qa d) := by unfold pot; linarith [h12 x]
  have he : Qp D x - pot x * D x = -(pot x - (w x + v x)) * (w x - v x) := by
      unfold D
      rw [H2.Yt hw'.1.contDiffAt hv'.1.contDiffAt,h3 x hx,h5]
      ring
  rw [he,neg_mul,neg_mul,hq,neg_mul,<- mul_pow]
  constructor
  · rw [sq]
    exact neg_le_neg (QQ hb' (hu x hx.le) (Wz.mpr (h12 x)) (by positivity))
  · exact WS.mpr (Qk hb (Wz.mpr (h12 x)))
 have hi := hw'.2.2.1.sub hv'.2.2.1
 rw [sub_zero] at hi
 obtain ⟨H,hH,hH',H'⟩ := UP hd hQ0.le (hw'.1.sub hv'.1) hi hl hr hu (fun x hx => (h0 x hx).1)
 have hCC : C <= 2*C + Q := by linarith
 refine ⟨H,hH,hH',widen hv zero_le_one hCC,widen hw zero_le_one hCC,hfg, (by positivity : 0 <= c / 2 ^ (-Qa d)).trans hH,by linarith,?_⟩
 intro y hy
 simp only [sub_zero,mul_one,WK] at hy ⊢
 exact (H' y hy).trans (Qd (by linarith) (by positivity))
lemma kt (hd : d = 2 ∨ d = 3) {Ω : Type*} [MeasurableSpace Ω]
  {P : QE Ω} [Qi P] {L : Ω -> Qc d -> ℝ} (h : Ql P L) :
  ∃ (C m H : ℝ) (b J : ℕ -> ℝ) (v w : ℕ -> Qc d -> ℝ),
    0 < C /\ 0 < m /\ 0 < H /\ (∀ n, 0 < b n) /\ Qq b atTop atTop /\
    Qq J atTop (𝓝 H) /\ ∀ n, Xx C 1 (J n) 0 (Yk 0 (b n) m) (Yk 0 (b n) (2*m)) (v n) (w n) := by
 obtain ⟨m,c,b,v,w,hm,hc,hb,hv⟩ := Vq hd h
 obtain ⟨C,hC,near⟩ := T16.JO hd hc
 have hb0 : ∀ n, 0 < b n := fun n => Wo zero_lt_one (hv n).1
 have van : ∀ n m' y, y ∉ Qe (0 : Qc d) 1 -> Yk 0 (b n) m' y = 0 := by
  intro n m' y hy
  rw [QA,not_lt] at hy
  rw [Yk,Xq _ (hb0 n) _ ((div_le_self zero_le_one (hv n).1).trans hy),mul_zero]
 have step : ∀ n, ∃ J, c / 2 ^ (-Qa d) <= J /\ J <= 2 * C /\
      Xx (2 * C + (2*C)^2 / gap d) 1 J 0 (Yk 0 (b n) m) (Yk 0 (b n) (2*m)) (v n) (w n) := by
  intro n
  obtain ⟨-,h1,h2,h3⟩ := hv n
  have h4 : ∀ y, Yk (0 : Qc d) (b n) m y <= Yk 0 (b n) (2*m) y := fun y => Qd (by linarith) ((JL 0 (hb0 n)).2.2 y)
  have h5 : ∀ y : Qc d, ‖y - 0‖ = 2 * 1 -> c / 1 ^ 2 <= v n y := by
      intro y hy
      simpa using (h3 y (by simpa using hy)).1
  refine qs hd hC hc
      (near _ _ _ _ one_pos (VM _ (hb0 n) hm.le) (van _ _) h1 h5)
      (near _ _ _ _ one_pos (VM _ (hb0 n) (by positivity)) (van _ _) h2 (fun y hy => (h5 y hy).trans (H4.YJ h1 h2 h4 y))) h4 ?_ (fun x hx => (h3 x hx).2)
  intro x y he
  have H1 := T11.rad (x := 0) h1 (fun x y h => by unfold Yk; rw [JA 0 _ _ _ h]) x y (by simpa using he)
  have H2 := T11.rad (x := 0) h2 (fun x y h => by unfold Yk; rw [JA 0 _ _ _ h]) x y (by simpa using he)
  rw [H1,H2]
 choose J hJ hJ' hp using step
 obtain ⟨H,hH,φ,hφ,hlim⟩ := isCompact_Icc.tendsto_subseq (x := J) (fun n => show J n ∈ Set.Icc (c / 2 ^ (-Qa d)) (2*C) from ⟨hJ n,hJ' n⟩)
 have hg : 0 < gap d := T11.k_pos hd
 exact ⟨_,m,H,b ∘ φ,J ∘ φ,v ∘ φ,w ∘ φ, by positivity,hm, Wo (by positivity) hH.1,fun n => hb0 _,hb.comp hφ.tendsto_atTop,hlim,fun n => hp _⟩
lemma Ux {r u : ℝ} (hr : 0 < r) (hu : 0 < u) (q : ℝ) : r⁻¹ ^ 2 * (r⁻¹ * u) ^ (-q) = r ^ (q-2) * u ^ (-q) := by
 rw [Wc (by positivity) hu.le, Kl hr.le, QJ hr.le, inv_inv,WV hr,Wb,inv_pow]
 ring
def VI (x : Qc d) (r : ℝ) (v : Qc d -> ℝ) (y : Qc d) := r⁻¹ ^ 2 * v (r⁻¹ • (y - x))
lemma XO {C b m r : ℝ} {v : Qc d -> ℝ} (x : Qc d) (hr : 0 < r)
  (hb : 0 < b) (hm : 0 < m) (hv : YW C 1 0 (Yk 0 b m) v) :
  YW C r x (Yk x (b * r⁻¹) (m * r⁻¹ ^ (4 - (d:ℝ)))) (VI x r v) := by
 have h1 : 0 < r⁻¹ := by positivity
 have h2 := Xl hv.2.2.1 x h1
 rw [smul_zero,sub_zero] at h2
 refine ⟨VM _ (by positivity) (by positivity), ?_, h2, ?_⟩
 · intro y hy
   rw [QA,not_lt] at hy
   rw [<- Ja 0 x b m h1,smul_zero,sub_zero]
   dsimp only
   rw [hv.2.1, mul_zero]
   rw [QA,sub_zero,WD,Qx h1.le,not_lt, le_inv_mul_iff₀ hr,mul_one]
   exact hy
 · intro y hy
   have hy0 : 0 < ‖y - x‖ := by linarith
   have h3 := hv.2.2.2 (r⁻¹ • (y - x)) (by rw [sub_zero,WD,Qx h1.le,mul_one,le_inv_mul_iff₀ hr]; linarith)
   rw [sub_zero,WD,Qx h1.le,WK,mul_one] at h3
   have h4 := Qb h3 (QK (r⁻¹))
   have h5 : r⁻¹ ^ 2 * (lam d / (r⁻¹ * ‖y - x‖) ^ 2) = lam d / ‖y - x‖ ^ 2 := by field_simp
   rw [<- QX (QK (r⁻¹))] at h4
   rw [<- abs_mul,QX (QK (r⁻¹)),mul_sub,h5,mul_left_comm _ C, Ux hr hy0,<- QG] at h4
   exact h4
lemma VE {C b m r H : ℝ} {v w : Qc d -> ℝ} (x : Qc d) (hr : 0 < r)
  (hb : 0 < b) (hm : 0 < m) (h : Xx C 1 H 0 (Yk 0 b m) (Yk 0 b (2*m)) v w) :
  Xx C r H x (Yk x (b * r⁻¹) (m * r⁻¹ ^ (4 - (d:ℝ)))) (Yk x (b * r⁻¹) (2*(m * r⁻¹ ^ (4 - (d:ℝ))))) (VI x r v) (VI x r w) := by
 obtain ⟨hv,hw,hfg,hH,hH',he⟩ := h
 have h1 : 0 < r⁻¹ := by positivity
 rw [<- QG 2 m]
 refine ⟨XO x hr hb hm hv,XO x hr hb (by positivity) hw,?_,hH,hH',?_⟩
 · intro y
   rw [<- Ja 0 x b m h1,<- Ja 0 x b (2*m) h1]
   exact Qb (hfg _) (by positivity)
 intro y hy
 have hy0 : 0 < ‖y - x‖ := by linarith
 have h3 := he (r⁻¹ • (y - x)) (by rw [sub_zero,WD,Qx h1.le,mul_one,le_inv_mul_iff₀ hr]; linarith)
 rw [sub_zero,WD,Qx h1.le,WK,mul_one,WK,mul_one] at h3
 have h4 := Qb h3 (QK (r⁻¹))
 have h5 : -Qa d - ss d = -(Qa d + ss d) := by ring
 have h6 : Qa d + ss d - 2 = 2 * ss d := by unfold ss; ring
 rw [<- QX (QK (r⁻¹))] at h4
 rw [<- abs_mul,QX (QK (r⁻¹)),mul_sub,mul_sub,mul_left_comm _ H,Ux hr hy0, mul_left_comm _ C,h5,Ux hr hy0,h6,<- h5,<- QG H,<- QG C] at h4
 exact h4
def X {Ω : Type*} (L : Ω -> Qc d -> ℝ) (m r : ℝ) (x : Qc d) (ω : Ω) := E (m * r⁻¹ ^ (4 - (d:ℝ))) (L ω x) - E (2 * (m * r⁻¹ ^ (4 - (d:ℝ)))) (L ω x)
def Rep {Ω : Type*} [MeasurableSpace Ω] (P : QE Ω) (L : Ω -> Qc d -> ℝ)
    (C r H : ℝ) (x : Qc d) (F : Ω -> ℝ) : Prop :=
 Qv F P /\ (∀ ω, 0 <= F ω /\ F ω <= 1) /\
    ∃ (f g v w : ℕ -> Qc d -> ℝ) (J : ℕ -> ℝ),
      (∀ n, Xx C r (J n) x (f n) (g n) (v n) (w n)) /\ Qq J atTop (𝓝 H) /\
      Qq (fun n => ∫ ω, |(Qf (-(∫ y, f n y * L ω y)) - Qf (-(∫ y, g n y * L ω y))) - F ω| ∂P) atTop (𝓝 0)
lemma Xbd {Ω : Type*} (L : Ω -> Qc d -> ℝ) {m r : ℝ} (hm : 0 < m) (hr : 0 < r) (x : Qc d) (ω : Ω) : 0 <= X L m r x ω /\ X L m r x ω <= 1 := by
 set k := m * r⁻¹ ^ (4 - (d:ℝ))
 have hk : 0 < k := by positivity
 change 0 <= E k (L ω x) - E (2*k) (L ω x) /\ E k (L ω x) - E (2*k) (L ω x) <= 1
 refine ⟨Wz.mpr (Q6.mpr (neg_le_neg (Qd (by linarith) (le_max_right _ _)))),?_⟩
 exact (sub_le_self _ (QF _).le).trans ((le_abs_self _).trans (Ebd hk.le _))
lemma qG (h : Ql P L) (m r : ℝ) :
  Measurable (fun q : Ω × Qc d => X L m r q.2 q.1) :=
 (UF h.1 _).sub (UF h.1 _)
lemma jd {Ω : Type*} [MeasurableSpace Ω] {P : QE Ω}
  {A B : ℕ -> Ω -> ℝ} {F G : Ω -> ℝ} (hA : ∀ n, Qv (A n) P)
  (hB : ∀ n, Qv (B n) P) (hF : Qv F P) (hG : Qv G P)
  (lA : Qq (fun n => ∫ ω, |A n ω - F ω| ∂P) atTop (𝓝 0))
  (lB : Qq (fun n => ∫ ω, |B n ω - G ω| ∂P) atTop (𝓝 0)) :
  Qq (fun n => ∫ ω, |A n ω - B n ω - (F ω - G ω)| ∂P) atTop (𝓝 0) := by
 have hl := lA.add lB
 rw [add_zero] at hl
 refine squeeze_zero (fun n => integral_nonneg fun ω => WM _) (fun n => ?_) hl
 have i1 : Qv (fun ω => |A n ω - F ω|) P := ((hA n).sub hF).abs
 have i2 : Qv (fun ω => |B n ω - G ω|) P := ((hB n).sub hG).abs
 rw [<- integral_add i1 i2]
 refine integral_mono_of_nonneg (Eventually.of_forall fun ω => WM _) (i1.add i2) (Eventually.of_forall fun ω => ?_)
 dsimp only
 rw [show A n ω - B n ω - (F ω - G ω) = (A n ω - F ω) - (B n ω - G ω) by ring]
 exact abs_sub _ _
lemma jQ [Qi P] (h : Ql P L) {C m H r : ℝ} (hm : 0 < m) (hr : 0 < r)
  {b J : ℕ -> ℝ} {v w : ℕ -> Qc d -> ℝ} (hb0 : ∀ n, 0 < b n) (hb : Qq b atTop atTop)
  (hJ : Qq J atTop (𝓝 H)) (hp : ∀ n, Xx C 1 (J n) 0 (Yk 0 (b n) m) (Yk 0 (b n) (2*m)) (v n) (w n)) :
  ∀ᵐ x ∂volume, Rep P L C r H x (X L m r x) := by
 have hk := hb.atTop_mul_const (Kj.mpr hr)
 have hk0 : ∀ n, 0 < b n * r⁻¹ := fun n => Wl (hb0 n) (Kj.mpr hr)
 set k := m * r⁻¹ ^ (4 - (d:ℝ))
 have hk1 : 0 <= k := by positivity
 have hk2 : 0 <= 2*k := by positivity
 filter_upwards [Uh h hk] with x hx
 have hX : Measurable (fun ω => L ω x) := h.1.comp measurable_prodMk_right
 have hi := qD (P := P) hX hk1
 have hi' := qD (P := P) hX hk2
 have Q := fun n => VE x hr (hb0 n) hm (hp n)
 refine ⟨hi.sub hi',Xbd L hm hr x,_,_,_,_,_,Q,hJ,?_⟩
 exact jd (fun n => T11.Yn h (T13.ke (Q n)).1 (T13.ke (Q n)).2)
  (fun n => T11.Yn h (T13.kf (Q n)).1 (T13.kf (Q n)).2) hi hi'
  (XX h hk0 hx hk1) (XX h hk0 hx hk2)
end Mass
namespace Mass
open Cap T
variable {C r H G : ℝ} {x y : Qc d} {F U : Ω -> ℝ}
lemma Rep.widen (p : Rep P L C r H x F) (hr : 0 <= r) {C' : ℝ} (hC : C <= C') : Rep P L C' r H x F := by
 obtain ⟨a,b,f,g,v,w,J,hj,l,t⟩ := p
 exact ⟨a,b,f,g,v,w,J,fun n => VF (hj n) hr hC,l,t⟩
lemma z5 (hd : d = 2 ∨ d = 3) (_hC : 0 <= C) :
  ∃ K : ℝ, 3 <= K /\ ∀ r a t : ℝ, 0 < r -> K*r <= t -> t <= a ->
    lam d / 2 / a^2 <= lam d / t^2 - C*r^ss d * t^(-Qa d) := by
 have hl := T8.Jm hd
 have l := (T11.XW hd).const_mul C
 rw [mul_zero] at l
 obtain ⟨b,hb,hb'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (l.eventually_lt_const (show 0 < lam d / 2 by linarith))
 change 0 < b at hb
 set K := 3 + 1/b
 have hk : 3 <= K := Wu (by positivity)
 refine ⟨K,hk,?_⟩
 intro r a t hr ht ha
 have ht0 : 0 < t := by nlinarith
 have hrb : r / t < b := by
  rw [div_lt_iff₀ ht0, mul_comm, <- div_lt_iff₀ hb]
  have he : K*r = 3*r + r/b := by unfold K; ring
  linarith
 have hv : C*(r/t)^ss d < lam d / 2 := hb' ⟨by positivity,hrb⟩
 rw [WX hr.le ht0.le] at hv
 have hp : C*r^ss d * t^(-Qa d) <= lam d / 2 / t^2 := by
  rw [T8.U9 ht0,QJ ht0.le,Wb,QJ ht0.le]
  exact (le_of_eq (by ring)).trans (div_le_div_of_nonneg_right hv.le (QK t))
 have hl' := div_le_div_of_nonneg_left (half_pos hl).le (by positivity : 0 < t^2) (Ws ht0.le ha 2)
 linarith [show lam d / t^2 = 2 * (lam d / 2 / t^2) by ring]
end Mass
namespace Mass
open T
variable {B : Ω -> ℝ}
def YX (d : ℕ) := ss d / (4 - (d:ℝ))
def Jk (d : ℕ) (u : ℝ) := u^(-(1 + YX d))
def Vi (P : QE Ω) (L : Ω -> Qc d -> ℝ) (B : Ω -> ℝ) :=
 ∀ ε : ℝ, 0 < ε -> Qq
   (fun t => P {ω | ε < |boundaryMassApprox (L ω) t - B ω|}) atTop (𝓝 0)
lemma Vi.inMeasure (hc : Vi P L B) : TendstoInMeasure P (fun t ω => boundaryMassApprox (L ω) t) atTop B := by
 rw [tendstoInMeasure_iff_norm]
 intro ε hε
 refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hc _ (half_pos hε)) (fun _ => bot_le) (fun t => measure_mono ?_)
 intro ω hω
 exact Wo (half_lt_self hε) hω
lemma UH (h : Ql P L) (t : ℝ) : Measurable (fun q : Ω × ℝ => boundaryMassApprox (L q.1) (q.2*t)) := by
 have m1 : Measurable (fun q : (Ω × ℝ) × Qc d => L q.1.1 q.2) := h.1.comp (show Measurable (fun q : (Ω × ℝ) × Qc d => (q.1.1,q.2)) by fun_prop)
 have m2 : Measurable (fun q : (Ω × ℝ) × Qc d => -(q.1.2*t)) := by fun_prop
 have m3 := (m1.mul (m2.mul m1).exp).stronglyMeasurable.integral_prod_right' (ν := (volume : QE (Qc d)))
 have m4 : Measurable (fun q : Ω × ℝ => (q.2*t)^(1 + YX d)) := by fun_prop
 exact m4.mul m3.measurable
set_option maxHeartbeats 1100000 in
lemma UA [Qi P] (h : Ql P L) (hB : Measurable B)
  (hc : Vi P L B) {b : ℕ -> ℝ} (hb : Qq b atTop atTop) :
  ∃ j : ℕ -> ℕ, StrictMono j /\ ∀ᵐ ω ∂P,
    Qq (fun n => boundaryMassApprox (L ω) (b (j n))) atTop (𝓝 (B ω)) /\
    ∀ᵐ u ∂(volume.restrict (KK (1:ℝ) 2)), Qq (fun n => boundaryMassApprox (L ω) (u*b (j n))) atTop (𝓝 (B ω)) := by
 set μ := (volume : QE ℝ).restrict (KK 1 2)
 have t : TendstoInMeasure (P.prod μ) (fun n (q : Ω × ℝ) => boundaryMassApprox (L q.1) (q.2*b n)) atTop (fun q => B q.1) := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  set S := fun n => {q : Ω × ℝ | ε <= ‖boundaryMassApprox (L q.1) (q.2*b n) - B q.1‖}
  have hm : ∀ n, MeasurableSet (S n) := fun n => measurableSet_le QR (((UH h (b n)).sub (hB.comp measurable_fst)).norm)
  change Qq (fun n => P.prod μ (S n)) _ _
  simp_rw [fun n => Measure.prod_apply_symm (μ := P) (ν := μ) (hm n)]
  have hl : ∀ᵐ u ∂μ, Qq (fun n => P ((fun ω => (ω,u)) ⁻¹' S n)) atTop (𝓝 0) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have hu0 : 0 < u := lt_trans one_pos hu.1
      change Qq (fun n => P {ω | ε <= ‖boundaryMassApprox (L ω) (u*b n) - B ω‖}) atTop (𝓝 0)
      exact ((tendstoInMeasure_iff_norm.mp hc.inMeasure) ε hε).comp (hb.const_mul_atTop hu0)
  have hz := tendsto_lintegral_of_dominated_convergence (μ := μ) (f := fun _ => 0)
      (fun _ => 1) (fun n => measurable_measure_prodMk_right (μ := P) (hm n))
      (fun n => Eventually.of_forall fun u => prob_le_one) (by simp) hl
  simpa only [lintegral_zero] using hz
 obtain ⟨j,hj,hj'⟩ := t.exists_seq_tendsto_ae
 obtain ⟨k,hk,hk'⟩ := (hc.inMeasure.comp (hb.comp hj.tendsto_atTop)).exists_seq_tendsto_ae
 refine ⟨j ∘ k,hj.comp hk,?_⟩
 filter_upwards [hk',Measure.ae_ae_of_ae_prod hj'] with ω hω hω'
 refine ⟨hω,?_⟩
 filter_upwards [hω'] with u hu
 exact hu.comp hk.tendsto_atTop
end Mass
namespace Mass
open T
variable {l : Qc d -> ℝ} {t u : ℝ}
lemma X5 (l : Qc d -> ℝ) (ht : 0 < t) (hu : 0 < u) :
  Jk d u * boundaryMassApprox l (u*t) =
  t ^ (1+YX d) * ∫ x, l x * Qf (-(u*t) * l x) := by
 change u^(-(1+YX d)) * ((u*t)^(1+YX d) * _) = _
 rw [Wc hu.le ht.le, <- QG,<- QG,T12.zc hu,one_mul]
lemma VT (hl : Qv l) (h0 : ∀ᵐ x ∂volume, 0 <= l x) (ht : 0 < t) : Qv (fun x => l x * Qf (-t * l x)) := by
 refine hl.mono' (hl.aestronglyMeasurable.mul (Real.continuous_exp.comp_aestronglyMeasurable (aestronglyMeasurable_const.mul hl.aestronglyMeasurable))) ?_
 filter_upwards [h0] with x hx
 rw [Qx (Qk hx (QF _).le)]
 exact Q4 hx (QL.mpr (mul_nonpos_of_nonpos_of_nonneg (WS.mpr ht.le) hx))
lemma zA (hl : Qv l) (h0 : ∀ᵐ x ∂volume, 0 <= l x) (ht : 0 < t) (hu : 1 <= u) : ‖Jk d u * boundaryMassApprox l (u*t)‖ <= boundaryMassApprox l t := by
 rw [X5 l ht (by linarith)]
 have hi : 0 <= ∫ x, l x * Qf (-(u*t) * l x) := by
  refine Wf ?_
  filter_upwards [h0] with x hx
  exact Qk hx (QF _).le
 rw [Qx (Qk (Qt ht.le _) hi)]
 refine Qb (integral_mono_ae (VT hl h0 (Wl (by linarith) ht)) (VT hl h0 ht) ?_) (Qt ht.le _)
 filter_upwards [h0] with x hx
 exact Qb (Q6.mpr (Qd (neg_le_neg (le_mul_of_one_le_left ht.le hu)) hx)) hx
lemma qW (t v : ℝ) :
  (∫ u in KK (1:ℝ) 2, v * Qf (-(u*t) * v)) * t =
  Qf (-(t*v)) - Qf (-(2*t*v)) := by
 rw [<- integral_mul_const,<- intervalIntegral.integral_of_le (by norm_num : (1:ℝ) <= 2)]
 have h : ∀ u ∈ Set.uIcc (1:ℝ) 2, HasDerivAt (fun x => -Qf (-(x*t)*v)) (v * Qf (-(u*t)*v) * t) u := by
  intro u _
  have h1 := (((((hasDerivAt_id' u).mul_const t).neg).mul_const v).exp).neg
  convert h1 using 1 <;> first | rfl | (simp only [Pi.neg_apply]; ring)
 rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h ((by fun_prop : Continuous (fun u => v * Qf (-(u*t)*v) * t)).intervalIntegrable _ _)]
 simp only [one_mul,neg_mul]
 ring
lemma qC (hm : Measurable l) (hl : Qv l) (h0 : ∀ᵐ x ∂volume, 0 <= l x)
  (ht : 0 < t) :
  (∫ u in KK (1:ℝ) 2, Jk d u * boundaryMassApprox l (u*t)) =
  t ^ YX d * ∫ x, E t (l x) - E (2*t) (l x) := by
 set μ := (volume : QE ℝ).restrict (KK 1 2)
 set f := fun u (x : Qc d) => l x * Qf (-(u*t) * l x)
 have hf : Qv (Kg f) (μ.prod volume) := by
  refine (hl.comp_snd μ).mono' ?_ ?_
  · have h : Measurable (Kg f) := by
       unfold f Kg
       fun_prop
    exact h.aestronglyMeasurable
  filter_upwards [K7.ae h0,
      K8.ae (ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (1:ℝ)) (b := 2)))] with z hx hu
  change ‖l z.2 * Qf (-(z.1*t)*l z.2)‖ <= l z.2
  rw [Qx (Qk hx (QF _).le)]
  exact Q4 hx (QL.mpr (mul_nonpos_of_nonpos_of_nonneg (WS.mpr (Qk (one_pos.trans hu.1).le ht.le)) hx))
 have h1 : (∫ u in KK (1:ℝ) 2, Jk d u * boundaryMassApprox l (u*t)) = ∫ u, t^(1+YX d) * (∫ x, f u x) ∂μ := by
  refine WT ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  exact X5 l ht (one_pos.trans hu.1)
 rw [h1,QC,integral_integral_swap hf,Qm ht,W6, mul_comm t,QG,mul_comm t,<- integral_mul_const]
 congr 1
 refine WT ?_
 filter_upwards [h0] with x hx
 unfold E
 rw [max_eq_left hx]
 exact qW t (l x)
end Mass
namespace Mass
open T
variable {B : Ω -> ℝ} {m : ℝ}
def cw (d : ℕ) := ∫ u in KK (1:ℝ) 2, Jk d u
lemma zE (d : ℕ) : 0 < cw d := by
 unfold cw
 rw [<- intervalIntegral.integral_of_le (by norm_num : (1:ℝ) <= 2)]
 refine intervalIntegral.intervalIntegral_pos_of_pos_on ?_ ?_ (by norm_num)
 · have hi : ContinuousOn (Jk d) (Set.uIcc 1 2) := by
      rw [Set.uIcc_of_le (by norm_num : (1:ℝ) <= 2)]
      exact continuousOn_id.rpow_const (fun u hu => Or.inl (one_pos.trans_le hu.1).ne')
   exact hi.intervalIntegrable
 · intro u hu
   exact Qh (one_pos.trans hu.1) _
lemma qe [Qi P] (h : Ql P L) (hB : Measurable B)
  (hc : Vi P L B) {b : ℕ -> ℝ} (hb : Qq b atTop atTop) :
  ∃ j : ℕ -> ℕ, StrictMono j /\ ∀ᵐ ω ∂P,
    Qq (fun n => (b (j n)) ^ YX d * ∫ x, E (b (j n)) (L ω x) - E (2*b (j n)) (L ω x)) atTop (𝓝 (cw d * B ω)) := by
 obtain ⟨j,hj,ht⟩ := UA h hB hc hb
 refine ⟨j,hj,?_⟩
 filter_upwards [ht,h.2.1] with ω hω hω'
 set f := fun (n : ℕ) (u : ℝ) => Jk d u * boundaryMassApprox (L ω) (u*b (j n))
 have hi : ∀ n, Measurable (f n) := by
  intro n
  have h1 : Measurable (Jk d) := by unfold Jk; fun_prop
  exact h1.mul ((UH h (b (j n))).comp (We (x := ω)))
 have hb' := (hb.comp hj.tendsto_atTop).eventually (Wv 0)
 have hv : Qq (fun n => ∫ u in KK (1:ℝ) 2, f n u) atTop (𝓝 (∫ u in KK (1:ℝ) 2, Jk d u * B ω)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => B ω + 1) (Eventually.of_forall fun n => (hi n).aestronglyMeasurable) ?_ (Q2 _) ?_
  · filter_upwards [hb',hω.1.eventually_lt_const (show B ω < B ω + 1 by linarith)] with n hn hn'
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact (zA hω'.1 hω'.2 hn hu.1.le).trans hn'.le
  · filter_upwards [hω.2] with u hu
    exact hu.const_mul (Jk d u)
 rw [integral_mul_const] at hv
 refine hv.congr' ?_
 filter_upwards [hb'] with n hn
 exact qC (h.1.comp We) hω'.1 hω'.2 hn
lemma zo [Qi P] (hd : d = 2 ∨ d = 3) (h : Ql P L)
  (hB : Measurable B) (hc : Vi P L B) (hm : 0 < m) {b : ℕ -> ℝ}
  (hb : Qq b atTop (𝓝[>] 0)) :
  ∃ j : ℕ -> ℕ, StrictMono j /\ ∀ᵐ ω ∂P,
    Qq (fun n => (b (j n)) ^ (-ss d) * ∫ x, X L m (b (j n)) x ω) atTop (𝓝 ((cw d / m ^ YX d) * B ω)) := by
 have h4 : 0 < 4 - (d:ℝ) := by rcases hd with hd|hd <;> norm_num [hd]
 have ht := ((tendsto_rpow_atTop h4).comp (tendsto_inv_nhdsGT_zero.comp hb)).const_mul_atTop hm
 obtain ⟨j,hj,hl⟩ := qe h hB hc ht
 refine ⟨j,hj,?_⟩
 filter_upwards [hl] with ω hω
 have h1 := hω.div_const (m ^ YX d)
 rw [mul_div_right_comm] at h1
 refine h1.congr' ?_
 filter_upwards [(hb.comp hj.tendsto_atTop).eventually self_mem_nhdsWithin] with n hn
 change 0 < b (j n) at hn
 have e : (m * (b (j n))⁻¹ ^ (4 - (d:ℝ))) ^ YX d = m^YX d * (b (j n))^(-ss d) := by
  have eq : (4-(d:ℝ))*YX d = ss d := by unfold YX; field_simp
  rw [Wc hm.le (by positivity),<- Q3 (by positivity),eq, Kl hn.le,QJ hn.le]
 dsimp only [Kc]
 rw [e,QG,mul_div_cancel_left₀ _ (Qh hm _).ne']
 rfl
end Mass
namespace Mass
open T
universe u
variable {B : Ω -> ℝ} {C m G H : ℝ}
def UG (L : Ω -> Qc d -> ℝ) (ω : Ω) (M : ℝ) : Prop :=
 Qq (fun s : ℝ => Qj (s ^ (Qa d - 2)) * volume {x : Qc d | Out L (1 / s) x ω}) atTop (𝓝 (Qj M))
lemma UG.seq {ω : Ω} {M : ℝ} (hl : UG L ω M) (hm : 0 <= M)
  {b : ℕ -> ℝ} (hb : Qq b atTop (𝓝[>] 0)) :
  Qq (fun n => b n ^ (-ss d) * (volume {x | Out L (b n) x ω}).toReal) atTop (𝓝 M) := by
 have h1 := (KN Ke).comp (hl.comp (tendsto_inv_nhdsGT_zero.comp hb))
 rw [Kd hm] at h1
 refine h1.congr' ?_
 filter_upwards [hb.eventually self_mem_nhdsWithin] with n hn
 change 0 < b n at hn
 dsimp only [Kc]
 rw [one_div,inv_inv,ZT,Kd (by positivity), Kl hn.le,QJ hn.le]
 rfl
end Mass
namespace Tilt
def D (f : ℕ -> ℝ) (k : ℕ) := f k - f (k+1)
def R (f : ℕ -> ℝ) (k : ℕ) := f k + D f k
def CM (f : ℕ -> ℝ) : Prop := ∀ n k : ℕ, 0 <= D^[n] f k
variable {f g : ℕ -> ℝ}
lemma jL (f g : ℕ -> ℝ) : D (fun k => f k + g k) = fun k => D f k + D g k := funext fun _ => by unfold D; ring
lemma jM (f g : ℕ -> ℝ) : D (fun k => f k * g k) = fun k => D f k * g k + f (k+1) * D g k := funext fun _ => by unfold D; ring
lemma CM.shift (h : CM f) : CM (fun k => f (k+1)) := by
 have e : ∀ n : ℕ, D^[n] (fun k => f (k+1)) = fun k => D^[n] f (k+1) := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => rw [Qw,Qw,ih]; rfl
 intro n k
 rw [e]
 exact h _ _
lemma CM.diff (h : CM f) : CM (D f) := fun n k => h (n+1) k
lemma jh (n : ℕ) (f g : ℕ -> ℝ) : D^[n] (fun k => f k + g k) = fun k => D^[n] f k + D^[n] g k := by
 induction n with
 | zero => rfl
 | succ n ih => simp only [Qw,ih,jL]
lemma CM.add (hf : CM f) (hg : CM g) : CM (fun k => f k + g k) := by
 intro n k
 rw [jh]
 exact WP (hf n k) (hg n k)
lemma CM.mul (hf : CM f) (hg : CM g) : CM (fun k => f k * g k) := by
 intro n k
 induction n generalizing f g with
 | zero => exact Qk (hf 0 k) (hg 0 k)
 | succ n ih =>
   rw [Zl,jM,jh]
   exact WP (ih hf.diff hg) (ih hf.shift hg.diff)
lemma CM.step (hf : CM f) : CM (Tilt.R f) := hf.add hf.diff
lemma CM.pos (hf : CM f) (n k : ℕ) : 0 <= R^[n] f k := by
 induction n generalizing f with
 | zero => exact hf 0 k
 | succ n ih => exact ih hf.step
lemma jP (n : ℕ) (f g : ℕ -> ℝ) : R^[n] (fun k => f k + g k) = fun k => R^[n] f k + R^[n] g k := by
 induction n with
 | zero => rfl
 | succ n ih =>
   rw [Qw,Qw,Qw,ih]
   funext k
   unfold R D
   ring
lemma jm (n : ℕ) (f g : ℕ -> ℝ) : R^[n] (fun k => f k - g k) = fun k => R^[n] f k - R^[n] g k := by
 induction n with
 | zero => rfl
 | succ n ih =>
   rw [Qw,Qw,Qw,ih]
   funext k
   unfold R D
   ring
lemma kz (n : ℕ) (c : ℝ) (f : ℕ -> ℝ) : R^[n] (fun k => c * f k) = fun k => c * R^[n] f k := by
 induction n with
 | zero => rfl
 | succ n ih =>
   rw [Qw,Qw,ih]
   funext k
   unfold R D
   ring
lemma DR (f : ℕ -> ℝ) : D (R f) = R (D f) := by
 funext k
 unfold D R
 simp only [D]
 ring
lemma Vt (hf : CM (D f)) (hg : CM (D g)) (n k : ℕ) : R^[n] (fun j => f j * g j) k <= R^[n] f k * R^[n] g k := by
 induction n generalizing f g with
 | zero => exact le_rfl
 | succ n ih =>
   have e : R (fun j => f j * g j) = fun j => R f j * R g j - 2 * (D f j * D g j) := by
      funext j
      unfold R D
      ring
   simp only [Zl,e,jm,kz]
   exact (sub_le_self _ (Qk (by norm_num) ((hf.mul hg).pos n k))).trans (ih (by rw [DR]; exact hf.step) (by rw [DR]; exact hg.step))
lemma YO (hf : CM (fun k => f (k+1)-f k)) (hg : CM (D g)) (n k : ℕ) : R^[n] f k * R^[n] g k <= R^[n] (fun j => f j * g j) k := by
 have h : CM (D (fun j => (-1:ℝ)*f j)) := by
  rw [show D (fun j => (-1:ℝ)*f j) = fun k => f (k+1)-f k from funext fun j => by unfold D; ring]
  exact hf
 have h1 := Vt h hg n k
 simp only [QG,kz] at h1
 linarith
end Tilt
namespace Tilt
variable {f g : ℕ -> ℝ}
lemma zx (n : ℕ) (c : ℝ) : R^[n] (fun _ => c) = fun _ => c := by
 induction n with
 | zero => rfl
 | succ n ih => rw [Qw,ih]; funext k; simp [R,D]
lemma qE (n : ℕ) (f : ℕ -> ℝ) : R^[n] (fun k => f (k+1)) = fun k => R^[n] f (k+1) := by
 induction n with
 | zero => rfl
 | succ n ih => rw [Qw,Qw,ih]; rfl
lemma zy (hf : CM (fun k => f (k+1)-f k)) (n k : ℕ) : R^[n] (fun j => (f j)^2) k <= (R^[n] f k)^2 := by
 have h : CM (D (fun j => (-1:ℝ)*f j)) := by
  rw [show D (fun j => (-1:ℝ)*f j) = fun k => f (k+1)-f k from funext fun j => by unfold D; ring]
  exact hf
 have h1 := YO (f := f) hf h n k
 simp only [show (fun j => f j * (-1*f j)) = fun j => (-1:ℝ)*(f j)^2 from funext fun _ => by ring,kz] at h1
 linarith
lemma Un {v w : ℝ -> ℕ -> ℝ} {t : ℝ}
  (h : ∀ k, HasDerivAt (fun x => v x k) (w t k) t) (n k : ℕ) :
  HasDerivAt (fun x => R^[n] (v x) k) (R^[n] (w t) k) t := by
 induction n generalizing k with
 | zero => exact h k
 | succ n ih =>
   simp only [Qw]
   exact (ih k).add ((ih k).sub (ih (k+1)))
lemma Um {v : ℝ -> ℕ -> ℝ} {w : ℕ -> ℝ} {t : ℝ}
  (h : ∀ k, HasDerivAt (fun x => v x k) (w k) t) (n k : ℕ) :
  HasDerivAt (fun x => D^[n] (v x) k) (D^[n] w k) t := by
 induction n generalizing k with
 | zero => exact h k
 | succ n ih =>
   simp only [Qw]
   exact (ih k).sub (ih (k+1))
def Mix (f : ℕ -> ℝ) := ∀ t : ℝ, 0 < t -> CM (fun k => Qf (-t * f k))
lemma Mix.inc (h : Mix f) : CM (fun k => f (k+1) - f k) := by
 intro n k
 set V := fun (t : ℝ) j => Qf (-t*f j)
 have hd : ∀ j, HasDerivAt (fun t => V t j) (-f j) 0 := by
  intro j
  simpa [V] using ((((hasDerivAt_id' (0:ℝ)).neg).mul_const (f j)).exp)
 have hm : ∀ j, HasDerivAt (fun t => D (V t) j) (f (j+1) - f j) 0 := by
  intro j
  rw [show f (j+1) - f j = -f j - -f (j+1) by ring]
  exact (hd j).sub (hd _)
 have hh := (Um (v := fun t => D (V t)) (w := fun j => f (j+1) - f j) hm n k).tendsto_slope_zero_right
 have hz : D^[n] (D (V 0)) = fun _ => 0 := by
  clear hh
  induction n with
  | zero => funext j; simp [V,D]
  | succ n ih => rw [Qw,ih]; funext j; simp [D]
 refine ge_of_tendsto hh ?_
 filter_upwards [self_mem_nhdsWithin] with t ht
 rw [zero_add,hz,sub_zero,smul_eq_mul]
 exact Qk (inv_nonneg.mpr (le_of_lt ht)) ((h t ht).diff n k)
lemma Mix.bound (h : Mix f) (n k : ℕ) : R^[n] (fun j => Qf (-f j)) k <= Qf (-R^[n] f k) := by
 set V := fun (t : ℝ) j => Qf (-t*f j)
 set a := R^[n] f k
 set W := fun t => Qf (t*a) * R^[n] (V t) k
 have hd : ∀ t, HasDerivAt W (Qf (t*a) * a * R^[n] (V t) k + Qf (t*a) * R^[n] (fun j => -1 * (f j * V t j)) k) t := by
  intro t
  have hi : ∀ j, HasDerivAt (fun x => V x j) (-1 * (f j * V t j)) t := by
      intro j
      have hh := (((hasDerivAt_id' t).neg).mul_const (f j)).exp
      simp only [Pi.neg_apply] at hh
      unfold V
      rw [show -1*(f j*Qf (-t*f j)) = Qf (-t*f j)*(-1*f j) by ring]
      exact hh
  have h1 : HasDerivAt (fun x => Qf (x*a)) (Qf (t*a)*a) t := by simpa using ((hasDerivAt_id' t).mul_const a).exp
  exact h1.mul (Un (v := V) (w := fun s j => -1 * (f j * V s j)) hi n k)
 have hw : AntitoneOn W (Set.Ici 0) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici _)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt) ?_
  intro x hx
  rw [interior_Ici] at hx
  have hh := YO (f := f) h.inc (h x hx).diff n k
  rw [(hd x).deriv,kz]
  change a * R^[n] (V x) k <= R^[n] (fun j => f j * V x j) k at hh
  linarith only [Qb hh (QF (x*a)).le]
 have hl := hw (show (0:ℝ) ∈ Set.Ici 0 by simp) (show (1:ℝ) ∈ Set.Ici 0 by simp) (by norm_num)
 simp only [W,V,one_mul,zero_mul,neg_zero,neg_mul,WW,zx,mul_one] at hl
 rw [Real.exp_neg,<- one_div,Wm (QF _),mul_comm]
 exact hl
end Tilt
namespace Tilt
open Cap
variable {f g : Qc d -> ℝ} {v : ℕ -> Qc d -> ℝ}
lemma J0 {A B : Ω -> ℝ} {z : ℕ -> ℝ}
  (h : ∀ k : ℕ, Qv (fun ω => Qf (-(A ω + (k:ℝ)*B ω))) P /\ (∫ ω, Qf (-(A ω + (k:ℝ)*B ω)) ∂P) = z k)
  {T : (ℕ -> ℝ) -> ℕ -> ℝ} {a : ℝ} (ht : ∀ f k, T f k = a*f k - f (k+1)) (n k : ℕ) :
  Qv (fun ω => (a - Qf (-B ω))^n * Qf (-(A ω + (k:ℝ)*B ω))) P /\
  (∫ ω, (a - Qf (-B ω))^n * Qf (-(A ω + (k:ℝ)*B ω)) ∂P) = T^[n] z k := by
 induction n generalizing k with
 | zero => simpa using h k
 | succ n ih =>
   have eq : (fun ω => (a - Qf (-B ω))^(n+1) * Qf (-(A ω + (k:ℝ)*B ω))) =
       fun ω => a*((a - Qf (-B ω))^n * Qf (-(A ω + (k:ℝ)*B ω))) - (a - Qf (-B ω))^n * Qf (-(A ω + ((k+1:ℕ):ℝ)*B ω)) := by
      funext ω
      rw [show -(A ω + ((k+1:ℕ):ℝ)*B ω) = -B ω + -(A ω + (k:ℝ)*B ω) by push_cast; ring, WN,pow_succ]
      ring
   rw [eq]
   refine ⟨((ih k).1.const_mul a).sub (ih (k+1)).1,?_⟩
   rw [WI ((ih k).1.const_mul a) (ih (k+1)).1,QC,(ih k).2, (ih (k+1)).2,Qw,ht]
def YF (L : Ω -> Qc d -> ℝ) (f : Qc d -> ℝ) (ω : Ω) := ∫ x, f x * L ω x
lemma JX (h : Ql P L) (hf : Yf f) (hg : Yf g)
  (hv : ∀ k : ℕ, Sol (fun x => f x + (k:ℝ)*g x) (v k)) (k : ℕ) :
  Qv (fun ω => Qf (-(YF L f ω + (k:ℝ)*YF L g ω))) P /\
  (∫ ω, Qf (-(YF L f ω + (k:ℝ)*YF L g ω)) ∂P) = Qf (-v k 0) := by
 have ht := T9.X3 hf (T11.Yx hg (Wd (α := ℝ) k))
 have he : (fun ω => Qf (-(∫ x, (f x + (k:ℝ)*g x) * L ω x))) =ᵐ[P] fun ω => Qf (-(YF L f ω + (k:ℝ)*YF L g ω)) := by
  filter_upwards [h.2.1] with ω hω
  unfold YF
  rw [<- QC,<- integral_add (T11.YM hf hω.1) ((T11.YM hg hω.1).const_mul _)]
  simp only [add_mul,QG]
 exact ⟨(T11.Yn h ht (hv k)).congr he, (WT he.symm).trans (H4.laplace_exp h ht (hv k))⟩
lemma qp (h : Ql P L) (hf : Yf f) (hg : Yf g)
  (hv : ∀ k : ℕ, Sol (fun x => f x + (k:ℝ)*g x) (v k)) :
  CM (fun k => Qf (-v k 0)) := by
 intro n k
 rw [<- (J0 (JX h hf hg hv) (T := D) (a := 1) (fun _ _ => by rw [one_mul]; rfl) n k).2]
 refine Wf ?_
 filter_upwards [h.2.1] with ω hω
 have hz : 0 <= YF L g ω := by
  refine Wf ?_
  filter_upwards [hω.2] with x hx
  exact Qk (hg.2.2 x) hx
 exact Qk (pow_nonneg (Wz.mpr (QL.mpr (WS.mpr hz))) _) (QF _).le
lemma kB (h : Ql P L) (hf : Yf f) (hg : Yf g)
  (hv : ∀ k : ℕ, Sol (fun x => f x + (k:ℝ)*g x) (v k)) (y : Qc d) :
  Mix (fun k => v k y) := by
 intro t ht
 let T := QI ℝ (Qc d)
 set s := QS t
 have hs : 0 < s := Zv.mpr ht
 set a := -(s⁻¹ • y)
 have h1 : ∀ k : ℕ, Sol
      (fun x => s^4 * f (s • T (x-a)) + (k:ℝ)*(s^4 * g (s • T (x-a))))
      (fun x => s^2 * v k (s • T (x-a))) := by
  intro k
  convert H6.Yy (hv k) T hs a using 1
  funext x
  ring
 have h2 := qp h (H6.Yq hf T hs a) (H6.Yq hg T hs a) h1
 have he : s • T (0-a) = y := by simp [a,T,smul_smul,hs.ne']
 simpa only [he,show s^2 = t from ZC ht.le,neg_mul] using h2
lemma kq {a : ℕ -> ℝ} (h : Mix a) (n k : ℕ) :
  R^[n+1] (fun j => a j ^ 2) k <= (R^[n+1] a k)^2 - 2 * (R^[n] a (k+1) - R^[n] a k)^2 := by
 set b := fun j => a (j+1) - a j
 have hb : CM b := h.inc
 have ha : CM (fun j => (a (j+1+1)+a (j+1)) - (a (j+1)+a j)) := by
  convert hb.shift.add hb using 1
  funext j
  unfold b
  ring
 have he := YO (f := fun j => a (j+1)+a j) (g := b) ha hb.diff n k
 have e : (fun j => (a (j+1)+a j)*b j) = fun j => (a (j+1))^2 - (a j)^2 := funext fun j => by unfold b; ring
 rw [e] at he
 unfold b at he
 simp only [jm,jP,qE n a,qE n (fun i => a i ^ 2)] at he
 have er : ∀ z j, R z j = z j + (z j - z (j+1)) := fun _ _ => rfl
 simp only [Qw,er]
 linarith only [he,zy h.inc n k]
def U (v : ℕ -> Qc d -> ℝ) (n k : ℕ) (x : Qc d) := R^[n] (fun j => v j x) k
lemma qF (v : ℕ -> Qc d -> ℝ) (n k : ℕ) : U v (n+1) k = fun x => 2*U v n k x + (-1)*U v n (k+1) x := by
 funext x
 unfold U
 rw [Qw]
 unfold R D
 ring
lemma jn (hv : ∀ k : ℕ, Sol (fun x => f x + (k:ℝ)*g x) (v k)) (n k : ℕ) :
  ContDiff ℝ 2 (U v n k) /\ Qq (U v n k) (Qn (Qc d)) (𝓝 0) /\
  ∀ x, Qp (U v n k) x = R^[n] (fun j => v j x ^ 2) k -
    2 * (f x + ((k:ℝ)-n)*g x) := by
 induction n generalizing k with
 | zero =>
   refine ⟨(hv k).1,(hv k).2.2.1,fun x => ?_⟩
   rw [Zb,sub_zero]
   exact (hv k).2.2.2 x
 | succ n ih =>
   obtain ⟨a,b,c⟩ := ih k
   obtain ⟨e,i,j⟩ := ih (k+1)
   rw [qF]
   refine ⟨(Qy.mul a).add (Qy.mul e),?_,fun x => ?_⟩
   · simpa only [mul_zero,add_zero] using (b.const_mul 2).add (i.const_mul (-1))
   rw [H3.Yd a.contDiffAt e.contDiffAt,c,j,Qw]
   unfold R D
   push_cast
   ring
def J5 (w : Qc d -> ℝ) (x : Qc d) (c : ℝ) : Prop := ∃ z : Qc d -> ℝ, ContDiff ℝ 2 z /\ (∀ y, z y <= w y) /\ z x = w x /\ c <= Qp z x
lemma J5.mono {w : Qc d -> ℝ} {x : Qc d} {c c' : ℝ} (h : J5 w x c) (he : c' <= c) : J5 w x c' := by
 obtain ⟨z,hz,ha,hb,hc⟩ := h
 exact ⟨z,hz,ha,hb,he.trans hc⟩
lemma Xu {u w : Qc d -> ℝ} (hu : Continuous u) (hw : ContDiff ℝ 2 w)
  (lu : Qq u (Qn (Qc d)) (𝓝 0))
  (lw : Qq w (Qn (Qc d)) (𝓝 0))
  {c : Qc d -> ℝ} (hl : ∀ x, J5 u x (c x))
  (h : ∀ x, w x < u x -> Qp w x < c x) : ∀ x, u x <= w x := by
 intro x
 by_contra! hx
 have ht := lu.sub lw
 rw [sub_zero] at ht
 have h0 := half_pos (sub_pos.mpr hx)
 obtain ⟨K,hK,hb⟩ := T8.Xk (ht.eventually_le_const h0)
 have hxK : x ∈ K := by
  by_contra hn
  have h1 := hb x hn
  linarith
 obtain ⟨y,hy,hmax⟩ := hK.exists_isMaxOn ⟨x,hxK⟩ (hu.sub hw.continuous).continuousOn
 have hy1 : u x - w x <= u y - w y := hmax hxK
 obtain ⟨z,hz,hzw,he,hc⟩ := hl y
 have hm : IsLocalMax (fun t => z t - w t) y := by
  refine Eventually.of_forall fun t => ?_
  change z t - w t <= z y - w y
  rw [he]
  refine (sub_le_sub (hzw t) (le_refl (w t))).trans ?_
  by_cases ht' : t ∈ K
  · exact hmax ht'
  · have h1 := hb t ht'
    linarith
 have h1 := H2.Yh (u := fun t => z t - w t) (hz.contDiffAt.sub hw.contDiffAt) hm
 rw [H2.Yt hz.contDiffAt hw.contDiffAt] at h1
 linarith [h y (by linarith)]
lemma qw (hg : Yf g) (hv : ∀ k : ℕ, Sol (fun x => f x + (k:ℝ)*g x) (v k))
  (hm : ∀ x, Mix (fun k => v k x)) {w : Qc d -> ℝ} (hw : Continuous w)
  (hw0 : ∀ x, 0 <= w x) (lw : Qq w (Qn (Qc d)) (𝓝 0))
  {n : ℕ} (hl : ∀ x, J5 w x (w x ^ 2 - 2 * (f x - (n:ℝ)*g x))) :
  ∀ x, w x <= U v n 0 x := by
 induction n with
 | zero =>
   refine Xu hw (hv 0).1 lw (hv 0).2.2.1 hl ?_
   intro x hx
   change v 0 x < w x at hx
   change Qp (v 0) x < _
   rw [(hv 0).2.2.2]
   simp only [Zb,zero_mul,add_zero,sub_zero]
   exact sub_lt_sub_right (pow_lt_pow_left₀ hx ((hv 0).2.1 x) (by norm_num : 2 ≠ 0)) _
 | succ n ih =>
   have hh : ∀ x, w x <= U v n 0 x := ih (fun x => by
      apply (hl x).mono
      push_cast
      linarith [hg.2.2 x])
   obtain ⟨hu,lu,he⟩ := jn hv (n+1) 0
   refine Xu hw hu lw lu hl ?_
   intro x hx
   rw [he x,Zb,zero_sub,neg_mul,<- sub_eq_add_neg]
   refine sub_lt_sub_right ?_ _
   have h1 := kq (hm x) n 0
   change _ <= (U v (n+1) 0 x)^2 - 2 * (U v n 1 x - U v n 0 x)^2 at h1
   refine h1.trans_lt ?_
   rw [qF] at hx ⊢
   have h2 := hh x
   have h3 := hw0 x
   have h4 : 0 < U v n 1 x - U v n 0 x := by linarith
   have h5 : 0 < w x - (2 * U v n 0 x + -1 * U v n 1 x) := by linarith
   nlinarith only [Qk (Wz.mpr h2) h5.le, Qk h3 h5.le, sq_pos_of_pos h4,QK (U v n 0 x - w x)]
end Tilt
namespace Tilt
open Cap
variable {f g : Qc d -> ℝ} {w : Qc d -> ℝ}
lemma UI (h : Ql P L) (hf : Yf f) (hg : Yf g) (hw : Continuous w)
  (hw0 : ∀ x, 0 <= w x) (lw : Qq w (Qn (Qc d)) (𝓝 0))
  (hl : ∀ x, J5 w x (w x ^ 2 - 2 * (f x - g x))) (n : ℕ) (hn : 0 < n) :
  Qv (fun ω => (2 - Qf (-((n:ℝ)⁻¹ * YF L g ω)))^n * Qf (-YF L f ω)) P /\
  (∫ ω, (2 - Qf (-((n:ℝ)⁻¹ * YF L g ω)))^n * Qf (-YF L f ω) ∂P) <= Qf (-w 0) := by
 set b : ℝ := (n:ℝ)⁻¹
 have hb : 0 < b := by unfold b; positivity
 have h1 := T11.Yx hg hb.le
 choose v hv using fun k : ℕ => H4.Ym h _ (T9.X3 hf (T11.Yx h1 (Wd (α := ℝ) k)))
 have hm := kB h hf h1 hv
 have hu := qw h1 hv hm hw hw0 lw (n := n) (fun x => by
  rw [<- QG,show (n:ℝ) * b = 1 from mul_inv_cancel₀ (by positivity),one_mul]
  exact hl x)
 have eq : YF L (fun x => b * g x) = fun ω => b * YF L g ω := by
  funext ω
  unfold YF
  simp only [QG,QC]
 have ht := J0 (JX h hf h1 hv) (T := R) (a := 2) (fun a k => by unfold R D; ring) n 0
 simp only [eq,Zb,zero_mul,add_zero] at ht
 refine ⟨ht.1,ht.2.trans_le (((hm 0).bound n 0).trans ?_)⟩
 exact Q6.mpr (neg_le_neg (hu 0))
lemma Uj {B : ℝ} (hb : 0 <= B) : Qq (fun n : ℕ => (2 - Qf (-((n:ℝ)⁻¹ * B)))^n) atTop (𝓝 (Qf B)) := by
 have hd : HasDerivAt (fun t : ℝ => KP (2 - Qf (-(t*B)))) B 0 := by
  have h1 := (((hasDerivAt_id' (0:ℝ)).mul_const B).neg).exp.const_sub 2
  have h2 := h1.log (by norm_num)
  simpa [Pi.neg_apply,show (2:ℝ)-1 = 1 by norm_num] using h2
 have ht : Qq (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝[>] 0) := tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop
 have hl := (hd.tendsto_slope_zero_right.comp ht).rexp
 refine hl.congr fun n => ?_
 simp only [KY,zero_add,smul_eq_mul,inv_inv,zero_mul,neg_zero, WW,show (2:ℝ)-1 = 1 by norm_num, Real.log_one,sub_zero]
 have hx := QL.mpr (WS.mpr (Qk (by positivity : 0 <= (n:ℝ)⁻¹) hb))
 rw [Real.exp_nat_mul,ZF (by linarith)]
theorem ja (h : Ql P L) (hf : Yf f) (hg : Yf g) (hw : Continuous w)
  (hw0 : ∀ x, 0 <= w x) (lw : Qq w (Qn (Qc d)) (𝓝 0))
  (hl : ∀ x, J5 w x (w x ^ 2 - 2 * (f x - g x))) :
  (∫⁻ ω, Qj (Qf (YF L g ω - YF L f ω)) ∂P) <= Qj (Qf (-w 0)) := by
 set F := fun (n : ℕ) (ω : Ω) => (2 - Qf (-(((n+1:ℕ):ℝ)⁻¹ * YF L g ω)))^(n+1) * Qf (-YF L f ω)
 have pos : ∀ᵐ ω ∂P, 0 <= YF L g ω := by
  filter_upwards [h.2.1] with ω hω
  refine Wf ?_
  filter_upwards [hω.2] with x hx
  exact Qk (hg.2.2 x) hx
 have q : ∀ n, Qv (F n) P /\ (∫ ω, F n ω ∂P) <= Qf (-w 0) := fun n => UI h hf hg hw hw0 lw hl _ (Nat.succ_pos n)
 have fat := lintegral_liminf_le' (u := atTop) (μ := P)
  (f := fun n ω => Qj (F n ω))
  (fun n => (q n).1.aemeasurable.ennreal_ofReal)
 refine le_trans (lintegral_mono_ae ?_) (fat.trans ?_)
 · filter_upwards [pos] with ω hω
   have h1 := ((Uj hω).comp (tendsto_add_atTop_nat 1)).mul_const (Qf (-YF L f ω))
   rw [<- WN,<- sub_eq_add_neg] at h1
   exact (WR h1).liminf_eq.ge
 · refine liminf_le_of_le (h := ?_)
   intro b hb
   obtain ⟨n,hn⟩ := hb.exists
   refine hn.trans ?_
   rw [<- ofReal_integral_eq_lintegral_ofReal (q n).1]
   · exact QU (q n).2
   filter_upwards [pos] with ω hω
   have h1 := QL.mpr (WS.mpr (Qk (by positivity : 0 <= ((n+1:ℕ):ℝ)⁻¹) hω))
   exact Qk (pow_nonneg (by linarith) _) (QF _).le
end Tilt
namespace Tilt
open ContinuousLinearMap
variable {q : ℝ}
def Q (y : Qc d) (q : ℝ) (x : Qc d) := q^2 + ‖x-y‖^2
lemma qa (y : Qc d) (hq : 0 < q) (x : Qc d) : 0 < Q y q x := by unfold Q; positivity
lemma VN (y : Qc d) (hq : 0 < q) (t : ℝ) (x : Qc d) :
  HasFDerivAt (fun z : Qc d => Q y q z ^ t) ((2*t * Q y q x ^ (t-1)) • innerSL ℝ (x - y)) x := by
 have h1 : HasFDerivAt (Q y q) ((2 : ℝ) • innerSL ℝ (x - y)) x := by
  refine ((((hasFDerivAt_id x).sub_const y).norm_sq).const_add (q^2)).congr_fderiv ?_
  ext v
  simp [two_smul]
 refine (h1.rpow_const (p := t) (Or.inl (qa y hq x).ne')).congr_fderiv ?_
 rw [smul_smul]
 congr 1
 ring
lemma jN (y : Qc d) (hq : 0 < q) (t : ℝ) (x : Qc d) (i : Fin d) : Qr i (fun z => Q y q z ^ t) x = 2*t * Q y q x ^ (t-1) * (x i-y i) := by
 unfold Qr
 rw [(VN y hq t x).fderiv,smul_apply,H3.YG]
 rfl
lemma jO (y : Qc d) (hq : 0 < q) (t : ℝ) (x : Qc d) (i : Fin d) :
  Qr i (Qr i (fun z => Q y q z ^ t)) x = 2*t * Q y q x ^ (t-1) + 4*t*(t-1)*Q y q x ^ (t-2) * (x i-y i)^2 := by
 have hc : HasFDerivAt (fun z : Qc d => z i - y i) (Wh i : Qc d →L[ℝ] ℝ) x := (Wh i : Qc d →L[ℝ] ℝ).hasFDerivAt.sub_const (y i)
 have h1 : HasFDerivAt (fun z => 2*t*Q y q z^(t-1)*(z i-y i)) _ x := ((VN y hq (t-1) x).const_mul (2*t)).mul hc
 have he : Qr i (fun z => Q y q z ^ t) = fun z => 2*t * Q y q z ^ (t-1) * (z i-y i) := funext fun z => jN y hq t z i
 rw [he,H2.Yc h1]
 simp only [add_apply,smul_apply,smul_eq_mul,H3.YG,show t-1-1 = t-2 by ring,
  show (x-y) i = x i - y i from rfl, show (Wh i : Qc d →L[ℝ] ℝ) (Qs i 1) = 1 by simp]
 ring
lemma jl (y : Qc d) (hq : 0 < q) (t : ℝ) (x : Qc d) :
  Qp (fun z => Q y q z ^ t) x = (2*t*d) * Q y q x ^ (t-1) + 4*t*(t-1)*Q y q x ^ (t-2) * ‖x-y‖^2 := by
 have hs : ∑ i, (x i - y i)^2 = ‖x-y‖^2 := by
  rw [Km]
  rfl
 unfold Qp
 rw [Qz rfl fun i _ => jO y hq t x i,Wy, Zh,KM,Fintype.card_fin,nsmul_eq_mul,<- QM,hs]
 ring
def raw (y : Qc d) (q : ℝ) (x : Qc d) := (Q y q x ^ (-(3:ℝ)/4) - 1/8) / 64
lemma jk (y : Qc d) (hq : 0 < q) (t : ℝ) : ContDiff ℝ 2 (fun z => Q y q z ^ t) := by
 have hc : ContDiff ℝ 2 (Q y q) := Qy.add ((contDiff_id.sub Qy).norm_sq ℝ)
 exact hc.rpow_const_of_ne (fun z => (qa y hq z).ne')
lemma kk (y : Qc d) (hq : 0 < q) : ContDiff ℝ 2 (raw y q) := ((jk y hq _).sub Qy).div_const _
lemma zh (y : Qc d) (hq : 0 < q) (x : Qc d) :
  Qp (raw y q) x =
  ((-3/2*(d:ℝ) + 21/4) * Q y q x ^ (-(7:ℝ)/4)
    - 21/4 * Q y q x ^ (-(11:ℝ)/4) * q^2) / 64 := by
 have h1 : raw y q = fun z => (1/64) * Q y q z ^ (-(3:ℝ)/4) + (-1/64) * (1/8) := funext fun _ => by unfold raw; ring
 have hp : Q y q x ^ (-(11:ℝ)/4) * Q y q x = Q y q x ^ (-(7:ℝ)/4) := by
  rw [<- Real.rpow_add_one (qa y hq x).ne']
  norm_num
 rw [h1,H3.Yd (jk y hq _).contDiffAt Qu, H5.YL,jl y hq,show -(3:ℝ)/4-1 = -7/4 by norm_num, show -(3:ℝ)/4-2 = -11/4 by norm_num]
 rw [show ‖x-y‖^2 = Q y q x - q^2 by unfold Q; ring]
 linear_combination 21/256 * hp
end Tilt
namespace Tilt
open T11
variable {q : ℝ}
lemma qB : (16:ℝ)^(-(3:ℝ)/4) = 1/8 := by
 rw [show (16:ℝ) = 2^(4:ℝ) by norm_num,<- Q3 (by norm_num : (0:ℝ) <= 2)]
 norm_num
lemma Uw (y : Qc d) (hq : 0 < q) (x : Qc d) : 0 < raw y q x ↔ Q y q x < 16 := by
 have h := qa y hq x
 unfold raw
 rw [div_pos_iff_of_pos_right (by norm_num : (0:ℝ) < 64),sub_pos,<- qB]
 constructor
 · intro h1
   exact lt_of_not_ge fun h2 => h1.not_ge (QH (by norm_num) h2 (by norm_num))
 · intro h1
   exact Real.rpow_lt_rpow_of_neg h h1 (by norm_num)
lemma qz (y : Qc d) (hq : 0 < q) (x : Qc d) (hx : 0 < raw y q x) : raw y q x ^ 2 <= Q y q x ^ (-(7:ℝ)/4) / 256 /\ 1/256 <= Q y q x ^ (-(7:ℝ)/4) := by
 have he := (Uw y hq x).mp hx
 set t := Q y q x
 have ht : 0 < t := qa y hq x
 have h1 : t ^ ((1:ℝ)/4) <= 16 := by
  refine (QP ht.le he.le (by norm_num : (0:ℝ) <= 1/4)).trans ?_
  exact (QY (by norm_num : (1:ℝ) <= 16) (by norm_num : (1:ℝ)/4 <= 1)).trans_eq (W6 _)
 have e : (t^(-(3:ℝ)/4))^2 = t^(-(7:ℝ)/4)*t^((1:ℝ)/4) := by
  rw [<- Wb,<- Q3 ht.le,<- Qm ht]
  norm_num
 constructor
 · have h2 := Qb h1 (Qt ht.le (-(7:ℝ)/4))
   rw [<- e] at h2
   have h3 : raw y q x <= t^(-(3:ℝ)/4)/64 := by unfold raw; change (t^(-(3:ℝ)/4)-1/8)/64 <= _; linarith
   nlinarith only [h2,Ws hx.le h3 2]
 · refine le_trans ?_ (QH ht he.le (by norm_num : -(7:ℝ)/4 <= 0))
   refine le_trans ?_ (QY (by norm_num : (1:ℝ) <= 16) (by norm_num : -(2:ℝ) <= -7/4))
   norm_num
def Y8 (q : ℝ) := (q^2)^(-(7:ℝ)/4)
lemma ku (hd : d <= 3) (y : Qc d) (hq : 0 < q) (x : Qc d) (hx : 0 < raw y q x) : raw y q x ^ 2 - 2 * (Y8 q * bt y (8*q) x - 1/262144) <= Qp (raw y q) x := by
 have hd' : (d:ℝ) <= 3 := by exact_mod_cast hd
 obtain ⟨h1,h2⟩ := qz y hq x hx
 have ht := qa y hq x
 have h3 : Q y q x ^ (-(11:ℝ)/4) * Q y q x = Q y q x ^ (-(7:ℝ)/4) := by
  rw [<- Real.rpow_add_one ht.ne']
  norm_num
 have h4 := Qd hd' (Qt ht.le (-(7:ℝ)/4))
 have h5 := Qt ht.le (-(11:ℝ)/4)
 rw [zh y hq]
 by_cases h : 16*q^2 <= Q y q x
 · have h6 := Qb h h5
   have h7 := Qk (show 0 <= Y8 q by unfold Y8; positivity) (YE y (8*q) x)
   linarith only [h1,h2,h3,h4,h6,h7]
 · have h6 : q^2 <= Q y q x := Wu (QK _)
   have h7 := Qb h6 h5
   have h8 : Q y q x ^ (-(7:ℝ)/4) <= Y8 q := QH (by positivity) h6 (by norm_num)
   have h9 : ‖x-y‖ <= 8*q/2 := by
      unfold Q at h
      nlinarith [QK q]
   rw [Vp (by positivity : 0 < 8*q) x h9,mul_one]
   linarith only [h1,h2,h3,h4,h7,h8]
def Xj (y : Qc d) (q : ℝ) (x : Qc d) := max 0 (raw y q x)
lemma VJ (y : Qc d) (hq : 0 < q) : Qq (Xj y q) (Qn (Qc d)) (𝓝 0) := by
 refine tendsto_const_nhds.congr' ?_
 filter_upwards [(H3.Ye y).eventually (Q7 4)] with x hx
 exact (max_eq_left (le_of_not_gt fun h => by
  have h1 := (Uw y hq x).mp h
  unfold Q at h1
  nlinarith [QK q])).symm
lemma Uz (hd : d <= 3) {y a : Qc d} (ha : ‖y-a‖ <= 1) (hq : 0 < q) (hq1 : q <= 1)
  (x : Qc d) : J5 (Xj y q) x ((Xj y q x)^2 - 2 * (Y8 q * bt y (8*q) x - 1/262144 * bt a 1 x)) := by
 by_cases hx : 0 < raw y q x
 · refine ⟨raw y q,kk y hq,fun z => le_max_right _ _,(max_eq_right hx.le).symm,?_⟩
   rw [Xj,max_eq_right hx.le]
   have h0 : bt a 1 x <= 1 := Wk.le_one _
   linarith [ku hd y hq x hx]
 · have hx1 : x ∉ Qe a 1 := by
      intro hb
      have he := QA.mp hb
      have he' := norm_sub_le_norm_sub_add_norm_sub x a y
      rw [norm_sub_rev a y] at he'
      apply hx
      rw [Uw y hq x]
      unfold Q
      nlinarith [QT (x-y)]
   refine ⟨fun _ => 0,Qy,fun z => le_max_left _ _,(max_eq_left (le_of_not_gt hx)).symm,?_⟩
   rw [Xj,max_eq_left (le_of_not_gt hx),H5.YL,Y4 one_pos x hx1]
   linarith [Qk (show 0 <= Y8 q by unfold Y8; positivity) (YE y (8*q) x)]
end Tilt
namespace Tilt
open Cap T11
variable {f g w : Qc d -> ℝ} {s q : ℝ}
lemma X8 (h : Ql P L) (hf : Yf f) (hg : Yf g) (hw : Continuous w)
  (hw0 : ∀ x, 0 <= w x) (lw : Qq w (Qn (Qc d)) (𝓝 0))
  (hl : ∀ x, J5 w x (w x ^ 2 - 2 * (f x - g x))) (hs : 0 < s) (a : Qc d) :
  (∫⁻ ω, Qj (Qf (YF L (fun x => s^4*g (s • (x-a))) ω -
      YF L (fun x => s^4*f (s • (x-a))) ω)) ∂P) <= Qj (Qf (-(s^2*w (s • (0-a))))) := by
 let T := QI ℝ (Qc d)
 refine ja h (H6.Yq hf T hs a) (H6.Yq hg T hs a) (w := fun x => s^2*w (s • T (x-a))) ?_ (fun x => Qk (QK _) (hw0 _)) ?_ ?_
 · exact QN.mul (hw.comp (by fun_prop))
 · have ht : Qq (fun x : Qc d => s • T (x-a)) (Qn (Qc d)) (Qn (Qc d)) := by
      rw [Kt]
      exact (H6.YU T hs a).tendsto_cocompact
   simpa only [Kc,mul_zero] using (lw.comp ht).const_mul (s^2)
 intro x
 obtain ⟨z,hz,hzw,he,ht⟩ := hl (s • T (x-a))
 refine ⟨fun u => s^2*z (s • T (u-a)),Qy.mul (H6.Yp hz T s a), fun _ => Qb (hzw _) (QK _),by simp only [he],?_⟩
 rw [H3.Yj (H6.Yp hz T s a).contDiffAt,H6.Ji hz]
 simp only [show T (x-a) = x-a from rfl] at ht ⊢
 linarith only [Qb ht (show 0 <= s^4 by positivity)]
def V (L : Ω -> Qc d -> ℝ) (x : Qc d) (r : ℝ) (ω : Ω) := (r⁻¹)^4 * YF L (bt x r) ω
lemma UM (x : Qc d) {r : ℝ} (hr : 0 < r) (q : ℝ) (y : Qc d) : bt 0 q (r⁻¹ • (y-x)) = bt x (q*r) y := by
 unfold bt
 rw [sub_zero,WD,Qx (Kj.mpr hr).le,mul_pow,mul_pow,inv_pow]
 congr 2
 ring
lemma kv (hd : d <= 3) (h : Ql P L) (x : Qc d) {r : ℝ} (hr : 0 < r)
  (hq : 0 < q) (hq1 : q <= 1) :
  (∫⁻ ω, Qj (Qf (1/262144 * V L x r ω - Y8 q * (8*q)^4 * V L x (8*q*r) ω)) ∂P) <= 1 := by
 have hf := Yx (YB (0 : Qc d) (by positivity : 0 < 8*q)) (show 0 <= Y8 q by unfold Y8; positivity)
 have hg := Yx (YB (0 : Qc d) one_pos) (by norm_num : (0:ℝ) <= 1/262144)
 have hw : Continuous (Xj (0 : Qc d) q) := QN.max (kk _ hq).continuous
 have l := X8 h hf hg hw (fun _ => le_max_left _ _) (VJ _ hq) (Uz hd (by simp) hq hq1) (Kj.mpr hr) x
 have eb : ∀ u c : ℝ, 0 < u -> ∀ ω,
      YF L (fun y => (r⁻¹)^4 * (c * bt 0 u (r⁻¹ • (y-x)))) ω = c * u^4 * V L x (u*r) ω := by
  intro u c hu ω
  unfold V YF
  simp only [UM x hr,QG,QC]
  rw [mul_inv,mul_pow]
  field_simp
 simp only [eb 1 _ one_pos,eb _ _ (by positivity : 0 < 8*q),one_mul,one_pow,mul_one] at l
 refine l.trans (ENNReal.ofReal_le_one.mpr (QL.mpr ?_))
 exact WS.mpr (Qk (QK _) (le_max_left _ _))
def q0 : ℝ := ((2:ℝ)⁻¹^50)^2
def Yo : ℝ := 128*q0
def XU : ℝ := 1/134217728
lemma Yg : 0 < Yo /\ Yo <= 1/2 := by norm_num [Yo,q0]
lemma XT : 0 < q0 /\ q0 <= 1 := by norm_num [q0]
lemma U7 : 0 < XU := by norm_num [XU]
lemma zg : Y8 q0 * (8*q0)^4 * 512 <= XU := by
 have e : Y8 q0 = ((2:ℝ)⁻¹^50)^(-(7:ℝ)) := by
  unfold Y8 q0
  rw [<- Wb,<- Wb,<- Q3 (by positivity), <- Q3 (by positivity)]
  norm_num
 rw [e]
 norm_num [XU,q0,QJ (by norm_num : (0:ℝ) <= 1/1125899906842624)]
end Tilt
namespace Tilt
open T11
variable {ω : Ω} {x z : Qc d} {r T : ℝ}
lemma zz (hi : Qv (L ω)) (hn : ∀ᵐ y ∂volume, 0 <= L ω y) (hr : 0 < r) (hx : ‖x-z‖ <= r) : V L x r ω <= 256 * V L z (4*r) ω := by
 have e : (r⁻¹)^4 = 256 * ((4*r)⁻¹)^4 := by rw [mul_inv,mul_pow]; ring
 unfold V YF
 rw [<- QG,<- e]
 refine Qb (integral_mono_ae (YM (YB x hr) hi) (YM (YB z (by positivity)) hi) ?_) (by positivity)
 filter_upwards [hn] with y hy
 refine Qd ?_ hy
 by_cases h1 : y ∈ Qe x r
 · rw [QA] at h1
   rw [Vp (by positivity : 0 < 4*r) y (by linarith [norm_sub_le_norm_sub_add_norm_sub y x z])]
   exact Wk.le_one _
 rw [Y4 hr _ h1]
 exact YE _ _ _
def W (L : Ω -> Qc d -> ℝ) (r : ℝ) (ω : Ω) (z : Qc d) : ℝ≥0∞ :=
 Qj (Qf (1/262144 * V L z (4*r) ω - Y8 q0 * (8*q0)^4 * V L z (8*q0*(4*r)) ω))
lemma Vj (h : Ql P L) (r : ℝ) : Measurable (fun z : Ω × Qc d => V L z.2 r z.1) := by
 have m1 : Measurable (fun q : (Ω × Qc d) × Qc d => bt q.1.2 r q.2) := by
  apply Wk.continuous.measurable.comp
  fun_prop
 have m2 := h.1.comp (show Measurable (fun q : (Ω × Qc d) × Qc d => (q.1.1,q.2)) by fun_prop)
 have m3 := (m1.mul m2).stronglyMeasurable.integral_prod_right' (ν := volume)
 simpa only [V,YF,Pi.mul_apply,KY] using m3.measurable.const_mul ((r⁻¹)^4)
lemma Vk (h : Ql P L) (r : ℝ) : Measurable (Kg (W L r)) :=
 (((QR.mul (Vj h (4*r))).sub
   (QR.mul (Vj h (8*q0*(4*r))))).exp).ennreal_ofReal
lemma bad (hi : Qv (L ω)) (hn : ∀ᵐ y ∂volume, 0 <= L ω y) (hr : 0 < r)
  (ht : 0 <= T) (hh : T <= V L x r ω) (hl : V L x (Yo*r) ω <= 2*T)
  (hz : z ∈ Qo x (r*(Yo/4))) :
  Qj (Qf (XU*T)) <= W L r ω z := by
 have h0 := Yg.1
 rw [KT,dist_eq_norm] at hz
 have h1 : ‖x-z‖ <= r := by
  rw [norm_sub_rev]
  nlinarith [Yg.2]
 have h2 := hh.trans (zz hi hn hr h1)
 have h3 := zz (x := z) (z := x) hi hn (show 0 < 8*q0*(4*r) from Wl (Wl (by norm_num) XT.1) (by positivity)) (by
  convert hz using 1
  unfold Yo
  ring)
 rw [show 4*(8*q0*(4*r)) = Yo*r by unfold Yo; ring] at h3
 have h4 := h3.trans (Qb hl (by norm_num))
 have h5 : 0 <= Y8 q0 * (8*q0)^4 := by unfold Y8; positivity
 have h6 := Qb h4 h5
 have h7 := Qd zg ht
 refine QU (Q6.mpr ?_)
 unfold XU at h7 ⊢
 linarith only [h2,h6,h7]
lemma kF [Qi P] (hd : d <= 3) (h : Ql P L)
  (hr : 0 < r) (D : Set (Qc d)) :
  (∫⁻ ω, ∫⁻ z in D, W L r ω z ∂volume ∂P) <= volume D := by
 rw [lintegral_lintegral_swap (Vk h r).aemeasurable]
 have e : ∀ z, (∫⁻ ω, W L r ω z ∂P) <= 1 := fun z => kv hd h z (by positivity) XT.1 XT.2
 exact (lintegral_mono e).trans_eq (by simp)
end Tilt
namespace Tilt
variable {ω : Ω} {x : Qc d} {r T M : ℝ}
lemma Xp {B : ℝ} (hb : 1 < B) {Z : ℕ -> Ω -> ℝ≥0∞} (hm : ∀ n, Measurable (Z n)) {A : ℝ≥0∞}
  (ha : A ≠ ⊤) (h : ∀ n, (∫⁻ ω, Z n ω ∂P) <= A) :
  ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, Z n ω < Qj (B^n) := by
 have hb0 : 0 < B := by linarith
 have h1 : ∀ n, P {ω | Qj (B^n) <= Z n ω} <= Qj (A.toReal * ((1:ℝ)/B)^n) := by
  intro n
  have h2 := meas_ge_le_lintegral_div (μ := P) (hm n).aemeasurable (ZU.mpr (show 0 < B^n by positivity)).ne' Ke
  refine h2.trans ((ENNReal.div_le_div_right (h n) _).trans ?_)
  rw [div_pow,one_pow,<- mul_div_assoc,mul_one,ENNReal.ofReal_div_of_pos (by positivity), Kp ha]
 have hs := summable_geometric_of_lt_one (by positivity : (0:ℝ) <= 1/B) (by exact (div_lt_one hb0).mpr hb : (1:ℝ)/B < 1)
 have hsum : ∑' n, P {ω | Qj (B^n) <= Z n ω} ≠ ∞ := ne_top_of_le_ne_top (hs.mul_left A.toReal).tsum_ofReal_ne_top (ZB h1)
 filter_upwards [ae_eventually_notMem hsum] with ω hω
 filter_upwards [hω] with n hn
 exact lt_of_not_ge hn
lemma zJ {Z : ℕ -> Ω -> ℝ≥0∞} (hm : ∀ n, Measurable (Z n)) {A : ℝ≥0∞}
  (ha : A ≠ ⊤) (h : ∀ n, (∫⁻ ω, Z n ω ∂P) <= A) :
  ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, Z n ω < Qj ((2:ℝ)^n) :=
 Xp (by norm_num) hm ha h
lemma jT {W' : Qc d -> ℝ≥0∞} {a c : ℝ} (hc : 0 <= c)
  (hr : 0 < r) (hw : Measurable W') (hb : ∀ z ∈ Qo x (r*a), Qj c <= W' z)
  (hsub : Qo x (r*a) ⊆ Qo 0 (M+1)) :
  Qj (c*r^d) * (volume : QE (Qc d)) (Qo 0 a) <= ∫⁻ z in Qo 0 (M+1), W' z := by
 have h2 := setLIntegral_mono (μ := volume) (s := Qo x (r*a)) (f := fun _ => Qj c) (g := W') hw hb
 rw [lintegral_const,WH,Measure.addHaar_closedBall_mul_of_pos volume x hr, finrank_euclideanSpace,Fintype.card_fin] at h2
 rw [Ww hc,QG]
 exact h2.trans (lintegral_mono_set hsub)
lemma Uy {F : Ω -> Qc d -> ℝ≥0∞} (h : Measurable (Kg F)) (ω : Ω) : Measurable (F ω) := h.comp We
lemma VG (hr : 0 < r) (hr1 : r <= 1) (hx : ‖x‖ <= M) : Qo x (r*(Yo/4)) ⊆ Qo 0 (M+1) := by
 intro y hy
 rw [KT,dist_eq_norm] at hy
 rw [mem_closedBall_zero_iff]
 have h1 := norm_sub_le_norm_sub_add_norm_sub y x 0
 rw [sub_zero,sub_zero] at h1
 linarith only [h1,hx,hy,hr1,Qb (show Yo/4 <= 1 by linarith [Yg.2]) hr.le]
set_option maxHeartbeats 1600000 in
lemma qn (h : Ql P L) (hi : Qv (L ω))
  (hn : ∀ᵐ y ∂volume, 0 <= L ω y) (hr : 0 < r) (hr1 : r <= 1)
  (ht : 0 <= T) (hx : ‖x‖ <= M) (hh : T <= V L x r ω) (hl : V L x (Yo*r) ω <= 2*T) :
  Qj (Qf (XU*T)*r^d) * (volume : QE (Qc d)) (Qo 0 (Yo/4)) <=
  ∫⁻ z in Qo 0 (M+1), W L r ω z := by
 exact jT (W' := W L r ω) (c := Qf (XU*T)) (a := Yo/4) (x := x) (M := M)
  (QF _).le hr (Uy (Vk h r) ω)
  (fun z hz => bad hi hn hr ht hh hl hz) (VG hr hr1 hx)
def Jw (d : ℕ) := KP (4 / Yo^d) / XU
lemma JU (d : ℕ) : 0 < Jw d := by
 have h0 := Yg.1
 have h1 := pow_le_one₀ h0.le (show Yo <= 1 by linarith [Yg.2]) (n := d)
 exact div_pos (Real.log_pos ((one_lt_div (by positivity)).mpr (by linarith))) U7
lemma UQ (d : ℕ) : ∀ᶠ n : ℕ in atTop,
  Qj ((2:ℝ)^n) <=
      Qj (Qf (XU*(Jw d * (n:ℝ)))*(Yo^n)^d) * (volume : QE (Qc d)) (Qo 0 (Yo/4)) := by
 have h0 := Yg.1
 set b := (volume : QE (Qc d)).real (Qo 0 (Yo/4))
 have hb : 0 < b := ZS (Metric.measure_closedBall_pos volume _ (by positivity)).ne' measure_closedBall_lt_top.ne
 have ht := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).atTop_mul_const hb
 filter_upwards [ht.eventually (Q7 1)] with n hn
 have e : XU*(Jw d * (n:ℝ)) = (n:ℝ)*KP (4/Yo^d) := by
  unfold Jw
  have hr := U7
  field_simp
 rw [e,Real.exp_nat_mul,ZF (by positivity),<- pow_mul,mul_comm n d,pow_mul, div_pow,WB _ (by positivity)]
 have h1 : (2:ℝ)^n <= 4^n*b := by
  rw [show (4:ℝ) = 2*2 by norm_num,mul_pow,QG]
  exact le_mul_of_one_le_right (by positivity) hn
 refine (QU h1).trans ?_
 rw [Ww (by positivity)]
 exact mul_le_mul' le_rfl ENNReal.ofReal_toReal_le
end Tilt
namespace Tilt
open T11
variable {ω : Ω} {x : Qc d}
lemma Uf : Qq (fun n : ℕ => Yo^n) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one Yg.1.le (by linarith [Yg.2])
lemma Ut (h : Ql P L) (hn : ∀ᵐ y ∂volume, 0 <= L ω y)
  (hx : x ∉ (H4.occ L ω).support) :
  ∀ᶠ n : ℕ in atTop, V L x (Yo^n) ω = 0 := by
 obtain ⟨S,hS,hz⟩ := W1.mp hx
 obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hS
 have h1 : ∫⁻ y in Qe x r, Qj (L ω y) = 0 := by
  rw [<- WF _ Q8]
  exact measure_mono_null hs hz
 have h2 := (ae_restrict_iff' Q8).1 ((lintegral_eq_zero_iff ((h.1.comp We).ennreal_ofReal)).1 h1)
 filter_upwards [Uf.eventually_lt_const hr] with n hn'
 unfold V YF
 suffices (∫ y, bt x (Yo^n) y * L ω y) = 0 by rw [this,mul_zero]
 refine integral_eq_zero_of_ae ?_
 filter_upwards [h2,hn] with y hy hy'
 change bt x (Yo^n) y * L ω y = 0
 change y ∈ Qe x r -> Qj (L ω y) = 0 at hy
 by_cases h3 : y ∈ Qe x r
 · rw [le_antisymm (Kn.mp (hy h3)) hy',mul_zero]
 rw [Y4 (pow_pos Yg.1 n) y (fun h4 => h3 (QV hn'.le h4)),zero_mul]
lemma qy [Qi P] (hd : d <= 3) (h : Ql P L) (M : ℝ) :
  ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ∀ x : Qc d, ‖x‖ <= M ->
      Jw d * (n:ℝ) <= V L x (Yo^n) ω ->
      Jw d * ((n+1:ℕ):ℝ) <= V L x (Yo^(n+1)) ω := by
 set D0 := Qo (0 : Qc d) (M+1)
 set Z := fun (n : ℕ) ω => ∫⁻ z in D0, W L (Yo^n) ω z
 have hm : ∀ n, Measurable (Z n) := fun n => (Vk h _).lintegral_prod_right' (ν := volume.restrict D0)
 have ha := zJ (P := P) hm measure_closedBall_lt_top.ne (fun n => kF hd h (pow_pos Yg.1 n) D0)
 filter_upwards [ha,h.2.1] with ω hω hi
 filter_upwards [hω,UQ d,Q7 1] with n hn hn' hn1
 intro x hx hv
 by_contra! hlt
 have h2 : V L x (Yo*Yo^n) ω <= 2*(Jw d*(n:ℝ)) := by
  rw [<- pow_succ']
  have h3 : 1 <= (n:ℝ) := by exact_mod_cast hn1
  push_cast at hlt
  nlinarith [JU d]
 have h3 := qn h hi.1 hi.2 (pow_pos Yg.1 n)
  (pow_le_one₀ Yg.1.le (by linarith [Yg.2]))
  (Qk (JU d).le (Wd _)) hx hv h2
 exact hn.not_ge (hn'.trans h3)
theorem X9 [Qi P] (hd : d <= 3) (h : Ql P L) (M : ℝ) :
  ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ∀ x : Qc d, ‖x‖ <= M -> x ∉ (H4.occ L ω).support -> V L x (Yo^n) ω < Jw d * (n:ℝ) := by
 filter_upwards [qy hd h M,h.2.1] with ω hω hi
 obtain ⟨N,hN⟩ := eventually_atTop.1 hω
 filter_upwards [Q7 N] with n hn x hx h0
 by_contra! hv
 have hu : ∀ j, n <= j -> Jw d * (j:ℝ) <= V L x (Yo^j) ω := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => exact hv
  | succ j hj ih => exact hN j (hn.trans hj) x hx ih
 obtain ⟨j,he,he',hj⟩ := ((Ut h hi.2 h0).and ((Q7 n).and (Wv 0))).exists
 have ht := hu j he'
 rw [he] at ht
 exact (Wl (JU d) (Nat.cast_pos.mpr hj)).not_ge ht
end Tilt
namespace Tilt
open Cap T T11
variable {a r : ℝ}
lemma jb (hd : d = 2 ∨ d = 3) (h : Ql P L) (ha : 0 < a) :
  ∃ C : ℝ, 0 < C /\ ∀ (x : Qc d) (r : ℝ), 0 < r ->
    ∃ v : Qc d -> ℝ, YW C r x (fun y => (r⁻¹)^4*(a*bt x r y)) v := by
 obtain ⟨N,hN,hN'⟩ := src hd (0 : Qc d) one_pos
 obtain ⟨w,hw⟩ := H4.Ym h _ (Yx (YB 0 one_pos) hN)
 obtain ⟨v,hv⟩ := H4.Ym h _ (Yx (YB 0 one_pos) ha.le)
 set c := min 1 (a/(N+1))
 have hc : 0 < c := by unfold c; positivity
 have hc1 : c <= 1 := min_le_left _ _
 have hca : c*N <= a := by
  have h1 := (Wm (show 0 < N+1 by positivity)).mp (show c <= a/(N+1) from min_le_right _ _)
  linarith
 have hcw : ∀ y, c*w y <= v y := by
  have t := (hw.2.2.1.const_mul c).sub hv.2.2.1
  rw [mul_zero,sub_zero] at t
  suffices ∀ y, c*w y - v y <= 0 from fun y => sub_nonpos.mp (this y)
  refine T8.VB ((Qy.mul hw.1).sub hv.1) (fun ε hε => t.eventually_le_const hε) ?_
  intro y hy
  rw [H2.Yt (Qy.mul hw.1).contDiffAt hv.1.contDiffAt, H3.Yj hw.1.contDiffAt, hw.2.2.2,hv.2.2.2]
  have h1 : v y ^ 2 < (c*w y)^2 := pow_lt_pow_left₀ (sub_pos.mp hy) (hv.2.1 y) (by norm_num)
  have h2 := Qd (Q4 hc.le hc1) (QK (w y))
  have h3 := Qd hca (YE 0 1 y)
  linarith only [h1,h2,h3]
 have hl := T8.Jm hd
 obtain ⟨C,hC,H⟩ := T16.JO hd (show 0 < c*lam d/4 by positivity)
 refine ⟨C,hC,?_⟩
 intro x r hr
 let T := QI ℝ (Qc d)
 have he : (fun y => (r⁻¹)^4*(a*bt x r y)) = fun y => (r⁻¹)^4 * (a*bt 0 1 (r⁻¹ • T (y-x))) := by
  funext y
  simp only [show T (y-x) = y-x from rfl,UM x hr,one_mul]
 have ht : Yf (fun y => (r⁻¹)^4*(a*bt x r y)) := Yx (Yx (YB x hr) ha.le) (by positivity)
 have hs : Sol (fun y => (r⁻¹)^4*(a*bt x r y)) (fun y => (r⁻¹)^2*v (r⁻¹ • T (y-x))) := by
  rw [he]
  exact H6.Yy hv T (Kj.mpr hr) x
 refine ⟨_,H r x _ _ hr ht (fun y hy => by simp [Y4 hr y hy]) hs ?_⟩
 intro y hy
 set z := r⁻¹ • T (y-x)
 have hz : ‖z-0‖ = 2 := by
  rw [sub_zero,WD,Qx (by positivity),T.norm_map,hy]
  field_simp
 have hh := hN' w hw z (by rw [hz]; norm_num)
 rw [hz] at hh
 have he' : c*lam d/4/r^2 = (r⁻¹)^2*(c*(lam d/(2:ℝ)^2)) := by rw [inv_pow]; ring
 rw [he']
 exact Qb ((Qb hh hc.le).trans (hcw _)) (QK _)
def J (L : Ω -> Qc d -> ℝ) (a r : ℝ) (ω : Ω) (x : Qc d) :=
 Qj (Qf (-(a * V L x r ω)) - {q : Ω × Qc d | H4.occ L q.1 (Qe q.2 r) = 0}.indicator (fun _ => (1:ℝ)) (ω,x))
lemma zw (h : Ql P L) (a r : ℝ) : Measurable (Kg (J L a r)) :=
 ((QR.mul (Vj h r)).neg.exp.sub (QR.indicator
   (measurableSet_eq_fun (T12.Jo h.1 r) QR))).ennreal_ofReal
lemma ky [Qi P] (hd : d = 2 ∨ d = 3) (h : Ql P L)
  (ha : 0 < a) {b : ℝ} (hb : 0 < b) :
  ∃ D : ℝ, 0 < D /\ ∀ r : ℝ, 0 < r -> 2*r <= b -> ∀ x : Qc d, b <= ‖x‖ ->
    (∫⁻ ω, J L a r ω x ∂P) <= Qj (D * r^ss d) := by
 obtain ⟨C,hC,H⟩ := jb hd h ha
 set K := 24 * 2^Qa d + C
 have hK : 0 < K := by unfold K; positivity
 refine ⟨K*b^(-Qa d),by positivity,?_⟩
 intro r hr hrb x hx
 obtain ⟨v,p⟩ := H x r hr
 set f := fun y => (r⁻¹)^4*(a*bt x r y)
 have ht : Yf f := p.1
 have hv : Sol f v := p.2.2.1
 set S := {ω | H4.occ L ω (Qe x r) = 0}
 have hm : MeasurableSet S := H4.measurableSet_avoid h Q8
 have h1 : (fun ω => J L a r ω x) = fun ω => Qj (Qf (-YF L f ω) - S.indicator (fun _ => (1:ℝ)) ω) := by
  funext ω
  have e : a*V L x r ω = YF L f ω := by
      unfold V YF f
      simp only [QG,QC]
      ring
  unfold J
  rw [e]
  rfl
 have hp : ∀ᵐ ω ∂P, 0 <= Qf (-YF L f ω) - S.indicator (fun _ => (1:ℝ)) ω := by
  filter_upwards [XC h (Q8 (x := x) (ε := r))] with ω hz
  by_cases ho : ω ∈ S
  · have eh : YF L f ω = 0 := hz ho f p.2.1
    simp [ho,eh]
  · rw [QO ho,sub_zero]
    exact (QF _).le
 have i1 : Qv (fun ω => Qf (-YF L f ω)) P := Yn h ht hv
 have i2 := (Q2 (μ := P) (1:ℝ)).indicator hm
 have hreal : Qv (fun ω => Qf (-YF L f ω) - S.indicator (fun _ => (1:ℝ)) ω) P := i1.sub i2
 rw [h1,<- ofReal_integral_eq_lintegral_ofReal hreal hp,WI i1 i2]
 have ex : (∫ ω, Qf (-YF L f ω) ∂P) = Qf (-v 0) := H4.laplace_exp h ht hv
 have es : (∫ ω, S.indicator (fun _ => (1:ℝ)) ω ∂P) = Qf (-(cap (Qe x r) 0)) := by
  rw [integral_indicator_const _ hm,smul_eq_mul,mul_one]
  exact Jx hd h (by linarith : r < ‖x‖)
 rw [ex,es]
 refine QU ?_
 have hx0 : 2*r <= ‖0-x‖ := by rw [T10.n0]; linarith
 have h2 := H5.Je hd x 0 hr hx0
 have h3 := (T8.Yv p hx0).1
 have h4 := H5.YH (H5.YT hd) ht p.2.1 hv (by rw [T10.n0]; linarith : r < ‖0-x‖)
 refine (T10.J7 (hv.2.1 _) h4).trans ?_
 have hx' : 0 < Qa d := by have e := T8.Y7 hd; unfold ss at e; linarith
 have h5 := Qb
  (QH hb hx (WS.mpr hx'.le))
  (show 0 <= K*r^ss d by positivity)
 rw [T10.n0] at h2 h3
 unfold K ss lam at *
 linarith only [h2,h3,h5]
end Tilt
namespace Tilt
open Cap T T11
variable {a b M K : ℝ}
def rad (n : ℕ) := Yo^n/4
lemma Xd (n : ℕ) : 0 < rad n := div_pos (pow_pos Yg.1 _) (by norm_num)
lemma ze : Qq rad atTop (𝓝 0) := by
 change Qq (fun n : ℕ => Yo^n/4) atTop (𝓝 0)
 simpa only [zero_div] using Uf.div_const 4
end Tilt
namespace Tilt
open T
variable {a b M K : ℝ}
lemma VD [Qi P] (hd : d <= 3) (h : Ql P L) (M : ℝ) :
  ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ∀ x : Qc d, ‖x‖ <= M ->
      KR x (H4.occ L ω).supportᶜ <= Qj (rad n/2) ->
      V L x (rad n) ω <= 256 * Jw d * (n:ℝ) := by
 filter_upwards [X9 hd h (M+1), h.2.1] with ω hω hi
 filter_upwards [hω,ze.eventually_lt_const one_pos] with n hn hr x hx hdist
 have hp := Xd n
 have ht : Qj (rad n/2) < Qj (rad n) := (WQ hp).mpr (by linarith)
 obtain ⟨z,hz,hxz⟩ := Zw.mp (hdist.trans_lt ht)
 rw [edist_dist, WQ hp,dist_eq_norm] at hxz
 have hz' : ‖z‖ <= M+1 := by
  have h1 := norm_sub_le_norm_sub_add_norm_sub z x 0
  rw [sub_zero,sub_zero,norm_sub_rev z] at h1
  linarith
 have h2 := zz hi.1 hi.2 hp hxz.le
 rw [show 4*rad n = Yo^n by unfold rad; ring] at h2
 rw [QG]
 exact h2.trans (Qb (hn z hz' hz).le (by norm_num))
end Tilt
namespace N
open Cap T
def sg : ℝ := 1 / 20
structure One {d : ℕ} (C r H : ℝ) (x : Qc d) (f v D : Qc d -> ℝ) : Prop where
 near : YW C r x f v
 cd : ContDiff ℝ 2 D
 lim : Qq D (Qn (Qc d)) (𝓝 0)
 nn : ∀ y, 0 <= D y
 Hn : 0 <= H
 HC : H <= C
 up : ∀ y, 2 * r <= ‖y - x‖ -> D y <= C * r ^ ss d * ‖y - x‖ ^ (-Qa d)
 ex : ∀ y, 2 * r <= ‖y - x‖ ->
  |D y - H * r ^ ss d * ‖y - x‖ ^ (-Qa d)|
     <= C * r ^ (ss d + sg) * ‖y - x‖ ^ (-Qa d - sg)
structure zv {d : ℕ} (r : ℝ) (x1 x2 : Qc d) (v1 D1 v2 D2 V a b m : Qc d -> ℝ) (E : ℝ) : Prop where
 ca : ContDiff ℝ 2 a
 cb : ContDiff ℝ 2 b
 cm : ContDiff ℝ 2 m
 la : Qq a (Qn (Qc d)) (𝓝 0)
 lb : Qq b (Qn (Qc d)) (𝓝 0)
 lm : Qq m (Qn (Qc d)) (𝓝 0)
 na : ∀ y, 0 <= a y
 nb : ∀ y, 0 <= b y
 nm : ∀ y, 0 <= m y
 am : ∀ y, a y + m y <= D1 y
 bm : ∀ y, b y + m y <= D2 y
 Vb : ∀ y, v1 y + b y <= V y
 Va : ∀ y, v2 y + a y <= V y
 ea : ∀ y, 2 * r <= ‖y - x1‖ -> 2 * r <= ‖y - x2‖ -> 2 * V y * a y - a y ^ 2 <= Qp a y /\ Qp a y <= 2 * V y * a y
 eb : ∀ y, 2 * r <= ‖y - x1‖ -> 2 * r <= ‖y - x2‖ -> 2 * V y * b y - b y ^ 2 <= Qp b y /\ Qp b y <= 2 * V y * b y
 em : ∀ y, 2 * r <= ‖y - x1‖ -> 2 * r <= ‖y - x2‖ ->
  2 * V y * m y - 2 * a y * b y - 2 * m y * (a y + b y) - m y ^ 2 <= Qp m y /\
    Qp m y <= 2 * V y * m y - 2 * a y * b y
 e1 : ∀ y, 2 * r <= ‖y - x1‖ -> 2 * r <= ‖y - x2‖ -> 2 * (v1 y - D1 y) * (D1 y - a y) - 2 * a y * v2 y <= Qp (fun z => D1 z - a z) y
 e2 : ∀ y, 2 * r <= ‖y - x1‖ -> 2 * r <= ‖y - x2‖ -> 2 * (v2 y - D2 y) * (D2 y - b y) - 2 * b y * v1 y <= Qp (fun z => D2 z - b z) y
 E1 : Qf (-V 0) * (m 0 + a 0 * b 0) <= E
 E2 : E <= Qf (-V 0) * (Qf (a 0 + b 0 + m 0) - Qf (a 0) - Qf (b 0) + 1)
section marks
variable {I : Type} [Fintype I] [DecidableEq I]
def mob (g : Finset I -> ℝ) (A : Finset I) : ℝ := ∑ S ∈ A.powerset, (-1 : ℝ) ^ (A \ S).card * g S
def nu (u : Finset I -> ℝ) (A : Finset I) : ℝ := mob (fun S => u Qg - u Sᶜ) A
def Xw (Q : Finset (Finset I)) : Prop := ∅ ∈ Q /\ ∀ A ∈ Q, ∀ B ⊆ A, B ∈ Q
def Phi {Ω : Type*} (L : Ω -> Qc d -> ℝ) (f : I -> Qc d -> ℝ) (Q : Finset (Finset I)) (ω : Ω) : ℝ :=
 ∑ A ∈ Q.erase ∅, (∏ i ∈ A, (1 - Qf (-(∫ y, f i y * L ω y)))) *
   ∏ i ∈ Aᶜ, Qf (-(∫ y, f i y * L ω y))
def YK (f : I -> Qc d -> ℝ) (u : Finset I -> Qc d -> ℝ) : Prop := ∀ T : Finset I, Sol (fun y => ∑ i ∈ T, f i y) (u T)
def NQ (u : Finset I -> Qc d -> ℝ) (Q : Finset (Finset I)) (y : Qc d) : ℝ := ∑ A ∈ Q, nu (fun T => u T y) A
def Fam (C r H : ℝ) (x : Qc d) (f : I -> Qc d -> ℝ) (Q : Finset (Finset I)) : Prop :=
 (∀ i, Yf (f i)) /\ (∀ i y, y ∉ Qe x r -> f i y = 0) /\ Xw Q /\
    ∃ u : Finset I -> Qc d -> ℝ, YK f u /\
      One C r H x (fun y => ∑ i, f i y) (u Qg) (NQ u Q)
end marks
def Rep {Ω : Type*} [MeasurableSpace Ω] (P : QE Ω) (L : Ω -> Qc d -> ℝ)
    (C r H : ℝ) (x : Qc d) (F : Ω -> ℝ) : Prop :=
 Qv F P /\ (∀ ω, 0 <= F ω /\ F ω <= 1) /\
    ∃ (k : ℕ -> ℕ) (f : ∀ n, Fin (k n) -> Qc d -> ℝ) (Q : ∀ n, Finset (Finset (Fin (k n))))
      (J : ℕ -> ℝ),
      (∀ n, Fam C r (J n) x (f n) (Q n)) /\ Qq J atTop (𝓝 H) /\
      Qq (fun n => ∫ ω, |Phi L (f n) (Q n) ω - F ω| ∂P) atTop (𝓝 0)
section alg
variable {I : Type} [Fintype I] [DecidableEq I]
lemma VC (g : Finset I -> ℝ) {a : I} {B : Finset I} (h : a ∉ B) : mob g (insert a B) = mob (fun S => g (insert a S)) B - mob g B := by
 unfold mob
 rw [Zo h, add_comm, sub_eq_add_neg, <- ZA]
 congr 1
 · refine Qz rfl fun S _ => ?_
   have e : insert a B \ insert a S = B \ S := by
      ext x
      simp only [Zi, Z4]
      have h1 : x ∈ B -> x ≠ a := fun h1 h2 => h (h2 ▸ h1)
      tauto
   rw [e]
 · refine Qz rfl fun S hS => ?_
   have h1 : a ∉ S := fun h2 => h (QZ.1 hS h2)
   rw [Finset.insert_sdiff_of_notMem _ h1, Finset.card_insert_of_notMem (by simp [h]), pow_succ]
   ring
lemma JS (S : Finset I) : ∀ g : Finset I -> ℝ, ∑ A ∈ S.powerset, mob g A = g S := by
 induction S using Ky with
 | empty => intro g; simp [mob]
 | insert a S h ih =>
   intro g
   have e : ∀ A ∈ S.powerset, mob g (insert a A) = mob (fun S => g (insert a S)) A - mob g A := fun A hA => VC g fun h1 => h (QZ.1 hA h1)
   rw [Zo h, Qz rfl e, WJ, ih, ih]
   ring
lemma XN {g F : Finset I -> ℝ} (h : ∀ S, ∑ A ∈ S.powerset, F A = g S) (A : Finset I) : mob g A = F A := by
 induction A using Finset.strongInduction with
 | H A ih =>
   have h1 := (JS A g).trans (h A).symm
   have e1 := W4 A.powerset (mob g) (Zt A)
   have e2 := W4 A.powerset F (Zt A)
   have h2 : ∑ B ∈ A.powerset.erase A, mob g B = ∑ B ∈ A.powerset.erase A, F B :=
      Qz rfl fun B hB => by
       obtain ⟨h3, h4⟩ := Q9.1 hB
       exact ih B (Finset.ssubset_iff_subset_ne.2 ⟨QZ.1 h4, h3⟩)
   linarith
lemma XM {X : Type} [Fintype X] (σ : X -> Finset I) (w : X -> ℝ) {g : Finset I -> ℝ}
  (h : ∀ S, ∑ x with σ x ⊆ S, w x = g S) (Q : Finset (Finset I)) :
  ∑ A ∈ Q, mob g A = ∑ x with σ x ∈ Q, w x := by
 have h1 : ∀ A, mob g A = ∑ x with σ x = A, w x := XN fun S => by
  rw [Za]
  simpa only [QZ] using h S
 simp only [h1]
 exact Za _ _ _ _
lemma zQ (z : Finset I -> ℝ) (Q : Finset (Finset I)) :
  ∑ A ∈ Q, mob (fun S => z S * z S) A
    = ∑ p : Finset I × Finset I with p.1 ∪ p.2 ∈ Q, mob z p.1 * mob z p.2 := by
 refine XM (fun p : Finset I × Finset I => p.1 ∪ p.2) _ (fun S => ?_) Q
 have e : (Qg.filter fun p : Finset I × Finset I => p.1 ∪ p.2 ⊆ S) = S.powerset ×ˢ S.powerset := by
  ext p
  simp [Finset.union_subset_iff]
 rw [e, ZV, <- KC, JS]
lemma kV (z : Finset I -> ℝ) (Q : Finset (Finset I)) :
  ∑ A ∈ Q, mob (fun S => Qf (z S)) A
    = ∑ F : Finset (Finset I) with F.sup id ∈ Q, ∏ B ∈ F, (Qf (mob z B) - 1) := by
 refine XM (fun F : Finset (Finset I) => F.sup id) _ (fun S => ?_) Q
 have e : (Qg.filter fun F : Finset (Finset I) => F.sup id ⊆ S) = S.powerset.powerset := by
  ext F
  simp only [Wq, QD, true_and, QZ]
  rw [Finset.sup_le_iff (α := Finset I)]
  exact ⟨fun h B hB => QZ.2 (h B hB), fun h B hB => QZ.1 (h hB)⟩
 have e2 : ∏ B ∈ S.powerset, (1 + (Qf (mob z B) - 1)) = Qf (z S) := by
  rw [<- JS S z, ZE]
  exact Z3 rfl fun B _ => by ring
 rw [e, <- ZO, e2]
structure Tri (a b m : Finset (Finset I)) : Prop where
 sub : ∀ M ∈ m, ∀ B ⊆ M, B ≠ ∅ -> B ∈ a ∨ B ∈ b ∨ B ∈ m
 ha : ∃ p : Finset I, (∀ B ∈ a, B ⊆ p) /\ ∀ M ∈ m, ¬ M ⊆ p
 hb : ∃ p : Finset I, (∀ B ∈ b, B ⊆ p) /\ ∀ M ∈ m, ¬ M ⊆ p
 dab : Disjoint a b
 un : ∀ A ∈ a, ∀ B ∈ b, A ∪ B ∈ m
lemma Tri.ne {a b m : Finset (Finset I)} (t : Tri a b m) : ∅ ∉ m := by
 obtain ⟨p, _, h⟩ := t.ha
 exact fun h1 => h _ h1 (Finset.empty_subset _)
lemma UE {Q : Finset (Finset I)} (h : ∀ M ∈ Q, ∀ B ⊆ M, B ≠ ∅ -> B ∈ Q) (h0 : ∅ ∉ Q) : Tri ∅ ∅ Q :=
 ⟨fun M hM B hB hn => Or.inr (Or.inr (h M hM B hB hn)),
   ⟨∅, by simp, fun M hM h1 => h0 (WL.1 h1 ▸ hM)⟩,
   ⟨∅, by simp, fun M hM h1 => h0 (WL.1 h1 ▸ hM)⟩,
   Finset.disjoint_empty_left _, by simp⟩
lemma J4 {X : Type} [DecidableEq X] {F : X -> ℝ} (h : ∀ x, 0 <= F x) (s t : Finset X) : ∑ x ∈ s ∪ t, F x <= ∑ x ∈ s, F x + ∑ x ∈ t, F x := by
 rw [<- Zz]
 exact Wu (WC fun x _ => h x)
lemma Tri.pair {a b m : Finset (Finset I)} (t : Tri a b m) {B C : Finset I} (hB : B ≠ ∅)
  (hC : C ≠ ∅) (h : B ∪ C ∈ m) :
  (B, C) ∈ ((a ×ˢ b) ∪ (b ×ˢ a)) ∪ ((m ×ˢ (a ∪ b)) ∪ (((a ∪ b) ×ˢ m) ∪ (m ×ˢ m))) := by
 have q1 := t.sub _ h _ Finset.subset_union_left hB
 have q2 := t.sub _ h _ Finset.subset_union_right hC
 obtain ⟨x, x1, x2⟩ := t.ha
 obtain ⟨y, y1, y2⟩ := t.hb
 simp only [Wp, Wj]
 rcases q1 with q1 | q1 | q1 <;> rcases q2 with q2 | q2 | q2
 · exact absurd (ZM (x1 _ q1) (x1 _ q2)) (x2 _ h)
 · exact Or.inl (Or.inl ⟨q1, q2⟩)
 · exact Or.inr (Or.inr (Or.inl ⟨Or.inl q1, q2⟩))
 · exact Or.inl (Or.inr ⟨q1, q2⟩)
 · exact absurd (ZM (y1 _ q1) (y1 _ q2)) (y2 _ h)
 · exact Or.inr (Or.inr (Or.inl ⟨Or.inr q1, q2⟩))
 · exact Or.inr (Or.inl ⟨q1, Or.inl q2⟩)
 · exact Or.inr (Or.inl ⟨q1, Or.inr q2⟩)
 · exact Or.inr (Or.inr (Or.inr ⟨q1, q2⟩))
lemma jG {n : Finset I -> ℝ} (h0 : ∀ A, 0 <= n A) (he : n ∅ = 0) {a b m : Finset (Finset I)}
  (t : Tri a b m) :
  2 * (∑ A ∈ a, n A) * (∑ A ∈ b, n A)
    <= ∑ p : Finset I × Finset I with p.1 ∪ p.2 ∈ m, n p.1 * n p.2 /\
  ∑ p : Finset I × Finset I with p.1 ∪ p.2 ∈ m, n p.1 * n p.2
    <= 2 * (∑ A ∈ a, n A) * (∑ A ∈ b, n A)
      + 2 * (∑ A ∈ m, n A) * (∑ A ∈ a, n A + ∑ A ∈ b, n A) + (∑ A ∈ m, n A) ^ 2 := by
 have hF : ∀ p : Finset I × Finset I, 0 <= n p.1 * n p.2 := fun p => Qk (h0 _) (h0 _)
 have hp : ∀ x y : Finset (Finset I), ∑ p ∈ x ×ˢ y, n p.1 * n p.2 = (∑ A ∈ x, n A) * ∑ A ∈ y, n A := fun x y => by rw [ZV, <- KC]
 constructor
 · have h1 : Disjoint (a ×ˢ b) (b ×ˢ a) := Finset.disjoint_product.2 (Or.inl t.dab)
   have h2 : ∑ p ∈ (a ×ˢ b) ∪ (b ×ˢ a), n p.1 * n p.2 <= ∑ p : Finset I × Finset I with p.1 ∪ p.2 ∈ m, n p.1 * n p.2 := by
      refine QW (fun p h3 => ?_) fun p _ _ => hF p
      simp only [Wq, QD, true_and]
      rcases Wp.1 h3 with h4 | h4
      · exact t.un _ (Wj.1 h4).1 _ (Wj.1 h4).2
      · rw [ZZ]
        exact t.un _ (Wj.1 h4).2 _ (Wj.1 h4).1
   rw [W7 h1, hp, hp] at h2
   linarith
 · rw [<- Zr]
   have h2 : ∑ p ∈ (Qg.filter fun p : Finset I × Finset I => p.1 ∪ p.2 ∈ m).filter (fun p => n p.1 * n p.2 ≠ 0), n p.1 * n p.2
       <= ∑ p ∈ ((a ×ˢ b) ∪ (b ×ˢ a)) ∪ ((m ×ˢ (a ∪ b)) ∪ (((a ∪ b) ×ˢ m) ∪ (m ×ˢ m))),
         n p.1 * n p.2 := by
      refine QW (fun p h3 => ?_) fun p _ _ => hF p
      obtain ⟨h4, h5⟩ := Wq.1 h3
      have h4 := (Wq.1 h4).2
      have n1 : p.1 ≠ ∅ := fun h => h5 (by rw [h, he, zero_mul])
      have n2 : p.2 ≠ ∅ := fun h => h5 (by rw [h, he, mul_zero])
      exact t.pair n1 n2 h4
   have g1 := J4 hF ((a ×ˢ b) ∪ (b ×ˢ a)) ((m ×ˢ (a ∪ b)) ∪ (((a ∪ b) ×ˢ m) ∪ (m ×ˢ m)))
   have g2 := J4 hF (a ×ˢ b) (b ×ˢ a)
   have g3 := J4 hF (m ×ˢ (a ∪ b)) (((a ∪ b) ×ˢ m) ∪ (m ×ˢ m))
   have g4 := J4 hF ((a ∪ b) ×ˢ m) (m ×ˢ m)
   simp only [hp] at g1 g2 g3 g4
   have g5 := Qb (J4 h0 a b) (WC fun A (_ : A ∈ m) => h0 A)
   refine h2.trans (g1.trans ?_)
   linarith
end alg
section alg
variable {I : Type} [Fintype I] [DecidableEq I]
lemma XJ (n : Finset I -> ℝ) (t : Finset (Finset I)) : ∑ F ∈ t.powerset, ∏ B ∈ F, (Qf (n B) - 1) = Qf (∑ B ∈ t, n B) := by
 rw [<- ZO, ZE]
 exact Z3 rfl fun B _ => by ring
lemma jU {n : Finset I -> ℝ} (h0 : ∀ A, 0 <= n A) (he : n ∅ = 0) {a b m : Finset (Finset I)}
  (t : Tri a b m) :
  (∑ A ∈ m, n A) + (∑ A ∈ a, n A) * (∑ A ∈ b, n A) <= ∑ F : Finset (Finset I) with F.sup id ∈ m, ∏ B ∈ F, (Qf (n B) - 1) /\
  ∑ F : Finset (Finset I) with F.sup id ∈ m, ∏ B ∈ F, (Qf (n B) - 1)
    <= Qf (∑ A ∈ a, n A + ∑ A ∈ b, n A + ∑ A ∈ m, n A)
      - Qf (∑ A ∈ a, n A) - Qf (∑ A ∈ b, n A) + 1 := by
 have h1 : ∀ B, n B <= Qf (n B) - 1 := fun B => by
  have := W8 (n B)
  linarith
 have hw : ∀ F : Finset (Finset I), 0 <= ∏ B ∈ F, (Qf (n B) - 1) := fun F => WZ fun B _ => (h0 B).trans (h1 B)
 have hd := Finset.disjoint_iff_ne.1 t.dab
 constructor
 · have d1 : Disjoint (m.image fun M => ({M} : Finset (Finset I))) ((a ×ˢ b).image fun p => ({p.1, p.2} : Finset (Finset I))) := by
      refine W3.2 fun F f1 f2 => ?_
      obtain ⟨M, _, rfl⟩ := KL.1 f1
      obtain ⟨p, hp, hp2⟩ := KL.1 f2
      have hp := Wj.1 hp
      have e1 : p.1 ∈ ({M} : Finset (Finset I)) := by rw [<- hp2]; simp
      have e2 : p.2 ∈ ({M} : Finset (Finset I)) := by rw [<- hp2]; simp
      exact hd _ hp.1 _ hp.2 ((Kv.1 e1).trans (Kv.1 e2).symm)
   have h2 : ∑ F ∈ (m.image fun M => ({M} : Finset (Finset I))) ∪
         ((a ×ˢ b).image fun p => ({p.1, p.2} : Finset (Finset I))),
         ∏ B ∈ F, (Qf (n B) - 1)
       <= ∑ F : Finset (Finset I) with F.sup id ∈ m, ∏ B ∈ F, (Qf (n B) - 1) := by
      refine QW (fun F h3 => ?_) fun F _ _ => hw F
      simp only [Wq, QD, true_and]
      rcases Wp.1 h3 with h4 | h4
      · obtain ⟨M, hM, rfl⟩ := KL.1 h4
        simpa using hM
      · obtain ⟨p, hp, rfl⟩ := KL.1 h4
        have hp := Wj.1 hp
        have := t.un _ hp.1 _ hp.2
        simpa [Finset.sup_insert, Finset.sup_singleton] using this
   have i1 : Set.InjOn (fun M : Finset I => ({M} : Finset (Finset I))) m := fun A _ B _ h => Finset.singleton_injective h
   have i2 : Set.InjOn (fun p : Finset I × Finset I => ({p.1, p.2} : Finset (Finset I))) (a ×ˢ b : Finset (Finset I × Finset I)) := by
      rintro ⟨A, B⟩ hA ⟨A', B'⟩ hA' h
      have hA := Wj.1 (Finset.mem_coe.1 hA)
      have hA' := Wj.1 (Finset.mem_coe.1 hA')
      dsimp only at h hA hA'
      have e1 : A ∈ ({A', B'} : Finset (Finset I)) := by rw [<- h]; simp
      have e2 : B ∈ ({A', B'} : Finset (Finset I)) := by rw [<- h]; simp
      simp only [Z4, Kv] at e1 e2
      have e1 := e1.resolve_right (hd _ hA.1 _ hA'.2)
      have e2 := e2.resolve_left fun h => hd _ hA'.1 _ hA.2 h.symm
      rw [e1, e2]
   rw [W7 d1, Z7 i1, Z7 i2] at h2
   refine le_trans (WU (Ko fun M _ => ?_) ?_) h2
   · rw [KW]
     exact h1 M
   · rw [KC, <- ZN]
     refine Ko fun p hp => ?_
     have hp := Wj.1 hp
     rw [Finset.prod_pair (hd _ hp.1 _ hp.2)]
     exact QQ (h1 _) (h1 _) (h0 _) ((h0 _).trans (h1 _))
 · rw [<- Zr]
   set X := (Qg.filter fun F : Finset (Finset I) => F.sup id ∈ m).filter (fun F => ∏ B ∈ F, (Qf (n B) - 1) ≠ 0)
   obtain ⟨x, x1, x2⟩ := t.ha
   obtain ⟨y, y1, y2⟩ := t.hb
   have hX : ∀ F ∈ X, F.sup id ∈ m := fun F hF => (Wq.1 (Wq.1 hF).1).2
   have d1 : Disjoint X (a.powerset ∪ b.powerset) := by
      refine W3.2 fun F f1 f2 => ?_
      rcases Wp.1 f2 with h4 | h4
      · exact x2 _ (hX F f1) (Finset.sup_le fun B hB => x1 _ (QZ.1 h4 hB))
      · exact y2 _ (hX F f1) (Finset.sup_le fun B hB => y1 _ (QZ.1 h4 hB))
   have h2 : ∑ F ∈ X ∪ (a.powerset ∪ b.powerset), ∏ B ∈ F, (Qf (n B) - 1) <= ∑ F ∈ (a ∪ b ∪ m).powerset, ∏ B ∈ F, (Qf (n B) - 1) := by
      refine QW (fun F h3 => ?_) fun F _ _ => hw F
      refine QZ.2 fun B hB => ?_
      rcases Wp.1 h3 with h4 | h4
      · have hB0 : B ≠ ∅ := fun h => (Wq.1 h4).2 (ZP hB (by rw [h, he]; simp))
        have := t.sub _ (hX F h4) B (Finset.le_sup (f := id) hB) hB0
        simp only [Wp]
        tauto
      · simp only [Wp, QZ] at h4 ⊢
        rcases h4 with h4 | h4
        · exact Or.inl (Or.inl (h4 hB))
        · exact Or.inl (Or.inr (h4 hB))
   have h3 := Zz (s₁ := a.powerset) (s₂ := b.powerset) (f := fun F => ∏ B ∈ F, (Qf (n B) - 1))
   have h5 : a.powerset ∩ b.powerset = {∅} := by
      ext F
      simp only [Finset.mem_inter, QZ, Kv]
      constructor
      · rintro ⟨f1, f2⟩
        have f3 := Finset.subset_inter f1 f2
        rw [Finset.disjoint_iff_inter_eq_empty.1 t.dab] at f3
        exact WL.1 f3
      · rintro rfl
        simp
   rw [h5, Kh, Z0, XJ, XJ] at h3
   rw [W7 d1, XJ] at h2
   have h4 : Qf (∑ B ∈ a ∪ b ∪ m, n B) <= Qf (∑ A ∈ a, n A + ∑ A ∈ b, n A + ∑ A ∈ m, n A) := Q6.2 ((J4 h0 _ _).trans (add_le_add_left (J4 h0 _ _) _))
   linarith
end alg
section lap
lemma qQ {F G : Qc d -> ℝ} (hF : Differentiable ℝ F) (hG : Differentiable ℝ G) (A B : ℝ)
  (i : Fin d) : Qr i (fun y => A * F y + B * G y) = fun y => A * Qr i F y + B * Qr i G y := by
 funext x
 have h : HasFDerivAt (fun y => A * F y + B * G y) (A • fderiv ℝ F x + B • fderiv ℝ G x) x := ((hF x).hasFDerivAt.const_mul A).add ((hG x).hasFDerivAt.const_mul B)
 unfold Qr
 rw [h.fderiv]
 rfl
lemma VR {F : Qc d -> ℝ} (hF : ContDiff ℝ 2 F) (i : Fin d) : Differentiable ℝ (Qr i F) := fun _ => (H2.Yz hF.contDiffAt).differentiableAt (by norm_num)
lemma VW {F G : Qc d -> ℝ} (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G) (A B : ℝ)
  (x : Qc d) :
  Qp (fun y => A * F y + B * G y) x = A * Qp F x + B * Qp G x := by
 unfold Qp
 rw [QM, QM, <- Wy]
 refine Qz rfl fun i _ => ?_
 rw [qQ (hF.differentiable (by norm_num)) (hG.differentiable (by norm_num)), qQ (VR hF i) (VR hG i)]
lemma VY {ι : Type} (s : Finset ι) (c : ι -> ℝ) {G : ι -> Qc d -> ℝ}
  (hG : ∀ i, ContDiff ℝ 2 (G i)) (x : Qc d) :
  Qp (fun y => ∑ i ∈ s, c i * G i y) x = ∑ i ∈ s, c i * Qp (G i) x := by
 classical
 induction s using Ky with
 | empty =>
   have h := VW (d := d) (F := fun _ => 0) (G := fun _ => 0) Qy Qy 0 0 x
   simpa using h
 | insert a s h ih =>
   have e : (fun y => ∑ i ∈ insert a s, c i * G i y) = fun y => c a * G a y + 1 * ∑ i ∈ s, c i * G i y := by
      funext y
      rw [KG h, one_mul]
   rw [e, VW (hG a) (ContDiff.sum fun i _ => Qy.mul (hG i)), ih, KG h, one_mul]
variable {I : Type} [Fintype I] [DecidableEq I]
lemma kS {G : Finset I -> Qc d -> ℝ} (hG : ∀ S, ContDiff ℝ 2 (G S))
  (Q : Finset (Finset I)) (x : Qc d) :
  Qp (fun y => ∑ A ∈ Q, mob (fun S => G S y) A) x = ∑ A ∈ Q, mob (fun S => Qp (G S) x) A := by
 simp only [mob]
 have h1 : ∀ A : Finset I, ContDiff ℝ 2 (fun y => ∑ S ∈ A.powerset, (-1 : ℝ) ^ (A \ S).card * G S y) := fun A => ContDiff.sum fun i _ => Qy.mul (hG i)
 have h2 := VY Q (fun _ => (1:ℝ)) h1 x
 simp only [one_mul] at h2
 rw [h2]
 exact Qz rfl fun A _ => VY _ _ hG x
lemma kW (c : ℝ) (F G : Finset I -> ℝ) (A : Finset I) : mob (fun S => c * F S - G S) A = c * mob F A - mob G A := by
 unfold mob
 rw [QM, <- WJ]
 exact Qz rfl fun S _ => by ring
lemma Ud (c : ℝ) {A : Finset I} (h : A ≠ ∅) : mob (fun _ => c) A = 0 := by rw [XN (F := fun A : Finset I => if A = ∅ then c else 0) (fun S => by simp) A, if_neg h]
lemma Xc (v : Finset I -> ℝ) : nu v ∅ = 0 := by simp [nu, mob]
variable {f : I -> Qc d -> ℝ} {u : Finset I -> Qc d -> ℝ}
lemma zU (hu : YK f u) {y : Qc d} (hy : ∀ i, f i y = 0) (Q : Finset (Finset I)) :
  Qp (NQ u Q) y = 2 * u Qg y * NQ u Q y
      - ∑ p : Finset I × Finset I with p.1 ∪ p.2 ∈ Q,
        nu (fun T => u T y) p.1 * nu (fun T => u T y) p.2 := by
 have h1 : Qp (NQ u Q) y = ∑ A ∈ Q, mob (fun S => Qp (fun z => u Qg z - u Sᶜ z) y) A := kS (G := fun S y => u Qg y - u Sᶜ y) (fun S => (hu _).1.sub (hu _).1) Q y
 have h2 : ∀ T, Qp (u T) y = u T y ^ 2 := fun T => by
  rw [(hu T).2.2.2 y]
  simp [hy]
 have h3 : ∀ S : Finset I, Qp (fun z => u Qg z - u Sᶜ z) y
      = 2 * u Qg y * (u Qg y - u Sᶜ y)
        - (u Qg y - u Sᶜ y) * (u Qg y - u Sᶜ y) := fun S => by
  rw [H2.Yt (hu _).1.contDiffAt (hu _).1.contDiffAt, h2, h2]
  ring
 simp only [h3, kW] at h1
 rw [h1, WJ, <- QM, zQ]
 rfl
theorem YQ (hu : YK f u) (Q : Finset (Finset I)) : ContDiff ℝ 2 (NQ u Q) /\ Qq (NQ u Q) (Qn (Qc d)) (𝓝 0) := by
 constructor
 · refine ContDiff.sum fun A _ => ContDiff.sum fun S _ => Qy.mul ?_
   exact (hu _).1.sub (hu _).1
 · have h : Qq (fun y => ∑ A ∈ Q, ∑ S ∈ A.powerset,
        (-1 : ℝ) ^ (A \ S).card * (u Qg y - u Sᶜ y)) (Qn (Qc d))
        (𝓝 (∑ A ∈ Q, ∑ S ∈ A.powerset, (-1 : ℝ) ^ (A \ S).card * (0 - 0))) :=
    tendsto_finsetSum _ fun A _ => tendsto_finsetSum _ fun S _ => ((hu _).2.2.1.sub (hu _).2.2.1).const_mul _
   simp only [sub_zero, mul_zero, Finset.sum_const_zero] at h
   exact h
theorem Ju (hu : YK f u) (y : Qc d) : ∑ A, nu (fun T => u T y) A = u Qg y := by
 have h0 : u ∅ = fun _ => 0 := H4.JD (hu ∅) (by simpa using H4.XZ)
 have h := JS (Qg : Finset I) (fun S => u Qg y - u Sᶜ y)
 rw [ZH, Z5, h0, sub_zero] at h
 exact h
end lap
section law
variable {I : Type} [Fintype I] [DecidableEq I] {f : I -> Qc d -> ℝ} {u : Finset I -> Qc d -> ℝ}
def tm (L : Ω -> Qc d -> ℝ) (f : I -> Qc d -> ℝ) (A : Finset I) (ω : Ω) : ℝ := (∏ i ∈ A, (1 - Qf (-(∫ y, f i y * L ω y)))) * ∏ i ∈ Aᶜ, Qf (-(∫ y, f i y * L ω y))
lemma je (e : I -> ℝ) (A : Finset I) : (∏ i ∈ A, (1 - e i)) * ∏ i ∈ Aᶜ, e i = mob (fun S => ∏ i ∈ Sᶜ, e i) A := by
 refine (XN (F := fun A => (∏ i ∈ A, (1 - e i)) * ∏ i ∈ Aᶜ, e i) (fun S => ?_) A).symm
 have h1 : ∀ B ∈ S.powerset, (∏ i ∈ B, (1 - e i)) * ∏ i ∈ Bᶜ, e i = ((∏ i ∈ B, (1 - e i)) * ∏ i ∈ S \ B, e i) * ∏ i ∈ Sᶜ, e i := fun B hB => by
  have h2 : Bᶜ = (S \ B) ∪ Sᶜ := by
      ext x
      have hx : x ∈ B -> x ∈ S := fun h => QZ.1 hB h
      simp only [Zj, Wp, Zi]
      tauto
  rw [h2, Finset.prod_union (W3.2 fun x h1 h2 => Zj.1 h2 (Zi.1 h1).1), QG]
 rw [Qz rfl h1, <- Zp, <- Finset.prod_add]
 simp
lemma JV (hf : ∀ i, Yf (f i)) (T : Finset I) : Yf (fun y => ∑ i ∈ T, f i y) := by
 induction T using Ky with
 | empty => simpa using H4.Ui (d := d)
 | insert a s h ih =>
   simp only [KG h]
   exact ⟨(hf a).1.add ih.1, (hf a).2.1.add ih.2.1, fun x => WP ((hf a).2.2 x) (ih.2.2 x)⟩
lemma ki (h : Ql P L) (hf : ∀ i, Yf (f i)) (T : Finset I) :
  (fun ω => Qf (-(∫ y, (∑ i ∈ T, f i y) * L ω y))) =ᵐ[P] fun ω => ∏ i ∈ T, Qf (-(∫ y, f i y * L ω y)) := by
 filter_upwards [h.2.1] with ω hω
 simp only [Zp]
 rw [<- ZE, ZA, <- integral_finsetSum T (fun i _ => T11.YM (hf i) hω.1)]
lemma UD (h : Ql P L) (hf : ∀ i, Yf (f i)) (hu : YK f u) (A : Finset I) : Qv (tm L f A) P /\ ∫ ω, tm L f A ω ∂P = mob (fun S => Qf (-u Sᶜ 0)) A := by
 have e : tm L f A = fun ω => ∑ S ∈ A.powerset, (-1 : ℝ) ^ (A \ S).card * ∏ i ∈ Sᶜ, Qf (-(∫ y, f i y * L ω y)) := funext fun ω => je _ A
 have h1 : ∀ T : Finset I, Qv (fun ω => ∏ i ∈ T, Qf (-(∫ y, f i y * L ω y))) P := fun T => (T11.Yn h (JV hf T) (hu T)).congr (ki h hf T)
 have h2 : ∀ T : Finset I, ∫ ω, ∏ i ∈ T, Qf (-(∫ y, f i y * L ω y)) ∂P = Qf (-u T 0) := fun T => (WT (ki h hf T)).symm.trans (H4.laplace_exp h (JV hf T) (hu T))
 rw [e]
 refine ⟨integrable_finsetSum _ fun S _ => (h1 _).const_mul _, ?_⟩
 rw [integral_finsetSum _ fun S _ => (h1 _).const_mul _]
 simp only [QC, h2]
 rfl
lemma zt (h : Ql P L) (hf : ∀ i, Yf (f i)) : ∀ᵐ ω ∂P, ∀ A, 0 <= tm L f A ω := by
 have h1 : ∀ᵐ ω ∂P, ∀ i, 0 <= ∫ y, f i y * L ω y := ae_all_iff.2 fun i => T11.JI h (hf i).2.2
 filter_upwards [h1] with ω hω A
 refine Qk (WZ fun i _ => ?_) (WZ fun i _ => (QF _).le)
 exact Wz.2 (QL.2 (WS.2 (hω i)))
lemma zP (h : Ql P L) (hf : ∀ i, Yf (f i)) (hu : YK f u) (y : Qc d) (A : Finset I) {t : ℝ} (ht : 0 < t) : 0 <= mob (fun S => Qf (-(t * u Sᶜ y))) A := by
 let T := QI ℝ (Qc d)
 set s := QS t
 have hs : 0 < s := Zv.mpr ht
 set a := -(s⁻¹ • y)
 have h1 : YK (fun i x => s ^ 4 * f i (s • T (x - a))) (fun S x => s ^ 2 * u S (s • T (x - a))) := by
  intro S
  have h2 := H6.Yy (hu S) T hs a
  simp only [QM] at h2
  exact h2
 have h2 := (UD h (fun i => H6.Yq (hf i) T hs a) h1 A).2
 have h3 := Wf ((zt h (fun i => H6.Yq (hf i) T hs a)).mono fun ω hω => hω A)
 have he : s • T (0 - a) = y := by simp [a, T, smul_smul, hs.ne']
 rw [h2] at h3
 simpa only [he, show s ^ 2 = t from ZC ht.le] using h3
theorem Jv [Qi P] (h : Ql P L) (hf : ∀ i, Yf (f i)) (hu : YK f u) (y : Qc d) (A : Finset I) : 0 <= nu (fun T => u T y) A := by
 rcases eq_or_ne A ∅ with rfl | hA
 · rw [Xc]
 have h1 : ∀ c : ℝ, Qq (fun t : ℝ => t⁻¹ * (Qf (-(t * c)) - 1)) (𝓝[>] 0) (𝓝 (-c)) := by
  intro c
  have h2 := (((hasDerivAt_id' (0:ℝ)).mul_const c).neg).exp
  have h3 := h2.tendsto_slope_zero_right
  simpa using h3
 have h2 : Qq (fun t : ℝ => ∑ S ∈ A.powerset, (-1 : ℝ) ^ (A \ S).card *
   (t⁻¹ * (Qf (-(t * u Sᶜ y)) - 1))) (𝓝[>] 0)
   (𝓝 (∑ S ∈ A.powerset, (-1 : ℝ) ^ (A \ S).card * (-u Sᶜ y))) :=
  tendsto_finsetSum _ fun S _ => (h1 _).const_mul _
 have h3 : nu (fun T => u T y) A = ∑ S ∈ A.powerset, (-1 : ℝ) ^ (A \ S).card * (-u Sᶜ y) := by
  have h4 := Ud (u Qg y) hA
  unfold nu
  unfold mob at h4 ⊢
  rw [<- sub_zero (∑ S ∈ A.powerset, _), <- h4, <- WJ]
  exact Qz rfl fun S _ => by ring
 rw [h3]
 refine ge_of_tendsto h2 ?_
 filter_upwards [self_mem_nhdsWithin] with t ht
 have h5 := zP h hf hu y A ht
 have h4 := Ud 1 hA
 have h6 : ∑ S ∈ A.powerset, (-1 : ℝ) ^ (A \ S).card * (t⁻¹ * (Qf (-(t * u Sᶜ y)) - 1)) = t⁻¹ * (mob (fun S => Qf (-(t * u Sᶜ y))) A - mob (fun _ => 1) A) := by
  unfold mob
  rw [<- WJ, QM]
  exact Qz rfl fun S _ => by ring
 rw [h6, h4, sub_zero]
 exact Qk (inv_nonneg.2 (le_of_lt ht)) h5
end law
section tri
variable {I : Type} [Fintype I] [DecidableEq I] {f : I -> Qc d -> ℝ} {u : Finset I -> Qc d -> ℝ} {Q a b m : Finset (Finset I)}
lemma kc [Qi P] (h : Ql P L) (hf : ∀ i, Yf (f i)) (hu : YK f u) (Q : Finset (Finset I)) (y : Qc d) : 0 <= NQ u Q y := WC fun A _ => Jv h hf hu y A
lemma Jn [Qi P] (h : Ql P L) (hf : ∀ i, Yf (f i))
  (hu : YK f u) {Q R : Finset (Finset I)} (hQ : Q ⊆ R) (y : Qc d) :
  NQ u Q y <= NQ u R y :=
 QW hQ fun A _ _ => Jv h hf hu y A
lemma XQ (u : Finset I -> Qc d -> ℝ) (Q : Finset (Finset I)) : NQ u (Q.erase ∅) = NQ u Q := by
 funext y
 unfold NQ
 by_cases hQ : ∅ ∈ Q
 · rw [<- W4 Q _ hQ, Xc, zero_add]
 · rw [KE hQ]
lemma Us (u : Finset I -> Qc d -> ℝ) (y : Qc d) : NQ u ∅ y = 0 := Finset.sum_empty
lemma Xw.tri (hQ : Xw Q) : Tri ∅ ∅ (Q.erase ∅) :=
 UE (fun M hM B hB hn => Q9.2 ⟨hn, hQ.2 M (Zu hM) B hB⟩) (ZR _ _)
lemma Xe [Qi P] (h : Ql P L) (hf : ∀ i, Yf (f i))
  (hu : YK f u) (t : Tri a b m) {y : Qc d} (hy : ∀ i, f i y = 0) :
  2 * u Qg y * NQ u m y - 2 * NQ u a y * NQ u b y
      - 2 * NQ u m y * (NQ u a y + NQ u b y) - NQ u m y ^ 2 <= Qp (NQ u m) y /\
    Qp (NQ u m) y <= 2 * u Qg y * NQ u m y - 2 * NQ u a y * NQ u b y := by
 have h1 := jG (fun A => Jv h hf hu y A) (Xc _) t
 rw [zU hu hy m]
 unfold NQ
 constructor
 · linarith [h1.2]
 · linarith [h1.1]
theorem zS [Qi P] (h : Ql P L) (hf : ∀ i, Yf (f i))
  (hu : YK f u) (hQ : Xw Q) {y : Qc d} (hy : ∀ i, f i y = 0) :
  2 * u Qg y * NQ u Q y - NQ u Q y ^ 2 <= Qp (NQ u Q) y /\
    Qp (NQ u Q) y <= 2 * u Qg y * NQ u Q y := by
 have h1 := Xe h hf hu hQ.tri hy
 rw [XQ, Us] at h1
 constructor
 · linarith [h1.1]
 · linarith [h1.2]
lemma V3 (h : Ql P L) (hf : ∀ i, Yf (f i)) (hu : YK f u)
  (Q : Finset (Finset I)) : Qv (Phi L f Q) P /\ ∫ ω, Phi L f Q ω ∂P
      = Qf (-u Qg 0) *
        ∑ A ∈ Q.erase ∅, mob (fun S => Qf (u Qg 0 - u Sᶜ 0)) A := by
 have e : Phi L f Q = fun ω => ∑ A ∈ Q.erase ∅, tm L f A ω := rfl
 rw [e]
 refine ⟨integrable_finsetSum _ fun A _ => (UD h hf hu A).1, ?_⟩
 rw [integral_finsetSum _ fun A _ => (UD h hf hu A).1, QM]
 refine Qz rfl fun A _ => ?_
 rw [(UD h hf hu A).2]
 unfold mob
 rw [QM]
 refine Qz rfl fun S _ => ?_
 rw [mul_left_comm, <- WN]
 congr 2
 ring
lemma V5 [Qi P] (h : Ql P L) (hf : ∀ i, Yf (f i))
  (hu : YK f u) (t : Tri a b m) :
  Qf (-u Qg 0) * (NQ u m 0 + NQ u a 0 * NQ u b 0) <= ∫ ω, Phi L f m ω ∂P /\
      ∫ ω, Phi L f m ω ∂P <= Qf (-u Qg 0) *
        (Qf (NQ u a 0 + NQ u b 0 + NQ u m 0) - Qf (NQ u a 0) - Qf (NQ u b 0) + 1) := by
 have h1 := jU (fun A => Jv h hf hu 0 A) (Xc _) t
 have h2 := kV (fun S => u Qg 0 - u Sᶜ 0) m
 rw [(V3 h hf hu m).2, KE t.ne, h2]
 exact ⟨Qb h1.1 (QF _).le, Qb h1.2 (QF _).le⟩
lemma qx (L : Ω -> Qc d -> ℝ) (f : I -> Qc d -> ℝ) (Q : Finset (Finset I)) : Phi L f (Q.erase ∅) = Phi L f Q := by
 funext ω
 unfold Phi
 rw [KE (ZR _ _)]
theorem U4 [Qi P] (h : Ql P L) (hf : ∀ i, Yf (f i))
  (hu : YK f u) (hQ : Xw Q) :
  Qf (-u Qg 0) * NQ u Q 0 <= ∫ ω, Phi L f Q ω ∂P /\ ∫ ω, Phi L f Q ω ∂P <= Qf (-u Qg 0) * (Qf (NQ u Q 0) - 1) := by
 have h1 := V5 h hf hu hQ.tri
 rw [XQ, Us, qx, WW] at h1
 refine ⟨le_of_eq_of_le (by ring) h1.1, h1.2.trans (le_of_eq ?_)⟩
 rw [zero_add, zero_add]
 ring
lemma Uo (h : Ql P L) (hf : ∀ i, Yf (f i)) : ∃ u : Finset I -> Qc d -> ℝ, YK f u := by
 choose u hu using fun T : Finset I => H4.Ym h _ (JV hf T)
 exact ⟨u, hu⟩
theorem Uv [Qi P] (h : Ql P L) (hf : ∀ i, Yf (f i))
  (Q : Finset (Finset I)) :
  Qv (Phi L f Q) P /\ ∀ᵐ ω ∂P, 0 <= Phi L f Q ω /\ Phi L f Q ω <= 1 := by
 obtain ⟨u, hu⟩ := Uo h hf
 refine ⟨(V3 h hf hu Q).1, ?_⟩
 filter_upwards [zt h hf] with ω hω
 refine ⟨WC fun A _ => hω A, ?_⟩
 have h1 : ∑ A ∈ Q.erase ∅, tm L f A ω <= ∑ A, tm L f A ω := QW (Ka _) fun A _ _ => hω A
 have h2 : ∑ A, tm L f A ω = 1 := by
  unfold tm
  rw [<- Fintype.prod_add]
  simp
 rw [h2] at h1
 exact h1
end tri
section emb
variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
def pr (e : I ↪ K) (A : Finset K) : Finset I := Qg.filter fun i => e i ∈ A
lemma zs (e : I ↪ K) {k : K -> Qc d -> ℝ} {w : Finset K -> Qc d -> ℝ}
  {u : Finset I -> Qc d -> ℝ} (hw : YK k w) (hu : YK (fun i => k (e i)) u)
  (R : Finset (Finset I)) :
  NQ u R = NQ w (Qg.filter fun A => pr e A ∈ R /\ pr e A ≠ ∅) := by
 funext y
 have h1 : ∀ S : Finset I, u S = w (S.map e) := fun S => H4.JD (hu S) (by simpa only [Finset.sum_map] using hw (S.map e))
 have h2 : ∀ S : Finset I, ∑ A with pr e A ⊆ S, nu (fun T => w T y) A = w Qg y - u Sᶜ y := by
  intro S
  have h3 : (Qg.filter fun A => pr e A ⊆ S) = ((Sᶜ.map e)ᶜ).powerset := by
      ext A
      simp only [Wq, QD, true_and, QZ, pr, Finset.subset_iff, Zj, Finset.mem_map, not_exists, not_and]
      constructor
      · rintro h a ha i hi rfl
        exact hi (h ha)
      · intro h i hi
        by_contra hc
        exact h hi i hc rfl
  have h4 := JS ((Sᶜ.map e)ᶜ) (fun S => w Qg y - w Sᶜ y)
  rw [compl_compl, <- h1] at h4
  rw [h3]
  exact h4
 have h5 : ∀ S : Finset I, ∑ A with pr e A ⊆ S, (if pr e A = ∅ then 0 else nu (fun T => w T y) A) = u Qg y - u Sᶜ y := by
  intro S
  have h7 := h2 ∅
  rw [ZX] at h7
  have h8 : ∑ A with pr e A ⊆ ∅, nu (fun T => w T y) A = ∑ A with pr e A ⊆ S, if pr e A = ∅ then nu (fun T => w T y) A else 0 := by
      rw [KH, KH]
      refine Qz rfl fun A _ => ?_
      by_cases a2 : pr e A = ∅
      · simp [a2]
      · simp [a2, WL]
  have h9 : u Qg y - u Sᶜ y = ∑ A with pr e A ⊆ S, nu (fun T => w T y) A - ∑ A with pr e A ⊆ ∅, nu (fun T => w T y) A := by
      rw [h2 S, h7]
      ring
  rw [h9, h8, <- WJ]
  refine Qz rfl fun A _ => ?_
  by_cases a2 : pr e A = ∅ <;> simp [a2]
 refine (XM (pr e) _ h5 R).trans ?_
 unfold NQ
 rw [KH, KH]
 refine Qz rfl fun A _ => ?_
 by_cases a1 : pr e A ∈ R <;> by_cases a2 : pr e A = ∅ <;> simp [a1, a2]
end emb
section two
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] {Q : Finset (Finset I)} {R : Finset (Finset J)}
def fa (J : Type) [Fintype J] [DecidableEq J] (Q : Finset (Finset I)) : Finset (Finset (I ⊕ J)) := Qg.filter fun A => A.toLeft ∈ Q.erase ∅ /\ A.toRight = ∅
def fb (I : Type) [Fintype I] [DecidableEq I] (R : Finset (Finset J)) : Finset (Finset (I ⊕ J)) := Qg.filter fun A => A.toLeft = ∅ /\ A.toRight ∈ R.erase ∅
def fm (Q : Finset (Finset I)) (R : Finset (Finset J)) : Finset (Finset (I ⊕ J)) := Qg.filter fun A => A.toLeft ∈ Q.erase ∅ /\ A.toRight ∈ R.erase ∅
lemma Y0 {A : Finset (I ⊕ J)} : A ∈ fa J Q ↔ (A.toLeft ≠ ∅ /\ A.toLeft ∈ Q) /\ A.toRight = ∅ := by simp [fa]
lemma Y3 {A : Finset (I ⊕ J)} : A ∈ fb I R ↔ A.toLeft = ∅ /\ (A.toRight ≠ ∅ /\ A.toRight ∈ R) := by simp [fb]
lemma Yu {A : Finset (I ⊕ J)} : A ∈ fm Q R ↔ (A.toLeft ≠ ∅ /\ A.toLeft ∈ Q) /\ (A.toRight ≠ ∅ /\ A.toRight ∈ R) := by simp [fm]
lemma tl0 : (∅ : Finset (I ⊕ J)).toLeft = ∅ := by
 ext x
 simp
lemma tr0 : (∅ : Finset (I ⊕ J)).toRight = ∅ := by
 ext x
 simp
lemma V0 {A : Finset (I ⊕ J)} (h1 : A.toLeft = ∅) (h2 : A.toRight = ∅) : A = ∅ := by
 rw [<- Zm (u := A), h1, h2]
 rfl
lemma ju : Disjoint (fa J Q) (fb I R) := W3.2 fun _ h1 h2 => (Y0.1 h1).1.1 (Y3.1 h2).1
lemma jw {Q' : Finset (Finset I)} : Disjoint (fa J Q) (fm Q' R) := W3.2 fun _ h1 h2 => (Yu.1 h2).2.1 (Y0.1 h1).2
lemma jx {R' : Finset (Finset J)} : Disjoint (fb I R) (fm Q R') := W3.2 fun _ h1 h2 => (Yu.1 h2).1.1 (Y3.1 h1).1
lemma jI (hQ : Xw Q) : Tri ∅ ∅ (fa J Q) := by
 refine UE (fun M hM B hB hn => ?_) fun h => (Y0.1 h).1.1 tl0
 have h1 := Y0.1 hM
 have h2 : B.toRight = ∅ := WL.1 (h1.2 ▸ Ku hB)
 exact Y0.2 ⟨⟨fun h => hn (V0 h h2), hQ.2 _ h1.1.2 _ (Kz hB)⟩, h2⟩
lemma jJ (hR : Xw R) : Tri ∅ ∅ (fb I R) := by
 refine UE (fun M hM B hB hn => ?_) fun h => (Y3.1 h).2.1 tr0
 have h1 := Y3.1 hM
 have h2 : B.toLeft = ∅ := WL.1 (h1.1 ▸ Kz hB)
 exact Y3.2 ⟨h2, fun h => hn (V0 h2 h), hR.2 _ h1.2.2 _ (Ku hB)⟩
lemma kw (hQ : Xw Q) (hR : Xw R) : Tri (fa J Q) (fb I R) (fm Q R) := by
 refine ⟨fun M hM B hB hn => ?_, ⟨Qg.disjSum ∅, fun B hB => Kq.2
      ⟨Ka _, (Y0.1 hB).2.le⟩, fun M hM h =>
      (Yu.1 hM).2.1 (WL.1 (Kq.1 h).2)⟩,
  ⟨(∅ : Finset I).disjSum Qg, fun B hB => Kq.2
    ⟨(Y3.1 hB).1.le, Ka _⟩, fun M hM h =>
    (Yu.1 hM).1.1 (WL.1 (Kq.1 h).1)⟩,
  ju, fun A hA B hB => ?_⟩
 · have h1 := Yu.1 hM
   have h2 := hQ.2 _ h1.1.2 _ (Kz hB)
   have h3 := hR.2 _ h1.2.2 _ (Ku hB)
   rw [Y0, Y3, Yu]
   by_cases a1 : B.toLeft = ∅
   · exact Or.inr (Or.inl ⟨a1, fun h => hn (V0 a1 h), h3⟩)
   · by_cases a2 : B.toRight = ∅
     · exact Or.inl ⟨⟨a1, h2⟩, a2⟩
     · exact Or.inr (Or.inr ⟨⟨a1, h2⟩, a2, h3⟩)
 · have h1 := Y0.1 hA
   have h2 := Y3.1 hB
   rw [Yu, Finset.toLeft_union, Finset.toRight_union, h1.2, h2.1, Finset.union_empty, Finset.empty_union]
   exact ⟨h1.1, h2.2⟩
lemma Tri.swap {I : Type} [Fintype I] [DecidableEq I] {a b m : Finset (Finset I)} (t : Tri a b m) : Tri b a m :=
 ⟨fun M hM B hB hn => by have := t.sub M hM B hB hn; tauto, t.hb, t.ha, t.dab.symm, fun A hA B hB => by rw [ZZ]; exact t.un B hB A hA⟩
lemma Uc : Xw (Qg : Finset (Finset I)) := ⟨QD _, fun _ _ _ _ => QD _⟩
variable {Ω : Type*} {L : Ω -> Qc d -> ℝ} {f : I -> Qc d -> ℝ} {g : J -> Qc d -> ℝ} {w : Finset (I ⊕ J) -> Qc d -> ℝ} {u : Finset I -> Qc d -> ℝ} {v : Finset J -> Qc d -> ℝ}
lemma kZ (hw : YK (Sum.elim f g) w) (hu : YK f u) (Q : Finset (Finset I)) (y : Qc d) : NQ u Q y = NQ w (fa J Q) y + NQ w (fm Q Qg) y := by
 have h1 : ∀ A : Finset (I ⊕ J), pr Function.Embedding.inl A = A.toLeft := fun A => by
  ext i
  simp [pr]
 rw [zs (Function.Embedding.inl : I ↪ I ⊕ J) hw hu Q]
 unfold NQ
 rw [<- W7 jw]
 refine Qz ?_ fun _ _ => rfl
 ext A
 rw [Wp, Y0, Yu]
 simp only [Wq, QD, true_and, h1]
 tauto
lemma kd (hw : YK (Sum.elim f g) w) (hv : YK g v) (R : Finset (Finset J)) (y : Qc d) : NQ v R y = NQ w (fb I R) y + NQ w (fm Qg R) y := by
 have h1 : ∀ A : Finset (I ⊕ J), pr Function.Embedding.inr A = A.toRight := fun A => by
  ext i
  simp [pr]
 rw [zs (Function.Embedding.inr : J ↪ I ⊕ J) hw hv R]
 unfold NQ
 rw [<- W7 jx]
 refine Qz ?_ fun _ _ => rfl
 ext A
 rw [Wp, Y3, Yu]
 simp only [Wq, QD, true_and, h1]
 tauto
lemma zR (hw : YK (Sum.elim f g) w) (y : Qc d) :
  w Qg y = NQ w (fa J Qg) y + NQ w (fb I Qg) y
    + NQ w (fm Qg Qg) y := by
 rw [<- Ju hw y]
 change NQ w Qg y = _
 rw [<- XQ w Qg]
 unfold NQ
 rw [<- W7 ju, <- W7 (Finset.disjoint_union_left.2 ⟨jw, jx⟩)]
 refine Qz ?_ fun _ _ => rfl
 ext A
 rw [Wp, Wp, Y0, Y3, Yu]
 simp only [Q9, QD, and_true]
 have h1 : A.toLeft = ∅ -> A.toRight = ∅ -> A = ∅ := V0
 have h2 : A = ∅ -> A.toLeft = ∅ /\ A.toRight = ∅ := by
  rintro rfl
  exact ⟨tl0, tr0⟩
 tauto
lemma kh (L : Ω -> Qc d -> ℝ) (f : I -> Qc d -> ℝ) (g : J -> Qc d -> ℝ)
  (Q : Finset (Finset I)) (R : Finset (Finset J)) (ω : Ω) :
  Phi L f Q ω * Phi L g R ω = Phi L (Sum.elim f g) (fm Q R) ω := by
 unfold Phi
 rw [KC, <- ZN]
 refine Finset.sum_nbij' (fun p => p.1.disjSum p.2) (fun A => (A.toLeft, A.toRight)) ?_ ?_ ?_ ?_ ?_
 · intro p hp
   have hp := Wj.1 hp
   have h1 := Q9.1 hp.1
   have h2 := Q9.1 hp.2
   refine Q9.2 ⟨fun h => h1.1 ?_, Yu.2 ?_⟩
   · have := congrArg Finset.toLeft h
     rw [KV, tl0] at this
     exact this
   · rw [KV, Zy]
     exact ⟨h1, h2⟩
 · intro A hA
   have h1 := Yu.1 (Zu hA)
   exact Wj.2 ⟨Q9.2 h1.1, Q9.2 h1.2⟩
 · intro p _
   simp only [KV, Zy]
 · intro A _
   exact Zm
 · intro p _
   have h1 : (p.1.disjSum p.2)ᶜ = (p.1ᶜ).disjSum (p.2ᶜ) := by ext (x | x) <;> simp
   rw [h1, ZQ, ZQ]
   simp only [Sum.elim_inl, Sum.elim_inr]
   ring
end two
section joint
lemma Vh [Qi P] {I : Type} [Fintype I] [DecidableEq I]
  {f : I -> Qc d -> ℝ} {u : Finset I -> Qc d -> ℝ} {m : Finset (Finset I)}
  (h : Ql P L) (hf : ∀ i, Yf (f i)) (hu : YK f u) (t : Tri ∅ ∅ m)
  {y : Qc d} (hy : ∀ i, f i y = 0) :
  2 * u Qg y * NQ u m y - NQ u m y ^ 2 <= Qp (NQ u m) y /\
    Qp (NQ u m) y <= 2 * u Qg y * NQ u m y := by
 have h1 := Xe h hf hu t hy
 rw [Us] at h1
 constructor
 · linarith [h1.1]
 · linarith [h1.2]
theorem Vw [Qi P] {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
  [DecidableEq J] {f : I -> Qc d -> ℝ} {g : J -> Qc d -> ℝ} {Q : Finset (Finset I)}
  {R : Finset (Finset J)} (h : Ql P L) {C r H G : ℝ} {x y : Qc d}
  (p : Fam C r H x f Q) (q : Fam C r G y g R) :
  ∃ V a b m : Qc d -> ℝ, ∃ f1 v1 D1 f2 v2 D2 : Qc d -> ℝ,
    One C r H x f1 v1 D1 /\ One C r G y f2 v2 D2 /\ Sol (fun z => f1 z + f2 z) V /\
        zv r x y v1 D1 v2 D2 V a b m (∫ ω, Phi L f Q ω * Phi L g R ω ∂P) /\
        (∀ z, D1 z <= a z + v2 z) /\ ∀ z, D2 z <= b z + v1 z := by
 obtain ⟨hf, f0, hQ, u, hu, o1⟩ := p
 obtain ⟨hg, g0, hR, v, hv, o2⟩ := q
 have hk : ∀ i, Yf (Sum.elim f g i) := by
  rintro (i | i)
  exacts [hf i, hg i]
 obtain ⟨w, hw⟩ := Uo h hk
 have zk : ∀ z, 2 * r <= ‖z - x‖ -> 2 * r <= ‖z - y‖ -> ∀ i, Sum.elim f g i z = 0 := by
  intro z h1 h2
  have aux : ∀ c : Qc d, 2 * r <= ‖z - c‖ -> z ∉ Qe c r := fun c h3 h4 => by
   rw [W2, dist_eq_norm] at h4
   have := QT (z - c)
   linarith
  rintro (i | i)
  · exact f0 i z (aux x h1)
  · exact g0 i z (aux y h2)
 have nn := kc h hk hw
 have l1 := kZ hw hu
 have l2 := kd hw hv
 have al := zR hw
 have v1 : ∀ z, u Qg z = NQ u Qg z := fun z => (Ju hu z).symm
 have v2 : ∀ z, v Qg z = NQ v Qg z := fun z => (Ju hv z).symm
 have hV : Sol (fun y => (∑ i, f i y) + ∑ j, g j y) (w Qg) := by
  have h1 := hw Qg
  simpa only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] using h1
 have ma : ∀ z, NQ w (fm Q R) z <= NQ w (fm Q Qg) z := Jn h hk hw fun A hA => Yu.2 ⟨(Yu.1 hA).1, (Yu.1 hA).2.1, QD _⟩
 have mb : ∀ z, NQ w (fm Q R) z <= NQ w (fm Qg R) z := Jn h hk hw fun A hA => Yu.2 ⟨⟨(Yu.1 hA).1.1, QD _⟩, (Yu.1 hA).2⟩
 have na : ∀ z, NQ w (fa J Q) z <= NQ w (fa J Qg) z := Jn h hk hw fun A hA => Y0.2 ⟨⟨(Y0.1 hA).1.1, QD _⟩, (Y0.1 hA).2⟩
 have nb : ∀ z, NQ w (fb I R) z <= NQ w (fb I Qg) z := Jn h hk hw fun A hA => Y3.2 ⟨(Y3.1 hA).1, (Y3.1 hA).2.1, QD _⟩
 have tm := kw hQ hR
 have ee : ∫ ω, Phi L f Q ω * Phi L g R ω ∂P = ∫ ω, Phi L (Sum.elim f g) (fm Q R) ω ∂P := WT (Eventually.of_forall fun ω => kh L f g Q R ω)
 have pt := V5 h hk hw tm
 rw [<- ee] at pt
 have mc : ∀ z, NQ w (fm Q Qg) z <= NQ w (fm Qg Qg) z := Jn h hk hw fun A hA => Yu.2 ⟨⟨(Yu.1 hA).1.1, QD _⟩, (Yu.1 hA).2⟩
 have md : ∀ z, NQ w (fm Qg R) z <= NQ w (fm Qg Qg) z := Jn h hk hw fun A hA => Yu.2 ⟨(Yu.1 hA).1, (Yu.1 hA).2.1, QD _⟩
 have da : ∀ z, NQ u Q z <= NQ w (fa J Q) z + v Qg z := fun z => by
  rw [l1 Q z, v2 z, l2 Qg z]
  linarith [mc z, nn (fb I Qg) z]
 have db : ∀ z, NQ v R z <= NQ w (fb I R) z + u Qg z := fun z => by
  rw [l2 R z, v1 z, l1 Qg z]
  linarith [md z, nn (fa J Qg) z]
 refine ⟨w Qg, NQ w (fa J Q), NQ w (fb I R), NQ w (fm Q R), _, _, _, _, _, _, o1, o2, hV, ?_, da, db⟩
 exact
  { ca := (YQ hw _).1
    cb := (YQ hw _).1
    cm := (YQ hw _).1
    la := (YQ hw _).2
    lb := (YQ hw _).2
    lm := (YQ hw _).2
    na := nn _
    nb := nn _
    nm := nn _
    am := fun z => by
        rw [l1 Q z]
        linarith [ma z]
    bm := fun z => by
        rw [l2 R z]
        linarith [mb z]
    Vb := fun z => by
        rw [v1 z, l1 Qg z, al z]
        linarith [nb z]
    Va := fun z => by
        rw [v2 z, l2 Qg z, al z]
        linarith [na z]
    ea := fun z h1 h2 => Vh h hk hw (jI hQ) (zk z h1 h2)
    eb := fun z h1 h2 => Vh h hk hw (jJ hR) (zk z h1 h2)
    em := fun z h1 h2 => Xe h hk hw tm (zk z h1 h2)
    e1 := fun z h1 h2 => by
        have e : (fun z => NQ u Q z - NQ w (fa J Q) z) = NQ w (fm Q Qg) := funext fun z => by rw [l1 Q z]; ring
        have t := (Xe h hk hw (kw hQ Uc) (zk z h1 h2)).1
        rw [al z] at t
        rw [e, l1 Q z, v1 z, l1 Qg z, v2 z, l2 Qg z]
        have s1 := QK (NQ w (fm Q Qg) z)
        have s2 := Qk (nn (fa J Q) z) (nn (fm Qg Qg) z)
        linarith
    e2 := fun z h1 h2 => by
        have e : (fun z => NQ v R z - NQ w (fb I R) z) = NQ w (fm Qg R) := funext fun z => by rw [l2 R z]; ring
        have t := (Xe h hk hw (kw Uc hR).swap (zk z h1 h2)).1
        rw [al z] at t
        rw [e, l2 R z, v2 z, l2 Qg z, v1 z, l1 Qg z]
        have s1 := QK (NQ w (fm Qg R) z)
        have s2 := Qk (nn (fb I R) z) (nn (fm Qg Qg) z)
        linarith
    E1 := pt.1
    E2 := pt.2 }
lemma q8 {X Y : ℕ -> Ω -> ℝ} {F U : Ω -> ℝ} (hX : ∀ n, Qv (X n) P)
  (hY : ∀ n, Qv (Y n) P) (hF : Qv F P) (hU : Qv U P)
  (hX1 : ∀ n, ∀ᵐ ω ∂P, 0 <= X n ω /\ X n ω <= 1) (hF1 : ∀ ω, 0 <= F ω /\ F ω <= 1)
  (hU1 : ∀ ω, 0 <= U ω /\ U ω <= 1)
  (h1 : Qq (fun n => ∫ ω, |X n ω - F ω| ∂P) atTop (𝓝 0))
  (h2 : Qq (fun n => ∫ ω, |Y n ω - U ω| ∂P) atTop (𝓝 0)) :
  Qq (fun n => ∫ ω, X n ω * Y n ω ∂P) atTop (𝓝 (∫ ω, F ω * U ω ∂P)) := by
 have pi : ∀ {A B : Ω -> ℝ}, Qv A P -> Qv B P -> (∀ᵐ ω ∂P, 0 <= A ω /\ A ω <= 1) -> Qv (fun ω => A ω * B ω) P := by
  intro A B hA hB hA1
  refine Integrable.mono' hB.norm (hA.aestronglyMeasurable.mul hB.aestronglyMeasurable) ?_
  filter_upwards [hA1] with ω h3
  rw [norm_mul, Qx h3.1]
  exact W9 (QT _) h3.2
 rw [Kb]
 have h3 := h1.add h2
 rw [add_zero] at h3
 refine squeeze_zero (fun n => QT _) (fun n => ?_) h3
 have j1 : Qv (fun ω => |X n ω - F ω|) P := ((hX n).sub hF).abs
 have j2 : Qv (fun ω => |Y n ω - U ω|) P := ((hY n).sub hU).abs
 rw [<- WI (pi (hX n) (hY n) (hX1 n)) (pi hF hU (Eventually.of_forall hF1)), <- integral_add j1 j2]
 refine norm_integral_le_of_norm_le (j1.add j2) ?_
 filter_upwards [hX1 n] with ω h5
 have e : X n ω * Y n ω - F ω * U ω = X n ω * (Y n ω - U ω) + (X n ω - F ω) * U ω := by ring
 rw [e]
 refine (norm_add_le _ _).trans ?_
 rw [norm_mul, norm_mul, Qx h5.1, Qx (hU1 ω).1, Wa, Wa]
 have b1 := W9 (WM (Y n ω - U ω)) h5.2
 have b2 := Q4 (WM (X n ω - F ω)) (hU1 ω).2
 show _ <= |X n ω - F ω| + |Y n ω - U ω|
 linarith
theorem Rep.joint' [Qi P] (h : Ql P L) {C r H G : ℝ} {x y : Qc d}
  {F U : Ω -> ℝ} (p : Rep P L C r H x F) (q : Rep P L C r G y U) :
  ∃ A B E : ℕ -> ℝ, Qq A atTop (𝓝 H) /\ Qq B atTop (𝓝 G) /\
    Qq E atTop (𝓝 (∫ ω, F ω * U ω ∂P)) /\
    ∀ n, ∃ V a b m : Qc d -> ℝ, ∃ f1 v1 D1 f2 v2 D2 : Qc d -> ℝ,
    One C r (A n) x f1 v1 D1 /\ One C r (B n) y f2 v2 D2 /\ Sol (fun z => f1 z + f2 z) V /\
        zv r x y v1 D1 v2 D2 V a b m (E n) /\
        (∀ z, D1 z <= a z + v2 z) /\ ∀ z, D2 z <= b z + v1 z := by
 obtain ⟨hF, F1, k, f, Q, A, hA, lA, tA⟩ := p
 obtain ⟨hU, U1, k', g, R, B, hB, lB, tB⟩ := q
 refine ⟨A, B, fun n => ∫ ω, Phi L (f n) (Q n) ω * Phi L (g n) (R n) ω ∂P, lA, lB, ?_, fun n => Vw h (hA n) (hB n)⟩
 exact q8 (fun n => (Uv h (hA n).1 (Q n)).1) (fun n => (Uv h (hB n).1 (R n)).1) hF hU (fun n => (Uv h (hA n).1 (Q n)).2) F1 U1 tA tB
lemma UU [Qi P] {I : Type} [Fintype I] [DecidableEq I]
  {f : I -> Qc d -> ℝ} {Q : Finset (Finset I)} (h : Ql P L) {C r H : ℝ}
  {x : Qc d} (p : Fam C r H x f Q) (hx : 2 * r <= ‖x‖) :
  ∫ ω, Phi L f Q ω ∂P <= C * r ^ ss d * ‖x‖ ^ (-Qa d) /\
  ∫ ω, Phi L f Q ω ∂P
    <= Qf (-(lam d / ‖x‖ ^ 2 - 2 * C * r ^ ss d * ‖x‖ ^ (-Qa d))) := by
 obtain ⟨hf, _, hQ, u, hu, o⟩ := p
 have hx' : 2 * r <= ‖(0 : Qc d) - x‖ := by rwa [zero_sub, norm_neg]
 have h1 := o.up 0 hx'
 have h2 := (abs_le.1 (o.near.2.2.2 0 hx')).1
 rw [zero_sub, norm_neg] at h1 h2
 have h3 : NQ u Q 0 <= u Qg 0 := (Jn h hf hu (Ka Q) 0).trans (Ju hu 0).le
 have h4 := kc h hf hu Q 0
 have h5 := (U4 h hf hu hQ).2
 have h6 : 0 <= Qf (NQ u Q 0) - 1 := Wz.2 (Real.one_le_exp h4)
 constructor
 · refine h5.trans (le_trans ?_ h1)
   have h7 : Qf (-u Qg 0) <= Qf (-NQ u Q 0) := Q6.2 (neg_le_neg h3)
   refine (Qd h7 h6).trans ?_
   rw [mul_sub, <- WN, neg_add_cancel, WW, mul_one]
   linarith [W8 (-NQ u Q 0)]
 · refine h5.trans ((Qb (sub_le_self _ zero_le_one) (QF _).le).trans ?_)
   rw [<- WN]
   refine Q6.2 ?_
   linarith
theorem Rep.mean [Qi P] (h : Ql P L) {C r H : ℝ} {x : Qc d}
  {F : Ω -> ℝ} (p : Rep P L C r H x F) (hr : 0 < r) (hC : 0 <= C) (hx : 2 * r <= ‖x‖) :
  ∫ ω, F ω ∂P <= C * r ^ ss d * ‖x‖ ^ (-Qa d) /\
  ∫ ω, F ω ∂P
    <= Qf (-(lam d / ‖x‖ ^ 2 - 2 * C * r ^ ss d * ‖x‖ ^ (-Qa d))) := by
 obtain ⟨hF, F1, k, f, Q, A, hA, lA, tA⟩ := p
 have hi := fun n => (Uv h (hA n).1 (Q n)).1
 have t : Qq (fun n => ∫ ω, Phi L (f n) (Q n) ω ∂P) atTop (𝓝 (∫ ω, F ω ∂P)) := by
  rw [Kb]
  refine squeeze_zero (fun n => QT _) (fun n => ?_) tA
  rw [<- WI (hi n) hF]
  exact norm_integral_le_integral_norm _
 exact ⟨le_of_tendsto' t fun n => (UU h (hA n) hx).1, le_of_tendsto' t fun n => (UU h (hA n) hx).2⟩
end joint
lemma jz (hd : d = 2 ∨ d = 3) : 0 < lam d := by rcases hd with rfl | rfl <;> norm_num [lam]
lemma ssp (hd : d = 2 ∨ d = 3) : 0 < ss d := by
 have := (H3.Z9 hd).2.1
 simp only [ss]; linarith
lemma Uu (hd : d = 2 ∨ d = 3) :
  Qa d * (Qa d + 2 - (d : ℝ)) = 2 * lam d /\ 5 / 2 < Qa d /\ Qa d < 3 := by
 obtain ⟨h1, h2, h3⟩ := H3.Z9 hd
 refine ⟨by rw [h1]; unfold lam; ring, ?_, h3⟩
 rcases hd with rfl | rfl <;> norm_num at h1 <;> nlinarith
lemma lcc {U F : Set (Qc d)} (hU : IsOpen U) (hF : IsClosed F)
  (hUF : U ⊆ F) {G B W S : Qc d -> ℝ}
  (hG : ∀ x ∈ F, ContDiffAt ℝ 2 G x) (hB : ∀ x ∈ F, ContDiffAt ℝ 2 B x)
  (hW : ∀ x ∈ U, 0 < W x)
  (hLG : ∀ x ∈ U, B x < G x -> W x * G x - S x <= Qp G x)
  (hLB : ∀ x ∈ U, Qp B x <= W x * B x - S x)
  (hs : ∀ x ∈ F, x ∉ U -> G x <= B x)
  (hinf : ∀ ε : ℝ, 0 < ε -> ∀ᶠ x in Qn (Qc d), x ∈ F -> G x <= B x + ε) :
  ∀ x ∈ F, G x <= B x := by
 have hbd : ∀ ε : ℝ, 0 < ε -> ∃ K : Set (Qc d), K ⊆ U /\ IsCompact K /\ ∀ x ∈ U, x ∉ K -> G x <= B x + ε := by
  intro ε hε
  refine ⟨{x ∈ F | B x + ε <= G x}, ?_, ?_, ?_⟩
  · rintro x ⟨hx, hx2⟩
    by_contra h
    have h3 := hs x hx h
    linarith
  · refine Kf (hF.isClosed_le ?_ ?_) ?_
    · exact fun x hx => ((hB x hx).continuousAt.add continuousAt_const).continuousWithinAt
    · exact fun x hx => (hG x hx).continuousAt.continuousWithinAt
    · rw [W5]
      filter_upwards [hinf (ε / 2) (by linarith)] with x hx hx2
      have h3 := hx2.2
      have h4 := hx hx2.1
      linarith
  · intro x hx hxK
    by_contra hlt
    exact hxK ⟨hUF hx, (not_le.mp hlt).le⟩
 have key := T.Xa hU (fun x hx => (hG x (hUF hx)).contDiffWithinAt) (fun x hx => (hB x (hUF hx)).contDiffWithinAt) hW hLG hLB hbd
 intro x hx
 by_cases h : x ∈ U
 · exact key x h
 · exact hs x hx h
lemma YS {f g : Qc d -> ℝ} {x : Qc d}
  (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin d) :
  Qr i (fun y => f y * g y) x = f x * Qr i g x + g x * Qr i f x := by
 unfold Qr
 rw [fderiv_fun_mul hf hg]
 simp
lemma Xs {f g : Qc d -> ℝ} {x : Qc d}
  (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
  Qp (fun y => f y * g y) x = f x * Qp g x + g x * Qp f x + 2 * ∑ i, Qr i f x * Qr i g x := by
 unfold Qp
 rw [QM, QM, QM, <- Wy, <- Wy]
 refine Qz rfl fun i _ => ?_
 have hev : Qr i (fun y => f y * g y) =ᶠ[𝓝 x] fun y => 1 * (f y * Qr i g y) + 1 * (g y * Qr i f y) := by
  filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with y h1 h2
  rw [YS (h1.differentiableAt (by norm_num)) (h2.differentiableAt (by norm_num)) i]
  ring
 have df := hf.differentiableAt (by norm_num)
 have dg := hg.differentiableAt (by norm_num)
 have cf := H3.Yl hf i
 have cg := H3.Yl hg i
 rw [H2.YZ hev, H3.Jf (f := fun y => f y * Qr i g y)
     (g := fun y => g y * Qr i f y) 1 1 (df.mul cg) (dg.mul cf) i, YS df cg i, YS dg cf i]
 ring
lemma gen {ρ : ℝ} (hρ : 0 < ρ) {v : Qc d -> ℝ}
  (hc2 : ContDiff ℝ 2 v) (hv0 : ∀ x, 0 <= v x)
  (hL : ∀ x, ρ < ‖x - 0‖ -> Qp v x <= v x ^ 2) (c1 c2 c3 q1 q2 q3 : ℝ)
  (h1 : 0 < q1) (h2 : 0 < q2) (h3 : 0 < q3)
  (halg : ∀ N : ℝ, ρ < N -> (c1 * N ^ (-q1) + c2 * N ^ (-q2) + c3 * N ^ (-q3)) ^ 2
      <= c1 * (q1 * (q1 + 2 - (d : ℝ)) * N ^ (-q1 - 2))
        + c2 * (q2 * (q2 + 2 - (d : ℝ)) * N ^ (-q2 - 2))
        + c3 * (q3 * (q3 + 2 - (d : ℝ)) * N ^ (-q3 - 2)))
  (hb : ∀ x, ‖x - 0‖ = ρ -> c1 * ρ ^ (-q1) + c2 * ρ ^ (-q2) + c3 * ρ ^ (-q3) <= v x) :
  ∀ x : Qc d, ρ <= ‖x - 0‖ ->
    c1 * ‖x - 0‖ ^ (-q1) + c2 * ‖x - 0‖ ^ (-q2) + c3 * ‖x - 0‖ ^ (-q3) <= v x := by
 have hc : ∀ q : ℝ, ∀ x : Qc d, ρ <= ‖x - 0‖ -> ContDiffAt ℝ 2 (fun x : Qc d => ‖x - 0‖ ^ (-q)) x := fun q x hx => H3.Z8 0 _ (H3.Ya hρ hx)
 have hcS : ∀ x : Qc d, ρ <= ‖x - 0‖ -> ContDiffAt ℝ 2 (fun x : Qc d => c1 * ‖x - 0‖ ^ (-q1) + c2 * ‖x - 0‖ ^ (-q2)) x := fun x hx => (Qu.mul (hc q1 x hx)).add (Qu.mul (hc q2 x hx))
 have main := H3.Yi 0 (ρ := ρ)
  (v := fun x => 1 * (c1 * ‖x - 0‖ ^ (-q1) + c2 * ‖x - 0‖ ^ (-q2)) + c3 * ‖x - 0‖ ^ (-q3))
  (w := v) (g := fun _ => 0)
  (fun x hx => (Qu.mul (hcS x hx)).add (Qu.mul (hc q3 x hx)))
  (fun x _ => hc2.contDiffAt) (fun x _ => hv0 x) ?_
  (fun x hx => by rw [sub_zero]; exact hL x hx) ?_ ?_
 · intro x hx
   have h := main x hx
   simp only [one_mul] at h
   exact h
 · intro x hx
   have hne := H3.Ya hρ hx.le
   rw [H3.Yd (hcS x hx.le) (hc q3 x hx.le) 1 c3, H3.Yd (hc q1 x hx.le) (hc q2 x hx.le) c1 c2, H3.Yb 0 q1 hne, H3.Yb 0 q2 hne, H3.Yb 0 q3 hne]
   have key := halg ‖x - 0‖ hx
   simp only [one_mul]
   linarith
 · intro x hx
   have h := hb x hx
   simp only [hx, one_mul]
   exact h
 · intro ε hε
   have t0 := H3.Ye (0 : Qc d)
   have tz : ∀ u : ℝ, 0 < u -> Qq (fun x : Qc d => ‖x - 0‖ ^ (-u)) (Qn (Qc d)) (𝓝 0) := fun u hu => (WG hu).comp t0
   have t1 := ((((tz q1 h1).const_mul c1).add ((tz q2 h2).const_mul c2)).const_mul 1).add ((tz q3 h3).const_mul c3)
   simp only [mul_zero, add_zero] at t1
   filter_upwards [t1.eventually_lt_const hε] with x hx
   have := hv0 x
   linarith
lemma kr {r μ τ : ℝ} (hr : 0 < r) (hμ : μ <= lam d) (hτ : 0 < τ)
  (hτμ : τ * (6 - (d : ℝ)) + τ ^ 2 <= μ) {v : Qc d -> ℝ} (hc2 : ContDiff ℝ 2 v) (hv0 : ∀ x, 0 <= v x)
  (hL : ∀ x, 2 * r < ‖x - 0‖ -> Qp v x <= v x ^ 2)
  (hb : ∀ x, ‖x - 0‖ = 2 * r -> μ * (2 * r) ^ (-(2 : ℝ)) <= v x) :
  ∀ x : Qc d, 2 * r <= ‖x - 0‖ ->
    (lam d - (lam d - μ) * ((2 * r) ^ τ * ‖x - 0‖ ^ (-τ))) * ‖x - 0‖ ^ (-(2 : ℝ)) <= v x := by
 have h2r : 0 < 2 * r := by linarith
 have e2 : ∀ N : ℝ, 0 < N -> N ^ (-(2 + τ)) = N ^ (-(2 : ℝ)) * N ^ (-τ) := by
  intro N hN
  rw [<- Qm hN]
  congr 1
  ring
 intro x hx
 have key := gen h2r hc2 hv0 hL (lam d) (-((lam d - μ) * (2 * r) ^ τ)) 0 2 (2 + τ) 1 (by norm_num) (by linarith) one_pos ?_ ?_ x hx
 · rw [e2 _ (by linarith)] at key
   refine le_trans (le_of_eq ?_) key
   ring
 · intro N hN
   have hpos : 0 < N := by linarith
   have e1 : N ^ (-(2 : ℝ) - 2) = (N ^ (-(2 : ℝ))) ^ 2 := by
      rw [sq, <- Qm hpos]
      norm_num
   have e3 : N ^ (-(2 + τ) - 2) = (N ^ (-(2 : ℝ))) ^ 2 * N ^ (-τ) := by
      rw [sq, <- Qm hpos, <- Qm hpos]
      congr 1
      ring
   have m0 : N ^ τ * N ^ (-τ) = 1 := by rw [<- Qm hpos, add_neg_cancel, W0]
   have m1 : (2 * r) ^ τ * N ^ (-τ) <= 1 := by
      rw [<- m0]
      exact Qd (QP h2r.le hN.le hτ.le) (by positivity)
   rw [e1, e2 N hpos, e3]
   exact T16.kA hμ rfl hτμ (by positivity) m1
 · intro y hy
   have m0 : (2 * r) ^ τ * (2 * r) ^ (-τ) = 1 := by rw [<- Qm h2r, add_neg_cancel, W0]
   refine le_trans (le_of_eq ?_) (hb y hy)
   rw [e2 _ h2r]
   linear_combination (-(lam d - μ) * (2 * r) ^ (-(2 : ℝ))) * m0
lemma ks (hd : d = 2 ∨ d = 3) {ρ κ : ℝ} (hρ : 0 < ρ) (hκ0 : 0 <= κ)
  (hκ : κ <= ss d * (3 * Qa d - (d : ℝ)) / 4)
  {v : Qc d -> ℝ} (hc2 : ContDiff ℝ 2 v) (hv0 : ∀ x, 0 <= v x)
  (hL : ∀ x, ρ < ‖x - 0‖ -> Qp v x <= v x ^ 2)
  (hb : ∀ x, ‖x - 0‖ = ρ -> (lam d - κ) * ρ ^ (-(2 : ℝ)) <= v x) :
  ∀ x : Qc d, ρ <= ‖x - 0‖ ->
    lam d * ‖x - 0‖ ^ (-(2 : ℝ)) - 2 * κ * ρ ^ ss d * ‖x - 0‖ ^ (-Qa d) <= v x := by
 have hk := T11.k_pos hd
 obtain ⟨hp, hp2, -⟩ := H3.Z9 hd
 obtain ⟨k, hkdef⟩ : ∃ k, k = ss d * (3 * Qa d - (d : ℝ)) := ⟨_, rfl⟩
 rw [<- hkdef] at hk hκ
 have hss : ss d = Qa d - 2 := rfl
 have hlam : lam d = 2 * (4 - (d : ℝ)) := rfl
 generalize Qa d = p at *
 generalize ss d = s at *
 generalize lam d = l at *
 obtain ⟨B, hB⟩ : ∃ B, B = (2 * κ) ^ 2 / k := ⟨_, rfl⟩
 have hB0 : 0 <= B := by rw [hB]; positivity
 have hBk : B * k = (2 * κ) ^ 2 := by rw [hB]; field_simp
 have hBκ : B <= κ := by
  rw [hB, WY hk]
  nlinarith
 obtain ⟨E, hE⟩ : ∃ E, E = ρ ^ s := ⟨_, rfl⟩
 have hE0 : 0 <= E := by rw [hE]; positivity
 rw [<- hE]
 intro x hx
 have key := gen hρ hc2 hv0 hL l (-(2 * κ * E)) (B * E ^ 2) 2 p (2 * p - 2) (by norm_num) (by linarith) (by linarith) ?_ ?_ x hx
 · have h2 : 0 <= B * E ^ 2 * ‖x - 0‖ ^ (-(2 * p - 2)) := by positivity
   linarith
 · intro N hN
   have hpos : 0 < N := by linarith
   have e1 : N ^ (-(2 : ℝ) - 2) = (N ^ (-(2 : ℝ))) ^ 2 := by
      rw [sq, <- Qm hpos]
      norm_num
   have e2 : N ^ (-p - 2) = N ^ (-p) * N ^ (-(2 : ℝ)) := by
      rw [<- Qm hpos]
      congr 1
   have e3 : N ^ (-(2 * p - 2) - 2) = N ^ (-(2 * p - 2)) * N ^ (-(2 : ℝ)) := by
      rw [<- Qm hpos]
      congr 1
   have e4 : N ^ (-(2 * p - 2)) * N ^ (-(2 : ℝ)) = (N ^ (-p)) ^ 2 := by
      rw [sq, <- Qm hpos, <- Qm hpos]
      congr 1
      ring
   have e5 : E * N ^ (-(2 * p - 2)) <= N ^ (-p) := by
      have h1 : E <= N ^ s := by
       rw [hE]
       exact QP hρ.le hN.le (by linarith)
      calc E * N ^ (-(2 * p - 2)) <= N ^ s * N ^ (-(2 * p - 2)) := Qd h1 (by positivity)
       _ = N ^ (-p) := by
           rw [<- Qm hpos]
           congr 1
           rw [hss]
           ring
   have c1' : 2 * (2 + 2 - (d : ℝ)) = l := by rw [hlam]; ring
   have c2 : p * (p + 2 - (d : ℝ)) = 2 * l := by rw [hp, hlam]; ring
   have c3 : (2 * p - 2) * (2 * p - 2 + 2 - (d : ℝ)) = 2 * l + k := by rw [<- c2, hkdef, hss]; ring
   rw [e1, e2, e3, c1', c2, c3]
   exact T16.jp e4 e5 hE0 (by positivity) (by positivity) hB0 (by linarith) hBk
 · intro y hy
   have b1 : E * ρ ^ (-p) = ρ ^ (-(2 : ℝ)) := by
      rw [hE, <- Qm hρ]
      congr 1
      rw [hss]
      ring
   have b2 : E ^ 2 * ρ ^ (-(2 * p - 2)) = ρ ^ (-(2 : ℝ)) := by
      rw [hE, sq, <- Qm hρ, <- Qm hρ]
      congr 1
      rw [hss]
      ring
   have b3 : B * ρ ^ (-(2 : ℝ)) <= κ * ρ ^ (-(2 : ℝ)) := Qd hBκ (by positivity)
   have b4 : l * ρ ^ (-(2 : ℝ)) + -(2 * κ * E) * ρ ^ (-p) + B * E ^ 2 * ρ ^ (-(2 * p - 2)) = (l - 2 * κ + B) * ρ ^ (-(2 : ℝ)) := by linear_combination (-(2 * κ)) * b1 + B * b2
   have b5 := hb y hy
   rw [b4]
   linarith
lemma VA (hd : d = 2 ∨ d = 3) {c ρ : ℝ} (hc : 0 < c) (hρ : 0 < ρ) :
  ∃ C : ℝ, 0 <= C /\ ∀ v : Qc d -> ℝ, ContDiff ℝ 2 v -> (∀ x, 0 <= v x) ->
    (∀ x, ρ < ‖x‖ -> Qp v x <= v x ^ 2) -> (∀ x, ‖x‖ = ρ -> c <= v x) ->
    ∀ y : Qc d, ρ <= ‖y‖ ->
      lam d / ‖y‖ ^ 2 - C * ‖y‖ ^ (-Qa d) <= v y := by
 have hd2 : (2 : ℝ) <= d := by rcases hd with rfl | rfl <;> norm_num
 have hd3 : (d : ℝ) <= 3 := by rcases hd with rfl | rfl <;> norm_num
 have hlam := jz hd
 have hlam4 : lam d <= 4 := by unfold lam; linarith
 have hk := T11.k_pos hd
 have hs := ssp hd
 obtain ⟨r, hrρ⟩ : ∃ r : ℝ, 2 * r = ρ := ⟨ρ / 2, by ring⟩
 have hr : 0 < r := by linarith
 obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = min (c * ρ ^ 2) (lam d) := ⟨_, rfl⟩
 have hμ0 : 0 < μ := by rw [hμ]; exact lt_min (by positivity) hlam
 have hμ1 : μ <= c * ρ ^ 2 := by rw [hμ]; exact min_le_left _ _
 have hμ2 : μ <= lam d := by rw [hμ]; exact min_le_right _ _
 obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = μ / 5 := ⟨_, rfl⟩
 have hτ0 : 0 < τ := by rw [hτ]; positivity
 have hτ1 : τ <= 1 := by linarith
 have hτμ : τ * (6 - (d : ℝ)) + τ ^ 2 <= μ := by nlinarith
 obtain ⟨K, hK2, hK⟩ := T16.UT hlam hμ0.le hτ0 hk
 have hK0 : 0 < K := by linarith
 obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = (lam d - μ) * (2 / K) ^ τ := ⟨_, rfl⟩
 rw [<- hκ] at hK
 have hκ0 : 0 <= κ := by
  rw [hκ]
  exact Qk (by linarith) (by positivity)
 have hKr : 0 < K * r := by positivity
 refine ⟨(lam d + 2 * κ) * (K * r) ^ ss d, by positivity, ?_⟩
 intro v hc2 hv0 hL hsph y hy
 have hpos : 0 < ‖y‖ := by linarith
 have hlow2 := kr hr hμ2 hτ0 hτμ hc2 hv0
  (fun x hx => hL x (by rw [sub_zero] at hx; linarith)) (fun z hz => by
      refine le_trans ?_ (hsph z (by rw [sub_zero] at hz; linarith))
      rw [<- H3.Yr _ _ (by linarith), hrρ, WY (by positivity)]
      exact hμ1)
 have hX : 0 <= (K * r) ^ ss d * ‖y‖ ^ (-Qa d) := by positivity
 rw [H3.Yr _ _ hpos.le]
 have h1 : 0 <= lam d * ((K * r) ^ ss d * ‖y‖ ^ (-Qa d)) := by positivity
 have h2 : 0 <= 2 * κ * ((K * r) ^ ss d * ‖y‖ ^ (-Qa d)) := by positivity
 rcases le_total (K * r) ‖y‖ with h | h
 · have h3 := ks hd hKr hκ0 hK hc2 hv0
      (fun x hx => hL x (by rw [sub_zero] at hx; nlinarith)) (fun z hz => by
      have h4 := hlow2 z (by rw [hz]; nlinarith)
      rw [hz] at h4
      have h5 : (2 * r) ^ τ * (K * r) ^ (-τ) = (2 / K) ^ τ := by
       rw [QJ hKr.le, <- WE, <- WX (by linarith) hKr.le, mul_div_mul_right _ _ hr.ne']
      rw [h5, <- hκ] at h4
      exact h4) y (by rw [sub_zero]; exact h)
   rw [sub_zero] at h3
   linarith
 · have h3 := hv0 y
   have h4 : ‖y‖ ^ (-(2 : ℝ)) = ‖y‖ ^ ss d * ‖y‖ ^ (-Qa d) := by
      rw [<- Qm hpos]
      congr 1
      unfold ss
      ring
   have h5 : ‖y‖ ^ ss d <= (K * r) ^ ss d := QP hpos.le h hs.le
   have h6 : ‖y‖ ^ (-(2 : ℝ)) <= (K * r) ^ ss d * ‖y‖ ^ (-Qa d) := by
      rw [h4]
      exact Qd h5 (by positivity)
   have h7 := Qb h6 hlam.le
   change lam d * ‖y‖ ^ (-(2 : ℝ)) - _ <= v y
   linarith
lemma J2 (n x : Qc d) (i : Fin d) : Qr i (fun y => innerSL ℝ n y) x = n i := by rw [H2.Yc ((innerSL ℝ n).hasFDerivAt), H3.YG]
lemma Xo (n x : Qc d) : Qp (fun y => innerSL ℝ n y) x = 0 := by
 unfold Qp
 refine KD fun i _ => ?_
 rw [show Qr i (fun y => innerSL ℝ n y) = fun _ => n i from funext fun y => J2 n y i]
 unfold Qr
 simp
lemma Xm (n x : Qc d) : ∑ i, n i * x i = innerSL ℝ n x := by
 rw [innerSL_apply_apply, PiLp.inner_apply]
 exact Qz rfl fun i _ => by simp [mul_comm]
lemma Jj (n x : Qc d) : ContDiffAt ℝ 2 (fun y => innerSL ℝ n y) x := (innerSL ℝ n).contDiff.contDiffAt
lemma Jp (t : ℝ) {x : Qc d} (hx : x ≠ 0) : ContDiffAt ℝ 2 (fun y : Qc d => ‖y‖ ^ t) x := by simpa only [sub_zero] using H3.Z8 0 t hx
lemma qR (t : ℝ) {x : Qc d} (hx : x ≠ 0) (i : Fin d) : Qr i (fun y : Qc d => ‖y‖ ^ t) x = t * ‖x‖ ^ (t - 2) * x i := by simpa only [sub_zero, PiLp.zero_apply] using H3.JE 0 t hx i
lemma VX (t : ℝ) {x : Qc d} (hx : x ≠ 0) : Qp (fun y : Qc d => ‖y‖ ^ t) x = t * (t + (d : ℝ) - 2) * ‖x‖ ^ (t - 2) := by simpa only [sub_zero] using H3.YD 0 t hx
lemma jA (n : Qc d) (t : ℝ) {x : Qc d} (hx : x ≠ 0) :
  Qp (fun y => innerSL ℝ n y * ‖y‖ ^ t) x = t * (t + (d : ℝ)) * (innerSL ℝ n x * ‖x‖ ^ (t - 2)) := by
 rw [Xs (Jj n x) (Jp t hx), Xo, VX t hx]
 have h : ∑ i, Qr i (fun y => innerSL ℝ n y) x * Qr i (fun y : Qc d => ‖y‖ ^ t) x = t * ‖x‖ ^ (t - 2) * innerSL ℝ n x := by
  rw [<- Xm, QM]
  refine Qz rfl fun i _ => ?_
  rw [J2, qR t hx]
  ring
 rw [h]
 ring
lemma jX {n : Qc d} (hn : ‖n‖ = 1) (t : ℝ) {x : Qc d} (hx : x ≠ 0) :
  Qp (fun y => innerSL ℝ n y * (innerSL ℝ n y * ‖y‖ ^ t)) x = 2 * ‖x‖ ^ t + t * (t + (d : ℝ) + 2) * (innerSL ℝ n x ^ 2 * ‖x‖ ^ (t - 2)) := by
 have hp := Jp t hx
 rw [Xs (Jj n x) ((Jj n x).mul hp), Xo, jA n t hx]
 have h : ∑ i, Qr i (fun y => innerSL ℝ n y) x * Qr i (fun y => innerSL ℝ n y * ‖y‖ ^ t) x = innerSL ℝ n x * (t * ‖x‖ ^ (t - 2)) * (∑ i, n i * x i) + ‖x‖ ^ t * ∑ i, n i * n i := by
  rw [QM, QM, <- Wy]
  refine Qz rfl fun i _ => ?_
  rw [YS ((Jj n x).differentiableAt (by norm_num)) (hp.differentiableAt (by norm_num)), J2, qR t hx]
  ring
 rw [h, Xm, Xm, innerSL_apply_apply ℝ n n, real_inner_self_eq_norm_sq, hn]
 ring
def ang (M : ℝ) (n x : Qc d) : ℝ :=
 1 * (M / 4 * ‖x‖ ^ (-(Qa d + sg))
   + M * (innerSL ℝ n x * ‖x‖ ^ (-(Qa d + sg) - 1)))
   + (-(M / 4)) * (innerSL ℝ n x * (innerSL ℝ n x * ‖x‖ ^ (-(Qa d + sg) - 2)))
lemma kC (hd : d = 2 ∨ d = 3) {p w : ℝ} (hp3 : p < 3)
  (hp : p * (p + 2 - (d : ℝ)) = 2 * lam d) (h0 : 0 <= w) (h1 : w <= 1) :
  1 / 4 * ((p + sg) * (p + sg + 2 - d)) + (p + sg + 1) * (p + sg + 1 - d) * w
    - 1 / 4 * (2 + (p + sg + 2) * (p + sg - d) * w ^ 2)
    <= 2 * lam d * (1 / 4 + w - 1 / 4 * w ^ 2) - 1 / 10 := by
 rcases hd with rfl | rfl
 · norm_num [lam] at hp ⊢
   have e : p ^ 2 = 8 := by linarith
   have hp0 : 0 <= (3 - p) * (1 / 4 + w - 1 / 4 * w ^ 2) := Qk (by linarith) (by nlinarith)
   unfold sg
   nlinarith [Qk h0 (Wz.2 h1)]
 · norm_num [lam] at hp ⊢
   have e : p ^ 2 = p + 4 := by linarith
   have hp0 : 0 <= (3 - p) * (1 / 4 + w - 1 / 4 * w ^ 2) := Qk (by linarith) (by nlinarith)
   unfold sg
   nlinarith [Qk h0 (Wz.2 h1)]
lemma Vo (M : ℝ) (n : Qc d) {x : Qc d} (hx : x ≠ 0) : ContDiffAt ℝ 2 (ang M n) x :=
 (Qu.mul ((Qu.mul (Jp _ hx)).add (Qu.mul ((Jj n x).mul (Jp _ hx))))).add (Qu.mul ((Jj n x).mul ((Jj n x).mul (Jp _ hx))))
lemma qK (M : ℝ) (n : Qc d) {x : Qc d} (hx : x ≠ 0) :
  ang M n x = M * ‖x‖ ^ (-(Qa d + sg)) * (1 / 4 + innerSL ℝ n x / ‖x‖ - 1 / 4 * (innerSL ℝ n x / ‖x‖) ^ 2) := by
 have hN := Wt.mpr hx
 unfold ang
 rw [WV hN, WV hN, W6, Wb]
 field_simp
 ring
lemma om {n : Qc d} (hn : ‖n‖ = 1) {x : Qc d} (hx : x ≠ 0) (h : 0 <= innerSL ℝ n x) : 0 <= innerSL ℝ n x / ‖x‖ /\ innerSL ℝ n x / ‖x‖ <= 1 := by
 have hN := Wt.mpr hx
 refine ⟨by positivity, (div_le_one hN).2 ?_⟩
 have := real_inner_le_norm n x
 rw [hn, one_mul] at this
 exact this
lemma kD (hd : d = 2 ∨ d = 3) {M : ℝ} (hM : 0 <= M) {n : Qc d} (hn : ‖n‖ = 1)
  {x : Qc d} (hx : x ≠ 0) (h : 0 <= innerSL ℝ n x) :
  Qp (ang M n) x <= Mass.pot x * ang M n x - M / 10 * ‖x‖ ^ (-(Qa d + sg) - 2) := by
 have hN := Wt.mpr hx
 obtain ⟨hw0, hw1⟩ := om hn hx h
 obtain ⟨hp, -, hp3⟩ := Uu hd
 have key := kC hd hp3 hp hw0 hw1
 have e : Qp (ang M n) x = M * ‖x‖ ^ (-(Qa d + sg) - 2) *
      (1 / 4 * ((Qa d + sg) * (Qa d + sg + 2 - d))
      + (Qa d + sg + 1) * (Qa d + sg + 1 - d) * (innerSL ℝ n x / ‖x‖)
      - 1 / 4 * (2 + (Qa d + sg + 2) * (Qa d + sg - d)
        * (innerSL ℝ n x / ‖x‖) ^ 2)) := by
  unfold ang
  rw [H3.Yd ((Qu.mul (Jp _ hx)).add
      (Qu.mul ((Jj n x).mul (Jp _ hx))))
      ((Jj n x).mul ((Jj n x).mul (Jp _ hx))), H3.Yd (Jp _ hx) ((Jj n x).mul (Jp _ hx)), VX _ hx, jA n _ hx, jX hn _ hx, show -(Qa d + sg) - 1 - 2 = -(Qa d + sg) - 2 - 1 by ring,
      WV hN (-(Qa d + sg) - 2) 1,
      WV hN (-(Qa d + sg) - 2) 2, W6, Wb]
  field_simp
  ring
 have e2 : Mass.pot x * ang M n x = M * ‖x‖ ^ (-(Qa d + sg) - 2) * (2 * lam d * (1 / 4 + innerSL ℝ n x / ‖x‖ - 1 / 4 * (innerSL ℝ n x / ‖x‖) ^ 2)) := by
  rw [qK M n hx, WV hN (-(Qa d + sg)) 2, Wb]
  unfold Mass.pot
  ring
 rw [e, e2]
 have hE : 0 <= M * ‖x‖ ^ (-(Qa d + sg) - 2) := by positivity
 have := Qb key hE
 linarith
lemma Vn {M : ℝ} (hM : 0 <= M) {n : Qc d} (hn : ‖n‖ = 1)
  {x : Qc d} (hx : x ≠ 0) (h : 0 <= innerSL ℝ n x) :
  M / 4 * ‖x‖ ^ (-(Qa d + sg)) <= ang M n x /\
    ang M n x <= 2 * M * ‖x‖ ^ (-(Qa d + sg)) := by
 obtain ⟨hw0, hw1⟩ := om hn hx h
 have hE : 0 <= M * ‖x‖ ^ (-(Qa d + sg)) := by positivity
 rw [qK M n hx]
 have h1 : 0 <= innerSL ℝ n x / ‖x‖ - 1 / 4 * (innerSL ℝ n x / ‖x‖) ^ 2 := by nlinarith
 have h2 : 1 / 4 + innerSL ℝ n x / ‖x‖ - 1 / 4 * (innerSL ℝ n x / ‖x‖) ^ 2 <= 2 := by nlinarith [QK (innerSL ℝ n x / ‖x‖)]
 have h3 := Qk hE h1
 have h4 := Qb h2 hE
 constructor <;> linarith
lemma jW (hd : d = 2 ∨ d = 3) {K C ρ M : ℝ} (hK : 0 <= K) (hρ : 1 <= ρ)
  (hM1 : 20 * K <= M) (hM2 : 4 * C * ρ ^ (Qa d + sg) <= M) (hC : 0 <= C)
  {D : Qc d -> ℝ} (hc : ContDiff ℝ 2 D)
  (hi : Qq D (Qn (Qc d)) (𝓝 0)) (h0 : ∀ y, 0 <= D y)
  (hb : ∀ y, ‖y‖ = ρ -> D y <= C)
  (hl : ∀ y, ρ < ‖y‖ -> |Qp D y - Mass.pot y * D y| <= K * (‖y‖ ^ (-Qa d)) ^ 2)
  (A : Qc d ≃ₗᵢ[ℝ] Qc d) {n : Qc d} (hn : ‖n‖ = 1)
  (hA : ∀ z, innerSL ℝ n z = 0 -> A z = z) {y : Qc d} (hy : ρ <= ‖y‖)
  (hny : 0 <= innerSL ℝ n y) :
  D y - D (A y) <= 2 * M * ‖y‖ ^ (-(Qa d + sg)) := by
 have hM : 0 <= M := by linarith
 have hρ0 : 0 < ρ := by linarith
 have hne : ∀ x : Qc d, ρ <= ‖x‖ -> x ≠ 0 := fun x hx => Wt.mp (by linarith)
 have ea : (fun x => D ((1 : ℝ) • A (x - 0))) = fun x => D (A x) := by funext x; rw [one_smul, sub_zero]
 have hcA : ContDiff ℝ 2 (fun x => D (A x)) := by rw [<- ea]; exact H6.Yp hc A 1 0
 have hLA : ∀ x, Qp (fun x => D (A x)) x = Qp D (A x) := by
  intro x
  have h := H6.Ji hc A 1 0 x
  rw [ea, one_smul, sub_zero, one_pow, one_mul] at h
  exact h
 have hU : IsOpen {x : Qc d | ρ < ‖x‖ /\ 0 < innerSL ℝ n x} :=
  (isOpen_lt QN continuous_norm).inter (isOpen_lt QN (innerSL ℝ n).continuous)
 have hF : IsClosed {x : Qc d | ρ <= ‖x‖ /\ 0 <= innerSL ℝ n x} :=
  (isClosed_le QN continuous_norm).inter (isClosed_le QN (innerSL ℝ n).continuous)
 have hang0 : ∀ x : Qc d, ρ <= ‖x‖ -> 0 <= innerSL ℝ n x -> 0 <= ang M n x := fun x h1 h2 => le_trans (by positivity) (Vn hM hn (hne x h1) h2).1
 have key := lcc hU hF (fun x hx => ⟨hx.1.le, hx.2.le⟩)
  (G := fun x => D x - D (A x)) (B := ang M n) (W := Mass.pot)
  (S := fun x => 2 * K * (‖x‖ ^ (-Qa d)) ^ 2)
  (fun x _ => hc.contDiffAt.sub hcA.contDiffAt) (fun x hx => Vo M n (hne x hx.1))
  ?_ ?_ ?_ ?_ ?_ y ⟨hy, hny⟩
 · exact key.trans (Vn hM hn (hne y hy) hny).2
 · rintro x ⟨h1, -⟩
   have h2 : 0 < ‖x‖ := by linarith
   have hl := jz hd
   unfold Mass.pot; positivity
 · rintro x ⟨h1, -⟩ -
   have h2 := abs_le.mp (hl x h1)
   have h3 := abs_le.mp (hl (A x) (by rw [A.norm_map]; exact h1))
   have e : Mass.pot (A x) = Mass.pot x := by unfold Mass.pot; rw [A.norm_map]
   rw [e, A.norm_map] at h3
   rw [H2.Yt hc.contDiffAt hcA.contDiffAt, hLA]
   linarith
 · rintro x ⟨h1, h2⟩
   refine (kD hd hM hn (hne x h1.le) h2.le).trans (sub_le_sub_left ?_ _)
   have hx1 : 1 <= ‖x‖ := by linarith
   have hx0 : 0 < ‖x‖ := by linarith
   have e : (‖x‖ ^ (-Qa d)) ^ 2 <= ‖x‖ ^ (-(Qa d + sg) - 2) := by
      rw [sq, <- Qm hx0]
      refine QY hx1 ?_
      have := (Uu hd).2.1
      unfold sg
      linarith
   calc 2 * K * (‖x‖ ^ (-Qa d)) ^ 2
       <= 2 * K * ‖x‖ ^ (-(Qa d + sg) - 2) :=
         Qb e (by linarith)
      _ <= M / 10 * ‖x‖ ^ (-(Qa d + sg) - 2) :=
          Qd (by linarith) (by positivity)
 · rintro x ⟨h1, h2⟩ hx
   rcases h2.eq_or_lt with h | h
   · rw [hA x h.symm, sub_self]
     exact hang0 x h1 h2
   · have h3 : ‖x‖ = ρ := le_antisymm (not_lt.mp fun h' => hx ⟨h', h⟩) h1
     refine le_trans ?_ (Vn hM hn (hne x h1) h2).1
     have h4 := hb x h3
     have h5 := h0 (A x)
     have h6 : ρ ^ (Qa d + sg) * ρ ^ (-(Qa d + sg)) = 1 := by rw [<- Qm hρ0, add_neg_cancel, W0]
     have h7 := Qd hM2 (by positivity : 0 <= ρ ^ (-(Qa d + sg)))
     rw [h3]
     have h8 : 4 * C * ρ ^ (Qa d + sg) * ρ ^ (-(Qa d + sg)) = 4 * C := by rw [QG, h6, mul_one]
     linarith
 · intro ε hε
   filter_upwards [hi.eventually_lt_const hε] with x hx hxF
   have h1 := h0 (A x)
   have h2 := hang0 x hxF.1 hxF.2
   linarith
lemma kE (hd : d = 2 ∨ d = 3) {K C ρ M : ℝ} (hK : 0 <= K) (hρ : 1 <= ρ)
  (hM1 : 20 * K <= M) (hM2 : 4 * C * ρ ^ (Qa d + sg) <= M) (hC : 0 <= C)
  {D : Qc d -> ℝ} (hc : ContDiff ℝ 2 D)
  (hi : Qq D (Qn (Qc d)) (𝓝 0)) (h0 : ∀ y, 0 <= D y)
  (hb : ∀ y, ‖y‖ = ρ -> D y <= C)
  (hl : ∀ y, ρ < ‖y‖ -> |Qp D y - Mass.pot y * D y| <= K * (‖y‖ ^ (-Qa d)) ^ 2)
  {y z : Qc d} (hy : ρ <= ‖y‖) (hz : ‖y‖ = ‖z‖) :
  D y - D z <= 2 * M * ‖y‖ ^ (-(Qa d + sg)) := by
 have hM : 0 <= M := by linarith
 by_cases he : y = z
 · rw [he, sub_self]; positivity
 have hn0 : 0 < ‖y - z‖ := Wt.mpr (sub_ne_zero.mpr he)
 have h := jW hd hK hρ hM1 hM2 hC hc hi h0 hb hl ((ℝ ∙ (y - z))ᗮ.reflection)
  (n := ‖y - z‖⁻¹ • (y - z)) (by rw [WD, norm_inv, norm_norm, inv_mul_cancel₀ hn0.ne'])
  ?_ hy ?_
 · rwa [Submodule.reflection_sub hz] at h
 · intro x hx
   apply Submodule.reflection_mem_subspace_eq_self
   rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
   rw [innerSL_apply_apply, real_inner_smul_left] at hx
   exact (mul_eq_zero.mp hx).resolve_left (Kj.mpr hn0).ne'
 · rw [innerSL_apply_apply, real_inner_smul_left, inner_sub_left, real_inner_self_eq_norm_sq]
   have h1 := real_inner_le_norm z y
   rw [<- hz] at h1
   exact Qk (Kj.mpr hn0).le (by nlinarith)
lemma zf (hd : d = 2 ∨ d = 3) {Q M ρ : ℝ} (hQ : 0 <= Q) (hρ : 1 <= ρ)
  {D : Qc d -> ℝ} (hc : ContDiff ℝ 2 D)
  (hi : Qq D (Qn (Qc d)) (𝓝 0))
  (hl : ∀ y, ρ < ‖y‖ ->
      |Qp D y - Mass.pot y * D y| <= Q * Mass.gap d * (‖y‖ ^ (-Qa d)) ^ 2)
  (ha : ∀ y z : Qc d, ρ <= ‖y‖ -> ‖y‖ = ‖z‖ -> D y - D z <= M * ‖y‖ ^ (-(Qa d + sg)))
  {x y : Qc d} (hx : ρ <= ‖x‖) (hy : ‖x‖ <= ‖y‖) :
  |D y * ‖y‖ ^ Qa d - D x * ‖x‖ ^ Qa d| <= (M + Q) * ‖x‖ ^ (-sg) := by
 have hx0 : 0 < ‖x‖ := by linarith
 have hy0 : 0 < ‖y‖ := hx0.trans_le hy
 have hinv : ∀ z : Qc d, 0 < ‖z‖ -> ‖z‖ ^ Qa d * ‖z‖ ^ (-Qa d) = 1 := fun z hz => by rw [<- Qm hz, add_neg_cancel, W0]
 have hq : ‖x‖ ^ (-(Qa d + sg)) = ‖x‖ ^ (-sg) * ‖x‖ ^ (-Qa d) := by rw [<- Qm hx0]; congr 1; ring
 have hsg : ‖x‖ ^ (-ss d) <= ‖x‖ ^ (-sg) := by
  refine QY (by linarith) ?_
  have := (Uu hd).2.1
  unfold sg ss
  linarith
 have hQs := Qb hsg hQ
 have hpx : 0 < ‖x‖ ^ (-Qa d) := by positivity
 have hpy : 0 < ‖y‖ ^ (-Qa d) := by positivity
 have hsy : 0 <= Q * ‖y‖ ^ (-ss d) := by positivity
 have eDx : D x = D x * ‖x‖ ^ Qa d * ‖x‖ ^ (-Qa d) := by rw [QG, hinv x hx0, mul_one]
 have eDy : D y = D y * ‖y‖ ^ Qa d * ‖y‖ ^ (-Qa d) := by rw [QG, hinv y hy0, mul_one]
 have hne : ∀ z : Qc d, ‖x‖ <= ‖z‖ -> z ≠ 0 := fun z hz => Wt.mp (hx0.trans_le hz)
 rw [abs_le]
 constructor
 · have h := Mass.XB hd hx0
      (G := Mass.bar (D x * ‖x‖ ^ Qa d - M * ‖x‖ ^ (-sg) - Q * ‖x‖ ^ (-ss d)) Q)
      (B := D) (fun z hz => Mass.Jy (hne z hz) _ _) (fun _ _ => hc.contDiffAt)
      (Mass.JR hd _ _) hi ?_ ?_ y hy
   · rw [Mass.J1 _ _ hy0] at h
     have h1 : (D x * ‖x‖ ^ Qa d - M * ‖x‖ ^ (-sg) - Q * ‖x‖ ^ (-ss d) + Q * ‖y‖ ^ (-ss d)) * ‖y‖ ^ (-Qa d) <= D y * ‖y‖ ^ Qa d * ‖y‖ ^ (-Qa d) := h.trans eDy.le
     have h2 := le_of_mul_le_mul_right h1 hpy
     linarith
   · intro z hz
     rw [Mass.Xz hd _ _ (hne z hz.le), add_sub_cancel_left]
     exact (abs_le.mp (hl z (hx.trans_lt hz))).2
   · intro z hz
     rw [Mass.J1 _ _ (by rw [hz]; exact hx0), hz]
     have h1 := ha x z hx hz.symm
     rw [hq] at h1
     calc _ = D x * ‖x‖ ^ Qa d * ‖x‖ ^ (-Qa d) - M * (‖x‖ ^ (-sg) * ‖x‖ ^ (-Qa d)) := by ring
       _ <= D z := by rw [<- eDx]; linarith
 · have h := Mass.XB hd hx0
      (B := Mass.bar (D x * ‖x‖ ^ Qa d + M * ‖x‖ ^ (-sg) + Q * ‖x‖ ^ (-ss d)) (-Q))
      (G := D) (fun _ _ => hc.contDiffAt) (fun z hz => Mass.Jy (hne z hz) _ _)
      hi (Mass.JR hd _ _) ?_ ?_ y hy
   · rw [Mass.J1 _ _ hy0] at h
     have h1 := eDy.symm.le.trans h
     have h2 := le_of_mul_le_mul_right h1 hpy
     linarith
   · intro z hz
     rw [Mass.Xz hd _ _ (hne z hz.le), add_sub_cancel_left]
     have := (abs_le.mp (hl z (hx.trans_lt hz))).1
     linarith
   · intro z hz
     rw [Mass.J1 _ _ (by rw [hz]; exact hx0), hz]
     have h1 := ha z x (by rw [hz]; exact hx) hz
     rw [hz, hq] at h1
     calc D z <= D x * ‖x‖ ^ Qa d * ‖x‖ ^ (-Qa d) + M * (‖x‖ ^ (-sg) * ‖x‖ ^ (-Qa d)) := by rw [<- eDx]; linarith
       _ = _ := by ring
lemma jr (hd : d = 2 ∨ d = 3) {M C ρ : ℝ} (hρ : 1 <= ρ) {D : Qc d -> ℝ}
  (h0 : ∀ y, 0 <= D y) (hu : ∀ y, ρ <= ‖y‖ -> D y <= C * ‖y‖ ^ (-Qa d))
  (hz : ∀ x y : Qc d, ρ <= ‖x‖ -> ‖x‖ <= ‖y‖ ->
      |D y * ‖y‖ ^ Qa d - D x * ‖x‖ ^ Qa d| <= M * ‖x‖ ^ (-sg)) :
  ∃ H : ℝ, 0 <= H /\ H <= C /\ ∀ y, ρ <= ‖y‖ ->
    |D y - H * ‖y‖ ^ (-Qa d)| <= M * ‖y‖ ^ (-(Qa d + sg)) := by
 obtain ⟨e, he⟩ := T11.Xf hd
 have hinv : ∀ z : Qc d, 0 < ‖z‖ -> ‖z‖ ^ Qa d * ‖z‖ ^ (-Qa d) = 1 := fun z hz => by rw [<- Qm hz, add_neg_cancel, W0]
 have hN : ∀ n : ℕ, ‖(ρ + (n : ℝ)) • e‖ = ρ + n := fun n => by rw [WD, he, mul_one, Qx (by positivity)]
 have hN1 : ∀ n : ℕ, ρ <= ‖(ρ + (n : ℝ)) • e‖ := fun n => by rw [hN]; exact Wu (by positivity)
 let Z : ℕ -> ℝ := fun n => D ((ρ + (n : ℝ)) • e) * ‖(ρ + (n : ℝ)) • e‖ ^ Qa d
 have ht : Qq (fun n : ℕ => ρ + (n : ℝ)) atTop atTop := tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
 have hsg : 0 < sg := by norm_num [sg]
 have hcs : CauchySeq Z := by
  refine cauchySeq_of_le_tendsto_0' (fun n => M * (ρ + (n : ℝ)) ^ (-sg)) ?_ ?_
  · intro n m hnm
    have h := hz ((ρ + (n : ℝ)) • e) ((ρ + (m : ℝ)) • e) (hN1 n)
       (by rw [hN, hN]; have : (n : ℝ) <= m := by exact_mod_cast hnm
           linarith)
    rw [dist_comm, Real.dist_eq]
    calc _ <= _ := h
       _ = _ := by rw [hN]
  · have := ((WG hsg).comp ht).const_mul M
    rw [mul_zero] at this
    exact this
 obtain ⟨H, hH⟩ := cauchySeq_tendsto_of_complete hcs
 refine ⟨H, ge_of_tendsto' hH fun n => ?_, le_of_tendsto' hH fun n => ?_, ?_⟩
 · exact Qk (h0 _) (by positivity)
 · have hp : 0 < ‖(ρ + (n : ℝ)) • e‖ := by have := hN1 n; linarith
   have h1 := Qd (hu _ (hN1 n)) (by positivity : 0 <= ‖(ρ + (n : ℝ)) • e‖ ^ Qa d)
   rw [QG, mul_comm (‖_‖ ^ (-Qa d)), hinv _ hp, mul_one] at h1
   exact h1
 · intro y hy
   have hy0 : 0 < ‖y‖ := by linarith
   have h1 : |H - D y * ‖y‖ ^ Qa d| <= M * ‖y‖ ^ (-sg) := by
      refine le_of_tendsto (hH.sub_const _).abs ?_
      filter_upwards [ht.eventually_ge_atTop ‖y‖] with n hn
      exact hz y _ hy (by rw [hN]; exact hn)
   have h2 := Qd h1 (by positivity : 0 <= ‖y‖ ^ (-Qa d))
   rw [<- QX (by positivity : 0 <= ‖y‖ ^ (-Qa d)), <- abs_mul, QX (by positivity : 0 <= ‖y‖ ^ (-Qa d)), sub_mul, QG, hinv y hy0, mul_one, abs_sub_comm, QG, <- Qm hy0] at h2
   rw [neg_add, add_comm (-Qa d)]
   exact h2
lemma kT {l N P v D a E : ℝ} (hP : 0 <= P) (hE : 0 <= E) (hD0 : 0 <= D) (hD : D <= E * P)
  (h1 : l / N ^ 2 - E * P <= v) (h2 : v <= l / N ^ 2 + E * P)
  (h3 : 2 * v * D - D ^ 2 <= a) (h4 : a <= 2 * v * D) :
  |a - 2 * (l / N ^ 2) * D| <= 3 * E ^ 2 * P ^ 2 := by
 have hEP : 0 <= E * P := Qk hE hP
 have a1 : (v - l / N ^ 2) * D <= (E * P) * (E * P) := (Qd (by linarith) hD0).trans (Qb hD hEP)
 have a2 : (l / N ^ 2 - v) * D <= (E * P) * (E * P) := (Qd (by linarith) hD0).trans (Qb hD hEP)
 have a3 : D ^ 2 <= (E * P) ^ 2 := Ws hD0 hD 2
 rw [abs_le]
 constructor <;> nlinarith
theorem X7 (hd : d = 2 ∨ d = 3) {c ρ : ℝ} (hc : 0 < c) (hρ : 2 <= ρ) :
  ∃ C κ : ℝ, 0 < C /\ 1 <= κ /\ ∀ f v D : Qc d -> ℝ, Yf f ->
    (∀ y, y ∉ Qe 0 1 -> f y = 0) -> Sol f v -> ContDiff ℝ 2 D ->
    Qq D (Qn (Qc d)) (𝓝 0) -> (∀ y, 0 <= D y /\ D y <= v y) ->
    (∀ y, 1 <= ‖y‖ -> 2 * v y * D y - D y ^ 2 <= Qp D y /\ Qp D y <= 2 * v y * D y) ->
    (∀ y, ‖y‖ = ρ -> c <= v y - D y) -> ∃ H, One C κ H 0 f v D := by
 have hρ0 : 0 < ρ := by linarith
 obtain ⟨C1, hC1, hlow⟩ := VA hd hc hρ0
 have hC0 := T11.C0_pos d
 obtain ⟨E, hE⟩ : ∃ E, E = T11.C0 d + C1 := ⟨_, rfl⟩
 have hE0 : 0 < E := by rw [hE]; linarith
 have hg : 0 < Mass.gap d := T11.k_pos hd
 obtain ⟨M, hM⟩ : ∃ M, M = 20 * (3 * E ^ 2) + 4 * E * ρ ^ (Qa d + sg) := ⟨_, rfl⟩
 have hM0 : 0 <= M := by rw [hM]; positivity
 obtain ⟨Q, hQ⟩ : ∃ Q, Q = 3 * E ^ 2 / Mass.gap d := ⟨_, rfl⟩
 have hQ0 : 0 <= Q := by rw [hQ]; positivity
 have hQg : Q * Mass.gap d = 3 * E ^ 2 := by rw [hQ]; field_simp
 refine ⟨E + (2 * M + Q), ρ, by positivity, by linarith, ?_⟩
 intro f v D hT hf0 hv hcD hiD hD hLD hsph
 have hoff : ∀ x : Qc d, 1 <= ‖x‖ -> f x = 0 := fun x hx => hf0 x (by rw [WA]; exact not_lt.2 hx)
 have hlv : ∀ x : Qc d, 1 <= ‖x‖ -> Qp v x = v x ^ 2 := fun x hx => by rw [hv.2.2.2 x, hoff x hx, mul_zero, sub_zero]
 have hG := hlow (fun x => v x - D x) (hv.1.sub hcD) (fun x => Wz.2 (hD x).2)
  (fun x hx => by
    rw [H2.Yt hv.1.contDiffAt hcD.contDiffAt, hlv x (by linarith)]
    have := (hLD x (by linarith)).1
    linarith) hsph
 have hup : ∀ y : Qc d, ρ <= ‖y‖ -> v y <= lam d / ‖y‖ ^ 2 + T11.C0 d * ‖y‖ ^ (-Qa d) := fun y hy => by
  have h := T11.up hd one_pos hf0 hv y (by rw [sub_zero]; linarith)
  rw [WK, mul_one, sub_zero] at h
  exact h
 have hP : ∀ y : Qc d, 0 <= ‖y‖ ^ (-Qa d) := fun y => by positivity
 have hDu : ∀ y : Qc d, ρ <= ‖y‖ -> D y <= E * ‖y‖ ^ (-Qa d) := fun y hy => by
  have h1 := hG y hy
  have h2 := hup y hy
  rw [hE, add_mul]
  linarith
 have hv1 : ∀ y : Qc d, ρ <= ‖y‖ -> lam d / ‖y‖ ^ 2 - E * ‖y‖ ^ (-Qa d) <= v y := fun y hy => by
  have h1 := hG y hy
  have h2 := (hD y).1
  have h3 := Qk hC0.le (hP y)
  rw [hE, add_mul]
  linarith
 have hv2 : ∀ y : Qc d, ρ <= ‖y‖ -> v y <= lam d / ‖y‖ ^ 2 + E * ‖y‖ ^ (-Qa d) := fun y hy => by
  have h2 := hup y hy
  have h3 := Qk hC1 (hP y)
  rw [hE, add_mul]
  linarith
 have hl : ∀ y : Qc d, ρ < ‖y‖ ->
   |Qp D y - Mass.pot y * D y| <= 3 * E ^ 2 * (‖y‖ ^ (-Qa d)) ^ 2 :=
  fun y hy => kT (hP y) hE0.le (hD y).1 (hDu y hy.le) (hv1 y hy.le) (hv2 y hy.le) (hLD y (by linarith)).1 (hLD y (by linarith)).2
 have hp0 : 0 < Qa d := by linarith [(Uu hd).2.1]
 have hb : ∀ y : Qc d, ‖y‖ = ρ -> D y <= E := fun y hy => by
  refine (hDu y hy.ge).trans (Q4 hE0.le ?_)
  exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
 have hang : ∀ y z : Qc d, ρ <= ‖y‖ -> ‖y‖ = ‖z‖ -> D y - D z <= 2 * M * ‖y‖ ^ (-(Qa d + sg)) := fun y z hy hz =>
  kE hd (by positivity) (by linarith)
   (by rw [hM]; exact Wu (by positivity))
   (by rw [hM]; exact le_add_of_nonneg_left (by positivity)) hE0.le hcD hiD (fun y => (hD y).1)
   hb hl hy hz
 obtain ⟨H, hH0, hHE, hH⟩ := jr hd (by linarith : (1 : ℝ) <= ρ) (fun y => (hD y).1) hDu (fun x y hx hy => zf hd hQ0 (by linarith) hcD hiD (by rw [hQg]; exact hl) hang hx hy)
 have hs := ssp hd
 have hr1 : 1 <= ρ ^ ss d := Zn (by linarith) hs.le
 have hsg : 0 < sg := by norm_num [sg]
 have hr2 : 1 <= ρ ^ (ss d + sg) := Zn (by linarith) (by linarith)
 have hMQ : 0 <= 2 * M + Q := by positivity
 have hbig : ∀ y : Qc d, E * ‖y‖ ^ (-Qa d) <= (E + (2 * M + Q)) * ρ ^ ss d * ‖y‖ ^ (-Qa d) := fun y => by
  refine Qd ?_ (hP y)
  have := Qb hr1 (by linarith : 0 <= E + (2 * M + Q))
  linarith
 refine ⟨H / ρ ^ ss d, ⟨hT, fun y hy => hf0 y fun h => hy ?_, hv, ?_⟩, hcD, hiD, fun y => (hD y).1, by positivity, ?_, ?_, ?_⟩
 · exact QV (by linarith) h
 · intro y hy
   rw [sub_zero] at hy ⊢
   refine le_trans ?_ (hbig y)
   have h1 := hv1 y (by linarith)
   have h2 := hv2 y (by linarith)
   rw [abs_le]
   constructor <;> linarith
 · refine (div_le_self hH0 hr1).trans ?_
   linarith
 · intro y hy
   rw [sub_zero] at hy ⊢
   exact (hDu y (by linarith)).trans (hbig y)
 · intro y hy
   rw [sub_zero] at hy ⊢
   rw [WB _ (by positivity)]
   refine (hH y (by linarith)).trans ?_
   rw [neg_add, <- sub_eq_add_neg]
   refine Qd ?_ (by positivity)
   have := Qb hr2 (by linarith : 0 <= E + (2 * M + Q))
   linarith
lemma qP (x : Qc d) (t K : ℝ) (y z : Qc d) (h : ‖y - x‖ = ‖z - x‖) : K * T11.bt x t y = K * T11.bt x t z := by unfold T11.bt; rw [h]
lemma qg {x y y1 : Qc d} {t R K K' : ℝ} (ht : 0 < t) (hR : t < R) (hK : K <= K')
  {v w : Qc d -> ℝ} (hv : Sol (fun z => K' * T11.bt x t z) v)
  (hw : Sol (fun z => K * T11.bt x t z) w) (h1 : ‖y1 - x‖ = R) (hy : R <= ‖y - x‖) :
  v y - w y <= v y1 - w y1 := by
 have hm : 0 <= v y1 - w y1 := Wz.2 (H4.YJ hw hv (fun z => Qd hK (T11.YE x t z)) y1)
 have hz : ∀ z : Qc d, R < ‖z - x‖ -> T11.bt x t z = 0 := fun z hz => T11.Y4 ht z (by rw [QA]; linarith)
 have key := H3.Yi x (ρ := R) (v := v) (w := fun z => w z + (v y1 - w y1))
  (g := fun _ => 0) (fun z _ => hv.1.contDiffAt)
  (fun z _ => hw.1.contDiffAt.add Qu) (fun z _ => WP (hw.2.1 z) hm)
  (fun z hz' => by
      rw [hv.2.2.2 z]
      simp only [hz z hz', mul_zero, le_refl]) ?_ ?_ ?_ y hy
 · linarith
 · intro z hz'
   have e : Qp (fun z => w z + (v y1 - w y1)) z = Qp w z := by
      have h := H3.Yd (x := z) hw.1.contDiffAt (Qu (c := (1 : ℝ))) 1 (v y1 - w y1)
      rw [H5.YL, mul_zero, add_zero, one_mul] at h
      simpa only [one_mul, mul_one] using h
   rw [e, hw.2.2.2 z]
   simp only [hz z hz', mul_zero, sub_zero]
   exact Ws (hw.2.1 z) (by linarith) 2
 · intro z hz'
   have e1 := T11.rad hv (qP x t K') z y1 (by rw [hz', h1])
   have e2 := T11.rad hw (qP x t K) z y1 (by rw [hz', h1])
   rw [e1, e2]
   linarith
 · intro ε hε
   filter_upwards [hv.2.2.1.eventually_lt_const hε] with z hz'
   have := hw.2.1 z
   linarith
lemma jK (hd : d = 2 ∨ d = 3) {Ω : Type*} [MeasurableSpace Ω] {P : QE Ω}
  [Qi P] {L : Ω -> Qc d -> ℝ} (h : Ql P L) (x : Qc d) {t R η : ℝ}
  (ht : 0 < t) (hR : t < R) (hη : 0 < η) :
  ∃ K0 : ℝ, 0 <= K0 /\ ∀ K, K0 <= K -> ∀ w, Sol (fun z => K * T11.bt x t z) w ->
    ∀ y, R <= ‖y - x‖ -> cap (Qe x t) y - w y <= η := by
 obtain ⟨y1, hy1⟩ := T11.XS hd x (by linarith : 0 <= R)
 have hT : ∀ K : ℝ, 0 <= K -> Yf (fun z => K * T11.bt x t z) := fun K hK => T11.Yx (T11.YB x ht) hK
 have h0 : ∀ (K : ℝ) (z : Qc d), z ∉ Qe x t -> K * T11.bt x t z = 0 := fun K z hz => by rw [T11.Y4 ht z hz, mul_zero]
 choose V hV using fun n : ℕ => H4.Ym h _ (hT n (Wd n))
 have hlim : ∀ y, t < ‖y - x‖ -> Qq (fun n => V n y) atTop (𝓝 (cap (Qe x t) y)) :=
  fun y hy => T11.gvy hd h ht hy (fun n : ℕ => hT n (Wd n)) (fun n => h0 n) (fun _ _ => le_rfl) hV
 obtain ⟨N, hN⟩ := ((hlim y1 (by rw [hy1]; exact hR)).eventually (lt_mem_nhds (sub_lt_self _ hη))).exists
 refine ⟨N, Wd N, fun K hK w hw y hy => ?_⟩
 have hwN : V N y1 <= w y1 := H4.YJ (hV N) hw (fun z => Qd hK (T11.YE x t z)) y1
 have hK0 : 0 <= K := (Wd N).trans hK
 have h1 : cap (Qe x t) y <= w y + η := by
  refine le_of_tendsto (hlim y (hR.trans_le hy)) ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop K] with n hn
  have h2 := qg ht hR hn (hV n) hw hy1 hy
  have h3 := H5.YH (H5.YT hd) (hT n (Wd n)) (h0 n) (hV n) (y := y1) (by rw [hy1]; exact hR)
  linarith
 linarith
def Nb {Ω : Type*} (L : Ω -> Qc d -> ℝ) (x : Qc d) (r : ℝ) : Set Ω := {ω | H4.occ L ω (Qe x r) ≠ 0 /\ ¬ Qe x r ⊆ (H4.occ L ω).support}
lemma jD {Ω : Type*} (L : Ω -> Qc d -> ℝ) (x : Qc d) (r : ℝ) :
  {ω | ¬ Qe x r ⊆ (H4.occ L ω).support} =
      ⋃ B ∈ {B ∈ TopologicalSpace.countableBasis (Qc d) | (B ∩ Qe x r).Nonempty},
        {ω | H4.occ L ω B = 0} := by
 ext ω
 simp only [KJ, K6, exists_prop, K5]
 constructor
 · rintro ⟨y, hy, hys⟩
   rw [W1] at hys
   obtain ⟨U, hU, h0⟩ := hys
   obtain ⟨B, hB, hyB, hBU⟩ := (TopologicalSpace.isBasis_countableBasis (Qc d)).mem_nhds_iff.mp hU
   exact ⟨B, ⟨hB, ⟨y, hyB, hy⟩⟩, measure_mono_null hBU h0⟩
 · rintro ⟨B, ⟨hB, ⟨y, hyB, hy⟩⟩, h0⟩
   refine ⟨y, hy, ?_⟩
   rw [W1]
   exact ⟨B, (TopologicalSpace.isOpen_of_mem_countableBasis hB).mem_nhds hyB, h0⟩
lemma JT (h : Ql P L) (x : Qc d) (r : ℝ) : MeasurableSet (Nb L x r) := by
 refine (H4.measurableSet_avoid h Q8).compl.inter ?_
 change MeasurableSet {ω | ¬ Qe x r ⊆ (H4.occ L ω).support}
 rw [jD]
 refine MeasurableSet.biUnion ((TopologicalSpace.countable_countableBasis (Qc d)).mono fun B hB => hB.1) fun B hB => ?_
 exact H4.measurableSet_avoid h (TopologicalSpace.isOpen_of_mem_countableBasis hB.1).measurableSet
lemma kX {Ω : Type*} (L : Ω -> Qc d -> ℝ) (x : Qc d) {r r' : ℝ} (hr : r <= r') : Nb L x r ⊆ Nb L x r' := by
 rintro ω ⟨h1, h2⟩
 exact ⟨fun h => h1 (measure_mono_null (QV hr) h), fun h => h2 ((QV hr).trans h)⟩
lemma Vv (hd : d = 2 ∨ d = 3) : ∃ θ a : ℝ, 0 < θ /\ θ < 1 /\ 0 < a /\ a * (256 * Tilt.Jw d) = -KP θ /\ ∀ n, Tilt.rad n ^ ss d <= (θ * θ) ^ n := by
 have hs := ssp hd
 obtain ⟨hr0, hr1⟩ := Tilt.Yg
 have hst := Tilt.JU d
 have hrad : ∀ n, 0 <= Tilt.rad n /\ Tilt.rad n <= Tilt.Yo ^ n := fun n => by
  have h := Tilt.Xd n
  refine ⟨h.le, ?_⟩
  unfold Tilt.rad at h ⊢
  linarith
 generalize Tilt.Yo = q at *
 generalize Tilt.Jw d = T at *
 obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = q ^ (ss d / 2) := ⟨_, rfl⟩
 have hθ0 : 0 < θ := by rw [hθ]; positivity
 have hθ1 : θ < 1 := by rw [hθ]; exact Real.rpow_lt_one hr0.le (by linarith) (by linarith)
 have hθs : q ^ ss d = θ * θ := by rw [hθ, <- Qm hr0]; congr 1; ring
 have hlog : KP θ < 0 := Real.log_neg hθ0 hθ1
 refine ⟨θ, -KP θ / (256 * T), hθ0, hθ1, div_pos (by linarith) (by positivity), WB _ (by positivity), fun n => ?_⟩
 rw [<- hθs, <- Q5, <- Q3 hr0.le, mul_comm, Q3 hr0.le, Q5]
 exact QP (hrad n).1 (hrad n).2 hs.le
lemma Vy {Ω : Type*} [MeasurableSpace Ω] {P : QE Ω} {θ D : ℝ} (hθ0 : 0 < θ)
  (hθ1 : θ < 1) {G : ℕ -> Ω -> ℝ≥0∞} (hm : ∀ n, Measurable (G n))
  (hG : ∀ n, ∫⁻ ω, G n ω ∂P <= Qj (D * (θ * θ) ^ n)) :
  ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, G n ω < Qj (θ ^ n) := by
 have hint : ∀ n : ℕ, ∫⁻ ω, Qj (((θ * θ) ^ n)⁻¹) * G n ω ∂P <= Qj D := fun n => by
  have hp : 0 < (θ * θ) ^ n := by positivity
  rw [lintegral_const_mul _ (hm n)]
  refine (mul_le_mul' le_rfl (hG n)).trans ?_
  rw [<- Ww (Kj.2 hp).le]
  refine QU (le_of_eq ?_)
  rw [mul_comm D, inv_mul_cancel_left₀ hp.ne']
 have hgr := Tilt.Xp (P := P) ((one_lt_inv₀ hθ0).2 hθ1)
  (Z := fun n ω => Qj (((θ * θ) ^ n)⁻¹) * G n ω)
  (fun n => (hm n).const_mul _) (A := Qj D) Ke hint
 filter_upwards [hgr] with ω h1
 filter_upwards [h1] with n hn
 by_contra hcon
 have hp : 0 < (θ * θ) ^ n := by positivity
 have h5 := mul_le_mul' (le_refl (Qj (((θ * θ) ^ n)⁻¹))) (not_lt.1 hcon)
 rw [<- Ww (Kj.2 hp).le] at h5
 have h6 : ((θ * θ) ^ n)⁻¹ * θ ^ n = θ⁻¹ ^ n := by
  have : θ ^ n ≠ 0 := (pow_pos hθ0 n).ne'
  rw [mul_pow, inv_pow]
  field_simp
 rw [h6] at h5
 exact absurd hn (not_lt.2 h5)
lemma ql (h : Ql P L) (x : Qc d) (a r : ℝ) : Measurable fun ω => Tilt.J L a r ω x := (Tilt.zw h a r).of_uncurry_right
lemma zZ (n : ℕ) : 2 * Tilt.rad n <= 1 := by
 have hr := Tilt.Yg
 have := pow_le_one₀ (n := n) hr.1.le (by linarith [hr.2] : Tilt.Yo <= 1)
 unfold Tilt.rad
 linarith
lemma US (hd : d = 2 ∨ d = 3) {Ω : Type*} [MeasurableSpace Ω] {P : QE Ω}
  [Qi P] {L : Ω -> Qc d -> ℝ} (h : Ql P L) {x : Qc d}
  (hx : ‖x‖ = 1) {θ a : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (ha0 : 0 < a)
  (hrs : ∀ n, Tilt.rad n ^ ss d <= (θ * θ) ^ n) :
  ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, Tilt.J L a (Tilt.rad n) ω x < Qj (θ ^ n) := by
 obtain ⟨D, hD, hJ⟩ := Tilt.ky hd h ha0 (zero_lt_one : (0 : ℝ) < 1)
 refine Vy (D := D) hθ0 hθ1 (G := fun n ω => Tilt.J L a (Tilt.rad n) ω x) (fun n => ql h x a (Tilt.rad n)) fun n => ?_
 refine (hJ (Tilt.rad n) (Tilt.Xd n) (zZ n) x hx.ge).trans ?_
 exact QU (Qb (hrs n) hD.le)
set_option maxHeartbeats 1000000 in
lemma kY (hd : d = 2 ∨ d = 3) {Ω : Type*} [MeasurableSpace Ω] {P : QE Ω}
  [Qi P] {L : Ω -> Qc d -> ℝ} (h : Ql P L) {x : Qc d}
  (hx : ‖x‖ = 1) : ∀ᵐ ω ∂P, ∃ n : ℕ, ω ∉ Nb L x (Tilt.rad n / 2) := by
 have hd3 : d <= 3 := by rcases hd with rfl | rfl <;> norm_num
 obtain ⟨θ, a, hθ0, hθ1, ha0, haC, hrs⟩ := Vv hd
 filter_upwards [US hd h hx hθ0 hθ1 ha0 hrs, Tilt.VD hd3 h 1] with ω h1 h2
 by_contra hcon
 simp only [not_exists, not_not] at hcon
 obtain ⟨n, hn1, hn2⟩ := (h1.and h2).exists
 have hN := hcon n
 have hrn := Tilt.Xd n
 have hV := hn2 x hx.le (by
  obtain ⟨y, hy, hys⟩ := K5.mp hN.2
  refine (Ze (show y ∈ (H4.occ L ω).supportᶜ from hys)).trans ?_
  rw [edist_dist]
  refine QU ?_
  rw [dist_comm]
  exact (W2.mp hy).le)
 have hch : H4.occ L ω (Qe x (Tilt.rad n)) ≠ 0 := fun h0 => hN.1 (measure_mono_null (QV (by linarith)) h0)
 refine absurd hn1 (not_lt.2 ?_)
 unfold Tilt.J
 refine QU ?_
 rw [QO (show (ω, x) ∉ {q : Ω × Qc d | H4.occ L q.1 (Qe q.2 (Tilt.rad n)) = 0} from hch), sub_zero]
 rw [<- ZF (pow_pos hθ0 n), Real.log_pow]
 refine Q6.2 ?_
 have h3 := Qb hV ha0.le
 have h4 : a * (256 * Tilt.Jw d * (n : ℝ)) = -((n : ℝ) * KP θ) := by rw [<- QG, haC]; ring
 linarith
lemma q9 (hd : d = 2 ∨ d = 3) {Ω : Type*} [MeasurableSpace Ω] {P : QE Ω}
  [Qi P] {L : Ω -> Qc d -> ℝ} (h : Ql P L) {x : Qc d}
  (hx : ‖x‖ = 1) {ε : ℝ} (hε : 0 < ε) :
  ∃ r : ℝ, 0 < r /\ r <= 1 / 2 /\ P.real (Nb L x r) <= ε := by
 have hr := Tilt.Yg
 have hanti : Antitone fun n => Nb L x (Tilt.rad n / 2) := by
  refine fun n m hnm => kX L x ?_
  have : Tilt.Yo ^ m <= Tilt.Yo ^ n := pow_le_pow_of_le_one hr.1.le (by linarith [hr.2]) hnm
  unfold Tilt.rad
  linarith
 have h0 : P (⋂ n, Nb L x (Tilt.rad n / 2)) = 0 := by
  have h1 := kY hd h hx
  rw [ae_iff] at h1
  refine measure_mono_null (fun ω hω => ?_) h1
  simp only [Set.mem_iInter] at hω
  simpa using hω
 have ht := tendsto_measure_iInter_atTop (μ := P) (fun n => (JT h x (Tilt.rad n / 2)).nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
 rw [h0] at ht
 obtain ⟨n, hn⟩ := (ht.eventually_lt_const (ZU.2 hε)).exists
 refine ⟨Tilt.rad n / 2, half_pos (Tilt.Xd n), ?_, ?_⟩
 · unfold Tilt.rad
   have := pow_le_one₀ (n := n) hr.1.le (by linarith [hr.2] : Tilt.Yo <= 1)
   linarith
 · exact ENNReal.toReal_le_of_le_ofReal hε.le hn.le
lemma V4 {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] (e : I -> ℝ) :
  ∑ A ∈ ((Qg : Finset (Finset I)).erase Qg).erase ∅,
    (∏ i ∈ A, (1 - e i)) * ∏ i ∈ Aᶜ, e i = 1 - (∏ i, e i) - ∏ i, (1 - e i) := by
 have h0 := Finset.prod_add (fun i => 1 - e i) e Qg
 simp only [sub_add_cancel, Finset.prod_const_one, ZH, <- Finset.compl_eq_univ_sdiff] at h0
 have h1 := W4 (Qg : Finset (Finset I)) (fun A => (∏ i ∈ A, (1 - e i)) * ∏ i ∈ Aᶜ, e i) (QD Qg)
 have h2 := W4 ((Qg : Finset (Finset I)).erase Qg)
  (fun A => (∏ i ∈ A, (1 - e i)) * ∏ i ∈ Aᶜ, e i) (a := ∅)
  (Q9.2 ⟨KZ.ne_empty.symm, QD _⟩)
 simp only [Z0, ZX, Z5, one_mul, mul_one] at h1 h2
 linarith
lemma za {I : Type} [DecidableEq I] (s : Finset I) (e : I -> ℝ) (h0 : ∀ i, 0 <= e i) (h1 : ∀ i, e i <= 1) : 1 - ∑ i ∈ s, e i <= ∏ i ∈ s, (1 - e i) := by
 induction s using Ky with
 | empty => simp
 | insert a s ha ih =>
   rw [KG ha, Finset.prod_insert ha]
   have h2 : ∏ i ∈ s, (1 - e i) <= 1 := ZW (fun i _ => Wz.2 (h1 i)) fun i _ => by linarith [h0 i]
   have h3 := Qb h2 (h0 a)
   linarith
lemma Xn {a b : ℝ} (ha : 0 <= a) (hab : a <= b) : Qf (-a) - Qf (-b) <= b - a := by
 have h1 := W8 (-(b - a))
 have h2 : Qf (-b) = Qf (-a) * Qf (-(b - a)) := by rw [<- WN]; congr 1; ring
 have h3 : Qf (-a) <= 1 := QL.2 (by linarith)
 have h4 : 0 <= (1 - Qf (-a)) * (b - a) := Qk (by linarith) (by linarith)
 have h5 := Qb h1 (QF (-a)).le
 rw [h2]
 linarith
open Classical in
lemma kg [Qi P] (h : Ql P L) {x0 : Qc d} {r : ℝ} {k : ℕ}
  {x : Fin (k + 1) -> Qc d} {t : Fin (k + 1) -> ℝ} (ht : ∀ i, 0 < t i)
  (hsub : ∀ i, Qe (x i) (t i) ⊆ Qe x0 r) {f : Fin (k + 1) -> Qc d -> ℝ}
  (hf : ∀ i, Yf (f i)) (hf0 : ∀ i y, y ∉ Qe (x i) (t i) -> f i y = 0) :
  ∀ᵐ ω ∂P, 0 <= Phi L f (Qg.erase Qg) ω /\
      Phi L f (Qg.erase Qg) ω <= (Nb L x0 r).indicator (fun _ => (1 : ℝ)) ω +
       ∑ i, (Qf (-(∫ y, f i y * L ω y)) -
         {ω | H4.occ L ω (Qe (x i) (t i)) = 0}.indicator (fun _ => (1 : ℝ)) ω) := by
 filter_upwards [ae_all_iff.2 fun i => T11.JI h (hf i).2.2,
  T11.XC h (O := Qe x0 r) Q8,
  ae_all_iff.2 fun i => T11.XC h (O := Qe (x i) (t i)) Q8]
  with ω h1 h2 h3
 have hphi : Phi L f (Qg.erase Qg) ω = 1 - (∏ i, Qf (-(∫ y, f i y * L ω y))) - ∏ i, (1 - Qf (-(∫ y, f i y * L ω y))) := by
  unfold Phi
  convert V4 (fun i => Qf (-(∫ y, f i y * L ω y)))
 have he0 : ∀ i, 0 <= Qf (-(∫ y, f i y * L ω y)) := fun i => (QF _).le
 have he1 : ∀ i, Qf (-(∫ y, f i y * L ω y)) <= 1 := fun i => QL.2 (WS.2 (h1 i))
 have hz : ∀ i, H4.occ L ω (Qe (x i) (t i)) = 0 -> Qf (-(∫ y, f i y * L ω y)) = 1 := fun i hi => by rw [h3 i hi (f i) (hf0 i), neg_zero, WW]
 have ha : ∀ i, 0 <= Qf (-(∫ y, f i y * L ω y)) - {ω | H4.occ L ω (Qe (x i) (t i)) = 0}.indicator (fun _ => (1 : ℝ)) ω := fun i => by
  by_cases hi : H4.occ L ω (Qe (x i) (t i)) = 0
  · rw [Wi (show ω ∈ {ω | H4.occ L ω (Qe (x i) (t i)) = 0} from hi), hz i hi, sub_self]
  · rw [QO (show ω ∉ {ω | H4.occ L ω (Qe (x i) (t i)) = 0} from hi), sub_zero]
    exact he0 i
 have hp0 : 0 <= ∏ i, Qf (-(∫ y, f i y * L ω y)) := WZ fun i _ => he0 i
 have hp1 : 0 <= ∏ i, (1 - Qf (-(∫ y, f i y * L ω y))) := WZ fun i _ => Wz.2 (he1 i)
 refine ⟨?_, ?_⟩
 · unfold Phi
   exact WC fun A _ => Qk (WZ fun i _ => Wz.2 (he1 i)) (WZ fun i _ => he0 i)
 rw [hphi]
 by_cases hN : ω ∈ Nb L x0 r
 · rw [Wi hN]
   have := WC fun i (_ : i ∈ Qg) => ha i
   linarith
 rw [QO hN, zero_add]
 by_cases hB : H4.occ L ω (Qe x0 r) = 0
 · have he : ∀ i, Qf (-(∫ y, f i y * L ω y)) = 1 := fun i => by rw [h2 hB (f i) fun y hy => hf0 i y fun hy' => hy (hsub i hy'), neg_zero, WW]
   have := WC fun i (_ : i ∈ Qg) => ha i
   refine le_trans ?_ this
   have e1 : ∏ i, Qf (-(∫ y, f i y * L ω y)) = 1 := Finset.prod_eq_one fun i _ => he i
   linarith
 · have hs : Qe x0 r ⊆ (H4.occ L ω).support := by
      by_contra hcon
      exact hN ⟨hB, hcon⟩
   have hc : ∀ i, H4.occ L ω (Qe (x i) (t i)) ≠ 0 := fun i hi => by
      have h4 := hs (hsub i (Wg (ht i)))
      rw [Zf] at h4
      exact (h4 _ (Metric.ball_mem_nhds _ (ht i))).ne' hi
   have h5 := za Qg (fun i => Qf (-(∫ y, f i y * L ω y))) he0 he1
   have h6 : ∑ i, (Qf (-(∫ y, f i y * L ω y)) - {ω | H4.occ L ω (Qe (x i) (t i)) = 0}.indicator (fun _ => (1 : ℝ)) ω) = ∑ i, Qf (-(∫ y, f i y * L ω y)) := Qz rfl fun i _ => by
      rw [QO (show ω ∉ {ω | H4.occ L ω (Qe (x i) (t i)) = 0} from hc i), sub_zero]
   rw [h6]
   linarith
lemma UR (hd : d = 2 ∨ d = 3) {Ω : Type*} [MeasurableSpace Ω] {P : QE Ω}
  [Qi P] {L : Ω -> Qc d -> ℝ} (h : Ql P L) {x0 : Qc d} {r : ℝ}
  {k : ℕ} {x : Fin (k + 1) -> Qc d} {t : Fin (k + 1) -> ℝ} (ht : ∀ i, 0 < t i)
  (ht0 : ∀ i, t i < ‖x i‖)
  (hsub : ∀ i, Qe (x i) (t i) ⊆ Qe x0 r) {f : Fin (k + 1) -> Qc d -> ℝ}
  (hf : ∀ i, Yf (f i)) (hf0 : ∀ i y, y ∉ Qe (x i) (t i) -> f i y = 0)
  {w : Fin (k + 1) -> Qc d -> ℝ} (hw : ∀ i, Sol (f i) (w i)) :
  ∫ ω, Phi L f (Qg.erase Qg) ω ∂P <= P.real (Nb L x0 r) +
    ∑ i, (Qf (-w i 0) - Qf (-(cap (Qe (x i) (t i)) 0))) := by
 have hae := kg h ht hsub hf hf0
 have hm : ∀ i, MeasurableSet {ω | H4.occ L ω (Qe (x i) (t i)) = 0} := fun i => H4.measurableSet_avoid h Q8
 have hi1 : Qv ((Nb L x0 r).indicator (fun _ => (1 : ℝ))) P := (Q2 1).indicator (JT h x0 r)
 have hi2 : ∀ i, Qv (fun ω => Qf (-(∫ y, f i y * L ω y))) P := fun i => T11.Yn h (hf i) (hw i)
 have hi3 : ∀ i, Qv ({ω | H4.occ L ω (Qe (x i) (t i)) = 0}.indicator (fun _ => (1 : ℝ))) P := fun i => (Q2 1).indicator (hm i)
 have hi4 : ∀ i, Qv (fun ω => Qf (-(∫ y, f i y * L ω y)) - {ω | H4.occ L ω (Qe (x i) (t i)) = 0}.indicator (fun _ => (1 : ℝ)) ω) P := fun i => (hi2 i).sub (hi3 i)
 refine (integral_mono_of_nonneg (hae.mono fun ω hω => hω.1) (hi1.add (integrable_finsetSum _ fun i _ => hi4 i)) (hae.mono fun ω hω => hω.2)).trans ?_
 have e : ∀ i, ∫ ω, (Qf (-(∫ y, f i y * L ω y)) - {ω | H4.occ L ω (Qe (x i) (t i)) = 0}.indicator (fun _ => (1 : ℝ)) ω) ∂P = Qf (-w i 0) - Qf (-(cap (Qe (x i) (t i)) 0)) := fun i => by
  rw [WI (hi2 i) (hi3 i), H4.laplace_exp h (hf i) (hw i), integral_indicator_const _ (hm i), smul_eq_mul, mul_one, T11.Jx hd h (ht0 i)]
 rw [integral_add' hi1 (integrable_finsetSum _ fun i _ => hi4 i), integral_indicator_const _ (JT h x0 r), smul_eq_mul, mul_one, integral_finsetSum _ fun i _ => hi4 i]
 exact WU le_rfl (Ko fun i _ => (e i).le)
lemma zC (hd : d = 2 ∨ d = 3) {Ω : Type*} [MeasurableSpace Ω] {P : QE Ω}
  [Qi P] {L : Ω -> Qc d -> ℝ} (h : Ql P L) {x0 : Qc d} {r : ℝ}
  (hx0 : ‖x0‖ = 1) (hr2 : r <= 1 / 2) (hN : P.real (Nb L x0 r) <= Qf (-96) / 8)
  {k : ℕ} {x : Fin (k + 1) -> Qc d} {t : Fin (k + 1) -> ℝ} (ht : ∀ i, 0 < t i)
  (hsub : ∀ i, Qe (x i) (t i) ⊆ Qe x0 r) {f : Fin (k + 1) -> Qc d -> ℝ}
  (hf : ∀ i, Yf (f i)) (hf0 : ∀ i y, y ∉ Qe (x i) (t i) -> f i y = 0)
  {u : Finset (Fin (k + 1)) -> Qc d -> ℝ} (hu : YK f u)
  (hc : ∀ i, cap (Qe (x i) (t i)) 0 - u {i} 0 <= Qf (-96) / (8 * ((k : ℝ) + 1))) :
  1 / 2 <= nu (fun T => u T 0) Qg := by
 have hd6 := H5.YT hd
 have hw : ∀ i, Sol (f i) (u {i}) := fun i => by
  have := hu {i}
  simpa only [Kh] using this
 have hx0' : ∀ y ∈ Qo x0 r, 1 / 2 <= ‖y‖ /\ ‖y‖ <= 3 / 2 := fun y hy => by
  rw [mem_closedBall_iff_norm] at hy
  have h1 := norm_sub_norm_le x0 y
  have h2 := norm_sub_norm_le y x0
  rw [norm_sub_rev] at h1
  constructor <;> linarith
 have ht0 : ∀ i, t i < ‖x i‖ := fun i => by
  by_contra hcon
  have h1 : (0 : Qc d) ∈ closure (Qe (x i) (t i)) := by
      rw [closure_ball (x i) (ht i).ne', mem_closedBall_iff_norm, zero_sub, norm_neg]
      exact not_lt.mp hcon
  have h2 := (hx0' 0 (Metric.closure_ball_subset_closedBall (closure_mono (hsub i) h1))).1
  rw [norm_zero] at h2
  linarith
 have hx : ∀ i, ‖x i‖ <= 3 / 2 := fun i => (hx0' _ (WO (hsub i (Wg (ht i))))).2
 have hF0 : ∀ y, y ∉ Qe x0 r -> ∑ i, f i y = 0 := fun y hy => KD fun i _ => hf0 i y fun hy' => hy (hsub i hy')
 have hV : u Qg 0 <= 96 := by
  have h1 := H5.JQ hd6 (a := x0) (x := 0) (r := r) (R := 1 / 2) hF0 (hu Qg) (by norm_num) (by rw [zero_sub, norm_neg, hx0]; linarith)
  norm_num at h1
  exact h1
 have hE : Qf (-96) <= 1 := QL.2 (by norm_num)
 have hE0 := QF (-96)
 have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
 have hlow : 8 / 9 - 1 / 8 <= u Qg 0 := by
  have h1 := H5.JJ hd6 (fun f hf => H4.Ym h f hf) (x 0) 0 (ht 0) (by rw [zero_sub, norm_neg]; exact ht0 0)
  rw [zero_sub, norm_neg] at h1
  have h2 : 8 / 9 <= 2 * (4 - (d : ℝ)) / ‖x 0‖ ^ 2 := by
      have h3 : 0 < ‖x 0‖ := (ht 0).trans (ht0 0)
      have hd3 : (d : ℝ) <= 3 := by rcases hd with rfl | rfl <;> norm_num
      rw [Wm (by positivity)]
      nlinarith [hx 0]
  have h3 := hc 0
  have h4 : Qf (-96) / (8 * ((k : ℝ) + 1)) <= 1 / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (0 : ℝ) <= k := Wd k
      linarith
  have h5 : u {0} 0 <= u Qg 0 := H4.YJ (hu {0}) (hu Qg) (fun y =>
      QW (Ka _) fun i _ _ => (hf i).2.2 y) 0
  linarith
 have hQ : Xw (Qg.erase (Qg : Finset (Fin (k + 1)))) := by
  refine ⟨Q9.2 ⟨KZ.ne_empty.symm, QD _⟩, ?_⟩
  intro A hA B hB
  refine Q9.2 ⟨fun hBu => (Q9.1 hA).1 ?_, QD _⟩
  exact Zx.1 (hBu ▸ hB)
 have hm := (U4 h hf hu hQ).1.trans (UR hd h ht ht0 hsub hf hf0 hw)
 have hsum : ∑ i, (Qf (-u {i} 0) - Qf (-(cap (Qe (x i) (t i)) 0))) <= Qf (-96) / 8 := by
  have h1 : ∀ i ∈ (Qg : Finset (Fin (k + 1))),
       Qf (-u {i} 0) - Qf (-(cap (Qe (x i) (t i)) 0)) <= Qf (-96) / (8 * ((k : ℝ) + 1)) := fun i _ =>
      (Xn ((hw i).2.1 0) (H5.YH hd6 (hf i) (hf0 i) (hw i) (by rw [zero_sub, norm_neg]; exact ht0 i))).trans (hc i)
  refine (Finset.sum_le_card_nsmul _ _ _ h1).trans (le_of_eq ?_)
  rw [KM, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp
 have hNQ : NQ u (Qg.erase Qg) 0 <= 1 / 4 := by
  have h1 : Qf (-96) <= Qf (-u Qg 0) := Q6.2 (by linarith)
  by_contra hcon
  have h2 := not_le.1 hcon
  have h3 : Qf (-96) * (1 / 4) < Qf (-u Qg 0) * NQ u (Qg.erase Qg) 0 := mul_lt_mul' h1 h2 (by norm_num) (QF _)
  linarith
 have htot := Ju hu (0 : Qc d)
 rw [<- W4 _ _ (QD Qg)] at htot
 have e : ∑ A ∈ Qg.erase Qg, nu (fun T => u T 0) A = NQ u (Qg.erase Qg) 0 := rfl
 rw [e] at htot
 linarith
lemma k6 {I : Type} [Fintype I] [DecidableEq I] (c : ℝ) (g : Finset I -> ℝ) (A : Finset I) : nu (fun T => c * g T) A = c * nu g A := by
 unfold nu mob
 rw [QM]
 exact Qz rfl fun S _ => by ring
theorem js (hd : d = 2 ∨ d = 3) {Ω : Type*} [MeasurableSpace Ω] {P : QE Ω}
  [Qi P] {L : Ω -> Qc d -> ℝ} (h : Ql P L) :
  ∃ ρ c : ℝ, 2 <= ρ /\ 0 < c /\ ∀ (k : ℕ) (z : Fin (k + 1) -> Qc d) (δ : Fin (k + 1) -> ℝ),
    (∀ i, 0 < δ i /\ Qe (z i) (δ i) ⊆ Qe 0 1) -> ∃ K0 : ℝ, 0 <= K0 /\
        ∀ K, K0 <= K -> ∀ u, YK (fun i y => K * T11.bt (z i) (δ i) y) u ->
          ∀ y, ‖y‖ = ρ -> c <= nu (fun T => u T y) Qg := by
 obtain ⟨e, he⟩ := T11.Xf hd
 have hE0 := QF (-96)
 obtain ⟨r, hr, hr2, hN⟩ := q9 hd h he (by positivity : 0 < Qf (-96) / 8)
 have hρ0 : 0 < r⁻¹ := Kj.2 hr
 have hρr : r⁻¹ * r = 1 := inv_mul_cancel₀ hr.ne'
 have hρ2 : 2 <= r⁻¹ := by rw [le_inv_comm₀ (by norm_num) hr]; linarith
 refine ⟨r⁻¹, r ^ 2 / 2, hρ2, by positivity, ?_⟩
 intro k z δ hz
 have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
 have hz1 : ∀ i, ‖z i‖ < 1 := fun i => WA.1 ((hz i).2 (Wg (hz i).1))
 have hδ : ∀ i, δ i <= 1 := fun i => by
  by_contra hcon
  have h1 := WA.1 ((hz i).2 (show z i + e ∈ Qe (z i) (δ i) by rw [QA, add_sub_cancel_left, he]; exact not_le.1 hcon))
  have h2 := WA.1 ((hz i).2 (show z i - e ∈ Qe (z i) (δ i) by rw [QA, sub_sub_cancel_left, norm_neg, he]; exact not_le.1 hcon))
  have h3 := norm_sub_le (z i + e) (z i - e)
  rw [show z i + e - (z i - e) = (2 : ℝ) • e by rw [two_smul]; abel, WD, he] at h3
  norm_num at h3
  linarith
 choose K1 hK1 hK using fun i => jK hd h (z i) (hz i).1
  (by linarith [hδ i, hz1 i] : δ i < 2 - ‖z i‖)
  (by positivity : 0 < r ^ 2 * (Qf (-96) / (8 * ((k : ℝ) + 1))))
 refine ⟨∑ i, K1 i, WC fun i _ => hK1 i, ?_⟩
 intro K hKK u hu y hy
 have hKi : ∀ i, K1 i <= K := fun i => (K3 (fun j _ => hK1 j) (QD i)).trans hKK
 have hK0 : 0 <= K := (hK1 0).trans (hKi 0)
 obtain ⟨A, hA⟩ : ∃ A : Qc d ≃ₗᵢ[ℝ] Qc d, A (-e) = r • y :=
  ⟨(ℝ ∙ (-e - r • y))ᗮ.reflection, Submodule.reflection_sub (by
    rw [norm_neg, he, WD, hy, Qx hr.le, mul_comm, hρr])⟩
 have hA0 : r⁻¹ • A (0 - e) = y := by rw [zero_sub, hA, smul_smul, hρr, one_smul]
 have hmem : ∀ i (x : Qc d), x ∈ Qe (e + A.symm (r • z i)) (r * δ i) ↔ r⁻¹ • A (x - e) ∈ Qe (z i) (δ i) := fun i x => by
  have h1 : r⁻¹ • A (x - e) - z i = r⁻¹ • A (x - (e + A.symm (r • z i))) := by rw [<- sub_sub, map_sub A (x - e), A.apply_symm_apply, smul_sub, smul_smul, hρr, one_smul]
  rw [QA, QA, h1, WD, A.norm_map, Qx hρ0.le, inv_mul_lt_iff₀ hr]
 have hb0 : ∀ i (x : Qc d), x ∉ Qe (z i) (δ i) -> K * T11.bt (z i) (δ i) x = 0 := fun i x hx => by rw [T11.Y4 (hz i).1 x hx, mul_zero]
 have key := zC hd h he hr2 hN (x := fun i => e + A.symm (r • z i)) (t := fun i => r * δ i)
  (fun i => Wl hr (hz i).1) (fun i x hx => by
    have h1 := WA.1 ((hz i).2 ((hmem i x).1 hx))
    rw [WD, A.norm_map, Qx hρ0.le, inv_mul_lt_iff₀ hr, mul_one] at h1
    exact QA.2 h1)
  (f := fun i x => r⁻¹ ^ 4 * (K * T11.bt (z i) (δ i) (r⁻¹ • A (x - e))))
  (fun i => H6.Yq (T11.Yx (T11.YB (z i) (hz i).1) hK0) A hρ0 e)
  (fun i x hx => by rw [hb0 i _ fun h' => hx ((hmem i x).2 h'), mul_zero])
  (u := fun T x => r⁻¹ ^ 2 * u T (r⁻¹ • A (x - e)))
  (fun T => by
    have h1 := H6.Yy (hu T) A hρ0 e
    simpa only [QM] using h1)
  (fun i => by
    rw [H6.Jd A hρ0 e (hmem i) 0, hA0, <- mul_sub]
    have h1 := hu {i}
    simp only [Kh] at h1
    have h2 := hK i K (hKi i) _ h1 y (by
        have h3 := norm_sub_norm_le y (z i)
        linarith)
    refine (Qb h2 (by positivity)).trans (le_of_eq ?_)
    rw [<- QG, <- mul_pow, hρr, one_pow, one_mul])
 simp only [hA0] at key
 rw [k6] at key
 have h1 := Qb key (by positivity : 0 <= r ^ 2)
 rw [<- QG, <- mul_pow, mul_comm r, hρr, one_pow, one_mul] at h1
 linarith
lemma Xi : 0 < sg := by norm_num [sg]
lemma Vf (hd : d = 2 ∨ d = 3) : sg <= ss d := by
 obtain ⟨h1, h2, h3⟩ := H3.Z9 hd
 unfold sg ss
 rcases hd with rfl | rfl
 · norm_num at h1
   nlinarith
 · norm_num at h1
   nlinarith
def YA (C r H1 H2 : ℝ) (x1 x2 : Qc d) (V a b m : Qc d -> ℝ) (E : ℝ) : Prop :=
 ∃ f1 v1 D1 f2 v2 D2 : Qc d -> ℝ,
   One C r H1 x1 f1 v1 D1 /\ One C r H2 x2 f2 v2 D2 /\ Sol (fun y => f1 y + f2 y) V /\ zv r x1 x2 v1 D1 v2 D2 V a b m E /\ (∀ y, D1 y <= a y + v2 y) /\ ∀ y, D2 y <= b y + v1 y
variable {C r H G E : ℝ} {x1 x2 : Qc d} {V a b m : Qc d -> ℝ}
lemma YA.swap (h : YA C r H G x1 x2 V a b m E) : YA C r G H x2 x1 V b a m E := by
 obtain ⟨f1, v1, D1, f2, v2, D2, o1, o2, s, q, da, db⟩ := h
 refine ⟨f2, v2, D2, f1, v1, D1, o2, o1, T9.XY s, ?_, db, da⟩
 exact { ca := q.cb, cb := q.ca, cm := q.cm, la := q.lb, lb := q.la, lm := q.lm
         na := q.nb, nb := q.na, nm := q.nm, am := q.bm, bm := q.am, Vb := q.Va, Va := q.Vb
         ea := fun z h1 h2 => q.eb z h2 h1
         eb := fun z h1 h2 => q.ea z h2 h1
         em := fun z h1 h2 => by
          have := q.em z h2 h1
          constructor <;> linarith [this.1, this.2]
         e1 := fun z h1 h2 => q.e2 z h2 h1
         e2 := fun z h1 h2 => q.e1 z h2 h1
         E1 := by have := q.E1; rwa [mul_comm (b 0)]
         E2 := by
          have := q.E2
          rw [add_comm (b 0)]
          linarith }
lemma fct (h : YA C r H G x1 x2 V a b m E) {y : Qc d}
  (h1 : 2 * r <= ‖y - x1‖) (h2 : 2 * r <= ‖y - x2‖) :
  0 <= a y /\ 0 <= b y /\ 0 <= m y /\
  a y + m y <= C * r ^ ss d * ‖y - x1‖ ^ (-Qa d) /\
  b y + m y <= C * r ^ ss d * ‖y - x2‖ ^ (-Qa d) /\
  2 * lam d / ‖y - x1‖ ^ 2 - 4 * C * r ^ ss d * ‖y - x1‖ ^ (-Qa d)
    <= 2 * V y - 2 * (a y + b y) - m y /\
  2 * lam d / ‖y - x2‖ ^ 2 - 4 * C * r ^ ss d * ‖y - x2‖ ^ (-Qa d)
    <= 2 * V y - 2 * (a y + b y) - m y := by
 obtain ⟨f1, v1, D1, f2, v2, D2, o1, o2, s, q, da, db⟩ := h
 have n1 := (T8.Yv o1.near h1).1
 have n2 := (T8.Yv o2.near h2).1
 have u1 := o1.up y h1
 have u2 := o2.up y h2
 have am := q.am y
 have bm := q.bm y
 have na := q.na y
 have nb := q.nb y
 have nm := q.nm y
 have Va := q.Va y
 have Vb := q.Vb y
 rw [mul_div_assoc, mul_div_assoc]
 refine ⟨na, nb, nm, by linarith, by linarith, by linarith, by linarith⟩
lemma lip {N H' G' E' : ℝ} {V' a' b' m' : Qc d -> ℝ} (hL : T9.NL d C N)
  (hex : ∀ f : Qc d -> ℝ, Yf f -> ∃ v, Sol f v) (hr : 0 < r)
  (h : YA C r H G x1 x2 V a b m E) (h' : YA C r H' G' x1 x2 V' a' b' m' E') {y : Qc d}
  (h1 : 2 * r <= ‖y - x1‖) (h2 : 2 * r <= ‖y - x2‖) :
  |V y - V' y| <= N * r ^ ss d * (‖y - x1‖ ^ (-Qa d)
      + ‖y - x2‖ ^ (-Qa d)) := by
 obtain ⟨f1, v1, D1, f2, v2, D2, o1, o2, s, q, da, db⟩ := h
 obtain ⟨f1', v1', D1', f2', v2', D2', o1', o2', s', q', da', db'⟩ := h'
 exact T9.jY hL hex hr o1.near o1'.near o2.near o2'.near s s' h1 h2
lemma jR (h : YA C r H G x1 x2 V a b m E) {y : Qc d} (h1 : 2 * r <= ‖y - x1‖) :
  a y <= H * r ^ ss d * ‖y - x1‖ ^ (-Qa d)
    + C * r ^ (ss d + sg) * ‖y - x1‖ ^ (-Qa d - sg) := by
 obtain ⟨f1, v1, D1, f2, v2, D2, o1, o2, s, q, da, db⟩ := h
 have := (abs_le.1 (o1.ex y h1)).2
 linarith [q.am y, q.nm y]
set_option maxHeartbeats 400000 in
lemma qI (hd : d = 2 ∨ d = 3) {Λ0 c C' : ℝ} (hC : 0 <= C) (hΛ0 : 2 <= Λ0)
  (hb : T9.Blk d C Λ0 c)
  (hC' : 0 <= C') (k1 : 1536 * C <= C' * c) (k2 : 384 * (Λ0 + 4) ^ ss d <= C') (k3 : 8 * C <= C')
  (hr : 0 < r) (hδ : (Λ0 + 4) * r <= ‖x1 - x2‖)
  (h : YA C r H G x1 x2 V a b m E) (y : Qc d)
  (hy1 : (Λ0 + 4) * r <= ‖y - x1‖) (hy2 : ‖y - x1‖ <= ‖x1 - x2‖ / 2) :
  H * r ^ ss d * ‖y - x1‖ ^ (-Qa d)
    - C * r ^ (ss d + sg) * ‖y - x1‖ ^ (-Qa d - sg) - a y
    <= (C' * ‖x1 - x2‖ ^ (-(2:ℝ)) * r ^ ss d) * ‖y - x1‖ ^ (-ss d) := by
 obtain ⟨f1, v1, D1, f2, v2, D2, o1, o2, s, q, da, -⟩ := h
 have hΛr : 2 * r <= Λ0 * r := Qd hΛ0 hr.le
 have hex : (Λ0 + 4) * r = Λ0 * r + 4 * r := by ring
 have hδ0 : 0 < ‖x1 - x2‖ := by linarith
 have hrs : 0 < r ^ ss d := Qh hr _
 have hδ2 : 0 < ‖x1 - x2‖ ^ (-(2:ℝ)) := Qh hδ0 _
 have hv2 := T8.zn hd (x1 := x1) o2.near (by linarith) hδ0
 have hW : ∀ x : Qc d, 2 * r <= ‖x - x1‖ ->
      2 * lam d / ‖x - x1‖ ^ 2 - 4 * C * r ^ ss d * ‖x - x1‖ ^ (-Qa d)
        <= 2 * (v1 x - D1 x) := by
  intro x hx
  have n1 := (T8.Yv o1.near hx).1
  have u1 := o1.up x hx
  rw [mul_div_assoc]
  linarith
 have hbl := fun (x : Qc d) (hx : (Λ0 + 4) * r < ‖x - x1‖) => hb x1 x r (2 * (v1 x - D1 x)) hr (by linarith) (hW x (by linarith))
 have main : ∀ x, (Λ0 + 4) * r <= ‖x - x1‖ -> ‖x - x1‖ <= ‖x1 - x2‖ / 2 -> D1 x - a x <= (C' * ‖x1 - x2‖ ^ (-(2:ℝ)) * r ^ ss d) * ‖x - x1‖ ^ (-ss d) := by
  refine T.JB (x1 := x1) (R1 := (Λ0 + 4) * r) (R2 := ‖x1 - x2‖ / 2)
      (G := fun y => D1 y - a y)
      (B := fun y => (C' * ‖x1 - x2‖ ^ (-(2:ℝ)) * r ^ ss d) * ‖y - x1‖ ^ (-ss d))
      (W := fun y => 2 * (v1 y - D1 y))
      (S := fun y => 2 * (384 * ‖x1 - x2‖ ^ (-(2:ℝ))) * (2 * C * r ^ ss d * ‖y - x1‖ ^ (-Qa d)))
      (fun x _ _ => (o1.cd.sub q.ca).contDiffAt)
      (fun x hx _ => Qu.mul (H3.Z8 x1 _ (T8.Yw (by linarith))))
      (fun x hx _ => (hbl x hx).1) (fun x hx hx' _ => ?_) (fun x hx _ => ?_) (fun x hx => ?_)
  · have htri := T8.tri x1 x2 x
    have e := q.e1 x (by linarith) (by linarith)
    have hv2x := hv2 x hx'.le
    have hv0 := o2.near.2.2.1.2.1 x
    have a1 : a x <= 2 * C * r ^ ss d * ‖x - x1‖ ^ (-Qa d) := by
       have := o1.up x (by linarith)
       have := o1.nn x
       linarith [q.am x, q.nm x]
    have m1 := QQ hv2x a1 (q.na x) (by positivity)
    refine le_trans ?_ e
    linarith
  · rw [T8.J8 x1 _ _ (T8.Yw (by linarith))]
    exact T8.kG hδ2.le hrs.le (Qt (QT _) _) hC' k1 (hbl x hx).2.1
  · show D1 x - a x <= _
    rcases hx with hx | hx
    · have hv2x := hv2 x (by linarith)
      have h1 := Qd (T8.q5 (s := ss d) (by linarith) hr hx k2) hδ2.le
      linarith [da x]
    · have hx0 : 0 < ‖x - x1‖ := by linarith
      have hd1 := o1.up x (by linarith)
      have e : ‖x - x1‖ ^ (-(2:ℝ)) = 4 * ‖x1 - x2‖ ^ (-(2:ℝ)) := by rw [hx, T8.YV hδ0]
      rw [T8.U9 hx0, e] at hd1
      have h2 := Qd k3 (Qk (Qk hδ2.le hrs.le) (Qt hx0.le (-ss d)))
      have h3 : 0 <= C * (‖x1 - x2‖ ^ (-(2:ℝ)) * r ^ ss d * ‖x - x1‖ ^ (-ss d)) := by positivity
      linarith [q.na x]
 have hm := main y hy1 hy2
 have hx := (abs_le.1 (o1.ex y (by linarith))).1
 linarith
end N
namespace N
open Cap T
variable {C r H G E : ℝ} {x1 x2 : Qc d} {V a b m : Qc d -> ℝ}
lemma ko {s p t r δ R : ℝ} (ht : 0 < t) (ht1 : t <= 1) (hp : p = s + 2) (hr : 0 < r)
  (hδ : 0 < δ) (hrδ : r <= δ) (hR : 0 < R) (h : R ^ 2 = r * δ) :
  r ^ (s + t) * R ^ (-p - t) = r ^ s * (r / δ) ^ (t / 2) * R ^ (-p) /\
  δ ^ (-(2:ℝ)) * r ^ s * R ^ (-s) <= r ^ s * (r / δ) ^ (t / 2) * R ^ (-p) := by
 have hRs : 0 < R ^ t := Qh hR _
 have hP : 0 < R ^ (-p) := Qh hR _
 have hrs : 0 < r ^ s := Qh hr _
 constructor
 · have e1 : r ^ (s + t) = r ^ s * r ^ t := Qm hr _ _
   have e2 : R ^ (-p - t) = R ^ (-p) / R ^ t := WV hR _ _
   rw [e1, e2, T8.V7 (s := t) hr hδ hR h]
   field_simp
 · have e1 : R ^ (-s) = R ^ (-p) * (r * δ) := by
      rw [<- h, <- Wb, <- Qm hR]
      congr 1; rw [hp]; ring
   have e2 : δ ^ (-(2:ℝ)) * (r * δ) = r / δ := by rw [QJ hδ.le, Wb]; field_simp
   have e3 : r / δ <= (r / δ) ^ (t / 2) := by
      have := QB (div_pos hr hδ) ((div_le_one hδ).2 hrδ) (by linarith : t / 2 <= 1)
      rwa [W6] at this
   have h5 := Qd e3 (Qk hrs.le hP.le)
   calc δ ^ (-(2:ℝ)) * r ^ s * R ^ (-s) = (δ ^ (-(2:ℝ)) * (r * δ)) * (r ^ s * R ^ (-p)) := by rw [e1]; ring
      _ <= (r / δ) ^ (t / 2) * (r ^ s * R ^ (-p)) := by rw [e2]; exact h5
      _ = _ := by ring
lemma V9 {s t r δ : ℝ} (hts : t <= s) (hr : 0 < r) (hδ : 0 < δ) (hrδ : r <= δ) : (r / δ) ^ (s / 2) <= (r / δ) ^ (t / 2) := QB (div_pos hr hδ) ((div_le_one hδ).2 hrδ) (by linarith)
lemma Vx {H H' Va V' a a' La La' : ℝ} (hH : 0 <= H) (hH' : 0 <= H')
  (h1 : 2 * Va * a - a ^ 2 <= La) (h2 : La' <= 2 * V' * a') :
  (2 * Va - a) * (H' * a - H * a') - (2 * (V' - Va) + a) * (H * a') <= H' * La - H * La' := by
 have := Qb h1 hH'
 have := Qb h2 hH
 linarith
lemma q6 {f g : Qc d -> ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (A B : ℝ)
  (x : Qc d) :
  Qp (fun y => A * f y - B * g y) x = A * Qp f x - B * Qp g x := by
 rw [H2.Yt (Qy.mul hf).contDiffAt (Qy.mul hg).contDiffAt, H3.Yj hf.contDiffAt, H3.Yj hg.contDiffAt]
lemma YA.reg (h : YA C r H G x1 x2 V a b m E) :
  (ContDiff ℝ 2 a /\ Qq a (Qn (Qc d)) (𝓝 0) /\ ∀ y, 0 <= a y) /\
  (ContDiff ℝ 2 m /\ Qq m (Qn (Qc d)) (𝓝 0) /\ ∀ y, 0 <= m y) /\
  0 <= H /\ H <= C := by
 obtain ⟨f1, v1, D1, f2, v2, D2, o1, o2, s, q, -, -⟩ := h
 exact ⟨⟨q.ca, q.la, q.na⟩, ⟨q.cm, q.lm, q.nm⟩, o1.Hn, o1.HC⟩
lemma YA.eqs (h : YA C r H G x1 x2 V a b m E) {y : Qc d}
  (h1 : 2 * r <= ‖y - x1‖) (h2 : 2 * r <= ‖y - x2‖) :
  (2 * V y * a y - a y ^ 2 <= Qp a y /\ Qp a y <= 2 * V y * a y) /\
  2 * V y * m y - 2 * a y * b y - 2 * m y * (a y + b y) - m y ^ 2 <= Qp m y /\
    Qp m y <= 2 * V y * m y - 2 * a y * b y := by
 obtain ⟨f1, v1, D1, f2, v2, D2, o1, o2, s, q, -, -⟩ := h
 exact ⟨q.ea y h1 h2, q.em y h1 h2⟩
set_option maxHeartbeats 1000000 in
lemma zI (hd : d = 2 ∨ d = 3) {N C2 Λa Λb c K : ℝ} (hC : 0 <= C)
  (hN : 0 <= N) (hC2 : 0 <= C2) (hΛa : 2 <= Λa) (hΛb : 2 <= Λb) (hK0 : 0 <= K)
  (hex : ∀ f : Qc d -> ℝ, Yf f -> ∃ v, Sol f v) (hL : T9.NL d C N) (hb : T9.Blk d C Λb c)
  (k1 : 4 * C ^ 2 * (N + C) * (2 + 2 ^ Qa d) <= K * c)
  (k2 : 2 * C * (C + C2) <= K) (k3 : 2 * C ^ 2 * 2 ^ Qa d * Λb ^ ss d <= K)
  {H' G' E' : ℝ} {V' a' b' m' : Qc d -> ℝ} (hr : 0 < r)
  (hδ : (Λa + Λb) ^ 2 * r <= ‖x1 - x2‖)
  (h : YA C r H G x1 x2 V a b m E) (h' : YA C r H' G' x1 x2 V' a' b' m' E')
  (hnear : ∀ y, Λa * r <= ‖y - x1‖ -> ‖y - x1‖ <= ‖x1 - x2‖ / 2 ->
      H' * r ^ ss d * ‖y - x1‖ ^ (-Qa d) - C * r ^ (ss d + sg) * ‖y - x1‖ ^ (-Qa d - sg) - a' y <= C2 * ‖x1 - x2‖ ^ (-(2:ℝ)) * r ^ ss d * ‖y - x1‖ ^ (-ss d))
  (y : Qc d) (hy1 : QS (r * ‖x1 - x2‖) <= ‖y - x1‖) (hy2 : Λb * r <= ‖y - x2‖) :
  H' * a y - H * a' y
      <= (K * r ^ ss d * (r / ‖x1 - x2‖) ^ (sg / 2)) * NN d (QS (r * ‖x1 - x2‖)) x1 y
        + (K * r ^ ss d * (r ^ ss d * ‖x1 - x2‖ ^ (-Qa d)))
          * ‖y - x2‖ ^ (-ss d) := by
 obtain ⟨-, hp2, hp3⟩ := H3.Z9 hd
 have hs := T8.Y7 hd
 have hps : Qa d = ss d + 2 := by simp only [ss]; ring
 have hs1 : ss d < 1 := by linarith
 have hp0 : 0 <= Qa d := by linarith
 obtain ⟨⟨ca, la, na⟩, -, hH0, hHC⟩ := h.reg
 obtain ⟨⟨ca', la', na'⟩, -, hH0', hHC'⟩ := h'.reg
 obtain ⟨hδ0, h16, hδb, hδa, hRa, hRb, hRδ, hR0, hRsq, -⟩ := T8.qX hΛa hΛb hr hδ
 have htri := T8.tri x1 x2
 have hth := V9 (Vf hd) hr hδ0 (by linarith)
 have hF := fun (x : Qc d) (h1 : 2 * r <= ‖x - x1‖) (h2 : 2 * r <= ‖x - x2‖) => fct h h1 h2
 have hF' := fun (x : Qc d) (h1 : 2 * r <= ‖x - x1‖) (h2 : 2 * r <= ‖x - x2‖) => fct h' h1 h2
 have hlip := fun (x : Qc d) (h1 : 2 * r <= ‖x - x1‖) (h2 : 2 * r <= ‖x - x2‖) => lip hL hex hr h h' h1 h2
 have hq := fun (x : Qc d) (h1 : 2 * r <= ‖x - x1‖) (h2 : 2 * r <= ‖x - x2‖) => (h.eqs h1 h2).1.1
 have hq' := fun (x : Qc d) (h1 : 2 * r <= ‖x - x1‖) (h2 : 2 * r <= ‖x - x2‖) => (h'.eqs h1 h2).1.2
 have hup := fun (x : Qc d) (h1 : 2 * r <= ‖x - x1‖) => jR h h1
 clear h h'
 generalize ‖x1 - x2‖ = δ at *
 generalize QS (r * δ) = R at *
 have h2b : 2 * r <= Λb * r := Qd hΛb hr.le
 have hrs : 0 < r ^ ss d := Qh hr _
 have hδp : 0 < δ ^ (-Qa d) := Qh hδ0 _
 have hθ : 0 < (r / δ) ^ (sg / 2) := Qh (div_pos hr hδ0) _
 have hRs2 : 0 < R ^ (ss d / 2) := Qh hR0 _
 have h2p : (0:ℝ) < 2 ^ Qa d := Qh (by norm_num) _
 have hA1 : 0 <= K * r ^ ss d * (r / δ) ^ (sg / 2) := by positivity
 have hA2 : 0 <= K * r ^ ss d * (r ^ ss d * δ ^ (-Qa d)) := by positivity
 have bl1 := fun (x : Qc d) (hx : R <= ‖x - x1‖) (hx' : Λb * r <= ‖x - x2‖) =>
  hb x1 x r (2 * V x - a x) hr (by linarith) (by
      obtain ⟨a0, b0, m0, -, -, w1, -⟩ := hF x (by linarith) (by linarith)
      linarith)
 have bl2 := fun (x : Qc d) (hx : R <= ‖x - x1‖) (hx' : Λb * r <= ‖x - x2‖) =>
  hb x2 x r (2 * V x - a x) hr (by linarith) (by
      obtain ⟨a0, b0, m0, -, -, -, w1⟩ := hF x (by linarith) (by linarith)
      linarith)
 have hB1 : ∀ x : Qc d, R <= ‖x - x1‖ -> Λb * r <= ‖x - x2‖ ->
      K * r ^ ss d * (r / δ) ^ (sg / 2) * ‖x - x1‖ ^ (-Qa d)
      <= (K * r ^ ss d * (r / δ) ^ (sg / 2)) * NN d R x1 x := fun x hx hx' =>
  Qb ((bl1 x hx hx').2.2.2 R hRb hx).2.1 hA1
 have hB1' : ∀ x : Qc d, R <= ‖x - x1‖ -> Λb * r <= ‖x - x2‖ -> 0 <= (K * r ^ ss d * (r / δ) ^ (sg / 2)) * NN d R x1 x := fun x hx hx' => (Qk hA1 (Qt (QT _) _)).trans (hB1 x hx hx')
 have hB2 : ∀ x : Qc d, 0 <= (K * r ^ ss d * (r ^ ss d * δ ^ (-Qa d))) * ‖x - x2‖ ^ (-ss d) := fun x => Qk hA2 (Qt (QT _) _)
 have hCN : ∀ x : Qc d, 0 < ‖x - x1‖ -> ContDiffAt ℝ 2 (NN d R x1) x := fun x hx =>
  (Qu.mul (H3.Z8 x1 _ (T8.Yw hx))).sub (Qu.mul (H3.Z8 x1 _ (T8.Yw hx)))
 refine T.Js (x1 := x1) (x2 := x2) (R1 := R) (R2 := Λb * r)
  (G := fun y => H' * a y - H * a' y)
  (B := fun y => (K * r ^ ss d * (r / δ) ^ (sg / 2)) * NN d R x1 y + (K * r ^ ss d * (r ^ ss d * δ ^ (-Qa d))) * ‖y - x2‖ ^ (-ss d))
  (W := fun y => 2 * V y - a y)
  (S := fun y => (2 * (V' y - V y) + a y) * (H * a' y))
  (fun x _ _ => ((Qy.mul ca).sub (Qy.mul ca')).contDiffAt)
  (fun x hx hx' => (Qu.mul (hCN x (by linarith))).add (Qu.mul (H3.Z8 x2 _ (T8.Yw (by linarith)))))
  (fun x hx hx' => (bl1 x hx.le hx'.le).1)
  (fun x hx hx' _ => ?_) (fun x hx hx' => ?_) (fun x hx hx' => ?_) (fun x hx hx' => ?_)
  (fun ε hε => ?_) y hy1 hy2
 · rw [q6 ca ca']
   exact Vx hH0 hH0' (hq x (by linarith) (by linarith)) (hq' x (by linarith) (by linarith))
 · have hx0 : 0 < ‖x - x1‖ := by linarith
   have hx0' : 0 < ‖x - x2‖ := by linarith
   have hE := H3.Yd (hCN x hx0) (H3.Z8 x2 (-ss d) (T8.Yw hx0'))
      (K * r ^ ss d * (r / δ) ^ (sg / 2))
      (K * r ^ ss d * (r ^ ss d * δ ^ (-Qa d)))
   refine (hE.le.trans (T8.qN hA1 hA2 ((bl1 x hx.le hx'.le).2.2.2 R hRb hx.le).1 (bl2 x hx.le hx'.le).2.1)).trans (sub_le_sub_left ?_ _)
   have hQp : 0 < ‖x - x1‖ ^ (-Qa d - ss d / 2 - 2) := Qh hx0 _
   have sa := (T8.VK hs hps hr hδ0 hR0 hRsq hx.le).trans (Qd hth (Wl hRs2 hQp).le)
   have hP1p : 0 < ‖x - x1‖ ^ (-Qa d) := Qh hx0 _
   have hP2p : 0 < ‖x - x2‖ ^ (-Qa d) := Qh hx0' _
   have hX := Qk hθ.le (Qk hRs2.le hQp.le)
   have sb := T8.jH hp0 hδ0 hrs.le hx0 hx0' (htri x) hX sa
   have hY := Qk (Qk hrs.le hδp.le) hP2p.le
   have h1 := T8.zm hrs.le hC (WP hN hC) hX hY h2p.le sa sb k1
   obtain ⟨-, -, m0', u', -, -, -⟩ := hF' x (by linarith) (by linarith)
   obtain ⟨-, -, m0, u, -, -, -⟩ := hF x (by linarith) (by linarith)
   have i1 := (abs_le.1 (hlip x (by linarith) (by linarith))).1
   have z1 : 0 <= C * r ^ ss d * ‖x - x1‖ ^ (-Qa d) := by positivity
   have z2 : 0 <= C * r ^ ss d * ‖x - x2‖ ^ (-Qa d) := by positivity
   have t2 : H * a' x <= C * (2 * C * r ^ ss d * ‖x - x1‖ ^ (-Qa d)) := QQ hHC (by linarith) (na' x) hC
   have t3 : 2 * (V' x - V x) + a x
       <= 2 * (N + C) * r ^ ss d * (‖x - x1‖ ^ (-Qa d)
         + ‖x - x2‖ ^ (-Qa d)) := by linarith
   have t4 : 0 <= 2 * (N + C) * r ^ ss d * (‖x - x1‖ ^ (-Qa d) + ‖x - x2‖ ^ (-Qa d)) := by positivity
   have h2 := QQ t3 t2 (Qk hH0 (na' x)) t4
   refine (h2.trans h1).trans (le_of_eq ?_)
   ring
 · have d1 := hup x (by linarith)
   have d3 := hnear x (by linarith) (by linarith)
   have b1 := hB1 x hx.ge hx'
   have b2 := hB2 x
   obtain ⟨er1, er2⟩ := ko Xi (by norm_num [sg]) hps hr hδ0 (by linarith) hR0 hRsq
   show H' * a x - H * a' x <= _
   rw [hx] at d1 d3 b1
   have hE : 0 <= r ^ ss d * (r / δ) ^ (sg / 2) * R ^ (-Qa d) := Qk (Qk hrs.le hθ.le) (Qt hR0.le _)
   refine T8.kn (F := r ^ ss d * R ^ (-Qa d))
      (b' := H' * (r ^ ss d * R ^ (-Qa d)) - C * (r ^ ss d * (r / δ) ^ (sg / 2) * R ^ (-Qa d)))
      (E := r ^ ss d * (r / δ) ^ (sg / 2) * R ^ (-Qa d))
      (E2 := δ ^ (-(2:ℝ)) * r ^ ss d * R ^ (-ss d)) hC hC2 hH0 hHC hH0' hHC' hE
      ?_ le_rfl ?_ er2 k2 ?_
   · rw [<- er1]; linarith
   · rw [<- er1]; linarith
   · linarith
 · have hge : δ / 2 <= ‖x - x1‖ := by linarith [htri x]
   obtain ⟨-, -, m0, u, -, -, -⟩ := hF x (by linarith) (by linarith)
   have b1 := hB1' x hx hx'.ge
   show H' * a x - H * a' x <= _
   have t1 : 0 <= H * a' x := Qk hH0 (na' x)
   have t3 := Qb (T8.qZ hp0 hδ0 hge) (Qk hC hrs.le)
   have t2 : H' * a x <= C * (C * r ^ ss d * (2 ^ Qa d * δ ^ (-Qa d))) := QQ hHC' ((by linarith : a x <= _).trans t3) (na x) hC
   have h2 := Qd (T8.q5 (s := ss d) (by linarith) hr hx' k3) (Qk hrs.le hδp.le)
   have h3 : 0 <= C * (C * r ^ ss d * (2 ^ Qa d * δ ^ (-Qa d))) := by positivity
   linarith
 · have ht : Qq (fun y => H' * a y - H * a' y) (Qn (Qc d)) (𝓝 0) := by
      have := (la.const_mul H').sub (la'.const_mul H)
      simpa using this
   filter_upwards [ht.eventually (gt_mem_nhds hε), (H3.Ye x1).eventually_ge_atTop R, (H3.Ye x2).eventually_ge_atTop (Λb * r)] with x hx h1 h2
   have b1 := hB1' x h1 h2
   have b2 := hB2 x
   linarith
def FDS (d : ℕ) (C Λ F : ℝ) : Prop :=
 ∀ (r H G E H' G' E' : ℝ) (x1 x2 : Qc d) (V a b m V' a' b' m' : Qc d -> ℝ),
   0 < r -> Λ * r <= ‖x1 - x2‖ -> YA C r H G x1 x2 V a b m E ->
   YA C r H' G' x1 x2 V' a' b' m' E' ->
   ∀ y, QS (r * ‖x1 - x2‖) <= ‖y - x1‖ -> Λ * r <= ‖y - x2‖ ->
     |H' * a y - H * a' y|
        <= F * r ^ ss d * ((r / ‖x1 - x2‖) ^ (sg / 2) * ‖y - x1‖ ^ (-Qa d)
            + r ^ ss d * ‖x1 - x2‖ ^ (-Qa d) * ‖y - x2‖ ^ (-ss d))
lemma XK (hd : d = 2 ∨ d = 3) (hC : 0 <= C)
  (hex : ∀ f : Qc d -> ℝ, Yf f -> ∃ v, Sol f v) :
  ∃ Λ F : ℝ, 2 <= Λ /\ 0 < F /\ FDS d C Λ F := by
 obtain ⟨Λb, c, hΛb, hc, hb⟩ := T.Ub hd hC
 obtain ⟨N, hN, hL⟩ := T.JN hd hC
 have h2p : (0:ℝ) < 2 ^ Qa d := Qh (by norm_num) _
 have hΛbs : 0 < Λb ^ ss d := Qh (by linarith) _
 have hΛs : 0 < (Λb + 4) ^ ss d := Qh (by linarith) _
 obtain ⟨C2, hC2, j1, j2, j3⟩ : ∃ C2 : ℝ, 0 < C2 /\ 1536 * C <= C2 * c /\ 384 * (Λb + 4) ^ ss d <= C2 /\ 8 * C <= C2 := by
  have a1 : 0 <= 1536 * C / c := by positivity
  refine ⟨1536 * C / c + 384 * (Λb + 4) ^ ss d + 8 * C + 1, by positivity, ?_, by linarith, by linarith⟩
  rw [<- WY hc]; linarith
 obtain ⟨K, hK0, k1, k2, k3⟩ : ∃ K : ℝ, 0 < K /\
      4 * C ^ 2 * (N + C) * (2 + 2 ^ Qa d) <= K * c /\ 2 * C * (C + C2) <= K /\
      2 * C ^ 2 * 2 ^ Qa d * Λb ^ ss d <= K := by
  have a1 : 0 <= 4 * C ^ 2 * (N + C) * (2 + 2 ^ Qa d) / c := by positivity
  have a2 : 0 <= 2 * C * (C + C2) := by positivity
  have a3 : 0 <= 2 * C ^ 2 * 2 ^ Qa d * Λb ^ ss d := by positivity
  refine ⟨4 * C ^ 2 * (N + C) * (2 + 2 ^ Qa d) / c + 2 * C * (C + C2) + 2 * C ^ 2 * 2 ^ Qa d * Λb ^ ss d + 1, by linarith, ?_, by linarith, by linarith⟩
  rw [<- WY hc]; linarith
 have one : ∀ (r H G E H' G' E' : ℝ) (x1 x2 : Qc d) (V a b m V' a' b' m' : Qc d -> ℝ),
      0 < r -> (Λb + 4 + Λb) ^ 2 * r <= ‖x1 - x2‖ -> YA C r H G x1 x2 V a b m E ->
      YA C r H' G' x1 x2 V' a' b' m' E' ->
      ∀ y, QS (r * ‖x1 - x2‖) <= ‖y - x1‖ -> (Λb + 4 + Λb) ^ 2 * r <= ‖y - x2‖ ->
      H' * a y - H * a' y
       <= 2 * K * r ^ ss d * ((r / ‖x1 - x2‖) ^ (sg / 2) * ‖y - x1‖ ^ (-Qa d)
           + r ^ ss d * ‖x1 - x2‖ ^ (-Qa d) * ‖y - x2‖ ^ (-ss d)) := by
  intro r H G E H' G' E' x1 x2 V a b m V' a' b' m' hr hδ h h' y hy1 hy2
  obtain ⟨hδ0, h16, hδb, hδa, hRa, hRb, hRδ, hR0, hRsq, hΛΛ⟩ := T8.qX (by linarith : 2 <= Λb + 4) hΛb hr hδ
  have main := zI hd hC hN.le hC2.le (by linarith) hΛb hK0.le hex hL hb k1 k2 k3 hr hδ h h'
      (fun y h1 h2 => qI hd hC hΛb hb hC2.le j1 j2 j3 hr hδa h' y h1 h2)
      y hy1 (hΛΛ.trans hy2)
  have h2b : 2 * r <= Λb * r := Qd hΛb hr.le
  obtain ⟨a0, b0, m0, -, -, w1, -⟩ := fct h (y := y) (by linarith) (by linarith)
  have hN := ((hb x1 y r (2 * V y - a y) hr (by linarith) (by linarith)).2.2.2 _ hRb hy1).2.2
  have hrs : 0 < r ^ ss d := Qh hr _
  have hδp : 0 < ‖x1 - x2‖ ^ (-Qa d) := Qh hδ0 _
  have hθ : 0 < (r / ‖x1 - x2‖) ^ (sg / 2) := Qh (div_pos hr hδ0) _
  have h1 := Qb hN (Qk (Qk hK0.le hrs.le) hθ.le)
  have h2 : 0 <= K * r ^ ss d * (r ^ ss d * ‖x1 - x2‖ ^ (-Qa d)) * ‖y - x2‖ ^ (-ss d) :=
      Qk (Qk (Qk hK0.le hrs.le) (Qk hrs.le hδp.le)) (Qt (QT _) _)
  linarith
 refine ⟨(Λb + 4 + Λb) ^ 2, 2 * K, by nlinarith, by positivity, ?_⟩
 intro r H G E H' G' E' x1 x2 V a b m V' a' b' m' hr hδ h h' y hy1 hy2
 have h1 := one r H G E H' G' E' x1 x2 V a b m V' a' b' m' hr hδ h h' y hy1 hy2
 have h2 := one r H' G' E' H G E x1 x2 V' a' b' m' V a b m hr hδ h' h y hy1 hy2
 exact abs_le.2 ⟨by linarith, h1⟩
lemma zr {A B A' B' M W L : ℝ} (hA : A <= A') (hB : B <= B') (hB0 : 0 <= B) (hA0 : 0 <= A')
  (h : 2 * W * M - 2 * A * B - 2 * M * (A + B) - M ^ 2 <= L) :
  (2 * W - 2 * (A + B) - M) * M - L <= 2 * (A' * B') := by
 have := QQ hA hB hB0 hA0
 linarith
set_option maxHeartbeats 400000 in
lemma jB (hd : d = 2 ∨ d = 3) {Λ c K : ℝ} (hC : 0 <= C) (hΛ : 2 <= Λ) (hc : 0 < c)
  (hb : T9.Blk d C Λ c) (hK0 : 0 <= K) (hK1 : 64 * C ^ 2 <= c * K) (hK2 : 16 * C * Λ <= K)
  (hr : 0 < r) (hδ : 2 * Λ * r <= ‖x1 - x2‖) (h : YA C r H G x1 x2 V a b m E) :
  ∀ y, Λ * r <= ‖y - x1‖ -> Λ * r <= ‖y - x2‖ ->
    m y <= K * r ^ (2 * ss d) * ‖x1 - x2‖ ^ (-Qa d)
        * (‖y - x1‖ ^ (-ss d) + ‖y - x2‖ ^ (-ss d)) := by
 obtain ⟨-, hp2, hp3⟩ := H3.Z9 hd
 have hs1 : ss d <= 1 := by unfold ss; linarith
 obtain ⟨-, ⟨hcd, hlim, hq⟩, -, -⟩ := h.reg
 have h2r : 2 * r <= Λ * r := Qd hΛ hr.le
 have hLr : 0 < Λ * r := by positivity
 have hδ0 : 0 < ‖x1 - x2‖ := Wo (by positivity) hδ
 have htri := T8.tri x1 x2
 have hE := Qh hr (ss d)
 have hEE := T9.J3 (s := ss d) hr
 have hDl := Qh hδ0 (-Qa d)
 have hin := T9.qo (Λ := Λ) hr (by linarith) hs1
 have key := T9.jq (M1 := K * r ^ (2 * ss d) * ‖x1 - x2‖ ^ (-Qa d)) (M2 := 0)
  (x1 := x1) (x2 := x2) (W := fun y => 2 * V y - 2 * (a y + b y) - m y) hΛ hc hb hr
  (le_refl (Λ * r)) (by positivity) le_rfl hcd hlim
  (fun y h1 h2 => (fct h (h2r.trans h1) (h2r.trans h2)).2.2.2.2.2.1)
  (fun y h1 h2 => (fct h (h2r.trans h1) (h2r.trans h2)).2.2.2.2.2.2)
  ?_ ?_
 · intro y h1 h2
   have := key y h1 h2
   linarith
 · intro y h1 h2
   obtain ⟨a0, b0, m0, u1, u2, -, -⟩ := fct h (h2r.trans h1) (h2r.trans h2)
   have t2 := T9.U5 hδ0 (hLr.trans_le h1) (hLr.trans_le h2) (by linarith) hp3.le (htri y)
   have hX1 := Qh (hLr.trans_le h1) (-Qa d)
   have hX2 := Qh (hLr.trans_le h2) (-Qa d)
   have ua : a y <= C * r ^ ss d * ‖y - x1‖ ^ (-Qa d) := by linarith
   have ub : b y <= C * r ^ ss d * ‖y - x2‖ ^ (-Qa d) := by linarith
   have t1 := zr ua ub b0 (by positivity) (h.eqs (h2r.trans h1) (h2r.trans h2)).2.1
   refine t1.trans ?_
   generalize ‖y - x1‖ ^ (-Qa d) = X1 at *
   generalize ‖y - x2‖ ^ (-Qa d) = X2 at *
   generalize ‖x1 - x2‖ ^ (-Qa d) = Δ at *
   rw [hEE]
   generalize r ^ ss d = E at *
   have t3 := Qb t2 (by positivity : 0 <= 2 * C ^ 2 * (E * E))
   have t4 := Qd hK1 (by positivity : 0 <= E * E * Δ * (X1 + X2))
   have t5 : 0 <= C ^ 2 * (E * E * Δ * (X1 + X2)) := by positivity
   linarith
 · intro y h1 h2 h0
   obtain ⟨a0, b0, m0, u1, u2, -, -⟩ := fct h (h2r.trans h1) (h2r.trans h2)
   have hY1 := Qh (hLr.trans_le h1) (-ss d)
   have hY2 := Qh (hLr.trans_le h2) (-ss d)
   have fin : ∀ X Y1 Y2 : ℝ, 0 < Y2 -> m y <= C * r ^ ss d * X ->
       X <= 8 * ‖x1 - x2‖ ^ (-Qa d) -> Y1 = (Λ * r) ^ (-ss d) ->
       m y <= K * r ^ (2 * ss d) * ‖x1 - x2‖ ^ (-Qa d) * (Y1 + Y2) := by
      intro X Y1 Y2 hY hX1 hX2 hY1
      rw [hY1]
      generalize ‖x1 - x2‖ ^ (-Qa d) = Δ at *
      have hF : 0 < r ^ (2 * ss d) := Qh hr _
      have hG : 0 < (Λ * r) ^ (-ss d) := Qh hLr _
      generalize r ^ (2 * ss d) = F at *
      generalize (Λ * r) ^ (-ss d) = L at *
      generalize r ^ ss d = E at *
      have k1 := Qb hX2 (by positivity : 0 <= C * E)
      have k2 := Qb hin (by positivity : 0 <= 8 * C * Δ)
      have k3 := Qd hK2 (by positivity : 0 <= Δ * (F * L))
      have k4 : 0 <= K * F * Δ * Y2 := by positivity
      have k5 : 0 <= C * Λ * (Δ * (F * L)) := by positivity
      linarith
   rw [zero_mul, add_zero]
   rcases h0 with h0 | h0
   · refine fin (‖y - x2‖ ^ (-Qa d)) _ _ hY2 (by linarith) (T9.YV hδ0 (by linarith) hp3.le ?_) (by rw [h0])
     linarith [htri y]
   · rw [add_comm (‖y - x1‖ ^ (-ss d))]
     refine fin (‖y - x1‖ ^ (-Qa d)) _ _ hY1 (by linarith) (T9.YV hδ0 (by linarith) hp3.le ?_) (by rw [h0])
     linarith [htri y]
set_option maxHeartbeats 400000 in
lemma jC (hd : d = 2 ∨ d = 3) {Λ c K K2 : ℝ} (hC : 0 <= C) (hΛ : 2 <= Λ)
  (hb : T9.Blk d C Λ c) (hK0 : 0 <= K) (hK1 : 64 * C ^ 2 <= c * K2) (hK2 : 128 * K <= K2)
  (hr : 0 < r) (hδ : 2 * Λ * r <= ‖x1 - x2‖) (h : YA C r H G x1 x2 V a b m E)
  (hD : ∀ y, Λ * r <= ‖y - x1‖ -> Λ * r <= ‖y - x2‖ ->
      m y <= K * r ^ (2 * ss d) * ‖x1 - x2‖ ^ (-Qa d)
          * (‖y - x1‖ ^ (-ss d) + ‖y - x2‖ ^ (-ss d))) :
  ∀ y, 4 * ‖x1 - x2‖ <= ‖y - x1‖ ->
    m y <= 2 * K2 * r ^ (2 * ss d) * ‖x1 - x2‖ ^ (-ss d) * ‖y - x1‖ ^ (-Qa d) := by
 obtain ⟨-, hp2, hp3⟩ := H3.Z9 hd
 have hs0 : 0 <= ss d := by unfold ss; linarith
 obtain ⟨-, ⟨hcd, hlim, hq⟩, -, -⟩ := h.reg
 have h2r : 2 * r <= Λ * r := Qd hΛ hr.le
 have hLr : 0 < Λ * r := by positivity
 have hδ0 : 0 < ‖x1 - x2‖ := Wo (by positivity) hδ
 have hδL : Λ * r <= ‖x1 - x2‖ := by linarith
 have htri : ∀ y, ‖y - x1‖ <= ‖x1 - x2‖ + ‖y - x2‖ := by
  intro y
  calc ‖y - x1‖ = ‖(y - x2) - (x1 - x2)‖ := by congr 1; abel
      _ <= ‖y - x2‖ + ‖x1 - x2‖ := norm_sub_le _ _
      _ = _ := add_comm _ _
 have hE := Qh hr (ss d)
 have hF := Qh hr (2 * ss d)
 have hEE := T9.J3 (s := ss d) hr
 have hDl := Qh hδ0 (-Qa d)
 have hDs := Qh hδ0 (-ss d)
 have hK20 : 0 <= K2 := by linarith
 set M := K2 * r ^ (2 * ss d) * ‖x1 - x2‖ ^ (-ss d) with hM
 have hM0 : 0 <= M := by positivity
 have hNN : ∀ y, 4 * ‖x1 - x2‖ <= ‖y - x1‖ -> ContDiffAt ℝ 2 (NN d (4 * ‖x1 - x2‖) x1) y := by
  intro y hy
  have hy1 := H3.Ya (by positivity) hy
  exact (Qu.mul (H3.Z8 x1 _ hy1)).sub (Qu.mul (H3.Z8 x1 _ hy1))
 have hblk : ∀ y, 4 * ‖x1 - x2‖ <= ‖y - x1‖ -> _ := fun y hy =>
  hb x1 y r (2 * V y - 2 * (a y + b y) - m y) hr (by linarith) (fct h (by linarith) (by linarith [htri y])).2.2.2.2.2.1
 have hsph : ∀ y, ‖y - x1‖ = 4 * ‖x1 - x2‖ -> m y <= M * NN d (4 * ‖x1 - x2‖) x1 y := by
  intro y h1
  have hy : 4 * ‖x1 - x2‖ <= ‖y - x1‖ := h1.ge
  have k2 := ((hblk y hy).2.2.2 (4 * ‖x1 - x2‖) (by linarith) hy).2.1
  have k1 := hD y (by linarith) (by linarith [htri y])
  have e1 : ‖y - x1‖ ^ (-ss d) <= ‖x1 - x2‖ ^ (-ss d) := QH hδ0 (by linarith) (by linarith)
  have e2 : ‖y - x2‖ ^ (-ss d) <= ‖x1 - x2‖ ^ (-ss d) := QH hδ0 (by linarith [htri y]) (by linarith)
  have e3 : ‖x1 - x2‖ ^ (-Qa d) <= 64 * ‖y - x1‖ ^ (-Qa d) := by
      have i1 := T9.YV (p := Qa d) (δ := 2 * ‖x1 - x2‖) (a := ‖x1 - x2‖) (by positivity) (by linarith) hp3.le (by linarith)
      have i2 := T9.YV (p := Qa d) (δ := ‖y - x1‖) (a := 2 * ‖x1 - x2‖) (by linarith) (by linarith) hp3.le (by linarith)
      linarith
  rw [hM]
  have hX := Qh (by linarith : 0 < ‖y - x1‖) (-Qa d)
  generalize ‖y - x1‖ ^ (-ss d) = Y1 at *
  generalize ‖y - x2‖ ^ (-ss d) = Y2 at *
  generalize ‖y - x1‖ ^ (-Qa d) = X at *
  generalize ‖x1 - x2‖ ^ (-Qa d) = Δ at *
  generalize ‖x1 - x2‖ ^ (-ss d) = L at *
  generalize r ^ (2 * ss d) = F at *
  have j1 := Qb (WU e1 e2) (by positivity : 0 <= K * F * Δ)
  have j2 := Qb e3 (by positivity : 0 <= 2 * K * F * L)
  have j3 := Qd hK2 (by positivity : 0 <= F * L * X)
  have j4 := Qb k2 (by positivity : 0 <= K2 * F * L)
  linarith
 have key := T.Js (x1 := x1) (x2 := x1) (R1 := 4 * ‖x1 - x2‖) (R2 := 4 * ‖x1 - x2‖)
  (G := m) (B := fun y => M * NN d (4 * ‖x1 - x2‖) x1 y)
  (W := fun y => 2 * V y - 2 * (a y + b y) - m y)
  (S := fun y => (2 * V y - 2 * (a y + b y) - m y) * m y - Qp m y)
  (fun x _ _ => hcd.contDiffAt)
  (fun x h1 _ => Qu.mul (hNN x h1))
  (fun x h1 _ => (hblk x h1.le).1)
  (fun x h1 h2 _ => by simp)
  ?_ ?_ ?_ ?_
 · intro y hy
   have k := key y hy hy
   have k2 := ((hblk y hy).2.2.2 (4 * ‖x1 - x2‖) (by linarith) hy).2.2
   have k3 := Qb k2 hM0
   calc _ <= _ := k
      _ <= _ := k3
      _ = _ := by rw [hM]; ring
 · intro y h1 _
   have hy := h1.le
   have l1 : 2 * r <= ‖y - x1‖ := by linarith
   have l2 : 2 * r <= ‖y - x2‖ := by linarith [htri y]
   obtain ⟨a0, b0, m0, u1, u2, -, -⟩ := fct h l1 l2
   have hy0 : 0 < ‖y - x1‖ := by linarith
   have hX1 := Qh hy0 (-Qa d)
   have ua : a y <= C * r ^ ss d * ‖y - x1‖ ^ (-Qa d) := by linarith
   have ub : b y <= C * r ^ ss d * ‖y - x2‖ ^ (-Qa d) := by linarith
   have t1 := zr ua ub b0 (by positivity) (h.eqs l1 l2).2.1
   have k2 := ((hblk y hy).2.2.2 (4 * ‖x1 - x2‖) (by linarith) hy).1
   have t2 : ‖y - x2‖ ^ (-Qa d) <= 8 * ‖y - x1‖ ^ (-Qa d) := T9.YV hy0 (by linarith) hp3.le (by linarith [htri y])
   have t3 := T9.kP (p := Qa d) hδ0 hs0 (by unfold ss; ring) (by linarith : ‖x1 - x2‖ <= ‖y - x1‖)
   have hZ := Qh hy0 (-Qa d - ss d / 2 - 2)
   have hR := Qh (by positivity : 0 < 4 * ‖x1 - x2‖) (ss d / 2)
   rw [H3.Yj (hNN y hy)]
   have k3 := Qb k2 hM0
   have main : 2 * ((C * r ^ ss d * ‖y - x1‖ ^ (-Qa d)) * (C * r ^ ss d * ‖y - x2‖ ^ (-Qa d)))
       <= M * (c * (4 * ‖x1 - x2‖) ^ (ss d / 2)
         * ‖y - x1‖ ^ (-Qa d - ss d / 2 - 2)) := by
      clear t1 k3 k2 hblk hsph hD
      rw [hM, hEE]
      generalize ‖y - x1‖ ^ (-Qa d - ss d / 2 - 2) = Z at *
      generalize (4 * ‖x1 - x2‖) ^ (ss d / 2) = Q at *
      generalize ‖y - x1‖ ^ (-Qa d) = X1 at *
      generalize ‖y - x2‖ ^ (-Qa d) = X2 at *
      generalize ‖x1 - x2‖ ^ (-ss d) = L at *
      generalize r ^ ss d = E at *
      have u1 := Qb t2 (by positivity : 0 <= 2 * C ^ 2 * (E * E) * X1)
      have u2 := Qb t3 (by positivity : 0 <= 16 * C ^ 2 * (E * E))
      have u3 := Qd hK1 (by positivity : 0 <= E * E * (L * (Q * Z)))
      have u4 : 0 <= C ^ 2 * (E * E * (L * (Q * Z))) := by positivity
      linarith
   linarith
 · exact fun y h1 _ => hsph y h1
 · exact fun y _ h2 => hsph y h2
 · intro ε hε
   filter_upwards [hlim.eventually (gt_mem_nhds hε), (H3.Ye x1).eventually (Q7 (4 * ‖x1 - x2‖))] with x hx hx1
   have k2 := ((hblk x hx1).2.2.2 (4 * ‖x1 - x2‖) (by linarith) hx1).2.1
   have k3 := Qk hM0 ((Qt (QT (x - x1)) _).trans k2)
   linarith
def DUS (d : ℕ) (C Λ U : ℝ) : Prop :=
 ∀ (r H G E : ℝ) (x1 x2 : Qc d) (V a b m : Qc d -> ℝ),
   0 < r -> Λ * r <= ‖x1 - x2‖ -> YA C r H G x1 x2 V a b m E ->
   (∀ y, Λ * r <= ‖y - x1‖ -> Λ * r <= ‖y - x2‖ ->
     m y <= U * r ^ (2 * ss d) * ‖x1 - x2‖ ^ (-Qa d)
         * (‖y - x1‖ ^ (-ss d) + ‖y - x2‖ ^ (-ss d))) /\
   ∀ y, 4 * ‖x1 - x2‖ <= ‖y - x1‖ ->
     m y <= U * r ^ (2 * ss d) * ‖x1 - x2‖ ^ (-ss d) * ‖y - x1‖ ^ (-Qa d)
lemma VZ (hd : d = 2 ∨ d = 3) (hC : 0 <= C) : ∃ Λ U : ℝ, 2 <= Λ /\ 0 < U /\ DUS d C Λ U := by
 obtain ⟨Λ, c, hΛ, hc, hb⟩ := T.Ub hd hC
 have hΛ0 : 0 < Λ := by linarith
 have hq : 0 <= 64 * C ^ 2 / c := by positivity
 have hq' : c * (64 * C ^ 2 / c) = 64 * C ^ 2 := by field_simp
 have hCL : 0 <= 16 * C * Λ := by positivity
 obtain ⟨K, hK⟩ : ∃ K, K = 64 * C ^ 2 / c + 16 * C * Λ + 1 := ⟨_, rfl⟩
 have hK0 : 0 < K := by rw [hK]; positivity
 have hK1 : 64 * C ^ 2 <= c * K := by
  rw [hK, mul_add, mul_add, hq']
  have := Qk hc.le hCL
  linarith
 have hK2 : 64 * C ^ 2 <= c * (128 * K) := by
  have := Wl hc hK0
  linarith
 refine ⟨2 * Λ, 256 * K, by linarith, by positivity, ?_⟩
 intro r H G E x1 x2 V a b m hr hδ h
 have h1 := jB hd hC hΛ hc hb hK0.le hK1 (by linarith) hr hδ h
 have h2 := jC hd hC hΛ hb hK0.le hK2 le_rfl hr hδ h h1
 have hLr : 0 < Λ * r := by positivity
 constructor
 · intro y y1 y2
   refine (h1 y (by linarith) (by linarith)).trans ?_
   have : 0 <= r ^ (2 * ss d) * ‖x1 - x2‖ ^ (-Qa d) * (‖y - x1‖ ^ (-ss d) + ‖y - x2‖ ^ (-ss d)) := by positivity
   have := Qk hK0.le this
   linarith
 · intro y hy
   refine (h2 y hy).trans (le_of_eq ?_)
   ring
lemma z9 {P P' W Va Va' a b m a' b' m' L L' : ℝ} (hP : 0 <= P) (hP' : 0 <= P')
  (hW : W = 2 * Va - 2 * (a + b) - m)
  (h1 : 2 * Va * m - 2 * a * b - 2 * m * (a + b) - m ^ 2 <= L)
  (h2 : L' <= 2 * Va' * m' - 2 * a' * b') :
  W * (P' * m + -P * m') - (P' * L + -P * L')
    <= (P' * ((b + b) * a) - P * ((b' + b') * a'))
      + -(P * m' * (2 * (Va - Va') - 2 * (a + b) - m)) := by
 have := Qb h1 hP'
 have := Qb h2 hP
 rw [hW]
 linarith
set_option maxHeartbeats 1000000 in
lemma km (hd : d = 2 ∨ d = 3) {Λ c N F U K : ℝ} (hC : 0 <= C) (hΛ : 2 <= Λ) (hc : 0 < c)
  (hF : 0 <= F) (hU : 0 <= U) (hK0 : 0 <= K)
  (hK1 : 4 * C ^ 2 * U * (N + C) + 68 * C ^ 2 * F <= c * K) (hK2 : 2 * C ^ 2 * U <= K)
  (hb : T9.Blk d C Λ c) (hNL : T9.NL d C N) (hFD : FDS d C Λ F) (hDU : DUS d C Λ U)
  (hex : ∀ f : Qc d -> ℝ, Yf f -> ∃ v, Sol f v)
  {H' G' E' : ℝ} {V' a' b' m' : Qc d -> ℝ}
  (hr : 0 < r) (hδ : Λ ^ 2 * r <= ‖x1 - x2‖)
  (h : YA C r H G x1 x2 V a b m E) (h' : YA C r H' G' x1 x2 V' a' b' m' E') :
  ∀ y, QS (r * ‖x1 - x2‖) <= ‖y - x1‖ -> QS (r * ‖x1 - x2‖) <= ‖y - x2‖ ->
    H' * G' * m y - H * G * m' y
       <= K * r ^ (2 * ss d) * ‖x1 - x2‖ ^ (-Qa d)
           * ((r / ‖x1 - x2‖) ^ (sg / 2) * (‖y - x1‖ ^ (-ss d) + ‖y - x2‖ ^ (-ss d))
             + (r * ‖x1 - x2‖) ^ (ss d / 2)
               * (‖y - x1‖ ^ (-(2 * ss d)) + ‖y - x2‖ ^ (-(2 * ss d)))) := by
 obtain ⟨-, hp2, hp3⟩ := H3.Z9 hd
 have hs0 : 0 <= ss d := by unfold ss; linarith
 obtain ⟨-, ⟨hcd, hlim, hq⟩, hH, hHC⟩ := h.reg
 obtain ⟨-, ⟨hcd', hlim', hq'⟩, hH', hHC'⟩ := h'.reg
 obtain ⟨-, -, hG, hGC⟩ := h.swap.reg
 obtain ⟨-, -, hG', hGC'⟩ := h'.swap.reg
 have hΛ0 : 0 < Λ := by linarith
 have h2r : 2 * r <= Λ * r := Qd hΛ hr.le
 have hLr : 0 < Λ * r := by positivity
 have hδ0 : 0 < ‖x1 - x2‖ := Wo (by positivity) hδ
 have hδL : Λ * r <= ‖x1 - x2‖ := by
  refine le_trans (Qd ?_ hr.le) hδ
  nlinarith
 have hRL : Λ * r <= QS (r * ‖x1 - x2‖) := by
  apply Kr
  have := Qb hδ hr.le
  nlinarith
 obtain ⟨hm1, hm2⟩ := T9.kU (s := ss d) hr hδ0
 have hth := V9 (Vf hd) hr hδ0 (by linarith)
 have hsym : ‖x2 - x1‖ = ‖x1 - x2‖ := norm_sub_rev _ _
 have htri := T8.tri x1 x2
 have hR0 : 0 < QS (r * ‖x1 - x2‖) := hLr.trans_le hRL
 have hYle : ∀ ρ, QS (r * ‖x1 - x2‖) <= ρ -> ρ ^ (-ss d) <= QS (r * ‖x1 - x2‖) ^ (-ss d) := fun ρ h => QH hR0 h (by linarith)
 have hE := Qh hr (ss d)
 have hEE := T9.J3 (s := ss d) hr
 have hDl := Qh hδ0 (-Qa d)
 have hQ : 0 < (r / ‖x1 - x2‖) ^ (sg / 2) := Qh (div_pos hr hδ0) _
 have hT : 0 < (r * ‖x1 - x2‖) ^ (ss d / 2) := Qh (Wl hr hδ0) _
 have hYq : ∀ ρ, QS (r * ‖x1 - x2‖) <= ρ -> ρ ^ (-ss d) <= (r / ‖x1 - x2‖) ^ (sg / 2) / r ^ ss d := fun ρ h => by
  rw [Wm hE, mul_comm]
  refine (Qb (hYle ρ h) hE.le).trans ?_
  rw [hm1]
  exact hth
 have hqE : r ^ ss d * ((r / ‖x1 - x2‖) ^ (sg / 2) / r ^ ss d) = (r / ‖x1 - x2‖) ^ (sg / 2) := by field_simp
 have hP0 : 0 <= H * G := Qk hH hG
 have hP : H * G <= C ^ 2 := by rw [sq]; exact QQ hHC hGC hG hC
 have hP0' : 0 <= H' * G' := Qk hH' hG'
 have hP' : H' * G' <= C ^ 2 := by rw [sq]; exact QQ hHC' hGC' hG' hC
 have key := T9.jq (x1 := x1) (x2 := x2) (r := r) (R := QS (r * ‖x1 - x2‖))
  (M1 := K * r ^ (2 * ss d) * ‖x1 - x2‖ ^ (-Qa d) * (r / ‖x1 - x2‖) ^ (sg / 2))
  (M2 := K * r ^ (2 * ss d) * ‖x1 - x2‖ ^ (-Qa d) * (r * ‖x1 - x2‖) ^ (ss d / 2))
  (G := fun y => (H' * G') * m y + (-(H * G)) * m' y)
  (W := fun y => 2 * V y - 2 * (a y + b y) - m y) hΛ hc hb hr hRL (by positivity) (by positivity)
  ((Qy.mul hcd).add (Qy.mul hcd'))
  (by simpa using (hlim.const_mul (H' * G')).add (hlim'.const_mul (-(H * G))))
  (fun y h1 h2 => (fct h (h2r.trans (hRL.trans h1)) (h2r.trans (hRL.trans h2))).2.2.2.2.2.1)
  (fun y h1 h2 => (fct h (h2r.trans (hRL.trans h1)) (h2r.trans (hRL.trans h2))).2.2.2.2.2.2)
  ?_ ?_
 · intro y h1 h2
   have := key y h1 h2
   linarith
 · intro y h1 h2
   have l1 := hRL.trans h1
   have l2 := hRL.trans h2
   obtain ⟨a0, b0, m0, u1, u2, -, -⟩ := fct h (h2r.trans l1) (h2r.trans l2)
   obtain ⟨a0', b0', m0', u1', u2', -, -⟩ := fct h' (h2r.trans l1) (h2r.trans l2)
   have d1 := hFD r H G E H' G' E' x1 x2 V a b m V' a' b' m' hr hδL h h' y h1 l2
   have d2 := hFD r G H E G' H' E' x2 x1 V b a m V' b' a' m' hr (hsym ▸ hδL) h.swap h'.swap y (hsym ▸ h2) l1
   rw [hsym] at d2
   have w1 := lip hNL hex hr h h' (h2r.trans l1) (h2r.trans l2)
   have hX1 := Qh (hLr.trans_le l1) (-Qa d)
   have hX2 := Qh (hLr.trans_le l2) (-Qa d)
   have w3 : |2 * (V y - V' y) - 2 * (a y + b y) - m y| <= 2 * ((N + C) * r ^ ss d * (‖y - x1‖ ^ (-Qa d) + ‖y - x2‖ ^ (-Qa d))) := by
      obtain ⟨w4, w5⟩ := abs_le.1 w1
      rw [abs_le]
      have z1 : 0 <= C * r ^ ss d * ‖y - x1‖ ^ (-Qa d) := by positivity
      have z2 : 0 <= C * r ^ ss d * ‖y - x2‖ ^ (-Qa d) := by positivity
      constructor <;> linarith
   have u := (hDU r H' G' E' x1 x2 V' a' b' m' hr hδL h').1 y l1 l2
   have hXX := T9.U5 hδ0 (hLr.trans_le l1) (hLr.trans_le l2) (by linarith) hp3.le (htri y)
   have hY1 := hYq _ h1
   have hY2 := hYq _ h2
   have hl := (h.eqs (h2r.trans l1) (h2r.trans l2)).2.1
   have hl' := (h'.eqs (h2r.trans l1) (h2r.trans l2)).2.2
   rw [hEE] at u
   have c1 := Qk (Qk hC hE.le) hX1.le
   have c2 := Qk (Qk hC hE.le) hX2.le
   have ca : a y <= 2 * C * r ^ ss d * ‖y - x1‖ ^ (-Qa d) := by linarith only [u1, m0, c1]
   have cb : b' y <= 2 * C * r ^ ss d * ‖y - x2‖ ^ (-Qa d) := by linarith only [u2', m0', c2]
   have z1 := T9.jS hU hE hDl hqE hY1 hY2 hP0 hP m0' u w3
   have z2 := T9.kA (H1 := H) (H2' := G') (a := b y) (b := b y) hC hF hE hDl hX1 hX2 hqE hQ
      hY1 hY2 hXX hH' hHC' hG hGC a0
      ca b0' cb b0' cb d1 d2 d2
   have z3 := Qd hK1 (by positivity : 0 <= r ^ ss d * r ^ ss d
      * ‖x1 - x2‖ ^ (-Qa d) * (r / ‖x1 - x2‖) ^ (sg / 2)
      * (‖y - x1‖ ^ (-Qa d) + ‖y - x2‖ ^ (-Qa d)))
   have z4 := z9 hP0 hP0' rfl hl hl'
   rw [H3.Yd hcd.contDiffAt hcd'.contDiffAt, hEE]
   refine z4.trans ?_
   clear d1 d2 w1 w3 u u1 u2 u1' u2' hXX hY1 hY2 hl hl' z4
   linarith only [z1, z2, z3]
 · intro y h1 h2 h0
   have l1 := hRL.trans h1
   have l2 := hRL.trans h2
   have u := (hDU r H G E x1 x2 V a b m hr hδL h).1 y l1 l2
   have u0 := hq y
   have u0' := Qk hP0 (hq' y)
   have hY1 := hYle _ h1
   have hY2 := hYle _ h2
   have hF' := Qh hr (2 * ss d)
   have p1 := Qh (hLr.trans_le l1) (-ss d)
   have p2 := Qh (hLr.trans_le l2) (-ss d)
   have q1 := Qh (hLr.trans_le l1) (-(2 * ss d))
   have q2 := Qh (hLr.trans_le l2) (-(2 * ss d))
   have hZ : QS (r * ‖x1 - x2‖) ^ (-(2 * ss d)) <= ‖y - x1‖ ^ (-(2 * ss d)) + ‖y - x2‖ ^ (-(2 * ss d)) := by
      rcases h0 with h0 | h0
      · rw [h0]; linarith
      · rw [h0]; linarith
   have hZ' := Qb hZ hT.le
   rw [hm2] at hZ'
   have s1 := Qd hP' u0
   have hLp := Qh hR0 (-ss d)
   clear hYq hYle hqE hm1 hm2 hth h h' hFD hDU hb hNL
   generalize QS (r * ‖x1 - x2‖) ^ (-ss d) = L at *
   generalize ‖y - x1‖ ^ (-ss d) = Y1 at *
   generalize ‖y - x2‖ ^ (-ss d) = Y2 at *
   generalize ‖y - x1‖ ^ (-(2 * ss d)) = Z1 at *
   generalize ‖y - x2‖ ^ (-(2 * ss d)) = Z2 at *
   generalize ‖x1 - x2‖ ^ (-Qa d) = Δ at *
   generalize (r / ‖x1 - x2‖) ^ (sg / 2) = q at *
   generalize (r * ‖x1 - x2‖) ^ (ss d / 2) = T0 at *
   generalize r ^ (2 * ss d) = E2 at *
   have s2 := Qb u (QK C)
   have s3 := Qb (WU hY1 hY2) (by positivity : 0 <= C ^ 2 * U * E2 * Δ)
   have s4 := Qd hK2 (by positivity : 0 <= E2 * Δ * L)
   have s5 := Qb hZ' (by positivity : 0 <= K * E2 * Δ)
   have s6 : 0 <= K * E2 * Δ * q * (Y1 + Y2) := by positivity
   linarith
def SDS (d : ℕ) (C Λ S : ℝ) : Prop :=
 ∀ (r H G E H' G' E' : ℝ) (x1 x2 : Qc d) (V a b m V' a' b' m' : Qc d -> ℝ),
   0 < r -> Λ * r <= ‖x1 - x2‖ -> YA C r H G x1 x2 V a b m E ->
   YA C r H' G' x1 x2 V' a' b' m' E' ->
   ∀ y, QS (r * ‖x1 - x2‖) <= ‖y - x1‖ -> QS (r * ‖x1 - x2‖) <= ‖y - x2‖ ->
     |H' * G' * m y - H * G * m' y|
        <= S * r ^ (2 * ss d) * ‖x1 - x2‖ ^ (-Qa d)
            * ((r / ‖x1 - x2‖) ^ (sg / 2) * (‖y - x1‖ ^ (-ss d) + ‖y - x2‖ ^ (-ss d))
              + (r * ‖x1 - x2‖) ^ (ss d / 2)
                * (‖y - x1‖ ^ (-(2 * ss d)) + ‖y - x2‖ ^ (-(2 * ss d))))
lemma Ve (hd : d = 2 ∨ d = 3) (hC : 0 <= C)
  (hex : ∀ f : Qc d -> ℝ, Yf f -> ∃ v, Sol f v) :
  ∃ Λ S : ℝ, 2 <= Λ /\ 0 < S /\ SDS d C Λ S := by
 obtain ⟨Λ1, c, hΛ1, hc, hb⟩ := T.Ub hd hC
 obtain ⟨N, hN, hNL⟩ := T.JN hd hC
 obtain ⟨Λ2, F, hΛ2, hF, hFD⟩ := XK hd hC hex
 obtain ⟨Λ3, U, hΛ3, hU, hDU⟩ := VZ hd hC
 obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = Λ1 + Λ2 + Λ3 := ⟨_, rfl⟩
 have mono : ∀ {A r t : ℝ}, A <= Λ -> 0 < r -> Λ * r <= t -> A * r <= t := fun hA hr h => (Qd hA hr.le).trans h
 have i1 : Λ1 <= Λ := by linarith
 have i2 : Λ2 <= Λ := by linarith
 have i3 : Λ3 <= Λ := by linarith
 have hb' : T9.Blk d C Λ c := by
  intro x y r W hr h hW
  obtain ⟨a1, a2, a3, a4⟩ := hb x y r W hr (mono i1 hr h) hW
  exact ⟨a1, a2, a3, fun R hR hR' => a4 R (mono i1 hr hR) hR'⟩
 have hFD' : FDS d C Λ F := by
  intro r H G E H' G' E' x1 x2 V a b m V' a' b' m' hr h a1 a2 y hy hy2
  exact hFD r H G E H' G' E' x1 x2 V a b m V' a' b' m' hr (mono i2 hr h) a1 a2 y hy (mono i2 hr hy2)
 have hDU' : DUS d C Λ U := by
  intro r H G E x1 x2 V a b m hr h a1
  have := hDU r H G E x1 x2 V a b m hr (mono i3 hr h) a1
  exact ⟨fun y hy hy2 => this.1 y (mono i3 hr hy) (mono i3 hr hy2), this.2⟩
 obtain ⟨A, hA⟩ : ∃ A, A = 4 * C ^ 2 * U * (N + C) + 68 * C ^ 2 * F := ⟨_, rfl⟩
 have hA0 : 0 <= A := by rw [hA]; positivity
 obtain ⟨K, hK⟩ : ∃ K, K = A / c + 2 * C ^ 2 * U + 1 := ⟨_, rfl⟩
 have hK0 : 0 < K := by rw [hK]; positivity
 have hK1 : A <= c * K := by
  have e : c * (A / c) = A := by field_simp
  have e2 : 0 <= c * (2 * C ^ 2 * U) := by positivity
  rw [hK, mul_add, mul_add, e]
  linarith
 have hK2 : 2 * C ^ 2 * U <= K := by
  have : 0 <= A / c := by positivity
  linarith
 have hL2 : 2 <= Λ := by linarith
 refine ⟨Λ ^ 2, K, by nlinarith, hK0, ?_⟩
 intro r H G E H' G' E' x1 x2 V a b m V' a' b' m' hr hδ h h' y y1 y2
 have s1 := km hd hC hL2 hc hF.le hU.le hK0.le (hA ▸ hK1) hK2 hb' hNL hFD' hDU' hex hr hδ h h' y y1 y2
 have s2 := km hd hC hL2 hc hF.le hU.le hK0.le (hA ▸ hK1) hK2 hb' hNL hFD' hDU' hex hr hδ h' h y y1 y2
 exact abs_le.2 ⟨by linarith, s1⟩
end N
namespace N
open Cap T
lemma zG {A B D v E : ℝ} (hA : 0 <= A) (hB : 0 <= B) (hD : 0 <= D) (hv : A + B + D <= v)
  (h1 : Qf (-v) * (D + A * B) <= E)
  (h2 : E <= Qf (-v) * (Qf (A + B + D) - Qf A - Qf B + 1)) :
  E <= A * B + D /\ |E - Qf (-v) * (A * B + D)| <= (A + B + D) * (A * B + D) := by
 have ev := QF (-v)
 have eT := QF (A + B + D)
 have hQ : 0 <= A * B + D := by positivity
 have low : ∀ t : ℝ, 0 <= t -> 0 <= Qf t - 1 /\ Qf t - 1 <= t * Qf t := by
  intro t ht
  have i1 := W8 t
  have i2 := Qb (W8 (-t)) (QF t).le
  rw [<- WN, add_neg_cancel, WW] at i2
  constructor <;> linarith
 obtain ⟨a1, a2⟩ := low A hA
 obtain ⟨b1, b2⟩ := low B hB
 obtain ⟨d1, d2⟩ := low D hD
 have m1 := QQ a2 b2 b1 (by positivity)
 have e1 : Qf (A + B + D) = Qf A * Qf B * Qf D := by rw [WN, WN]
 have pA := QF A
 have pB := QF B
 have key : Qf (A + B + D) - Qf A - Qf B + 1 <= Qf (A + B + D) * (A * B + D) := by
  rw [e1]
  have m2 := Qb d2 (Wl pA pB).le
  have m3 := Qk (Qk (Qk hA hB) (Wl pA pB).le) d1
  linarith
 have f1 : Qf (-v) * Qf (A + B + D) <= 1 := by
  rw [<- WN]
  exact QL.mpr (by linarith)
 have f2 := (low (A + B + D) (by positivity)).2
 have k1 := h2.trans (Qb key ev.le)
 have k2 := Qd f1 hQ
 have k3 := Qd (Qb f2 ev.le) hQ
 have k4 := Qb k2 (by positivity : 0 <= A + B + D)
 refine ⟨by linarith, abs_le.2 ⟨?_, by linarith⟩⟩
 have : 0 <= (A + B + D) * (A * B + D) := by positivity
 linarith
variable {C r H G E : ℝ} {x1 x2 : Qc d} {V a b m : Qc d -> ℝ}
lemma org (hd : d = 2 ∨ d = 3) (hC : 0 <= C) {Λ c α : ℝ} (hΛ : 2 <= Λ) (hb : T9.Blk d C Λ c)
  (hr : 0 < r) (ha : 0 < α) (ha1 : α <= 1) (hx1 : α <= ‖x1‖) (hx2 : α <= ‖x2‖) (hΛa : Λ * r <= α)
  (h : YA C r H G x1 x2 V a b m E) :
  (0 <= a 0 /\ 0 <= b 0 /\ 0 <= m 0) /\
  a 0 + m 0 <= C * r ^ ss d * α ^ (-4 : ℝ) /\ b 0 + m 0 <= C * r ^ ss d * α ^ (-4 : ℝ) /\
  0 <= V 0 /\ E <= a 0 * b 0 + m 0 /\
  |E - Qf (-V 0) * (a 0 * b 0 + m 0)| <= (a 0 + b 0 + m 0) * (a 0 * b 0 + m 0) := by
 obtain ⟨-, hp2, hp3⟩ := H3.Z9 hd
 have h2r : 2 * r <= Λ * r := Qd hΛ hr.le
 have l1 : 2 * r <= ‖(0 : Qc d) - x1‖ := by rw [T10.n0]; linarith
 have l2 : 2 * r <= ‖(0 : Qc d) - x2‖ := by rw [T10.n0]; linarith
 obtain ⟨a0, b0, m0, u1, u2, -, -⟩ := fct h l1 l2
 rw [T10.n0] at u1 u2
 have hE : 0 <= C * r ^ ss d := by positivity
 have p1 := Qb (T10.XD (q := Qa d) ha ha1 hx1 (by linarith) (by linarith)) hE
 have p2 := Qb (T10.XD (q := Qa d) ha ha1 hx2 (by linarith) (by linarith)) hE
 refine ⟨⟨a0, b0, m0⟩, u1.trans p1, u2.trans p2, ?_⟩
 obtain ⟨f1, v1, D1, f2, v2, D2, o1, o2, s, q, da, db⟩ := h
 have hW : 0 < 2 * (v1 0 - D1 0) := by
  refine (hb x1 0 r _ hr (by rw [T10.n0]; linarith) ?_).1
  have n1 := (T8.Yv o1.near l1).1
  have w1 := o1.up 0 l1
  rw [mul_div_assoc]
  linarith
 have hv : a 0 + b 0 + m 0 <= V 0 := by linarith [q.Vb 0, q.am 0]
 exact ⟨s.2.1 0, zG a0 b0 m0 hv q.E1 q.E2⟩
lemma VU {F r a δ s t X Y : ℝ} (hF : 0 <= F) (hr : 0 < r) (hr1 : r <= 1) (ha : 0 < a)
  (ha1 : a <= 1) (hδ : 0 < δ) (hδa : δ <= 2 / a) (ht : 0 < t) (hts : t <= s) (hs1 : s < 1)
  (hX0 : 0 <= X) (hY0 : 0 <= Y) (hX : X <= a ^ (-4 : ℝ)) (hY : Y <= a ^ (-4 : ℝ)) :
  F * r ^ s * ((r / δ) ^ (t / 2) * X + r ^ s * δ ^ (-(s + 2)) * Y)
    <= F * r ^ s * r ^ (t / 2) * (32 * (a ^ (-4 : ℝ)) ^ 2 * δ ^ (-(s + 2 + 1))) := by
 have h1 : (r / δ) ^ (t / 2) = r ^ (t / 2) * δ ^ (-(t / 2)) := by rw [WX hr.le hδ.le, QJ hδ.le, WE]
 have h2 := T10.qk (q := t / 2) (b := s + 2 + 1) ha ha1 hδ hδa (by linarith) (by linarith) (by linarith)
 have h3 := T10.qk (q := s + 2) (b := s + 2 + 1) ha ha1 hδ hδa (by linarith) (by linarith) (by linarith)
 have h4 : r ^ s <= r ^ (t / 2) := QB hr hr1 (by linarith)
 rw [h1]
 exact T10.zH hF (Qh hr s) (Qh hr _) (Qh ha _) (Qh hδ _) hX0 hY0 hX hY h2 h3 h4
lemma zj {S r a δ s t X Y : ℝ} (hS : 0 <= S) (hr : 0 < r) (hr1 : r <= 1) (ha : 0 < a)
  (ha1 : a <= 1) (hδ : 0 < δ) (hδa : δ <= 2 / a) (ht : 0 < t) (hts : t <= s) (hs1 : s < 1)
  (hX0 : 0 <= X) (hY0 : 0 <= Y) (hX : X <= 2 * a ^ (-4 : ℝ)) (hY : Y <= 2 * a ^ (-4 : ℝ)) :
  S * r ^ (2 * s) * δ ^ (-(s + 2)) * ((r / δ) ^ (t / 2) * X + (r * δ) ^ (s / 2) * Y)
    <= S * r ^ (2 * s) * r ^ (t / 2) * (64 * (a ^ (-4 : ℝ)) ^ 2 * δ ^ (-(s + 2 + 1))) := by
 have h1 : (r / δ) ^ (t / 2) = r ^ (t / 2) * δ ^ (-(t / 2)) := by rw [WX hr.le hδ.le, QJ hδ.le, WE]
 have h1' : (r * δ) ^ (s / 2) <= r ^ (t / 2) * δ ^ (s / 2) := by
  rw [Wc hr.le hδ.le]
  exact Qd (QB hr hr1 (by linarith)) (Qt hδ.le _)
 have h2 := T10.qk (q := s + 2 + t / 2) (b := s + 2 + 1) ha ha1 hδ hδa (by linarith) (by linarith) (by linarith)
 have h3 := T10.qk (q := s + 2 - s / 2) (b := s + 2 + 1) ha ha1 hδ hδa (by linarith) (by linarith) (by linarith)
 have e2 : δ ^ (-(s + 2 + t / 2)) = δ ^ (-(s + 2)) * δ ^ (-(t / 2)) := by rw [<- Qm hδ]; congr 1; ring
 have e3 : δ ^ (-(s + 2 - s / 2)) = δ ^ (-(s + 2)) * δ ^ (s / 2) := by rw [<- Qm hδ]; congr 1; ring
 rw [e2] at h2
 rw [e3] at h3
 have hw : 0 <= S * r ^ (2 * s) * δ ^ (-(s + 2)) := by positivity
 have q1 : (r / δ) ^ (t / 2) * X = r ^ (t / 2) * δ ^ (-(t / 2)) * X := by rw [h1]
 refine (Qb (WU q1.le (Qd h1' hY0)) hw).trans ?_
 exact T10.z8 hS (Qt hr.le _) (Qh hr _) (Qh ha _) (Qh hδ _) hX0 hY0 hX hY h2 h3
lemma er' {C K E q z P e T Q H1 H2 X : ℝ} (hC : 0 <= C) (hK : 0 <= K) (hE : 0 <= E)
  (hEq : E <= q) (hz : 0 <= z) (hP : 0 <= P)
  (hH1 : 0 <= H1) (hH1C : H1 <= C) (hH2 : 0 <= H2) (hH2C : H2 <= C)
  (hT0 : 0 <= T) (hT : T <= 2 * C * E * z)
  (hQ0 : 0 <= Q) (hQ : Q <= K * (E * E * P * z ^ 3)) (hX : |X - e * Q| <= T * Q) :
  |H1 * H2 * (X - e * Q)| <= 4 * C ^ 3 * K * (E * E * q * P * z ^ 4) := by
 have hCE : 0 <= C * E * z := by positivity
 exact T10.er (A := T) (B := 0) hC hK hE hEq hz hP hH1 hH1C hH2 hH2C hT0 hT le_rfl (by linarith) hQ0 hQ (by rwa [add_zero])
lemma qY {C F S N K E q z P e e' T T' A B D A' B' D' H1 H2 H1' H2' X X' : ℝ}
  (hC : 0 <= C) (hF : 0 <= F) (hS : 0 <= S) (hN : 0 <= N) (hK : 0 <= K) (hE : 0 <= E)
  (hq : 0 <= q) (hEq : E <= q) (hz : 1 <= z) (hP : 0 <= P)
  (hH1 : 0 <= H1) (hH1C : H1 <= C) (hH2 : 0 <= H2) (hH2C : H2 <= C)
  (hH1' : 0 <= H1') (hH1C' : H1' <= C) (hH2' : 0 <= H2') (hH2C' : H2' <= C)
  (hB0 : 0 <= B) (hB : B <= 2 * C * E * z)
  (hA0' : 0 <= A') (hA' : A' <= 2 * C * E * z)
  (hT0 : 0 <= T) (hT : T <= 2 * C * E * z) (hT0' : 0 <= T') (hT' : T' <= 2 * C * E * z)
  (hQ0 : 0 <= A * B + D) (hQ : A * B + D <= K * (E * E * P * z ^ 3))
  (hQ0' : 0 <= A' * B' + D') (hQ' : A' * B' + D' <= K * (E * E * P * z ^ 3))
  (d1 : |H1' * A - H1 * A'| <= F * E * q * (32 * z ^ 2 * P))
  (d2 : |H2' * B - H2 * B'| <= F * E * q * (32 * z ^ 2 * P))
  (d3 : |H1' * H2' * D - H1 * H2 * D'| <= S * (E * E) * q * (64 * z ^ 2 * P))
  (he0 : 0 <= e) (he1 : e <= 1) (hee : |e - e'| <= 2 * N * E * z)
  (hX : |X - e * (A * B + D)| <= T * (A * B + D))
  (hX' : |X' - e' * (A' * B' + D')| <= T' * (A' * B' + D')) :
  |H1' * H2' * X - H1 * H2 * X'|
      <= (128 * C ^ 2 * F + 64 * S + 2 * C ^ 2 * N * K + 8 * C ^ 3 * K)
        * (E * E * q * P * z ^ 4) := by
 have hz0 : 0 <= z := by linarith
 have a1 := abs_le.1 (er' hC hK hE hEq hz0 hP hH1' hH1C' hH2' hH2C' hT0 hT hQ0 hQ hX)
 have a2 := abs_le.1 (er' hC hK hE hEq hz0 hP hH1 hH1C hH2 hH2C hT0' hT' hQ0' hQ' hX')
 have a3 := T10.qd hC hF hE hq hz hP hH1 hH1C hH2' hH2C' hA0' hA' hB0 hB d1 d2
 have z24 : z ^ 2 <= z ^ 4 := pow_le_pow_right₀ hz (by norm_num)
 have a4 := Qb z24 (show 0 <= 64 * S * (E * E) * q * P by positivity)
 have a5 : |H1' * H2' * (A * B + D) - H1 * H2 * (A' * B' + D')| <= (128 * C ^ 2 * F + 64 * S) * (E * E * q * P * z ^ 4) := by
  have : H1' * H2' * (A * B + D) - H1 * H2 * (A' * B' + D') = (H1' * H2' * (A * B) - H1 * H2 * (A' * B')) + (H1' * H2' * D - H1 * H2 * D') := by ring
  rw [this]
  refine (abs_add_le _ _).trans ?_
  linarith
 have a6 : |e * (H1' * H2' * (A * B + D) - H1 * H2 * (A' * B' + D'))| <= (128 * C ^ 2 * F + 64 * S) * (E * E * q * P * z ^ 4) := by
  rw [abs_mul, QX he0]
  exact (W9 (WM _) he1).trans a5
 have a7 : |(e - e') * (H1 * H2 * (A' * B' + D'))| <= 2 * C ^ 2 * N * K * (E * E * q * P * z ^ 4) := by
  have m1 := QQ (QQ hH1C hH2C hH2 hC) hQ' hQ0' (Qk hC hC)
  have m2 := QQ hee m1 (Qk (Qk hH1 hH2) hQ0') (by positivity)
  have m4 := Qb hEq (show 0 <= 2 * C ^ 2 * N * K * (E * E * P * z ^ 4) by positivity)
  rw [abs_mul, QX (Qk (Qk hH1 hH2) hQ0')]
  linarith
 have b6 := abs_le.1 a6
 have b7 := abs_le.1 a7
 rw [abs_le]
 constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, b6.1, b6.2, b7.1, b7.2]
lemma zd (hd : d = 2 ∨ d = 3) {U Λ α : ℝ} (hC : 0 <= C) (hU : 0 <= U) (hDU : DUS d C Λ U)
  (hr : 0 < r) (ha : 0 < α) (ha1 : α <= 1) (hx1 : α <= ‖x1‖) (hx2 : α <= ‖x2‖)
  (hδ : 0 < ‖x1 - x2‖) (hδa : ‖x1 - x2‖ <= 2 / α) (hΛ : Λ * r <= ‖x1 - x2‖) (hΛa : Λ * r <= α)
  (h : YA C r H G x1 x2 V a b m E) (h0 : 0 <= a 0 /\ 0 <= b 0 /\ 0 <= m 0)
  (hA : a 0 <= 2 * C * r ^ ss d * α ^ (-4 : ℝ)) (hB : b 0 <= 2 * C * r ^ ss d * α ^ (-4 : ℝ)) :
  0 <= a 0 * b 0 + m 0 /\ a 0 * b 0 + m 0 <= (64 * C ^ 2 + 32 * U) *
    (r ^ ss d * r ^ ss d * ‖x1 - x2‖ ^ (-(ss d + 2 + 1)) * (α ^ (-4 : ℝ)) ^ 3) := by
 have hs0 := T8.Y7 hd
 obtain ⟨-, hp2, hp3⟩ := H3.Z9 hd
 have hp : Qa d = ss d + 2 := by unfold ss; ring
 have D1 := (hDU r H G E x1 x2 V a b m hr hΛ h).1 0 (by rw [T10.n0]; linarith) (by rw [T10.n0]; linarith)
 rw [T10.n0, T10.n0, hp, T9.J3 hr] at D1
 have hz1 : 1 <= α ^ (-4 : ℝ) := Wn ha ha1 (by norm_num)
 have hP := Qt hδ.le (-(ss d + 2 + 1))
 have hE := Qt hr.le (ss d)
 have hzP := T10.qk (q := 0) (b := ss d + 2 + 1) ha ha1 hδ hδa le_rfl (by linarith) (by linarith)
 rw [neg_zero, W0] at hzP
 have hw := T10.qk (q := ss d + 2) (b := ss d + 2 + 1) ha ha1 hδ hδa (by linarith) (by linarith) (by linarith)
 have D2 := D1.trans (T10.jv hU (Qk hE hE) (by linarith) hP (Qt (QT _) _) (Qt (QT _) _) (T10.XD ha ha1 hx1 (by linarith) (by linarith)) (T10.XD ha ha1 hx2 (by linarith) (by linarith)) hw)
 exact T10.qb hC hU hE hz1 hP hzP h0.1 hA h0.2.1 hB h0.2.2 D2
end N
namespace N
open Cap T
variable {C r H G E a : ℝ} {x y : Qc d} {V α β m : Qc d -> ℝ}
lemma jg {K K' R L z W E : ℝ} (hK : 0 <= K) (hK' : 0 <= K') (hR : 0 <= R) (hL : 0 <= L)
  (hz : 1 <= z) (hW : W = z ^ 4) (h : E <= K * R * L * (z * z)) :
  E <= (K + K') * W * R * L := by
 have h1 : z ^ 2 <= z ^ 4 := pow_le_pow_right₀ hz (by norm_num)
 have h2 := Qb h1 (by positivity : 0 <= K * R * L)
 have h3 : 0 <= K' * (z ^ 4 * R * L) := by positivity
 rw [hW]
 linarith only [h, h2, h3]
lemma zF (hd : d = 2 ∨ d = 3) (hC : 0 <= C) {Λ1 c Λ U K' : ℝ} (hΛ1 : 2 <= Λ1)
  (hb : T9.Blk d C Λ1 c) (hU : 0 <= U) (hK' : 0 <= K') (hDU : DUS d C Λ U)
  (hr : 0 < r) (ha : 0 < a) (ha1 : a <= 1) (hx : a <= ‖x‖) (hy : a <= ‖y‖) (hΛa : Λ1 * r <= a)
  (hδ : 0 < ‖x - y‖) (hrδ : Λ * r <= ‖x - y‖) (h : YA C r H G x y V α β m E)
  (h4 : 4 * ‖x - y‖ <= a) :
  E <= (4 * C ^ 2 + U + K') * a ^ (-16 : ℝ) * r ^ (2 * ss d) * ‖x - y‖ ^ (-ss d) := by
 have hs0 := T8.Y7 hd
 obtain ⟨-, hp2, hp3⟩ := H3.Z9 hd
 have hE := Qt hr.le (ss d)
 have hz1 : 1 <= a ^ (-4 : ℝ) := Wn ha ha1 (by norm_num)
 have hz4 : a ^ (-16 : ℝ) = (a ^ (-4 : ℝ)) ^ 4 := by rw [<- Q5, <- Q3 ha.le]; norm_num
 have hEE := T9.J3 (s := ss d) hr
 obtain ⟨⟨a0, b0, m0⟩, u1, u2, -, e1, -⟩ := org hd hC hΛ1 hb hr ha ha1 hx hy hΛa h
 have D1 := (hDU r H G E x y V α β m hr hrδ h).2 0 (by rw [T10.n0]; linarith)
 rw [T10.n0, hEE] at D1
 have b1 := T10.XD (q := Qa d) ha ha1 hx (by linarith) (by linarith)
 have hδ1 : 1 <= ‖x - y‖ ^ (-ss d) := Wn hδ (by linarith) (by linarith)
 have hCE : 0 <= C * r ^ ss d * a ^ (-4 : ℝ) := by positivity
 have f := T10.jf hC hU hE hz1 hδ1 (by linarith only [u1, m0, hCE]) b0 (by linarith only [u2, m0, hCE]) D1 b1 e1
 rw [hEE]
 exact jg (by positivity) hK' (by positivity) (by positivity) hz1 hz4 f
lemma kI {K K' R q P z W X : ℝ} (hK : 0 <= K) (hR : 0 <= R) (hq : 0 <= q) (hP : 0 <= P)
  (hz : 0 <= z) (hW : W = z ^ 4) (h : X <= K' * (R * q * P * z ^ 4)) :
  X <= (K + K') * W * R * (q * P) := by
 have h3 : 0 <= K * (R * q * P * z ^ 4) := by positivity
 rw [hW]
 linarith only [h, h3]
set_option maxHeartbeats 800000 in
lemma kJ (hd : d = 2 ∨ d = 3) (hC : 0 <= C) {Λ c U F S N K : ℝ} (hΛ : 2 <= Λ)
  (hb : T9.Blk d C Λ c) (hU : 0 <= U) (hF : 0 <= F) (hS : 0 <= S) (hN : 0 <= N)
  (hK : K = 64 * C ^ 2 + 32 * U) (hDU : DUS d C Λ U) (hFD : FDS d C Λ F) (hSD : SDS d C Λ S)
  (hNL : T9.NL d C N) (hex : ∀ f : Qc d -> ℝ, Yf f -> ∃ v, Sol f v)
  (hr : 0 < r) (ha : 0 < a) (ha1 : a <= 1) (hx : a <= ‖x‖) (hxu : ‖x‖ <= 1 / a) (hy : a <= ‖y‖)
  (hyu : ‖y‖ <= 1 / a) (hra : Λ * r <= a ^ 3) (hrδ : Λ * r <= ‖x - y‖)
  {H' G' E' : ℝ} {V' α' β' m' : Qc d -> ℝ}
  (h : YA C r H G x y V α β m E) (h' : YA C r H' G' x y V' α' β' m' E') :
  |H' * G' * E - H * G * E'| <= (128 * C ^ 2 * F + 64 * S + 2 * C ^ 2 * N * K + 8 * C ^ 3 * K)
      * (r ^ ss d * r ^ ss d * r ^ (sg / 2) * ‖x - y‖ ^ (-(ss d + 2 + 1))
        * (a ^ (-4 : ℝ)) ^ 4) := by
 have hs0 := T8.Y7 hd
 have hgs := Vf hd
 have hg0 := Xi
 obtain ⟨-, hp2, hp3⟩ := H3.Z9 hd
 have hp : Qa d = ss d + 2 := by unfold ss; ring
 have hs1 : ss d < 1 := by linarith
 have hK0 : 0 <= K := by rw [hK]; positivity
 have ha3 : a ^ 3 <= a := pow_le_of_le_one ha.le ha1 (by norm_num)
 have hΛa : Λ * r <= a := hra.trans ha3
 have t1 := Qd hΛ hr.le
 have h2a : 2 * r <= a := t1.trans hΛa
 have hδ : 0 < ‖x - y‖ := by linarith only [hrδ, t1, hr]
 have hE := Qt hr.le (ss d)
 have hz1 : 1 <= a ^ (-4 : ℝ) := Wn ha ha1 (by norm_num)
 have hEE := T9.J3 (s := ss d) hr
 have hCE : 0 <= C * r ^ ss d * a ^ (-4 : ℝ) := by positivity
 obtain ⟨⟨a0, b0, m0⟩, u1, u2, v0, e1, e2⟩ := org hd hC hΛ hb hr ha ha1 hx hy hΛa h
 obtain ⟨⟨a0', b0', m0'⟩, u1', u2', v0', e1', e2'⟩ := org hd hC hΛ hb hr ha ha1 hx hy hΛa h'
 have A1 : α 0 <= 2 * C * r ^ ss d * a ^ (-4 : ℝ) := by linarith only [u1, m0, hCE]
 have B1 : β 0 <= 2 * C * r ^ ss d * a ^ (-4 : ℝ) := by linarith only [u2, m0, hCE]
 have T1 : α 0 + β 0 + m 0 <= 2 * C * r ^ ss d * a ^ (-4 : ℝ) := by linarith only [u1, u2, m0]
 have A1' : α' 0 <= 2 * C * r ^ ss d * a ^ (-4 : ℝ) := by linarith only [u1', m0', hCE]
 have B1' : β' 0 <= 2 * C * r ^ ss d * a ^ (-4 : ℝ) := by linarith only [u2', m0', hCE]
 have T1' : α' 0 + β' 0 + m' 0 <= 2 * C * r ^ ss d * a ^ (-4 : ℝ) := by linarith only [u1', u2', m0']
 have T0 : 0 <= α 0 + β 0 + m 0 := by linarith only [a0, b0, m0]
 have T0' : 0 <= α' 0 + β' 0 + m' 0 := by linarith only [a0', b0', m0']
 have hδa : ‖x - y‖ <= 2 / a := by
  have e : 2 / a = 1 / a + 1 / a := by ring
  have := norm_sub_le x y
  rw [e]; linarith only [this, hxu, hyu]
 have hr1 : r <= 1 := by linarith only [h2a, ha1, hr]
 have hsq := T10.zl ha hδ hδa (r := r) (t1.trans hra)
 have hEq : r ^ ss d <= r ^ (sg / 2) := QB hr hr1 (by linarith only [hgs, hg0])
 have p1 := T10.XD (q := ss d + 2) ha ha1 hx (by linarith) (by linarith)
 have p2 := T10.XD (q := ss d + 2) ha ha1 hy (by linarith) (by linarith)
 have s1 := T10.XD (q := ss d) ha ha1 hx (by linarith) (by linarith)
 have s2 := T10.XD (q := ss d) ha ha1 hy (by linarith) (by linarith)
 have r1 := T10.XD (q := 2 * ss d) ha ha1 hx (by linarith) (by linarith)
 have r2 := T10.XD (q := 2 * ss d) ha ha1 hy (by linarith) (by linarith)
 have nn : ∀ (x : Qc d) (q : ℝ), 0 <= ‖x‖ ^ q := fun x q => Qt (QT x) q
 obtain ⟨Q0, Q1⟩ := zd hd hC hU hDU hr ha ha1 hx hy hδ hδa hrδ hΛa h ⟨a0, b0, m0⟩ A1 B1
 obtain ⟨Q0', Q1'⟩ := zd hd hC hU hDU hr ha ha1 hx hy hδ hδa hrδ hΛa h' ⟨a0', b0', m0'⟩ A1' B1'
 rw [<- hK] at Q1 Q1'
 have hrev : ‖y - x‖ = ‖x - y‖ := norm_sub_rev y x
 have n1 : ‖(0 : Qc d) - x‖ = ‖x‖ := T10.n0 x
 have n2 : ‖(0 : Qc d) - y‖ = ‖y‖ := T10.n0 y
 have d1 := hFD r H G E H' G' E' x y V α β m V' α' β' m' hr hrδ h h' 0 (by rw [n1]; exact hsq.trans hx) (by rw [n2]; exact hΛa.trans hy)
 rw [n1, n2, hp] at d1
 have d1' := d1.trans (VU hF hr hr1 ha ha1 hδ hδa hg0 hgs hs1 (nn _ _) (nn _ _) p1 s2)
 have d2 := hFD r G H E G' H' E' y x V β α m V' β' α' m' hr (by rw [hrev]; exact hrδ) h.swap h'.swap 0 (by rw [n2, hrev]; exact hsq.trans hy) (by rw [n1]; exact hΛa.trans hx)
 rw [n1, n2, hp, hrev] at d2
 have d2' := d2.trans (VU hF hr hr1 ha ha1 hδ hδa hg0 hgs hs1 (nn _ _) (nn _ _) p2 s1)
 have d3 := hSD r H G E H' G' E' x y V α β m V' α' β' m' hr hrδ h h' 0 (by rw [n1]; exact hsq.trans hx) (by rw [n2]; exact hsq.trans hy)
 rw [n1, n2, hp] at d3
 have d3' := d3.trans (zj hS hr hr1 ha ha1 hδ hδa hg0 hgs hs1 (WP (nn _ _) (nn _ _)) (WP (nn _ _) (nn _ _)) (by linarith only [s1, s2]) (by linarith only [r1, r2]))
 rw [hEE] at d3'
 have hl := lip hNL hex hr h h' (y := 0) (by rw [n1]; exact h2a.trans hx) (by rw [n2]; exact h2a.trans hy)
 rw [n1, n2, hp] at hl
 have hee : |Qf (-V 0) - Qf (-V' 0)| <= 2 * N * r ^ ss d * a ^ (-4 : ℝ) := by
  refine ((T10.kM v0 v0').trans hl).trans ?_
  have := Qb (WU p1 p2) (Qk hN hE)
  linarith only [this]
 obtain ⟨-, -, hH, hHC⟩ := h.reg
 obtain ⟨-, -, hH', hHC'⟩ := h'.reg
 obtain ⟨-, -, hG, hGC⟩ := h.swap.reg
 obtain ⟨-, -, hG', hGC'⟩ := h'.swap.reg
 exact qY hC hF hS hN hK0 hE (Qt hr.le (sg / 2)) hEq hz1
  (Qt hδ.le (-(ss d + 2 + 1))) hH hHC hG hGC hH' hHC' hG' hGC' b0 B1
  a0' A1' T0 T1 T0' T1' Q0 Q1 Q0' Q1' d1' d2' d3'
  (QF _).le (QL.mpr (WS.2 v0)) hee e2 e2'
theorem Vu (hd : d = 2 ∨ d = 3) (hC : 0 <= C)
  (hex : ∀ f : Qc d -> ℝ, Yf f -> ∃ v, Sol f v) :
  ∃ Λ D M : ℝ, 2 <= Λ /\ 0 < D /\ 0 <= M /\ ∀ (r a : ℝ) (x y : Qc d), 0 < r -> 0 < a -> a <= 1 ->
    a <= ‖x‖ -> ‖x‖ <= 1 / a -> a <= ‖y‖ -> ‖y‖ <= 1 / a -> Λ * r <= a ^ 3 -> Λ * r <= ‖x - y‖ ->
    (∀ {H G E : ℝ} {V α β m : Qc d -> ℝ}, YA C r H G x y V α β m E -> 4 * ‖x - y‖ <= a -> E <= D * a ^ (-M) * r ^ (2 * ss d) * ‖x - y‖ ^ (-ss d)) /\
    (∀ {H G E H' G' E' : ℝ} {V α β m V' α' β' m' : Qc d -> ℝ}, YA C r H G x y V α β m E -> YA C r H' G' x y V' α' β' m' E' ->
        |H' * G' * E - H * G * E'| <= D * a ^ (-M) * r ^ (2 * ss d) *
         (r ^ (sg / 2) * ‖x - y‖ ^ (-(Qa d + 1)))) := by
 obtain ⟨Λ1, c, hΛ1, hc, hb⟩ := T.Ub hd hC
 obtain ⟨N, hN, hNL⟩ := T.JN hd hC
 obtain ⟨Λ2, F, hΛ2, hF, hFD⟩ := XK hd hC hex
 obtain ⟨Λ3, U, hΛ3, hU, hDU⟩ := VZ hd hC
 obtain ⟨Λ4, S, hΛ4, hS, hSD⟩ := Ve hd hC hex
 obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = Λ1 + Λ2 + Λ3 + Λ4 := ⟨_, rfl⟩
 have mono : ∀ {A r t : ℝ}, A <= Λ -> 0 < r -> Λ * r <= t -> A * r <= t := fun hA hr h => (Qd hA hr.le).trans h
 have i1 : Λ1 <= Λ := by linarith
 have i2 : Λ2 <= Λ := by linarith
 have i3 : Λ3 <= Λ := by linarith
 have i4 : Λ4 <= Λ := by linarith
 have hb' : T9.Blk d C Λ c := by
  intro x y r W hr h hW
  obtain ⟨a1, a2, a3, a4⟩ := hb x y r W hr (mono i1 hr h) hW
  exact ⟨a1, a2, a3, fun R hR hR' => a4 R (mono i1 hr hR) hR'⟩
 have hFD' : FDS d C Λ F := by
  intro r H G E H' G' E' x1 x2 V a b m V' a' b' m' hr h a1 a2 y hy hy2
  exact hFD r H G E H' G' E' x1 x2 V a b m V' a' b' m' hr (mono i2 hr h) a1 a2 y hy (mono i2 hr hy2)
 have hDU' : DUS d C Λ U := by
  intro r H G E x1 x2 V a b m hr h a1
  have := hDU r H G E x1 x2 V a b m hr (mono i3 hr h) a1
  exact ⟨fun y hy hy2 => this.1 y (mono i3 hr hy) (mono i3 hr hy2), this.2⟩
 have hSD' : SDS d C Λ S := by
  intro r H G E H' G' E' x1 x2 V a b m V' a' b' m' hr h
  exact hSD r H G E H' G' E' x1 x2 V a b m V' a' b' m' hr (mono i4 hr h)
 have hp : Qa d + 1 = ss d + 2 + 1 := by unfold ss; ring
 have hL2 : 2 <= Λ := by linarith
 obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 64 * C ^ 2 + 32 * U := ⟨_, rfl⟩
 have hK0 : 0 <= K := by rw [hK]; positivity
 refine ⟨Λ, 4 * C ^ 2 + U + (128 * C ^ 2 * F + 64 * S + 2 * C ^ 2 * N * K + 8 * C ^ 3 * K), 16, hL2, by positivity, by norm_num, ?_⟩
 intro r a x y hr ha ha1 hx hxu hy hyu hra hrδ
 have ha3 : a ^ 3 <= a := pow_le_of_le_one ha.le ha1 (by norm_num)
 have hδ : 0 < ‖x - y‖ := Wo (Wl (by linarith) hr) hrδ
 constructor
 · intro H G E V α β m h h4
   exact zF hd hC hL2 hb' hU.le (by positivity) hDU' hr ha ha1 hx hy (hra.trans ha3) hδ hrδ h h4
 · intro H G E H' G' E' V α β m V' α' β' m' h h'
   have f := kJ hd hC hL2 hb' hU.le hF.le hS.le hN.le hK hDU' hFD' hSD' hNL hex hr ha ha1 hx hxu hy hyu hra hrδ h h'
   have hz4 : a ^ (-16 : ℝ) = (a ^ (-4 : ℝ)) ^ 4 := by rw [<- Q5, <- Q3 ha.le]; norm_num
   rw [T9.J3 hr, hp]
   exact kI (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) hz4 f
end N
namespace N
open Cap T T12
section kp
variable {C r H G : ℝ} {x y : Qc d} {F U V W : Ω -> ℝ}
def cr (P : QE Ω) (F U : Ω -> ℝ) : ℝ := ∫ ω, F ω * U ω ∂P
lemma Rep.bd (p : Rep P L C r H x F) (ω : Ω) : |F ω| <= 1 := (QX (p.2.1 ω).1).trans_le (p.2.1 ω).2
lemma Rep.ci (p : Rep P L C r H x F) (q : Rep P L C r G y U) : Qv (fun ω => F ω * U ω) P := T13.kj p.1 q.1 (Eventually.of_forall p.bd)
lemma Rep.cp (p : Rep P L C r H x F) (q : Rep P L C r G y U) : 0 <= cr P F U := integral_nonneg fun ω => Qk (p.2.1 ω).1 (q.2.1 ω).1
lemma Rep.cle (p : Rep P L C r H x F) (q : Rep P L C r G y U) : cr P F U <= ∫ ω, F ω ∂P := integral_mono (p.ci q) p.1 fun ω => Q4 (p.2.1 ω).1 (q.2.1 ω).2
lemma Rep.cre (p : Rep P L C r H x F) (q : Rep P L C r G y U) : cr P F U <= ∫ ω, U ω ∂P := integral_mono (p.ci q) q.1 fun ω => W9 (q.2.1 ω).1 (p.2.1 ω).2
lemma qU (p : Rep P L C r G x F) (q : Rep P L C r H x U)
  (p' : Rep P L C r G y V) (q' : Rep P L C r H y W) (t : ℝ) :
  (∫ ω, t * (H * F ω - G * U ω) * (t * (H * V ω - G * W ω)) ∂P) =
  t^2 * (H*H*cr P F V - G*H*cr P F W - H*G*cr P U V + G*G*cr P U W) := by
 have a := (p.ci p').const_mul (H*H)
 have b := (p.ci q').const_mul (G*H)
 have c := (q.ci p').const_mul (H*G)
 have e := (q.ci q').const_mul (G*G)
 have j : Qv (fun ω => H*H*(F ω*V ω) - G*H*(F ω*W ω)) P := a.sub b
 have k : Qv (fun ω => H*H*(F ω*V ω) - G*H*(F ω*W ω) - H*G*(U ω*V ω)) P := j.sub c
 unfold cr
 rw [<- QC,<- QC (G*H),<- QC (H*G), <- QC (G*G),<- WI a b,<- WI j c, <- integral_add k e,<- QC]
 exact WT (Eventually.of_forall fun ω => by ring)
lemma qT {u w v z B S : ℝ} (hG : 0 <= G) (hH : 0 <= H) (hw : 0 <= w) (hv : 0 <= v)
  (hu0 : 0 <= u) (hu : u <= B) (hz : z <= B) (hS : H*H+G*G <= S) :
  H*H*u - G*H*w - H*G*v + G*G*z <= S*B := by
 linarith [Qb hu (mul_self_nonneg H), Qb hz (mul_self_nonneg G),Qk (Qk hG hH) hw, Qk (Qk hH hG) hv, Qd hS (hu0.trans hu)]
lemma qi {u w v z B q : ℝ} (hH : 0 < H) (hG : 0 <= G) (hq : G <= q * H)
  (hu : |H*H*u-G*G*z| <= B) (hw : |H*H*w-G*H*z| <= B) (hv : |H*H*v-H*G*z| <= B) :
  H*H*u - G*H*w - H*G*v + G*G*z <= (1+2*q)*B := by
 have hB : 0 <= B := (WM _).trans hu
 apply le_of_mul_le_mul_left _ hH
 have e : H * ((1+2*q)*B) = (H+2*(q*H))*B := by ring
 rw [e]
 linarith only [Qb (abs_le.mp hu).2 hH.le, Qb (abs_le.mp hw).1 hG,Qb (abs_le.mp hv).1 hG, Qd hq hB]
lemma J6 {s r : ℝ} (hr : 0 < r) : (r^(-s))^2 * r^(2*s) = 1 := by rw [mul_comm (2:ℝ) s,Q3 hr.le,Wb,<- mul_pow,zc hr,one_pow]
lemma qA (hd : d = 2 ∨ d = 3) {Λ κ δ : ℝ} (hΛ : 2 <= Λ) (hr : 0 < r)
  (hδ : 0 <= δ) (hδ1 : δ < Λ*r) (hR : Λ*r <= r^κ) :
  r^(-ss d) <= Λ * (ff (ss d) (r^κ) (r^(-ss d)) δ + r^κ) := by
 unfold ff
 rw [if_pos (hδ1.trans_le hR)]
 have hΛ1 : 1 <= Λ := by linarith
 refine le_trans ?_ (Qb (Wu (by positivity)) (by linarith))
 split
 · exact le_mul_of_one_le_left (by positivity) hΛ1
 · exact zb (T8.Y7 hd).le (Jb hd) hr hΛ1 (lt_of_le_of_ne hδ (Ne.symm ‹δ ≠ 0›)) hδ1.le
lemma Rep.up [Qi P] (h : Ql P L) {B : ℝ}
  (p : Rep P L C r H x F) (q : Rep P L C r G y U)
  (b : ∀ {H G E : ℝ} {V a b m : Qc d -> ℝ}, YA C r H G x y V a b m E -> E <= B) :
  cr P F U <= B := by
 obtain ⟨A,A',E,_,_,hE,j⟩ := Rep.joint' h p q
 refine le_of_tendsto' hE fun n => ?_
 obtain ⟨V1,a1,b1,m1,j⟩ := j n
 have j1 : YA C r (A n) (A' n) x y V1 a1 b1 m1 (E n) := j
 exact b j1
lemma Rep.cmp [Qi P] (h : Ql P L) {B H' G' : ℝ}
  (p : Rep P L C r H x F) (q : Rep P L C r G y U)
  (p' : Rep P L C r H' x V) (q' : Rep P L C r G' y W)
  (b : ∀ {H G E H' G' E' : ℝ} {V a b m V' a' b' m' : Qc d -> ℝ}, YA C r H G x y V a b m E -> YA C r H' G' x y V' a' b' m' E' ->
      |H' * G' * E - H * G * E'| <= B) :
  |H' * G' * cr P F U - H * G * cr P V W| <= B := by
 obtain ⟨A1,A2,E,h1,h2,hE,j⟩ := Rep.joint' h p q
 obtain ⟨A1',A2',E',h1',h2',hE',j'⟩ := Rep.joint' h p' q'
 refine le_of_tendsto' ((((h1'.mul h2').mul hE).sub ((h1.mul h2).mul hE')).abs) fun n => ?_
 obtain ⟨V1,a1,b1,m1,j⟩ := j n
 obtain ⟨V2,a2,b2,m2,j'⟩ := j' n
 have j1 : YA C r (A1 n) (A2 n) x y V1 a1 b1 m1 (E n) := j
 have j2 : YA C r (A1' n) (A2' n) x y V2 a2 b2 m2 (E' n) := j'
 exact b j1 j2
set_option maxHeartbeats 1600000 in
lemma jE (hd : d = 2 ∨ d = 3) [Qi P] (h : Ql P L)
  {R C H0 : ℝ} (hR : 0 < R) (hC : 0 <= C) (hH0 : 0 < H0) (K0 : ℝ) :
  ∃ K J η κ r0 : ℝ, 3 <= K /\ K0 <= K /\ 0 < J /\ 0 < η /\ 0 < κ /\ 0 < r0 /\ r0 <= 1 /\
  ∀ r : ℝ, 0 < r -> r <= r0 -> ∃ A : ℝ, 0 <= A /\ A * r ^ κ <= J * r ^ η /\
  ∀ (G H : ℝ) (x y : Qc d) (F U V W : Ω -> ℝ), 0 <= G -> G <= C -> H0 <= H -> H <= C ->
    K*r <= ‖x‖ -> K*r <= ‖y‖ -> ‖x‖ <= R -> ‖y‖ <= R ->
    Rep P L C r G x F -> Rep P L C r H x U -> Rep P L C r G y V -> Rep P L C r H y W ->
    ∫ ω, r^(-ss d) * (H * F ω - G * U ω) * (r^(-ss d) * (H * V ω - G * W ω)) ∂P <=
      A * (ff (ss d) (r ^ κ) (r ^ (-ss d)) ‖x - y‖ + r ^ κ) := by
 obtain ⟨K1,hK1,low⟩ := Mass.z5 hd (show 0 <= 2*C by positivity)
 obtain ⟨Λ,D,M,hΛ,hD,hM,far⟩ := Vu hd hC (H4.Ym h)
 have hs := T8.Y7 hd
 have hs1 := Jb hd
 have hg0 := Xi
 have hp : 0 < Qa d := by unfold ss at hs; linarith
 have hp1 : 0 < Qa d + 1 := by linarith
 set κ := sg / 4 / (Qa d + 1)
 have hκ : κ * (Qa d + 1) = sg / 4 := WB _ hp1.ne'
 have hκ0 : 0 < κ := div_pos (by linarith) hp1
 have hκ1 : κ <= sg / 4 := by nlinarith
 have hκ2 : κ <= 1 / 2 := hκ1.trans (by norm_num [sg])
 set N := M + Qa d
 have hN : 0 <= N := by unfold N; positivity
 obtain ⟨η,r0,hη,hr0,hr1,cut⟩ := Outer.zD (s := ss d) hκ0 hN hΛ (half_pos (T8.Jm hd)) hR
 set S := C*C + C*C
 have hS : 0 <= S := by unfold S; positivity
 have hΛ0 : 0 < Λ := by linarith
 set q0 := C / H0
 have hq0 : 0 <= q0 := by unfold q0; positivity
 set J := S + S * C * Λ + S*D + (1+2*q0)*D
 have hJ : 0 < J := by unfold J; positivity
 refine ⟨max K1 K0,J,η,κ,r0,hK1.trans (le_max_left _ _),le_max_right _ _,hJ,hη,hκ0,hr0,hr1,?_⟩
 intro r hr hr'
 obtain ⟨a,ha,ha1,hR',hRκ,hsize,he⟩ := cut r hr hr'
 obtain ⟨hKκ,hKa,hκa,hra⟩ := z7 hr (hr'.trans hr1) ha ha1 hΛ hκ2 hRκ
 set A := S + S * (C*a^(-Qa d)) * Λ + S*(D*a^(-M)) + (1+2*q0)*(D*a^(-M))
 have hA : 0 <= A := by unfold A; positivity
 refine ⟨A,hA,?_,?_⟩
 · have h1 : 1 <= a^(-N) := Wn ha ha1 (by linarith)
   have h2 := T13.qJ ha ha1 (show Qa d <= N by unfold N; linarith)
   have h3 := T13.qJ ha ha1 (show M <= N by unfold N; linarith)
   have h4 : A <= J*a^(-N) := by
      unfold A J
      linarith [Qb h1 hS, Qb h2 (show 0 <= S*C*Λ by positivity), Qb h3 (show 0 <= S*D+(1+2*q0)*D by positivity)]
   refine (Qd h4 (by positivity : 0 <= r^κ)).trans ?_
   rw [QG]
   exact Qb hsize hJ.le
 intro G H x y F U V W hG hGC hH0H hHC hx hy hxR hyR p q p' q'
 have hH : 0 < H := hH0.trans_le hH0H
 have hx1 := (Qd (le_max_left K1 K0) hr.le).trans hx
 have hy1 := (Qd (le_max_left K1 K0) hr.le).trans hy
 rw [qU p q p' q']
 set Z := ff (ss d) (r ^ κ) (r ^ (-ss d)) ‖x - y‖ + r ^ κ
 have hz := Xh (s := ss d) (R := r ^ κ) (c0 := r ^ (-ss d)) (Qt hr.le _) (QT (x-y))
 have hZ : r^κ <= Z := le_add_of_nonneg_left hz
 have hZ0 : 0 <= Z := (Qt hr.le _).trans hZ
 have h3r := Qd hK1 hr.le
 have hx2 : 2*r <= ‖x‖ := by linarith
 have hy2 : 2*r <= ‖y‖ := by linarith
 have hSS : H*H+G*G <= S := WU (mul_self_le_mul_self hH.le hHC) (mul_self_le_mul_self hG hGC)
 have small : ∀ B : ℝ, cr P F V <= B -> cr P U W <= B ->
      (r^(-ss d))^2 * (S*B) <= A*Z ->
      (r^(-ss d))^2 * (H*H*cr P F V - G*H*cr P F W - H*G*cr P U V + G*G*cr P U W) <= A*Z :=
  fun _ u v b => (Qb (qT hG hH.le (p.cp q') (q.cp p') (p.cp p') u v hSS) (QK _)).trans b
 have pos1 : 0 <= S * (C*a^(-Qa d)) * Λ := by positivity
 have pos2 : 0 <= S*(D*a^(-M)) := by positivity
 have pos3 : 0 <= (1+2*q0)*(D*a^(-M)) := by positivity
 by_cases hn : ‖x‖ < a ∨ ‖y‖ < a
 · have eb : ∀ {Q : ℝ} {z z' : Qc d} {f g : Ω -> ℝ},
       Rep P L C r Q z f -> Rep P L C r Q z' g -> z = x -> z' = y ->
       cr P f g <= Qf (-(lam d / 2 / a^2)) := by
      rintro Q _ _ f g w w' rfl rfl
      rcases hn with hn|hn
      · exact ((w.cle w').trans (w.mean h hr hC hx2).2).trans (Q6.mpr (neg_le_neg (low r a _ hr hx1 hn.le)))
      · exact ((w.cre w').trans (w'.mean h hr hC hy2).2).trans (Q6.mpr (neg_le_neg (low r a _ hr hy1 hn.le)))
   refine small _ (eb p p' rfl rfl) (eb q q' rfl rfl) ?_
   have he1 : (r^(-ss d))^2 * Qf (-(lam d / 2 / a^2)) <= Z := by
      have := Qk (QK (r^(-ss d))) (QF (-(lam d / 2 / a^2))).le
      linarith
   rw [mul_left_comm]
   exact QQ (by unfold A; linarith) he1 (by positivity) hA
 push Not at hn
 by_cases ht : ‖x-y‖ < Λ*r
 · have e := Qb
      (QH ha hn.1 (WS.mpr hp.le))
      (show 0 <= C*r^ss d by positivity)
   refine small _ (((p.cle p').trans (p.mean h hr hC hx2).1).trans e) (((q.cle q').trans (q.mean h hr hC hx2).1).trans e) ?_
   have h1 := qA hd hΛ hr (QT _) ht hKκ
   have h2 := Qb h1 (show 0 <= S*(C*a^(-Qa d)) by positivity)
   rw [<- QG _ Λ] at h2
   refine le_trans ?_ (h2.trans (Qd (show S*(C*a^(-Qa d))*Λ <= A by unfold A; linarith) hZ0))
   exact le_of_eq (by
      have e1 := zc (s := ss d) hr
      linear_combination S*(C*a^(-Qa d))*r^(-ss d)*e1)
 have ht' := le_of_not_gt ht
 obtain ⟨hup,hcmp⟩ := far r a x y hr ha ha1 hn.1 (hxR.trans hR') hn.2 (hyR.trans hR') hKa ht'
 by_cases hδ : ‖x-y‖ < r^κ
 · have haδ : 4*‖x-y‖ <= a := by linarith
   refine small _ (p.up h p' fun j => hup j haδ) (q.up h q' fun j => hup j haδ) ?_
   have hz' : ‖x-y‖^(-ss d) <= Z := by
      unfold Z ff
      rw [if_pos hδ,if_neg ((Wl hΛ0 hr).trans_le ht').ne']
      exact Wu (by positivity)
   refine le_trans ?_ (QQ (show S*(D*a^(-M)) <= A by unfold A; linarith) hz' (by positivity) hA)
   exact le_of_eq (by linear_combination S*(D*a^(-M))*‖x-y‖^(-ss d)*J6 (s := ss d) hr)
 have hGq : G <= q0 * H := by
  have : C = q0 * H0 := by unfold q0; field_simp
  exact (hGC.trans this.le).trans (Qb hH0H hq0)
 have he1 := qi hH hG hGq (p.cmp h p' q q' hcmp) (p.cmp h q' q q' hcmp) (q.cmp h p' q q' hcmp)
 have he2 := zY hr (hr'.trans hr1) hp1.le hκ hκ1 (le_of_not_gt hδ)
 refine (Qb he1 (QK _)).trans ?_
 refine le_trans ?_ (QQ (show (1+2*q0)*(D*a^(-M)) <= A by unfold A; linarith) (he2.trans hZ) (by positivity) hA)
 exact le_of_eq (by linear_combination (1+2*q0)*(D*a^(-M))* (r^(sg/2)*‖x-y‖^(-(Qa d+1)))*J6 (s := ss d) hr)
end kp
section square2
variable {C r H G K R : ℝ} {F U : Qc d -> Ω -> ℝ}
def Zd (F U : Qc d -> Ω -> ℝ) (G H r : ℝ) (ω : Ω) (x : Qc d) : ℝ := r^(-ss d) * (H * F x ω - G * U x ω)
def rng (d : ℕ) (K R r : ℝ) : Set (Qc d) := {x | K*r <= ‖x‖ /\ ‖x‖ <= R}
lemma U8 (d : ℕ) (K R r : ℝ) : MeasurableSet (rng d K R r) :=
 (measurableSet_le QR measurable_norm).inter (measurableSet_le measurable_norm QR)
lemma zp (hr : 0 < r) (hG : 0 <= G) (hGC : G <= C) (hH : 0 <= H) (hHC : H <= C)
  (hF : ∀ x ω, 0 <= F x ω /\ F x ω <= 1) (hU : ∀ x ω, 0 <= U x ω /\ U x ω <= 1) (ω : Ω) (x : Qc d) :
  |Zd F U G H r ω x| <= r^(-ss d) * C := by
 obtain ⟨a,b⟩ := hF x ω
 obtain ⟨c,e⟩ := hU x ω
 unfold Zd
 rw [abs_mul,abs_of_pos (Qh hr _)]
 have h1 := Qk hH a
 have h2 := Qk hG c
 have h3 := Q4 hH b
 have h4 := Q4 hG e
 exact Qb (abs_le.mpr ⟨by linarith,by linarith⟩) (by positivity)
lemma VP (hF : Measurable (fun z : Ω × Qc d => F z.2 z.1))
  (hU : Measurable (fun z : Ω × Qc d => U z.2 z.1)) (G H r : ℝ) :
  Measurable (fun z : Ω × Qc d => Zd F U G H r z.1 z.2) :=
 QR.mul ((QR.mul hF).sub (QR.mul hU))
theorem kp (hd : d = 2 ∨ d = 3) [Qi P] (h : Ql P L)
  {R C H0 : ℝ} (hR : 0 < R) (hC : 0 <= C) (hH0 : 0 < H0) (K0 : ℝ) :
  ∃ K J η r0 : ℝ, 3 <= K /\ K0 <= K /\ 0 < J /\ 0 < η /\ 0 < r0 /\ r0 <= 1 /\
  ∀ (r G H : ℝ) (F U : Qc d -> Ω -> ℝ), 0 < r -> r <= r0 -> 0 <= G -> G <= C -> H0 <= H -> H <= C ->
    Measurable (fun z : Ω × Qc d => F z.2 z.1) ->
    Measurable (fun z : Ω × Qc d => U z.2 z.1) ->
    (∀ x ω, 0 <= F x ω /\ F x ω <= 1) -> (∀ x ω, 0 <= U x ω /\ U x ω <= 1) ->
    (∀ᵐ x ∂(volume : QE (Qc d)), K0*r <= ‖x‖ -> Rep P L C r G x (F x) /\ Rep P L C r H x (U x)) ->
    Qv (fun ω => (∫ x in rng d K R r, Zd F U G H r ω x)^2) P /\
    ∫ ω, (∫ x in rng d K R r, Zd F U G H r ω x)^2 ∂P <= J * r^η := by
 obtain ⟨K,J,η,κ,r0,hK,hK0,hJ,hη,hκ,hr0,hr1,hp⟩ := jE hd h hR hC hH0 K0
 set M := (volume : QE (Qc d)).real (Qo 0 R)
 have hM : 0 <= M := measureReal_nonneg
 set b : ℝ := (d : ℝ) * (volume : QE (Qc d)).real (Qe 0 1)
 have hb : 0 <= b := Qk (Wd _) measureReal_nonneg
 refine ⟨K,J*(b*M+M*M)+1,η,r0,hK,hK0,by positivity,hη,hr0,hr1,?_⟩
 intro r G H F U hr hr' hG hGC hH0H hHC mF mU bF bU hrep
 obtain ⟨A,hA,hJ',hpt⟩ := hp r hr hr'
 set μ : QE (Qc d) := volume.restrict (rng d K R r) with hμ
 have hsub : rng d K R r ⊆ Qo 0 R := fun _ hx => mem_closedBall_zero_iff.mpr hx.2
 have : IsFiniteMeasure μ := ⟨by
  rw [hμ,WH]
  exact lt_of_le_of_lt (measure_mono hsub) measure_closedBall_lt_top⟩
 have hμM : μ.real KF <= M := by
  rw [hμ,measureReal_def,WH]
  exact ZI measure_closedBall_lt_top.ne (measure_mono hsub)
 obtain ⟨c1,c2⟩ := Vr hd (s := ss d) (c0 := r ^ (-ss d)) (Jb hd)
  (Qh hr κ) (Ks hr.le (hr'.trans hr1) hκ.le)
  (Qt hr.le _) (μ := μ) Measure.restrict_le_self
 have hint : Qv (fun z : Qc d × Qc d => A * (ff (ss d) (r ^ κ) (r ^ (-ss d)) ‖z.1 - z.2‖ + r ^ κ)) (μ.prod μ) := (c1.add (Q2 _)).const_mul A
 have hx : ∀ᵐ x ∂μ, x ∈ rng d K R r /\ Rep P L C r G x (F x) /\ Rep P L C r H x (U x) := by
  rw [hμ]
  filter_upwards [ae_restrict_mem (U8 d K R r),ae_restrict_of_ae hrep] with x hx hrep
  exact ⟨hx,hrep ((Qd hK0 hr.le).trans hx.1)⟩
 have step := Vg (P := P) (μ := μ) (F := Zd F U G H r)
  (VP mF mU G H r) (zp hr hG hGC (hH0.le.trans hH0H) hHC bF bU) hint (by
    filter_upwards [K8.ae hx, K7.ae hx] with z h1 h2
    exact hpt G H z.1 z.2 _ _ _ _ hG hGC hH0H hHC h1.1.1 h2.1.1 h1.1.2 h2.1.2 h1.2.1 h1.2.2 h2.2.1 h2.2.2)
 refine ⟨step.1,step.2.trans ?_⟩
 rw [QC,integral_add c1 (Q2 _),integral_const,smul_eq_mul]
 have e : (μ.prod μ).real KF = μ.real KF * μ.real KF := by rw [<- Set.univ_prod_univ,measureReal_prod_prod]
 rw [e]
 have h1 := c2.trans (Qb hμM (by change 0 <= b*r^κ; positivity))
 have h2 := Qd (mul_self_le_mul_self measureReal_nonneg hμM) (Qt hr.le κ)
 refine (Qb (WU h1 h2) hA).trans ?_
 calc A * (b*r^κ*M + M*M*r^κ) = (b*M+M*M)*(A*r^κ) := by ring
  _ <= (b*M+M*M)*(J*r^η) := Qb hJ' (by positivity)
  _ <= _ := by linarith [Qh hr η]
theorem zi (hd : d = 2 ∨ d = 3) [Qi P] (h : Ql P L)
  {R C H0 : ℝ} (hR : 0 < R) (hC : 0 <= C) (hH0 : 0 < H0) (K0 : ℝ) {G H : ℝ -> ℝ}
  {F U : ℝ -> Qc d -> Ω -> ℝ}
  (hGH : ∀ r, 0 < r -> 0 <= G r /\ G r <= C /\ H0 <= H r /\ H r <= C)
  (mF : ∀ r, 0 < r -> Measurable (fun z : Ω × Qc d => F r z.2 z.1))
  (mU : ∀ r, 0 < r -> Measurable (fun z : Ω × Qc d => U r z.2 z.1))
  (bF : ∀ r, 0 < r -> ∀ x ω, 0 <= F r x ω /\ F r x ω <= 1)
  (bU : ∀ r, 0 < r -> ∀ x ω, 0 <= U r x ω /\ U r x ω <= 1)
  (hrep : ∀ r, 0 < r -> ∀ᵐ x ∂(volume : QE (Qc d)), K0*r <= ‖x‖ -> Rep P L C r (G r) x (F r x) /\ Rep P L C r (H r) x (U r x)) :
  ∃ (K : ℝ) (b : ℕ -> ℝ), 3 <= K /\ K0 <= K /\ Qq b atTop (𝓝[>] 0) /\
  ∀ᵐ ω ∂P, Qq (fun n => ∫ x in rng d K R (b n), Zd (F (b n)) (U (b n)) (G (b n)) (H (b n)) (b n) ω x) atTop (𝓝 0) := by
 obtain ⟨K,J,η,r0,hK,hK0,hJ,hη,hr0,-,s⟩ := kp hd h hR hC hH0 K0
 set T : ℝ -> Ω -> ℝ := fun r ω => ∫ x in rng d K R r, Zd (F r) (U r) (G r) (H r) r ω x
 have hl : TendstoInMeasure P T (𝓝[>] 0) (fun _ => 0) := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  have he := ((T15.XV hη).const_mul J).div_const (ε^2)
  rw [mul_zero,zero_div] at he
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ he
  filter_upwards [self_mem_nhdsWithin,Eventually.filter_mono nhdsWithin_le_nhds (gt_mem_nhds hr0)] with r hr hr'
  have hr : 0 < r := hr
  obtain ⟨g1,g2,g3,g4⟩ := hGH r hr
  obtain ⟨i,j⟩ := s r (G r) (H r) (F r) (U r) hr (le_of_lt hr') g1 g2 g3 g4 (mF r hr) (mU r hr) (bF r hr) (bU r hr) (hrep r hr)
  have hm := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun ω => QK (T r ω)) i (ε^2)
  have hi : {ω | ε <= ‖T r ω - 0‖} ⊆ {ω | ε^2 <= (T r ω)^2} := by
   intro ω hω
   simp only [KJ,sub_zero,Wa] at hω
   exact (Ws hε.le hω 2).trans_eq (sq_abs _)
  refine (measureReal_mono hi).trans ?_
  rw [Wm (by positivity : 0 < ε^2),mul_comm]
  exact hm.trans j
 obtain ⟨b,hb,hb'⟩ := hl.exists_seq_tendsto_ae'
 exact ⟨K,b,hK,hK0,hb,hb'⟩
lemma XI (hr : 0 < r) (hK : 0 < K) (hG : 0 <= G) (hGC : G <= C) (hH : 0 <= H) (hHC : H <= C)
  (mF : Measurable (fun z : Ω × Qc d => F z.2 z.1))
  (mU : Measurable (fun z : Ω × Qc d => U z.2 z.1))
  (bF : ∀ x ω, 0 <= F x ω /\ F x ω <= 1) (bU : ∀ x ω, 0 <= U x ω /\ U x ω <= 1) (ω : Ω) :
  |(∫ x in Qo 0 R, Zd F U G H r ω x) - (∫ x in rng d K R r, Zd F U G H r ω x)| <=
    (K^d * (volume : QE (Qc d)).real (Qe 0 1)) * C * r ^ ((d:ℝ) - ss d) := by
 have bd := zp (r := r) hr hG hGC hH hHC bF bU ω
 set D := Qo (0 : Qc d) R
 set S := rng d K R r
 have he : S ⊆ D := fun _ hx => mem_closedBall_zero_iff.mpr hx.2
 have hD : volume D < ⊤ := measure_closedBall_lt_top
 have hi : IntegrableOn (Zd F U G H r ω) D := by
  have : IsFiniteMeasure (volume.restrict D) := ⟨by rw [WH]; exact hD⟩
  exact Integrable.of_bound ((VP mF mU G H r).comp We).aestronglyMeasurable (C := r^(-ss d)*C) (Eventually.of_forall bd)
 have hs : D \ S ⊆ Qe 0 (K*r) := by
  rintro x ⟨hx,hx'⟩
  exact WA.mpr (lt_of_not_ge fun h0 => hx' ⟨h0,mem_closedBall_zero_iff.mp hx⟩)
 rw [<- setIntegral_sdiff (U8 d K R r) hi he,<- Wa]
 have hfg : 0 <= r^(-ss d)*C := (WM _).trans (bd 0)
 refine (norm_setIntegral_le_of_norm_le_const (lt_of_le_of_lt (measure_mono (show D \ S ⊆ D from Set.sdiff_subset)) hD) (fun x _ => bd x)).trans ?_
 have hvol := measureReal_mono (μ := volume) (hs.trans WO) measure_closedBall_lt_top.ne
 rw [Zc volume 0 (by positivity : 0 <= K*r), finrank_euclideanSpace,Fintype.card_fin] at hvol
 refine (Qb hvol hfg).trans ?_
 rw [WV hr,Q5,QJ hr.le,mul_pow]
 exact le_of_eq (by ring)
end square2
end N
namespace N
open Cap T
def YY {Ω : Type*} (L : Ω -> Qc d -> ℝ) (t : ℝ) (x : Qc d) (ω : Ω) : Prop := H4.occ L ω (Qe x t) ≠ 0 /\ ¬ Qe x t ⊆ (H4.occ L ω).support
def YP {Ω : Type*} (L : Ω -> Qc d -> ℝ) (t : ℝ) (x : Qc d) (ω : Ω) : ℝ := {q : Ω × Qc d | YY L t q.2 q.1}.indicator (fun _ => (1 : ℝ)) (ω, x)
def scm {I : Type} (x : Qc d) (r : ℝ) (f : I -> Qc d -> ℝ) (i : I) (y : Qc d) : ℝ := r⁻¹ ^ 4 * f i (r⁻¹ • (y - x))
lemma zV {I : Type} [Fintype I] [DecidableEq I] (c : ℝ) (g : Finset I -> ℝ) (A : Finset I) : nu (fun T => c * g T) A = c * nu g A := by
 simp only [nu, mob, QM]
 exact Qz rfl fun S _ => by ring
lemma kl {k r a e : ℝ} (hk : 0 < k) (hr : 0 < r) (ha : 0 < a) : r⁻¹ ^ 2 * (k ^ e * (r⁻¹ * a) ^ (-2 - e)) = (k * r) ^ e * a ^ (-2 - e) := by
 have h1 : (r⁻¹) ^ (-2 - e) = r ^ 2 * r ^ e := by
  rw [Kl hr.le, <- QJ hr.le, show -(-2 - e) = 2 + e by ring, Qm hr, Wb]
 rw [Wc (Kj.2 hr).le ha.le, Wc hk.le hr.le, h1]
 field_simp
theorem Fam.scale {I : Type} [Fintype I] [DecidableEq I] {f : I -> Qc d -> ℝ}
  {Q : Finset (Finset I)} {C κ H r : ℝ} (hκ : 0 < κ) (hr : 0 < r) (x : Qc d)
  (p : Fam C κ H 0 f Q) : Fam C (κ * r) H x (scm x r f) Q := by
 obtain ⟨p1, p2, p3, u, p4, o⟩ := p
 have hi : 0 < r⁻¹ := Kj.2 hr
 have nrm : ∀ y : Qc d, ‖r⁻¹ • (y - x) - 0‖ = r⁻¹ * ‖y - x‖ := fun y => by rw [sub_zero, WD, Qx hi.le]
 have zero : ∀ i y, y ∉ Qe x (κ * r) -> scm x r f i y = 0 := fun i y hy => by
  unfold scm
  rw [p2 i _ fun h => hy ?_, mul_zero]
  rw [QA, nrm] at h
  rw [QA]
  rwa [inv_mul_lt_iff₀ hr, mul_comm] at h
 have sum : ∀ T : Finset I, (fun y => ∑ i ∈ T, scm x r f i y) = fun y => r⁻¹ ^ 4 * (fun z => ∑ i ∈ T, f i z) (r⁻¹ • (y - x)) := fun T => by
  funext y
  simp only [scm, QM]
 have sol : YK (scm x r f) (fun T y => r⁻¹ ^ 2 * u T (r⁻¹ • (y - x))) := fun T => by
  rw [sum]
  exact H6.Yy (p4 T) (QI ℝ (Qc d)) hi x
 have tst : ∀ i, Yf (scm x r f i) := fun i => H6.Yq (p1 i) (QI ℝ (Qc d)) hi x
 have nq : NQ (fun T y => r⁻¹ ^ 2 * u T (r⁻¹ • (y - x))) Q = fun y => r⁻¹ ^ 2 * NQ u Q (r⁻¹ • (y - x)) := by
  funext y
  simp only [NQ, QM]
  exact Qz rfl fun A _ => zV _ _ A
 have far : ∀ y, 2 * (κ * r) <= ‖y - x‖ -> 0 < ‖y - x‖ /\ 2 * κ <= ‖r⁻¹ • (y - x) - 0‖ :=
  fun y hy => ⟨by nlinarith [Wl hκ hr], by
   rw [nrm, <- div_eq_inv_mul, Wm hr]
   linarith⟩
 have e1 : ∀ a : ℝ, 0 < a -> r⁻¹ ^ 2 * (κ ^ ss d * (r⁻¹ * a) ^ (-Qa d)) = (κ * r) ^ ss d * a ^ (-Qa d) := fun a ha => by
  rw [show -Qa d = -2 - ss d by unfold ss; ring]
  exact kl hκ hr ha
 have e2 : ∀ a : ℝ, 0 < a ->
   r⁻¹ ^ 2 * (κ ^ (ss d + sg) * (r⁻¹ * a) ^ (-Qa d - sg)) =
   (κ * r) ^ (ss d + sg) * a ^ (-Qa d - sg) := fun a ha => by
  rw [show -Qa d - sg = -2 - (ss d + sg) by unfold ss; ring]
  exact kl hκ hr ha
 have hn := o.near
 refine ⟨tst, zero, p3, _, sol, ?_⟩
 rw [nq]
 have tT : Yf (fun y => ∑ i, scm x r f i y) := by
  rw [sum Qg]
  exact H6.Yq hn.1 (QI ℝ (Qc d)) hi x
 refine ⟨⟨tT, fun y hy => KD fun i _ => zero i y hy, sol Qg, ?_⟩, Qy.mul (H6.Yp o.cd (QI ℝ (Qc d)) r⁻¹ x), ?_, fun y => Qk (by positivity) (o.nn _), o.Hn, o.HC, ?_, ?_⟩
 · intro y hy
   obtain ⟨h0, h1⟩ := far y hy
   have h2 := Qb (hn.2.2.2 _ h1) (QK r⁻¹)
   rw [nrm] at h2
   calc |r⁻¹ ^ 2 * u Qg (r⁻¹ • (y - x)) - lam d / ‖y - x‖ ^ 2|
        = r⁻¹ ^ 2 * |u Qg (r⁻¹ • (y - x)) - lam d / (r⁻¹ * ‖y - x‖) ^ 2| := by
          rw [<- QX (QK r⁻¹), <- abs_mul, QX (QK r⁻¹)]
          congr 1
          field_simp
    _ <= _ := h2
    _ = C * (r⁻¹ ^ 2 * (κ ^ ss d * (r⁻¹ * ‖y - x‖) ^ (-Qa d))) := by ring
    _ = _ := by rw [e1 _ h0]; ring
 · have ht : Qq (fun y : Qc d => r⁻¹ • (QI ℝ (Qc d)) (y - x)) (Qn (Qc d)) (Qn (Qc d)) := by
    rw [Kt]
    exact (H6.YU _ hi x).tendsto_cocompact
   have q := (o.lim.comp ht).const_mul (r⁻¹ ^ 2)
   rw [mul_zero] at q
   exact q
 · intro y hy
   obtain ⟨h0, h1⟩ := far y hy
   have h2 := Qb (o.up _ h1) (QK r⁻¹)
   rw [nrm] at h2
   calc _ <= _ := h2
    _ = C * (r⁻¹ ^ 2 * (κ ^ ss d * (r⁻¹ * ‖y - x‖) ^ (-Qa d))) := by ring
    _ = _ := by rw [e1 _ h0]; ring
 · intro y hy
   obtain ⟨h0, h1⟩ := far y hy
   have h2 := Qb (o.ex _ h1) (QK r⁻¹)
   rw [nrm] at h2
   calc |r⁻¹ ^ 2 * NQ u Q (r⁻¹ • (y - x)) - H * (κ * r) ^ ss d * ‖y - x‖ ^ (-Qa d)|
        = r⁻¹ ^ 2 * |NQ u Q (r⁻¹ • (y - x)) - H * κ ^ ss d * (r⁻¹ * ‖y - x‖) ^ (-Qa d)| := by
          rw [QG H, <- e1 _ h0, <- QX (QK r⁻¹), <- abs_mul, QX (QK r⁻¹)]
          congr 1
          ring
    _ <= _ := h2
    _ = C * (r⁻¹ ^ 2 * (κ ^ (ss d + sg) *
        (r⁻¹ * ‖y - x‖) ^ (-Qa d - sg))) := by ring
    _ = _ := by rw [e2 _ h0]; ring
theorem Fam.shrink (hd : d = 2 ∨ d = 3) {I : Type} [Fintype I] [DecidableEq I]
  {f : I -> Qc d -> ℝ} {Q : Finset (Finset I)} {C t r H : ℝ} {x : Qc d} (hC : 0 <= C)
  (ht : 0 < t) (htr : t <= r) (p : Fam C t H x f Q) :
  Fam C r (H * (t / r) ^ ss d) x f Q := by
 obtain ⟨p1, p2, p3, u, p4, o⟩ := p
 have hr := ht.trans_le htr
 have hs : 0 <= ss d := Xi.le.trans (Vf hd)
 have hb := QV (x := x) htr
 have hn := o.near
 have m1 : t ^ ss d <= r ^ ss d := QP ht.le htr hs
 have m2 : t ^ (ss d + sg) <= r ^ (ss d + sg) := QP ht.le htr (WP hs Xi.le)
 have q0 : 0 <= (t / r) ^ ss d := by positivity
 have q1 : (t / r) ^ ss d <= 1 := Ks (by positivity) ((div_le_one hr).2 htr) hs
 have q2 : (t / r) ^ ss d * r ^ ss d = t ^ ss d := by rw [<- Wc (by positivity) hr.le, WB _ hr.ne']
 have far : ∀ y, 2 * r <= ‖y - x‖ -> 2 * t <= ‖y - x‖ := fun y hy => by linarith
 refine ⟨p1, fun i y hy => p2 i y fun h => hy (hb h), p3, u, p4,
  ⟨⟨hn.1, fun y hy => hn.2.1 y fun h => hy (hb h), hn.2.2.1, fun y hy => ?_⟩, o.cd, o.lim, o.nn,
    Qk o.Hn q0, (Q4 o.Hn q1).trans o.HC, fun y hy => ?_,
    fun y hy => ?_⟩⟩
 · exact (hn.2.2.2 y (far y hy)).trans (Qd (Qb m1 hC) (by positivity))
 · exact (o.up y (far y hy)).trans (Qd (Qb m1 hC) (by positivity))
 · rw [QG H, q2]
   exact (o.ex y (far y hy)).trans (Qd (Qb m2 hC) (by positivity))
theorem Rep.widen {C C' r H : ℝ} {x : Qc d} {F : Ω -> ℝ} (hr : 0 < r) (hC : C <= C') (p : Rep P L C r H x F) :
  Rep P L C' r H x F := by
 obtain ⟨a, b, k, f, Q, J, c, t⟩ := p
 refine ⟨a, b, k, f, Q, J, fun n => ?_, t⟩
 obtain ⟨p1, p2, p3, u, p4, o⟩ := c n
 have hn := o.near
 have m : ∀ (e q : ℝ) (y : Qc d), C * r ^ e * ‖y - x‖ ^ q <= C' * r ^ e * ‖y - x‖ ^ q :=
  fun e q y => Qd (Qd hC (by positivity)) (by positivity)
 exact ⟨p1, p2, p3, u, p4, ⟨⟨hn.1, hn.2.1, hn.2.2.1, fun y hy => (hn.2.2.2 y hy).trans (m _ _ y)⟩, o.cd, o.lim, o.nn, o.Hn, o.HC.trans hC, fun y hy => (o.up y hy).trans (m _ _ y), fun y hy => (o.ex y hy).trans (m _ _ y)⟩⟩
lemma zW (t : Finset (Fin 2) -> ℝ) : nu t {1} = t Qg - t {0} := by
 unfold nu mob
 rw [show ({1} : Finset (Fin 2)).powerset = {∅, {1}} from by decide, Finset.sum_pair (by decide)]
 beta_reduce
 rw [show (({1} : Finset (Fin 2)) \ ∅).card = 1 from by decide,
  show (({1} : Finset (Fin 2)) \ {1}).card = 0 from by decide,
  show (∅ : Finset (Fin 2))ᶜ = Qg from by decide,
  show ({1} : Finset (Fin 2))ᶜ = {0} from by decide]
 ring
lemma k9 {Ω : Type*} (L : Ω -> Qc d -> ℝ) (f g : Qc d -> ℝ) (ω : Ω) :
  Phi L ![f, g] {∅, {1}} ω = (1 - Qf (-(∫ y, g y * L ω y))) * Qf (-(∫ y, f y * L ω y)) := by
 unfold Phi
 rw [show ({∅, {1}} : Finset (Finset (Fin 2))).erase ∅ = {{1}} from by decide,
  Kh, show ({1} : Finset (Fin 2))ᶜ = {0} from by decide,
  KW, KW]
 rfl
lemma UV (hd : d = 2 ∨ d = 3) {Ω : Type*} [MeasurableSpace Ω] {P : QE Ω}
  {L : Ω -> Qc d -> ℝ} (h : Ql P L) {C r H : ℝ} {x : Qc d}
  {f g v w : Qc d -> ℝ} (hC : 0 <= C) (hr : 0 < r) (p : Xx C r H x f g v w) :
  Fam (2 * C) r H x ![f, fun y => g y - f y] {∅, {1}} := by
 obtain ⟨a, b, le, H0, HC, ex⟩ := p
 have hs := Vf hd
 have t1 : Yf (fun y => g y - f y) := ⟨b.1.1.sub a.1.1, b.1.2.1.sub a.1.2.1, fun y => Wz.2 (le y)⟩
 obtain ⟨z, hz⟩ := H4.Ym h _ t1
 have low := H4.YJ a.2.2.1 b.2.2.1 le
 have pw : ∀ y, 2 * r <= ‖y - x‖ -> ∀ e : ℝ, e <= ss d ->
      r ^ (2 * ss d) * ‖y - x‖ ^ (-Qa d - ss d) <=
        r ^ (ss d + e) * ‖y - x‖ ^ (-Qa d - e) := fun y hy e he => by
  have h0 : 0 < ‖y - x‖ := by linarith
  rw [show 2 * ss d = (ss d + e) + (ss d - e) by ring, Qm hr,
      show -Qa d - e = (-Qa d - ss d) + (ss d - e) by ring,
      Qm h0]
  have h1 := QP hr.le (by linarith : r <= ‖y - x‖) (Wz.2 he)
  calc _ = (r ^ (ss d + e) * ‖y - x‖ ^ (-Qa d - ss d)) * r ^ (ss d - e) := by ring
      _ <= (r ^ (ss d + e) * ‖y - x‖ ^ (-Qa d - ss d)) * ‖y - x‖ ^ (ss d - e) :=
        Qb h1 (by positivity)
      _ = _ := by ring
 have hs0 : 0 <= ss d := Xi.le.trans hs
 have sols : YK ![f, fun y => g y - f y] (fun T : Finset (Fin 2) => if 0 ∈ T then (if 1 ∈ T then w else v) else (if 1 ∈ T then z else fun _ => 0)) := by
  intro T
  have e : ∀ y, ∑ i ∈ T, (![f, fun y => g y - f y] : Fin 2 -> Qc d -> ℝ) i y = (if 0 ∈ T then f y else 0) + (if 1 ∈ T then g y - f y else 0) := fun y => by
      have q := Finset.sum_ite_mem Qg T (fun i => (![f, fun y => g y - f y] : Fin 2 -> Qc d -> ℝ) i y)
      rw [Finset.univ_inter] at q
      rw [<- q, Fin.sum_univ_two]
      rfl
  simp only [e]
  by_cases h0 : (0 : Fin 2) ∈ T <;> by_cases h1 : (1 : Fin 2) ∈ T <;> simp only [h0, h1, if_true, if_false, add_zero, zero_add, add_sub_cancel]
  · exact b.2.2.1
  · exact a.2.2.1
  · exact hz
  · exact H4.XZ
 have nq : NQ (fun T : Finset (Fin 2) =>
      if 0 ∈ T then (if 1 ∈ T then w else v) else (if 1 ∈ T then z else fun _ => 0)) {∅, {1}} =
      fun y => w y - v y := by
  funext y
  unfold NQ
  rw [Finset.sum_pair (by decide), zW]
  simp [nu, mob]
 have su : (fun y => ∑ i, (![f, fun y => g y - f y] : Fin 2 -> Qc d -> ℝ) i y) = g := by
  funext y
  rw [Fin.sum_univ_two]
  exact add_sub_cancel (f y) (g y)
 have big : ∀ e q : ℝ, ∀ y, C * r ^ e * ‖y - x‖ ^ q <= 2 * C * r ^ e * ‖y - x‖ ^ q :=
  fun e q y => Qd (Qd (by linarith) (by positivity)) (by positivity)
 refine ⟨fun i => ?_, fun i y hy => ?_, ⟨by simp, ?_⟩, _, sols, ?_⟩
 · fin_cases i
   · exact a.1
   · exact t1
 · fin_cases i
   · exact a.2.1 y hy
   · exact (congrArg₂ (· - ·) (b.2.1 y hy) (a.2.1 y hy)).trans (sub_zero 0)
 · decide
 · rw [nq, su]
   simp only [QD, if_true]
   refine ⟨⟨b.1, b.2.1, b.2.2.1, fun y hy => (b.2.2.2 y hy).trans (big _ _ y)⟩, b.2.2.1.1.sub a.2.2.1.1, by simpa using b.2.2.1.2.2.1.sub a.2.2.1.2.2.1, fun y => Wz.2 (low y), H0, by linarith, fun y hy => ?_, fun y hy => ?_⟩
   · have h1 := (abs_le.1 (ex y hy)).2
     have h2 := Qb (pw y hy 0 hs0) hC
     rw [add_zero, sub_zero, <- QG, <- QG] at h2
     have h3 : H * r ^ ss d * ‖y - x‖ ^ (-Qa d) <= C * r ^ ss d * ‖y - x‖ ^ (-Qa d) := Qd (Qd HC (by positivity)) (by positivity)
     linarith
   · have h2 := Qb (pw y hy sg hs) hC
     rw [<- QG, <- QG] at h2
     exact ((ex y hy).trans h2).trans (big _ _ y)
theorem VH (hd : d = 2 ∨ d = 3) {Ω : Type*} [MeasurableSpace Ω] {P : QE Ω}
  [Qi P] {L : Ω -> Qc d -> ℝ} (h : Ql P L) {C r H : ℝ}
  {x : Qc d} {F : Ω -> ℝ} (hC : 0 <= C) (hr : 0 < r) (p : Mass.Rep P L C r H x F) :
  Rep P L (2 * C) r H x F := by
 obtain ⟨a, b, f, g, v, w, J, c, t, l⟩ := p
 refine ⟨a, b, fun _ => 2, fun n => ![f n, fun y => g n y - f n y], fun _ => {∅, {1}}, J, fun n => UV hd h hC hr (c n), t, l.congr fun n => WT ?_⟩
 filter_upwards [h.2.1] with ω hω
 have e : ∫ y, (g n y - f n y) * L ω y = (∫ y, g n y * L ω y) - ∫ y, f n y * L ω y := by
  simp only [sub_mul]
  exact WI (T11.YM (c n).2.1.1 hω.1) (T11.YM (c n).1.1 hω.1)
 rw [k9, e, sub_mul, one_mul, <- WN]
 congr 5
 ring
lemma zq (d : ℕ) {δ0 : ℝ} (h0 : 0 < δ0) (h1 : δ0 <= 1) :
  ∃ (z : ℕ -> Qc d) (δ : ℕ -> ℝ), z 0 = 0 /\ δ 0 = δ0 /\ z 1 = 0 /\ δ 1 = 1 /\
    (∀ n, 0 < δ n /\ δ n <= 1 /\ Qe (z n) (δ n) ⊆ Qe 0 1) /\
    ∀ O : Set (Qc d), IsOpen O -> (O ∩ Qe 0 1).Nonempty ->
      ∃ n, Qe (z n) (δ n) ⊆ O := by
 classical
 let q := TopologicalSpace.denseSeq (Qc d)
 let a : ℕ -> ℝ := fun m => 1 / ((m : ℝ) + 1)
 have ha : ∀ m, 0 < a m := fun m => Nat.one_div_pos_of_nat
 have ha1 : ∀ m, a m <= 1 := fun m => by
  show 1 / ((m : ℝ) + 1) <= 1
  rw [div_le_one (by positivity)]
  linarith [(Wd m : (0 : ℝ) <= m)]
 let g : ℕ -> Prop := fun n => Qe (q n.unpair.1) (a n.unpair.2) ⊆ Qe 0 1
 let z : ℕ -> Qc d := fun n => match n with
  | 0 => 0
  | 1 => 0
  | n + 2 => if g n then q n.unpair.1 else 0
 let δ : ℕ -> ℝ := fun n => match n with
  | 0 => δ0
  | 1 => 1
  | n + 2 => if g n then a n.unpair.2 else 1
 refine ⟨z, δ, rfl, rfl, rfl, rfl, ?_, ?_⟩
 · rintro (_ | _ | n)
   · exact ⟨h0, h1, QV h1⟩
   · exact ⟨one_pos, le_rfl, subset_rfl⟩
   · by_cases hg : g n
     · have e1 : z (n + 2) = q n.unpair.1 := if_pos hg
       have e2 : δ (n + 2) = a n.unpair.2 := if_pos hg
       rw [e1, e2]
       exact ⟨ha _, ha1 _, hg⟩
     · have e1 : z (n + 2) = 0 := if_neg hg
       have e2 : δ (n + 2) = 1 := if_neg hg
       rw [e1, e2]
       exact ⟨one_pos, le_rfl, subset_rfl⟩
 · rintro O hO ⟨y, hy, hy1⟩
   obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 (hO.inter Wx) y ⟨hy, hy1⟩
   obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hε)
   obtain ⟨j, hj⟩ := (TopologicalSpace.denseRange_denseSeq (Qc d)).exists_dist_lt y (ha m)
   have hs : Qe (q j) (a m) ⊆ O ∩ Qe 0 1 := fun w hw => hb (by
      rw [W2] at hw ⊢
      have h3 := dist_triangle w (q j) y
      have h4 : dist (q j) y < a m := by rw [dist_comm]; exact hj
      have hm' : a m < ε / 2 := hm
      linarith)
   have hg : g (KQ j m) := by
      show Qe (q (KQ j m).unpair.1) (a (KQ j m).unpair.2) ⊆ _
      rw [Nat.unpair_pair]
      exact hs.trans KX
   refine ⟨KQ j m + 2, ?_⟩
   have e1 : z (KQ j m + 2) = q (KQ j m).unpair.1 := if_pos hg
   have e2 : δ (KQ j m + 2) = a (KQ j m).unpair.2 := if_pos hg
   rw [e1, e2, Nat.unpair_pair]
   exact hs.trans Set.inter_subset_left
lemma qM {Ω : Type*} {L : Ω -> Qc d -> ℝ} {t : ℝ} (ht : 0 < t) {x : Qc d} {ω : Ω} (h0 : H4.occ L ω (Qe x t) = 0) : x ∉ (H4.occ L ω).support := by
 obtain ⟨n, hn⟩ := exists_nat_one_div_lt ht
 exact (H4.YI L ω x).2 ⟨n, measure_mono_null (QV hn.le) h0⟩
lemma Jt (x z y : Qc d) {s δ : ℝ} (hs : 0 < s) : y ∈ Qe (x + s • z) (s * δ) ↔ s⁻¹ • (y - x) ∈ Qe z δ := by
 rw [QA, QA]
 have e : y - (x + s • z) = s • (s⁻¹ • (y - x) - z) := by
  rw [smul_sub, smul_inv_smul₀ hs.ne']
  abel
 rw [e, WD, Qx hs.le]
 exact ⟨fun h => lt_of_mul_lt_mul_left h hs.le, fun h => mul_lt_mul_of_pos_left h hs⟩
lemma UN (x : Qc d) {z : Qc d} {s δ : ℝ} (hs : 0 < s)
  (h : Qe z δ ⊆ Qe 0 1) :
  Qe (x + s • z) (s * δ) ⊆ Qe x s := fun y hy => by
 have h1 := h ((Jt x z y hs).1 hy)
 have h2 := (Jt x 0 y (δ := 1) hs).2 h1
 rwa [smul_zero, add_zero, mul_one] at h2
lemma UZ {Ω : Type*} {L : Ω -> Qc d -> ℝ} {z : ℕ -> Qc d} {δ : ℕ -> ℝ}
  (hz : ∀ n, 0 < δ n /\ δ n <= 1 /\ Qe (z n) (δ n) ⊆ Qe 0 1)
  (hO : ∀ O : Set (Qc d), IsOpen O -> (O ∩ Qe 0 1).Nonempty -> ∃ n, Qe (z n) (δ n) ⊆ O) {s : ℝ} (hs : 0 < s) (x : Qc d) (ω : Ω) :
  ¬ Qe x s ⊆ (H4.occ L ω).support ↔
    ∃ n, H4.occ L ω (Qe (x + s • z n) (s * δ n)) = 0 := by
 constructor
 · intro h
   obtain ⟨y, hy, hys⟩ := K5.1 h
   obtain ⟨m, hm⟩ := (H4.YI L ω y).1 hys
   have hc : Continuous fun w : Qc d => x + s • w := by fun_prop
   obtain ⟨n, hn⟩ := hO ((fun w => x + s • w) ⁻¹' Qe y (1 / ((m : ℝ) + 1)))
      (Wx.preimage hc)
      ⟨s⁻¹ • (y - x), by
        show x + s • s⁻¹ • (y - x) ∈ Qe y (1 / ((m : ℝ) + 1))
        rw [smul_inv_smul₀ hs.ne', add_sub_cancel]
        exact Wg (by positivity), by
        have h1 := (Jt x 0 y (δ := 1) hs).1
        rw [smul_zero, add_zero, mul_one] at h1
        exact h1 hy⟩
   refine ⟨n, measure_mono_null (fun w hw => ?_) hm⟩
   have h2 : x + s • s⁻¹ • (w - x) ∈ Qe y (1 / ((m : ℝ) + 1)) := hn ((Jt x (z n) w hs).1 hw)
   rwa [smul_inv_smul₀ hs.ne', add_sub_cancel] at h2
 · rintro ⟨n, hn⟩ h
   exact qM (Wl hs (hz n).1) hn (h (UN x hs (hz n).2.2 (Wg (Wl hs (hz n).1))))
theorem Y9 (h : Ql P L) {t : ℝ} (ht : 0 < t) :
  Measurable (fun q : Ω × Qc d => YP L t q.2 q.1) := by
 obtain ⟨z, δ, -, -, -, -, hz, hO⟩ := zq d (δ0 := 1) one_pos le_rfl
 have hm : MeasurableSet {q : Ω × Qc d | YY L t q.2 q.1} := by
  have e : {q : Ω × Qc d | YY L t q.2 q.1} =
        {q : Ω × Qc d | H4.occ L q.1 (Qe q.2 t) = 0}ᶜ ∩ ⋃ n, {q : Ω × Qc d | H4.occ L q.1 (Qe (q.2 + t • z n) (t * δ n)) = 0} := by
   ext q
   simp only [Set.mem_inter_iff, Set.mem_compl_iff, KJ, K6]
   exact and_congr Iff.rfl (UZ hz hO ht q.2 q.1)
  rw [e]
  refine ((T12.Jo h.1 t) (measurableSet_singleton 0)).compl.inter (MeasurableSet.iUnion fun n => ?_)
  have h2 : Measurable fun q : Ω × Qc d => (q.1, q.2 + t • z n) := measurable_fst.prodMk (measurable_snd.add_const _)
  exact ((T12.Jo h.1 (t * δ n)).comp h2) (measurableSet_singleton 0)
 exact QR.indicator hm
open Classical in
lemma k8 [Qi P] (h : Ql P L) {x0 : Qc d} {r : ℝ} {k : ℕ}
  {x : Fin (k + 1) -> Qc d} {t : Fin (k + 1) -> ℝ} (ht : ∀ i, 0 < t i)
  (hsub : ∀ i, Qe (x i) (t i) ⊆ Qe x0 r) {f : Fin (k + 1) -> Qc d -> ℝ}
  (hf : ∀ i, Yf (f i)) (hf0 : ∀ i y, y ∉ Qe (x i) (t i) -> f i y = 0)
  {j : Fin (k + 1)} (hj : Qe x0 r ⊆ Qe (x j) (t j)) :
  ∀ᵐ ω ∂P, |Phi L f (Qg.erase Qg) ω - (Nb L x0 r).indicator (fun _ => (1 : ℝ)) ω| <=
      ∑ i, (Qf (-(∫ y, f i y * L ω y)) - {ω | H4.occ L ω (Qe (x i) (t i)) = 0}.indicator (fun _ => (1 : ℝ)) ω) +
        (Nb L x0 r ∩ {ω | ∀ i, H4.occ L ω (Qe (x i) (t i)) ≠ 0}).indicator (fun _ => (1 : ℝ)) ω := by
 filter_upwards [kg h ht hsub hf hf0, ae_all_iff.2 fun i => T11.JI h (hf i).2.2,
  ae_all_iff.2 fun i => T11.XC h (O := Qe (x i) (t i)) Q8]
  with ω h0 h1 h3
 have he0 : ∀ i, 0 <= Qf (-(∫ y, f i y * L ω y)) := fun i => (QF _).le
 have he1 : ∀ i, Qf (-(∫ y, f i y * L ω y)) <= 1 := fun i => QL.2 (WS.2 (h1 i))
 have hz : ∀ i, H4.occ L ω (Qe (x i) (t i)) = 0 -> Qf (-(∫ y, f i y * L ω y)) = 1 := fun i hi => by rw [h3 i hi (f i) (hf0 i), neg_zero, WW]
 have ha : ∀ i, 0 <= Qf (-(∫ y, f i y * L ω y)) - {ω | H4.occ L ω (Qe (x i) (t i)) = 0}.indicator (fun _ => (1 : ℝ)) ω := fun i => by
  by_cases hi : H4.occ L ω (Qe (x i) (t i)) = 0
  · rw [Wi (show ω ∈ {ω | H4.occ L ω (Qe (x i) (t i)) = 0} from hi), hz i hi, sub_self]
  · rw [QO (show ω ∉ {ω | H4.occ L ω (Qe (x i) (t i)) = 0} from hi), sub_zero]
    exact he0 i
 have hs := WC fun i (_ : i ∈ Qg) => ha i
 have hg : (0 : ℝ) <= (Nb L x0 r ∩ {ω | ∀ i, H4.occ L ω (Qe (x i) (t i)) ≠ 0}).indicator (fun _ => (1 : ℝ)) ω := Kx (fun _ _ => zero_le_one) ω
 rw [abs_le]
 refine ⟨?_, by linarith [h0.2]⟩
 by_cases hN : ω ∈ Nb L x0 r
 swap
 · rw [QO hN]
   linarith [h0.1]
 rw [Wi hN]
 by_cases hG : ∀ i, H4.occ L ω (Qe (x i) (t i)) ≠ 0
 · rw [Wi (show ω ∈ Nb L x0 r ∩ {ω | ∀ i, H4.occ L ω (Qe (x i) (t i)) ≠ 0} from ⟨hN, hG⟩)]
   linarith [h0.1]
 push Not at hG
 obtain ⟨i, hi⟩ := hG
 have hphi : Phi L f (Qg.erase Qg) ω = 1 - (∏ i, Qf (-(∫ y, f i y * L ω y))) - ∏ i, (1 - Qf (-(∫ y, f i y * L ω y))) := by
  unfold Phi
  convert V4 (fun i => Qf (-(∫ y, f i y * L ω y)))
 have hp : ∏ i, (1 - Qf (-(∫ y, f i y * L ω y))) = 0 := ZP (QD i) (by rw [hz i hi, sub_self])
 have hq : ∏ i, Qf (-(∫ y, f i y * L ω y)) <= Qf (-(∫ y, f j y * L ω y)) := by
  rw [<- Finset.mul_prod_erase _ _ (QD j)]
  exact Q4 (he0 j) (ZW (fun i _ => he0 i) fun i _ => he1 i)
 have hcj : H4.occ L ω (Qe (x j) (t j)) ≠ 0 := fun h0 => hN.1 (measure_mono_null hj h0)
 have hsj := K3 (fun i _ => ha i) (QD j)
 rw [QO (show ω ∉ {ω | H4.occ L ω (Qe (x j) (t j)) = 0} from hcj), sub_zero] at hsj
 rw [hphi, hp]
 linarith
lemma U3 (hd : d = 2 ∨ d = 3) {Ω : Type*} [MeasurableSpace Ω] {P : QE Ω}
  [Qi P] {L : Ω -> Qc d -> ℝ} (h : Ql P L) {x0 : Qc d} {r : ℝ}
  {k : ℕ} {x : Fin (k + 1) -> Qc d} {t : Fin (k + 1) -> ℝ} (ht : ∀ i, 0 < t i)
  (ht0 : ∀ i, t i < ‖x i‖)
  (hsub : ∀ i, Qe (x i) (t i) ⊆ Qe x0 r) {f : Fin (k + 1) -> Qc d -> ℝ}
  (hf : ∀ i, Yf (f i)) (hf0 : ∀ i y, y ∉ Qe (x i) (t i) -> f i y = 0)
  {j : Fin (k + 1)} (hj : Qe x0 r ⊆ Qe (x j) (t j))
  {w : Fin (k + 1) -> Qc d -> ℝ} (hw : ∀ i, Sol (f i) (w i)) :
  ∫ ω, |Phi L f (Qg.erase Qg) ω - (Nb L x0 r).indicator (fun _ => (1 : ℝ)) ω| ∂P <=
    ∑ i, (Qf (-w i 0) - Qf (-(cap (Qe (x i) (t i)) 0))) +
      P.real (Nb L x0 r ∩ {ω | ∀ i, H4.occ L ω (Qe (x i) (t i)) ≠ 0}) := by
 have hm : ∀ i, MeasurableSet {ω | H4.occ L ω (Qe (x i) (t i)) = 0} := fun i => H4.measurableSet_avoid h Q8
 have hG : MeasurableSet (Nb L x0 r ∩ {ω | ∀ i, H4.occ L ω (Qe (x i) (t i)) ≠ 0}) := by
  refine (JT h x0 r).inter ?_
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => (hm i).compl
 have hi1 : Qv ((Nb L x0 r ∩ {ω | ∀ i, H4.occ L ω (Qe (x i) (t i)) ≠ 0}).indicator (fun _ => (1 : ℝ))) P := (Q2 1).indicator hG
 have hi2 : ∀ i, Qv (fun ω => Qf (-(∫ y, f i y * L ω y))) P := fun i => T11.Yn h (hf i) (hw i)
 have hi3 : ∀ i, Qv ({ω | H4.occ L ω (Qe (x i) (t i)) = 0}.indicator (fun _ => (1 : ℝ))) P := fun i => (Q2 1).indicator (hm i)
 have hi4 : ∀ i, Qv (fun ω => Qf (-(∫ y, f i y * L ω y)) - {ω | H4.occ L ω (Qe (x i) (t i)) = 0}.indicator (fun _ => (1 : ℝ)) ω) P := fun i => (hi2 i).sub (hi3 i)
 refine (integral_mono_of_nonneg (Eventually.of_forall fun ω => WM _) ((integrable_finsetSum _ fun i _ => hi4 i).add hi1) (k8 h ht hsub hf hf0 hj)).trans ?_
 have e : ∀ i, ∫ ω, (Qf (-(∫ y, f i y * L ω y)) - {ω | H4.occ L ω (Qe (x i) (t i)) = 0}.indicator (fun _ => (1 : ℝ)) ω) ∂P = Qf (-w i 0) - Qf (-(cap (Qe (x i) (t i)) 0)) := fun i => by
  rw [WI (hi2 i) (hi3 i), H4.laplace_exp h (hf i) (hw i), integral_indicator_const _ (hm i), smul_eq_mul, mul_one, T11.Jx hd h (ht0 i)]
 rw [integral_add' (integrable_finsetSum _ fun i _ => hi4 i) hi1, integral_indicator_const _ hG, smul_eq_mul, mul_one, integral_finsetSum _ fun i _ => hi4 i]
 exact WU (Ko fun i _ => (e i).le) le_rfl
lemma kb [Qi P] (h : Ql P L) {I : Type} [Fintype I] [DecidableEq I]
  {f : I -> Qc d -> ℝ} {u : Finset I -> Qc d -> ℝ} (hf : ∀ i, Yf (f i)) (hu : YK f u)
  (i : I) (y : Qc d) :
  u Qg y - u {i} y <= NQ u (Qg.erase Qg) y := by
 have hs : ({i}ᶜ : Finset I).powerset ⊆ Qg.erase Qg := fun A hA => by
  refine Q9.2 ⟨fun h0 => ?_, QD _⟩
  have h1 := QZ.1 hA (h0 ▸ QD i)
  simp at h1
 have h2 := Jn h hf hu hs y
 have h3 : NQ u ({i}ᶜ : Finset I).powerset y = u Qg y - u {i} y := by
  unfold NQ nu
  rw [JS, compl_compl]
 rw [<- h3]
 exact h2
lemma V8 {I : Type} [DecidableEq I] {f : I -> Qc d -> ℝ} {u : Finset I -> Qc d -> ℝ} (hu : YK f u) (i : I) : Sol (f i) (u {i}) := by
 have := hu {i}
 simpa only [Kh] using this
lemma zT (hd : d = 2 ∨ d = 3) {Ω : Type*} [MeasurableSpace Ω] {P : QE Ω}
  [Qi P] {L : Ω -> Qc d -> ℝ} (h : Ql P L) {I : Type} [Fintype I]
  [DecidableEq I] {f : I -> Qc d -> ℝ} {u : Finset I -> Qc d -> ℝ} (hf : ∀ i, Yf (f i))
  (hu : YK f u) {i j : I} {δ0 η κ1 : ℝ} (h0 : 0 < δ0) (h1 : δ0 <= 1)
  (hi : ∀ y, y ∉ Qe 0 δ0 -> f i y = 0)
  (hs : (24 * 2 ^ Qa d) * δ0 ^ (Qa d - 2) <= κ1 / 2)
  {y : Qc d} (hy : 3 <= ‖y‖)
  (hκ : 2 * (4 - (d : ℝ)) / ‖y‖ ^ 2 + κ1 * ‖y‖ ^ (-Qa d) <= cap (Qe 0 1) y)
  (hc : cap (Qe 0 1) y - u {j} y <= η) :
  κ1 / 2 * ‖y‖ ^ (-Qa d) - η <= NQ u (Qg.erase Qg) y := by
 have h2 := kb h hf hu i y
 have h3 : u {j} y <= u Qg y := H4.YJ (hu {j}) (hu Qg)
  (fun x => QW (Ka _) fun a _ _ => (hf a).2.2 x) y
 have h4 := H5.YH (H5.YT hd) (hf i) hi (V8 hu i) (y := y) (by rw [sub_zero]; linarith)
 have h5 := H5.Je hd 0 y h0 (by rw [sub_zero]; linarith)
 rw [sub_zero] at h5
 have hp : 0 <= ‖y‖ ^ (-Qa d) := Qt (QT y) _
 have h6 := Qd hs hp
 linarith
lemma jj (hd : d = 2 ∨ d = 3) {C κ κ1 : ℝ} (hκ : 1 <= κ) (hκ1 : 0 < κ1)
  {J η : ℕ -> ℝ} {f v D : ℕ -> Qc d -> ℝ} (ho : ∀ n, One C κ (J n) 0 (f n) (v n) (D n))
  (hl : ∀ n y, 3 <= ‖y‖ -> κ1 / 2 * ‖y‖ ^ (-Qa d) - η n <= D n y)
  (hη : Qq η atTop (𝓝 0)) {H : ℝ} (hJ : Qq J atTop (𝓝 H)) : 0 < H := by
 have hsg : 0 < sg := by unfold sg; norm_num
 have h1 : Qq (fun M : ℝ => C * κ ^ (ss d + sg) * M ^ (-sg)) atTop (𝓝 0) := by
  have := (WG hsg).const_mul (C * κ ^ (ss d + sg))
  rwa [mul_zero] at this
 obtain ⟨M, hM1, hM2⟩ := ((h1.eventually_lt_const (show (0 : ℝ) < κ1 / 4 by linarith)).and (Q7 (3 * κ))).exists
 obtain ⟨y, hy⟩ := T11.XS hd 0 (show 0 <= M by linarith)
 rw [sub_zero] at hy
 have hM0 : 0 < M := by linarith
 have hB : 0 < M ^ (-Qa d) := Qh hM0 _
 have hs : 0 < κ ^ ss d := Qh (by linarith) _
 have key : ∀ n, κ1 / 4 * M ^ (-Qa d) - η n <= J n * κ ^ ss d * M ^ (-Qa d) := fun n => by
  have h2 := hl n y (by rw [hy]; linarith)
  have h3 := (abs_le.1 ((ho n).ex y (by rw [sub_zero, hy]; linarith))).2
  rw [sub_zero, hy, sub_eq_add_neg (-Qa d) sg, Qm hM0] at h3
  rw [hy] at h2
  have h4 := Qd hM1.le hB.le
  have h5 : C * κ ^ (ss d + sg) * (M ^ (-Qa d) * M ^ (-sg)) = C * κ ^ (ss d + sg) * M ^ (-sg) * M ^ (-Qa d) := by ring
  linarith
 have h6 := le_of_tendsto_of_tendsto' (hη.const_sub (κ1 / 4 * M ^ (-Qa d))) ((hJ.mul_const (κ ^ ss d)).mul_const (M ^ (-Qa d))) key
 rw [sub_zero] at h6
 by_contra hH
 have h7 : H * κ ^ ss d * M ^ (-Qa d) <= 0 := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hH) hs.le) hB.le
 have h8 : 0 < κ1 / 4 * M ^ (-Qa d) := by positivity
 linarith
lemma UB (hd : d = 2 ∨ d = 3) {κ1 : ℝ} (hκ1 : 0 < κ1) :
  ∃ δ0 : ℝ, 0 < δ0 /\ δ0 <= 1 /\
    (24 * 2 ^ Qa d) * δ0 ^ (Qa d - 2) <= κ1 / 2 := by
 have h1 := (T11.XW hd).const_mul (24 * 2 ^ Qa d)
 rw [mul_zero] at h1
 have h2 : ∀ᶠ e : ℝ in 𝓝[>] 0, e ∈ KK (0 : ℝ) 1 := Ioc_mem_nhdsGT one_pos
 obtain ⟨e, he1, he2⟩ := ((h1.eventually_lt_const (show (0 : ℝ) < κ1 / 2 by linarith)).and h2).exists
 exact ⟨e, he2.1, he2.2, he1.le⟩
def bf (z : ℕ -> Qc d) (δ : ℕ -> ℝ) (K : ℝ) (k : ℕ) (i : Fin (k + 1)) (y : Qc d) : ℝ := K * T11.bt (z i) (δ i) y
lemma VQ {z : ℕ -> Qc d} {δ : ℕ -> ℝ} (hz : ∀ n, 0 < δ n) {K : ℝ} (hK : 0 <= K) (k : ℕ) (i : Fin (k + 1)) : Yf (bf z δ K k i) := T11.Yx (T11.YB (z i) (hz i)) hK
lemma XA {z : ℕ -> Qc d} {δ : ℕ -> ℝ} (hz : ∀ n, 0 < δ n) (K : ℝ)
  {k : ℕ} (i : Fin (k + 1)) (y : Qc d) (hy : y ∉ Qe (z i) (δ i)) :
  bf z δ K k i y = 0 := by
 unfold bf
 rw [T11.Y4 (hz i) y hy, mul_zero]
lemma kK : Qq (fun n : ℕ => 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) atTop (𝓝 0) := by
 refine squeeze_zero (fun n => by positivity) (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
 have h0 : (0 : ℝ) <= n := Wd n
 exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
lemma zX (hd : d = 2 ∨ d = 3) {Ω : Type*} [MeasurableSpace Ω] {P : QE Ω}
  [Qi P] {L : Ω -> Qc d -> ℝ} (h : Ql P L) {z : ℕ -> Qc d}
  {δ : ℕ -> ℝ} (hz : ∀ n, 0 < δ n /\ δ n <= 1 /\ Qe (z n) (δ n) ⊆ Qe 0 1)
  {ρ c : ℝ} (hcov : ∀ (k : ℕ) (z : Fin (k + 1) -> Qc d) (δ : Fin (k + 1) -> ℝ),
      (∀ i, 0 < δ i /\ Qe (z i) (δ i) ⊆ Qe 0 1) -> ∃ K0 : ℝ, 0 <= K0 /\
        ∀ K, K0 <= K -> ∀ u, YK (fun i y => K * T11.bt (z i) (δ i) y) u ->
          ∀ y, ‖y‖ = ρ -> c <= nu (fun T => u T y) Qg) (n : ℕ) :
  ∃ K : ℝ, 0 <= K /\ (∀ u, YK (bf z δ K (n + 1)) u ->
      ∀ y, ‖y‖ = ρ -> c <= nu (fun T => u T y) Qg) /\
    ∀ (i : Fin (n + 1 + 1)) w, Sol (bf z δ K (n + 1) i) w -> ∀ y, 3 <= ‖y‖ ->
      cap (Qe (z i) (δ i)) y - w y <= 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
 obtain ⟨K0, hK0, hK⟩ := hcov (n + 1) (fun i => z i) (fun i => δ i) (fun i => ⟨(hz i).1, (hz i).2.2⟩)
 have h1 : ∀ i : Fin (n + 1 + 1), ∃ K1 : ℝ, 0 <= K1 /\ ∀ K, K1 <= K -> ∀ w,
      Sol (fun y => K * T11.bt (z i) (δ i) y) w -> ∀ y, 3 / 2 <= ‖y - z i‖ -> cap (Qe (z i) (δ i)) y - w y <= 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := fun i =>
  jK hd h (z i) (hz i).1 (by linarith [(hz i).2.1]) (by positivity)
 choose K1 hK1 hK2 using h1
 have hS : 0 <= ∑ i, K1 i := WC fun i _ => hK1 i
 have hle : ∀ i, K1 i <= K0 + ∑ i, K1 i := fun i => by
  have := K3 (fun i _ => hK1 i) (QD i)
  linarith
 refine ⟨K0 + ∑ i, K1 i, WP hK0 hS, hK _ (Wu hS), fun i w hw y hy => hK2 i _ (hle i) w hw y ?_⟩
 have h2 : ‖z i‖ < 1 := WA.1 ((hz i).2.2 (Wg (hz i).1))
 have h3 := norm_sub_norm_le y (z i)
 linarith
lemma qj {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] : Xw ((Qg : Finset (Finset I)).erase Qg) := by
 refine ⟨Q9.2 ⟨KZ.ne_empty.symm, QD _⟩, fun A hA B hB => Q9.2 ⟨fun h0 => ?_, QD _⟩⟩
 exact (Q9.1 hA).1 (Zx.1 (h0 ▸ hB))
lemma kN (hd : d = 2 ∨ d = 3) {Ω : Type*} [MeasurableSpace Ω] {P : QE Ω}
  [Qi P] {L : Ω -> Qc d -> ℝ} (h : Ql P L) {z : ℕ -> Qc d}
  {δ : ℕ -> ℝ} (hz : ∀ n, 0 < δ n /\ δ n <= 1 /\ Qe (z n) (δ n) ⊆ Qe 0 1)
  (hz0 : z 0 = 0) (hz1 : z 1 = 0) (hδ1 : δ 1 = 1) {C κ c ρ κ1 : ℝ} (hκ : 1 <= κ)
  (hone : ∀ f v D : Qc d -> ℝ, Yf f -> (∀ y, y ∉ Qe 0 1 -> f y = 0) -> Sol f v -> ContDiff ℝ 2 D -> Qq D (Qn (Qc d)) (𝓝 0) -> (∀ y, 0 <= D y /\ D y <= v y) -> (∀ y, 1 <= ‖y‖ -> 2 * v y * D y - D y ^ 2 <= Qp D y /\ Qp D y <= 2 * v y * D y) -> (∀ y, ‖y‖ = ρ -> c <= v y - D y) -> ∃ H, One C κ H 0 f v D)
  (hcap : ∀ y : Qc d, 1 < ‖y‖ -> 2 * (4 - (d : ℝ)) / ‖y‖ ^ 2 + κ1 * ‖y‖ ^ (-Qa d) <= cap (Qe 0 1) y)
  (hs : (24 * 2 ^ Qa d) * δ 0 ^ (Qa d - 2) <= κ1 / 2)
  {n : ℕ} {K : ℝ} (hK : 0 <= K) (h1 : ∀ u, YK (bf z δ K (n + 1)) u -> ∀ y, ‖y‖ = ρ -> c <= nu (fun T => u T y) Qg)
  (h2 : ∀ (i : Fin (n + 1 + 1)) w, Sol (bf z δ K (n + 1) i) w -> ∀ y, 3 <= ‖y‖ ->
      cap (Qe (z i) (δ i)) y - w y <= 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) :
  ∃ (J : ℝ) (f v D : Qc d -> ℝ),
    Fam C κ J 0 (bf z δ K (n + 1)) (Qg.erase Qg) /\ One C κ J 0 f v D /\
    ∀ y, 3 <= ‖y‖ -> κ1 / 2 * ‖y‖ ^ (-Qa d)
      - 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) <= D y := by
 have hf := VQ (z := z) (fun n => (hz n).1) hK (n + 1)
 have hf1 : ∀ i y, y ∉ Qe 0 1 -> bf z δ K (n + 1) i y = 0 := fun i y hy => XA (fun n => (hz n).1) K i y fun hy1 => hy ((hz i).2.2 hy1)
 obtain ⟨u, hu⟩ := Uo h hf
 have hQ := qj (I := Fin (n + 1 + 1))
 have htot : ∀ y, NQ u (Qg.erase Qg) y + nu (fun T => u T y) Qg = u Qg y := fun y => by
  rw [<- Ju hu y]
  exact Finset.sum_erase_add _ _ (QD _)
 obtain ⟨J, hJ⟩ := hone (fun y => ∑ i, bf z δ K (n + 1) i y) (u Qg)
  (NQ u (Qg.erase Qg)) (JV hf Qg)
  (fun y hy => KD fun i _ => hf1 i y hy) (hu Qg)
  (YQ hu _).1 (YQ hu _).2
  (fun y => ⟨kc h hf hu _ y, by linarith [htot y, Jv h hf hu y Qg]⟩)
  (fun y hy => zS h hf hu hQ fun i => hf1 i y (by
      rw [WA, not_lt]
      exact hy))
  (fun y hy => by linarith [htot y, h1 u hu y hy])
 refine ⟨J, _, _, _, ⟨hf, fun i y hy => hf1 i y fun hy1 => hy (QV hκ hy1), hQ, u, hu, hJ⟩, hJ, fun y hy => ?_⟩
 have h3 := h2 1 (u {1}) (V8 hu 1) y hy
 have e1 : ((1 : Fin (n + 1 + 1)) : ℕ) = 1 := Fin.val_one n
 have e0 : ((0 : Fin (n + 1 + 1)) : ℕ) = 0 := by simp
 rw [e1, hz1, hδ1] at h3
 refine zT hd h hf hu (i := 0) (j := 1) (hz 0).1 (hz 0).2.1 (fun y hy1 => ?_) hs hy (hcap y (by linarith)) h3
 refine XA (fun n => (hz n).1) K 0 y ?_
 rw [e0, hz0]
 exact hy1
lemma kO (hd : d = 2 ∨ d = 3) {Ω : Type*} [MeasurableSpace Ω] {P : QE Ω}
  [Qi P] {L : Ω -> Qc d -> ℝ} (h : Ql P L) :
  ∃ (z : ℕ -> Qc d) (δ K J : ℕ -> ℝ) (C κ H : ℝ) (φ : ℕ -> ℕ),
    (∀ n, 0 < δ n /\ δ n <= 1 /\ Qe (z n) (δ n) ⊆ Qe 0 1) /\
    (∀ O : Set (Qc d), IsOpen O -> (O ∩ Qe 0 1).Nonempty -> ∃ n, Qe (z n) (δ n) ⊆ O) /\ z 1 = 0 /\ δ 1 = 1 /\ 0 < C /\ 1 <= κ /\ 0 < H /\
    StrictMono φ /\ Qq (fun n => J (φ n)) atTop (𝓝 H) /\ (∀ n, 0 <= K n) /\
    (∀ n, Fam C κ (J n) 0 (bf z δ (K n) (n + 1)) (Qg.erase Qg)) /\
    ∀ n (i : Fin (n + 1 + 1)) w, Sol (bf z δ (K n) (n + 1) i) w -> ∀ y, 3 <= ‖y‖ ->
      cap (Qe (z i) (δ i)) y - w y <= 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
 obtain ⟨κ1, hκ1, hcap⟩ := H5.JH hd
 obtain ⟨δ0, h0, h1, hs⟩ := UB hd hκ1
 obtain ⟨z, δ, hz0, hδ0, hz1, hδ1, hz, hO⟩ := zq d h0 h1
 obtain ⟨ρ, c, hρ, hc, hcov⟩ := js hd h
 obtain ⟨C, κ, hC, hκ, hone⟩ := X7 hd hc hρ
 choose K hK hK1 hK2 using zX hd h hz hcov
 have hcap' : ∀ y : Qc d, 1 < ‖y‖ -> 2 * (4 - (d : ℝ)) / ‖y‖ ^ 2 + κ1 * ‖y‖ ^ (-Qa d) <= cap (Qe 0 1) y := fun y hy => by
  have := hcap 0 1 y (H4.Ym h) one_pos (by rwa [sub_zero])
  rwa [sub_zero, WK, mul_one] at this
 rw [<- hδ0] at hs
 choose J f v D hF hJ hlow using fun n => kN hd h hz hz0 hz1 hδ1 hκ hone hcap' hs (hK n) (hK1 n) (hK2 n)
 obtain ⟨H, -, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq (x := J) fun n => (⟨(hJ n).Hn, (hJ n).HC⟩ : J n ∈ Set.Icc 0 C)
 exact ⟨z, δ, K, J, C, κ, H, φ, hz, hO, hz1, hδ1, hC, hκ, jj hd hκ hκ1 (fun n => hJ (φ n)) (fun n => hlow (φ n)) (kK.comp hφ.tendsto_atTop) hlim, hφ, hlim, hK, hF, hK2⟩
lemma kQ [Qi P] (h : Ql P L) {z : ℕ -> Qc d} {δ : ℕ -> ℝ}
  (hz : ∀ n, 0 < δ n /\ δ n <= 1 /\ Qe (z n) (δ n) ⊆ Qe 0 1)
  (hO : ∀ O : Set (Qc d), IsOpen O -> (O ∩ Qe 0 1).Nonempty -> ∃ n, Qe (z n) (δ n) ⊆ O) {s : ℝ} (hs : 0 < s) (x : Qc d) :
  Qq (fun n : ℕ => P.real (Nb L x s ∩ {ω | ∀ i : Fin (n + 1 + 1), H4.occ L ω (Qe (x + s • z i) (s * δ i)) ≠ 0})) atTop (𝓝 0) := by
 have hm : ∀ n : ℕ, MeasurableSet (Nb L x s ∩ {ω | ∀ i : Fin (n + 1 + 1), H4.occ L ω (Qe (x + s • z i) (s * δ i)) ≠ 0}) :=
  fun n => by
      refine (JT h x s).inter ?_
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun i => (H4.measurableSet_avoid h Q8).compl
 have ha : Antitone fun n : ℕ => Nb L x s ∩ {ω | ∀ i : Fin (n + 1 + 1), H4.occ L ω (Qe (x + s • z i) (s * δ i)) ≠ 0} := fun n m hnm ω hω => ⟨hω.1, fun i => hω.2 ⟨i, by have := i.2; omega⟩⟩
 have h1 := tendsto_measure_iInter_atTop (μ := P) (fun n => (hm n).nullMeasurableSet) ha ⟨0, measure_ne_top P _⟩
 have h2 : ⋂ n : ℕ, (Nb L x s ∩ {ω | ∀ i : Fin (n + 1 + 1), H4.occ L ω (Qe (x + s • z i) (s * δ i)) ≠ 0}) = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun ω hω => ?_
  rw [Set.mem_iInter] at hω
  obtain ⟨m, hm0⟩ := (UZ hz hO hs x ω).1 (hω 0).1.2
  exact (hω m).2 ⟨m, by omega⟩ hm0
 rw [h2, measure_empty] at h1
 have h3 := (KN ENNReal.zero_ne_top).comp h1
 rw [ENNReal.toReal_zero] at h3
 exact h3
lemma z6 (hd : d = 2 ∨ d = 3) {Ω : Type*} [MeasurableSpace Ω] {P : QE Ω}
  [Qi P] {L : Ω -> Qc d -> ℝ} (h : Ql P L) {z : ℕ -> Qc d}
  {δ : ℕ -> ℝ} (hz : ∀ n, 0 < δ n /\ δ n <= 1 /\ Qe (z n) (δ n) ⊆ Qe 0 1)
  (hz1 : z 1 = 0) (hδ1 : δ 1 = 1) {n : ℕ} {K : ℝ} (hK : 0 <= K) {s : ℝ} (hs : 0 < s)
  {x : Qc d} (hx : 3 * s <= ‖x‖) (hT : ∀ i, Yf (scm x s (bf z δ K (n + 1)) i))
  (h2 : ∀ (i : Fin (n + 1 + 1)) w, Sol (bf z δ K (n + 1) i) w -> ∀ y, 3 <= ‖y‖ ->
      cap (Qe (z i) (δ i)) y - w y <= 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) :
  ∫ ω, |Phi L (scm x s (bf z δ K (n + 1))) (Qg.erase Qg) ω - YP L s x ω| ∂P
    <= s⁻¹ ^ 2 * (1 / ((n : ℝ) + 1)) + P.real (Nb L x s ∩
      {ω | ∀ i : Fin (n + 1 + 1), H4.occ L ω (Qe (x + s • z i) (s * δ i)) ≠ 0}) := by
 have hf := VQ (z := z) (fun n => (hz n).1) hK (n + 1)
 choose w hw using fun i => H4.Ym h _ (hf i)
 have hz' : ∀ i, ‖z i‖ < 1 := fun i => WA.1 ((hz i).2.2 (Wg (hz i).1))
 have ht0 : ∀ i : Fin (n + 1 + 1), s * δ i < ‖x + s • z i‖ := fun i => by
  have h3 := norm_sub_le (x + s • z i) (s • z i)
  rw [add_sub_cancel_right, WD, Qx hs.le] at h3
  have h4 := mul_lt_mul_of_pos_left (hz' i) hs
  have h5 := Qb (hz i).2.1 hs.le
  linarith
 have hw' : ∀ i, Sol (scm x s (bf z δ K (n + 1)) i) (fun y => s⁻¹ ^ 2 * w i (s⁻¹ • (y - x))) := fun i => H6.Yy (hw i) (QI ℝ (Qc d)) (Kj.2 hs) x
 have e1 : ((1 : Fin (n + 1 + 1)) : ℕ) = 1 := Fin.val_one n
 have key := U3 hd h (x0 := x) (r := s) (x := fun i : Fin (n + 1 + 1) => x + s • z i)
  (t := fun i : Fin (n + 1 + 1) => s * δ i) (fun i => Wl hs (hz i).1) ht0
  (fun i => UN x hs (hz i).2.2) hT
  (fun i y hy => by
      unfold scm
      rw [XA (fun n => (hz n).1) K i _ fun h0 => hy ((Jt x (z i) y hs).2 h0), mul_zero])
  (j := 1) (by rw [e1, hz1, hδ1, smul_zero, add_zero, mul_one]) hw'
 refine key.trans (WU ?_ le_rfl)
 have hy0 : 3 <= ‖s⁻¹ • ((0 : Qc d) - x)‖ := by
  rw [zero_sub, WD, norm_neg, norm_inv, Qx hs.le, inv_mul_eq_div, Wm hs]
  exact hx
 have hs2 : 0 <= s⁻¹ ^ 2 := by positivity
 have hterm : ∀ i : Fin (n + 1 + 1), Qf (-(s⁻¹ ^ 2 * w i (s⁻¹ • ((0 : Qc d) - x)))) -
      Qf (-(cap (Qe (x + s • z i) (s * δ i)) 0)) <= s⁻¹ ^ 2 * (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) := fun i => by
  have e : cap (Qe (x + s • z i) (s * δ i)) 0 = s⁻¹ ^ 2 * cap (Qe (z i) (δ i)) (s⁻¹ • ((0 : Qc d) - x)) :=
      H6.Jd (QI ℝ (Qc d)) (Kj.2 hs) x (fun y => Jt x (z i) y hs) 0
  have h3 := norm_sub_norm_le (s⁻¹ • ((0 : Qc d) - x)) (z i)
  have h4 := H5.YH (H5.YT hd) (hf i) (XA (fun n => (hz n).1) K i) (hw i) (y := s⁻¹ • ((0 : Qc d) - x)) (by linarith [hz' i, (hz i).2.1])
  rw [e]
  refine (Xn (Qk hs2 ((hw i).2.1 _)) (Qb h4 hs2)).trans ?_
  rw [<- mul_sub]
  exact Qb (h2 i (w i) (hw i) _ hy0) hs2
 refine (Ko fun i _ => hterm i).trans (le_of_eq ?_)
 rw [Zh, KM, Fintype.card_fin, nsmul_eq_mul]
 have h5 : (n : ℝ) + 1 ≠ 0 := by positivity
 have h6 : (n : ℝ) + 2 ≠ 0 := by positivity
 push_cast
 field_simp
 ring
lemma zu {Ω : Type*} (L : Ω -> Qc d -> ℝ) (t : ℝ) (x : Qc d) : YP L t x = (Nb L x t).indicator (fun _ => (1 : ℝ)) := by
 funext ω
 unfold YP
 by_cases hω : YY L t x ω
 · have h1 : (ω, x) ∈ {q : Ω × Qc d | YY L t q.2 q.1} := hω
   have h2 : ω ∈ Nb L x t := hω
   rw [Wi h1, Wi h2]
 · have h1 : (ω, x) ∉ {q : Ω × Qc d | YY L t q.2 q.1} := hω
   have h2 : ω ∉ Nb L x t := hω
   rw [QO h1, QO h2]
universe u
theorem U2 (hd : d = 2 ∨ d = 3) :
  ∃ C H κ : ℝ, 0 < C /\ 0 < H /\ 1 <= κ /\ ∀ (Ω : Type u) [MeasurableSpace Ω] (P : QE Ω)
    [Qi P] (L : Ω -> Qc d -> ℝ), Ql P L ->
    ∀ t r : ℝ, 0 < t -> t <= r -> ∀ x : Qc d, 3 * r <= ‖x‖ ->
      Rep P L C r (H * (t / r) ^ ss d) x (YP L (t / κ) x) := by
 by_cases hex : ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : QE Ω) (_ : Qi P) (L : Ω -> Qc d -> ℝ), Ql P L
 swap
 · exact ⟨1, 1, 1, one_pos, one_pos, le_rfl, fun Ω i1 P i2 L h => (hex ⟨Ω, i1, P, i2, L, h⟩).elim⟩
 obtain ⟨Ω0, _, P0, _, L0, h0⟩ := hex
 obtain ⟨z, δ, K, J, C, κ, H, φ, hz, hO, hz1, hδ1, hC, hκ, hH, hφ, hJ, hK, hF, hU⟩ := kO hd h0
 refine ⟨C, H, κ, hC, hH, hκ, fun Ω _ P _ L h t r ht htr x hx => ?_⟩
 have hκ0 : 0 < κ := by linarith
 have hs : 0 < t / κ := div_pos ht hκ0
 have hst : t / κ <= t := div_le_self ht.le hκ
 have hx' : 3 * (t / κ) <= ‖x‖ := by linarith
 have e : κ * (t / κ) = t := by field_simp
 have hF' : ∀ n, Fam C r (J n * (t / r) ^ ss d) x (scm x (t / κ) (bf z δ (K n) (n + 1))) (Qg.erase Qg) := fun n => by
  have h1 := Fam.scale hκ0 hs x (hF n)
  rw [e] at h1
  exact Fam.shrink hd hC.le ht htr h1
 refine ⟨?_, fun ω => ?_, fun n => φ n + 1 + 1,
  fun n => scm x (t / κ) (bf z δ (K (φ n)) (φ n + 1)), fun n => Qg.erase Qg,
  fun n => J (φ n) * (t / r) ^ ss d, fun n => hF' (φ n), hJ.mul_const _, ?_⟩
 · rw [zu]
   exact (Q2 (1 : ℝ)).indicator (JT h x (t / κ))
 · rw [zu]
   exact ⟨Kx (fun _ _ => zero_le_one) ω, Set.indicator_le_self' (fun _ _ => zero_le_one) ω⟩
 · have hlim := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ((t / κ)⁻¹ ^ 2)
   have hlim2 := hlim.add (kQ h hz hO hs x)
   rw [mul_zero, add_zero] at hlim2
   exact squeeze_zero (fun n => integral_nonneg fun ω => WM _)
    (fun n => z6 hd h hz hz1 hδ1 (hK (φ n)) hs hx' (hF' (φ n)).1 (hU (φ n)))
    (hlim2.comp hφ.tendsto_atTop)
end N
namespace N.Lim
open Cap T T12
section part
lemma sp (hd : d = 2 ∨ d = 3) : 0 < ss d := by
 have := (H3.Z9 hd).2.1
 unfold ss
 linarith
lemma Ua {Ω : Type*} (L : Ω -> Qc d -> ℝ) (t : ℝ) (x : Qc d) (ω : Ω) : 0 <= YP L t x ω /\ YP L t x ω <= 1 := by
 unfold YP
 by_cases h : (ω,x) ∈ {q : Ω × Qc d | YY L t q.2 q.1}
 · rw [Wi h]
   norm_num
 · rw [QO h]
   norm_num
omit [MeasurableSpace Ω] in
lemma qu {t t' : ℝ} {x : Qc d} {ω : Ω} (h : t <= t') (p : YY L t x ω) : YY L t' x ω :=
 ⟨fun h0 => p.1 (measure_mono_null (QV h) h0), fun h0 => p.2 ((QV h).trans h0)⟩
lemma qt (h : Ql P L) {t : ℝ} (ht : 0 < t) (ω : Ω) : MeasurableSet {x : Qc d | YY L t x ω} := by
 set S : Set (Ω × Qc d) := {q | YY L t q.2 q.1} with hS
 have h1 : Measurable (S.indicator (fun _ => (1:ℝ))) := Y9 h ht
 have h2 : MeasurableSet S := (measurable_indicator_const_iff (1:ℝ)).mp h1
 exact We h2
def YR (L : Ω -> Qc d -> ℝ) (R t : ℝ) (ω : Ω) : ℝ := ∫ x in Qo 0 R, YP L t x ω
def Ys (L : Ω -> Qc d -> ℝ) (κ R r : ℝ) (ω : Ω) : ℝ := r^(-ss d) * YR L R (r/κ) ω
lemma qH (h : Ql P L) {t : ℝ} (ht : 0 < t) (R : ℝ) (ω : Ω) : YR L R t ω = (volume ({x : Qc d | YY L t x ω} ∩ Qo 0 R)).toReal := by
 have hS := qt h ht ω
 change ∫ x in Qo 0 R, {x : Qc d | YY L t x ω}.indicator (fun _ => (1:ℝ)) x = _
 rw [integral_indicator_const _ hS,smul_eq_mul,mul_one,measureReal_def,Measure.restrict_apply hS]
lemma Vl (h : Ql P L) {t : ℝ} (ht : 0 < t) (R : ℝ) (ω : Ω) : IntegrableOn (fun x => YP L t x ω) (Qo 0 R) := by
 have : IsFiniteMeasure (volume.restrict (Qo (0 : Qc d) R)) := ⟨by rw [WH]; exact measure_closedBall_lt_top⟩
 exact Integrable.of_bound ((Y9 h ht).comp (We (x := ω))).aestronglyMeasurable
  (C := 1) (Eventually.of_forall fun x => (Qx (Ua L t x ω).1).trans_le (Ua L t x ω).2)
lemma VO (h : Ql P L) {t : ℝ} (ht : 0 < t) (R : ℝ) : Measurable (YR L R t) :=
 ((Y9 h ht).stronglyMeasurable.integral_prod_right'
   (ν := volume.restrict (Qo (0 : Qc d) R))).measurable
lemma jc {H q D T B : ℝ} (hH : 0 < H) (hq : 1/2 <= q) (h : |H*q*D - T| <= B) : D^2 <= (2/H)^2 * (2*T^2 + 2*B^2) := by
 have h1 : (H*q*D - T)^2 <= B^2 := sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2
 have h2 : (H*q*D)^2 <= 2*T^2 + 2*B^2 := by nlinarith [QK (H*q*D - 2*T)]
 have h3 : 1 <= 4*q^2 := by nlinarith
 have h4 : 1 * (H*D)^2 <= 4*q^2 * (H*D)^2 := Qd h3 (QK _)
 rw [div_pow,div_mul_eq_mul_div,Wm (by positivity : 0 < H^2)]
 have e1 : D^2*H^2 = 1*(H*D)^2 := by ring
 have e2 : 4*q^2 * (H*D)^2 = 2^2 * (H*q*D)^2 := by ring
 rw [e1]
 refine h4.trans (e2.le.trans ?_)
 exact Qb h2 (by norm_num)
lemma zd (hd : d = 2 ∨ d = 3) {r t : ℝ} (hr : 0 < r) (h1 : r/2 <= t) (h2 : t <= r) : 1/2 <= (t/r)^ss d /\ (t/r)^ss d <= 1 := by
 have ht : 0 < t := by linarith
 have h3 : 1/2 <= t/r := by rw [Wm hr]; linarith
 refine ⟨?_,Ks (by positivity) ((div_le_one hr).mpr h2) (sp hd).le⟩
 calc (1/2:ℝ) = (1/2:ℝ)^(1:ℝ) := (W6 _).symm
  _ <= (1/2:ℝ)^ss d := QB (by norm_num) (by norm_num) (Jb hd)
  _ <= _ := QP (by norm_num) h3 (sp hd).le
lemma jF {s r t : ℝ} (hr : 0 < r) (ht : 0 < t) : (t/r)^s * t^(-s) = r^(-s) := by
 rw [WX ht.le hr.le,QJ ht.le,QJ hr.le]
 have := (Qh ht s).ne'
 field_simp
lemma jo (h : Ql P L) {κ H r t : ℝ} (hκ : 0 < κ) (hr : 0 < r) (ht : 0 < t)
  (R : ℝ) (ω : Ω) :
  (∫ x in Qo 0 R, Zd (YP L (r/κ)) (YP L (t/κ)) H (H*(t/r)^ss d) r ω x) = H * (t/r)^ss d * (Ys L κ R r ω - Ys L κ R t ω) := by
 unfold Zd
 rw [QC,WI ((Vl h (div_pos hr hκ) R ω).const_mul _) ((Vl h (div_pos ht hκ) R ω).const_mul _),QC,QC]
 change r^(-ss d) * (H*(t/r)^ss d * YR L R (r/κ) ω - H * YR L R (t/κ) ω) = _
 unfold Ys
 linear_combination (H * YR L R (t/κ) ω) * jF (s := ss d) hr ht
end part
section l2
lemma L2P (hd : d = 2 ∨ d = 3) [Qi P] (h : Ql P L)
  {C H κ R : ℝ} (hC : 0 < C) (hH : 0 < H) (hκ : 1 <= κ) (hR : 0 < R)
  (hrep : ∀ t r : ℝ, 0 < t -> t <= r -> ∀ x : Qc d, 3 * r <= ‖x‖ -> Rep P L C r (H * (t / r) ^ ss d) x (YP L (t / κ) x)) :
  ∃ K η r0 : ℝ, 0 < K /\ 0 < η /\ 0 < r0 /\ r0 <= 1 /\ ∀ r t : ℝ, 0 < r -> r <= r0 ->
    r / 2 <= t -> t <= r ->
    Qv (fun ω => (Ys L κ R r ω - Ys L κ R t ω) ^ 2) P /\
    ∫ ω, (Ys L κ R r ω - Ys L κ R t ω) ^ 2 ∂P <= K * r ^ η := by
 have hκ0 : 0 < κ := by linarith
 obtain ⟨K,J,η,r0,hK,-,hJ,hη,hr0,hr1,sq⟩ := kp hd h hR (C := C + H) (by positivity) (half_pos hH) 3
 set c := (K^d * (volume : QE (Qc d)).real (Qe 0 1)) * (C + H) with hc
 have hd2 : (2:ℝ) <= d := by rcases hd with h|h <;> norm_num [h]
 have he : 1 <= (d:ℝ) - ss d := by linarith [Jb hd]
 refine ⟨(2/H)^2*(2*J+2*c^2),min η 1,r0,by positivity,lt_min hη one_pos,hr0,hr1,?_⟩
 intro r t hr hr' ht htr
 have ht0 : 0 < t := by linarith
 have hrκ := div_pos hr hκ0
 have htκ := div_pos ht0 hκ0
 obtain ⟨q1,q2⟩ := zd hd hr ht htr
 set q := (t/r)^ss d with hq
 have g1 : H/2 <= H*q := by nlinarith
 have g2 : H*q <= C + H := by nlinarith
 have hrep' : ∀ᵐ x ∂(volume : QE (Qc d)), 3*r <= ‖x‖ -> Rep P L (C+H) r H x (YP L (r/κ) x) /\ Rep P L (C+H) r (H*q) x (YP L (t/κ) x) := by
  refine Eventually.of_forall fun x hx => ⟨?_,?_⟩
  · have h1 := hrep r r hr le_rfl x hx
    rw [div_self hr.ne',WK,mul_one] at h1
    exact h1.widen hr (by linarith)
  · exact (hrep t r ht0 htr x hx).widen hr (by linarith)
 have bF := Ua L (r/κ)
 have bU := Ua L (t/κ)
 obtain ⟨i,j⟩ := sq r H (H*q) (YP L (r/κ)) (YP L (t/κ)) hr hr' hH.le (by linarith) g1 g2 (Y9 h hrκ) (Y9 h htκ) bF bU hrep'
 set T : Ω -> ℝ := fun ω => ∫ x in rng d K R r, Zd (YP L (r/κ)) (YP L (t/κ)) H (H*q) r ω x
 have hpt : ∀ ω, (Ys L κ R r ω - Ys L κ R t ω)^2 <= (2/H)^2 * (2*(T ω)^2 + 2*(c * r^((d:ℝ) - ss d))^2) := by
  intro ω
  have cb := XI (K := K) (R := R) hr (by linarith) hH.le (by linarith) (by linarith : 0 <= H*q) g2 (Y9 h hrκ) (Y9 h htκ) bF bU ω
  rw [jo h hκ0 hr ht0 R ω] at cb
  exact jc hH q1 cb
 have hi : Qv (fun ω => (2/H)^2 * (2*(T ω)^2 + 2*(c * r^((d:ℝ) - ss d))^2)) P := ((i.const_mul 2).add (Q2 _)).const_mul _
 have hm : Measurable (fun ω => (Ys L κ R r ω - Ys L κ R t ω)^2) := (((VO h hrκ R).const_mul _).sub ((VO h htκ R).const_mul _)).pow_const 2
 have hi' : Qv (fun ω => (Ys L κ R r ω - Ys L κ R t ω)^2) P :=
  hi.mono' hm.aestronglyMeasurable (Eventually.of_forall fun ω => by
      rw [Qx (QK _)]
      exact hpt ω)
 refine ⟨hi',(integral_mono hi' hi hpt).trans ?_⟩
 rw [QC,integral_add (i.const_mul 2) (Q2 _),QC, integral_const,probReal_univ,one_smul,QG ((2/H)^2)]
 refine Qb ?_ (QK (2/H))
 have hr1' : r <= 1 := hr'.trans hr1
 have p1 : r^η <= r^(min η 1) := QB hr hr1' (min_le_left _ _)
 have p2 : (r^((d:ℝ) - ss d))^2 <= r^(min η 1) := by
  have a1 : r^((d:ℝ) - ss d) <= 1 := Ks hr.le hr1' (by linarith)
  have a2 : r^((d:ℝ) - ss d) <= r^(min η 1) := QB hr hr1' ((min_le_right _ _).trans he)
  have a3 : 0 <= r^((d:ℝ) - ss d) := by positivity
  rw [pow_two]
  exact (W9 a3 a1).trans a2
 have p3 := Qb p1 hJ.le
 have p4 := Qb p2 (QK c)
 rw [mul_pow]
 linarith
end l2
section nbhd
variable {Ω : Type*} {L : Ω -> Qc d -> ℝ}
lemma qv {ρ : ℝ} {x : Qc d} {ω : Ω} (p : YY L ρ x ω) : KR x (frontier (H4.occ L ω).support) <= Qj ρ := by
 obtain ⟨y,hy,hys⟩ := Measure.nonempty_inter_support_of_pos (pos_iff_ne_zero.2 p.1)
 obtain ⟨w,hw,hws⟩ := K5.mp p.2
 obtain ⟨z,hz,hzf⟩ := T14.jt _ hys hws
 have hb : z ∈ Qe x ρ := (convex_ball x ρ).segment_subset hy hw hz
 refine (Ze hzf).trans ?_
 rw [edist_dist,dist_comm]
 exact QU (W2.mp hb).le
lemma qr {ρ ρ' : ℝ} (hρ : 0 <= ρ) (h : ρ < ρ') {x : Qc d} {ω : Ω}
  (p : KR x (frontier (H4.occ L ω).support) <= Qj ρ) :
  YY L ρ' x ω := by
 have h1 : Qj ρ < Qj ρ' := (WQ (by linarith)).mpr h
 obtain ⟨z,hz,hzx⟩ := Zw.mp (lt_of_le_of_lt p h1)
 rw [edist_dist,WQ (by linarith)] at hzx
 have hb : z ∈ Qe x ρ' := W2.mpr (by rwa [dist_comm])
 have hs : z ∈ (H4.occ L ω).support := Measure.isClosed_support.frontier_subset hz
 refine ⟨((Zf z).mp hs _ (Wx.mem_nhds hb)).ne',?_⟩
 intro hc
 exact hz.2 (interior_maximal hc Wx hb)
def PL {Ω : Type*} (L : Ω -> Qc d -> ℝ) (κ : ℝ) (ω : Ω) (M : ℝ) : Prop :=
 Qq (fun s : ℝ => Qj (s ^ (Qa d - 2)) * volume {x : Qc d | YY L (1/s/κ) x ω}) atTop (𝓝 (Qj M))
lemma PL.finish (hd : d = 2 ∨ d = 3) {κ M : ℝ} (hκ : 0 < κ) {ω : Ω} (p : PL L κ ω M) :
  Qq (fun s : ℝ => Qj (s ^ (Qa d - 2)) * boundaryNeighborhoodVolume (L ω) s) atTop (𝓝 (Qj (κ^ss d * M))) := by
 have h1 : Qq (fun s : ℝ => s/κ) atTop atTop := tendsto_id.atTop_div_const hκ
 have h2 := ENNReal.Tendsto.const_mul (a := Qj (κ^ss d)) (p.comp h1) (Or.inr Ke)
 rw [<- Ww (Qt hκ.le _)] at h2
 have h3 : Qq (fun s : ℝ => Qj (s ^ (Qa d - 2)) * volume {x : Qc d | YY L (1/s) x ω}) atTop (𝓝 (Qj (κ^ss d * M))) := by
  refine h2.congr' ?_
  filter_upwards [Wv (0:ℝ)] with s hs
  dsimp only [K4]
  have e : 1/(s/κ)/κ = 1/s := by field_simp
  have e2 : κ^ss d * (s/κ)^(Qa d - 2) = s^(Qa d - 2) := by
      rw [show ss d = Qa d - 2 from rfl,<- Wc hκ.le (by positivity), mul_div_cancel₀ _ hκ.ne']
  rw [e,<- QG,<- Ww (Qt hκ.le _),e2]
 refine Outer.UO (H1.JF d hd) h3 ?_
 intro s hs
 rw [T14.zB]
 have hp : 0 < s - 1 := by linarith
 refine ⟨measure_mono fun x hx => ?_,measure_mono fun x hx => ?_⟩
 · rw [<- one_div]
   exact qv hx
 · refine qr (inv_nonneg.mpr (by linarith)) ?_ hx
   rw [one_div]
   exact inv_strictAnti₀ hp (by linarith)
end nbhd
section global
lemma qc (h : Ql P L) {κ s : ℝ} (hκ : 0 < κ) (hs : 0 < s) (R : ℝ) (ω : Ω) :
  Qj (Ys L κ R (1/s) ω) = Qj (s ^ (Qa d - 2)) * volume ({x : Qc d | YY L (1/s/κ) x ω} ∩ Qo 0 R) := by
 have e : (1/s)^(-ss d) = s^(Qa d - 2) := by
  rw [one_div,QJ (inv_nonneg.mpr hs.le),Kl hs.le,inv_inv]
  rfl
 have hsκ : 0 < 1/s/κ := by positivity
 unfold Ys
 rw [e,qH h hsκ,Ww (Qt hs.le _),
  Kp (measure_lt_top_of_subset KX measure_closedBall_lt_top.ne).ne]
lemma k7 (hd : d = 2 ∨ d = 3) [Qi P] (h : Ql P L)
  {κ R : ℝ} (hκ : 0 < κ)
  (hL2 : ∃ K η r0 : ℝ, 0 < K /\ 0 < η /\ 0 < r0 /\ r0 <= 1 /\ ∀ r t : ℝ, 0 < r -> r <= r0 -> r / 2 <= t -> t <= r -> Qv (fun ω => (Ys L κ R r ω - Ys L κ R t ω) ^ 2) P /\ ∫ ω, (Ys L κ R r ω - Ys L κ R t ω) ^ 2 ∂P <= K * r ^ η) :
  ∀ᵐ ω ∂P, ∃ m : ℝ, 0 <= m /\ Qq (fun s : ℝ =>
      Qj (s ^ (Qa d - 2)) * volume ({x : Qc d | YY L (1/s/κ) x ω} ∩ Qo 0 R)) atTop
      (𝓝 (Qj m)) := by
 obtain ⟨K, η, r0, hK, hη, hr0, -, H⟩ := hL2
 obtain ⟨k0, hk0⟩ := exists_nat_ge (6 / η)
 have hk1 : 6 <= ((k0 + 1 : ℕ) : ℝ) * η := by
  have : 6 <= (k0 : ℝ) * η := by rwa [WY hη] at hk0
  push_cast
  nlinarith
 generalize hkk : k0 + 1 = k at hk1
 have hkpos : 0 < k := by omega
 have lim1 : Qq (fun n : ℕ => (1 + 1 / (n : ℝ)) ^ k) atTop (𝓝 ((1 + 0) ^ k)) := (tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat).pow k
 have ev1 : ∀ᶠ n : ℕ in atTop, (1 + 1 / (n : ℝ)) ^ k < 2 := lim1.eventually_lt_const (by norm_num)
 have lim2 : Qq (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
 have ev2 : ∀ᶠ n : ℕ in atTop, 1 / (n : ℝ) < r0 := lim2.eventually_lt_const hr0
 obtain ⟨N, hN⟩ := eventually_atTop.mp (ev1.and (ev2.and (Q7 1)))
 have hae := Vs (P := P) (fun n ω => Ys L κ R (1 / (n : ℝ) ^ k) ω) (K * 64) N (by
  intro n hn
  obtain ⟨g1, g2, g3⟩ := hN n hn
  have hn1 : (1 : ℝ) <= n := by exact_mod_cast g3
  have hn0 : (0 : ℝ) < n := by linarith
  have hp : (0 : ℝ) < (n : ℝ) ^ k := by positivity
  have hle : (n : ℝ) ^ k <= ((n : ℝ) + 1) ^ k := Ws hn0.le (by linarith) k
  have h2 : ((n : ℝ) + 1) ^ k <= 2 * (n : ℝ) ^ k := by
      have e : (n : ℝ) + 1 = (n : ℝ) * (1 + 1 / (n : ℝ)) := by field_simp
      rw [e, mul_pow]
      nlinarith
  have hself : (n : ℝ) <= (n : ℝ) ^ k := le_self_pow₀ hn1 hkpos.ne'
  have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
  have key := H (1 / (n : ℝ) ^ k) (1 / ((n + 1 : ℕ) : ℝ) ^ k) (by positivity)
      ((one_div_le_one_div_of_le hn0 hself).trans g2.le)
      (by
        rw [hcast, div_div, mul_comm]
        exact one_div_le_one_div_of_le (by positivity) h2)
      (by
        rw [hcast]
        exact one_div_le_one_div_of_le hp hle)
  refine ⟨key.1, key.2.trans ?_⟩
  rw [mul_div_assoc]
  exact Qb (Vd hk1 g3) hK.le)
 filter_upwards [hae] with ω hω
 obtain ⟨m, hm⟩ := hω
 have hpos : ∀ᶠ n : ℕ in atTop, (0:ℝ) < (n:ℝ)^k := by
  filter_upwards [Q7 1] with n hn
  have : (0:ℝ) < n := by exact_mod_cast hn
  positivity
 refine ⟨m, ge_of_tendsto hm ?_, ?_⟩
 · filter_upwards [hpos] with n hn
   have h1 : 0 < 1/(n:ℝ)^k := by positivity
   refine Qk (Qt h1.le _) ?_
   rw [qH h (div_pos h1 hκ)]
   exact ENNReal.toReal_nonneg
 · refine H1.zL
      (fun s => volume ({x : Qc d | YY L (1/s/κ) x ω} ∩ Qo 0 R))
      ?_ (Qa d - 2) (H1.JF d hd) k hkpos _ ?_
   · intro s t hs hst
     refine measure_mono (Set.inter_subset_inter_left _ ?_)
     intro x hx
     exact qu (div_le_div_of_nonneg_right (one_div_le_one_div_of_le hs hst) hκ.le) hx
   · refine (WR hm).congr' ?_
     filter_upwards [hpos] with n hn
     exact qc h hκ hn R ω
omit [MeasurableSpace Ω] in
lemma U0 {ω : Ω} {n : ℕ} (hn : H4.occ L ω (Qo 0 ((n:ℝ) + 1))ᶜ = 0)
  {t : ℝ} (ht : t <= 1) {x : Qc d} (hx : YY L t x ω) :
  x ∈ Qo 0 ((n:ℝ) + 2) := by
 rw [mem_closedBall_zero_iff]
 by_contra! h
 apply hx.1
 refine measure_mono_null ?_ hn
 intro y hy hy'
 have hy1 := W2.mp hy
 have hy2 := mem_closedBall_zero_iff.mp hy'
 have hy4 := dist_triangle x y 0
 rw [dist_zero_right, dist_comm x y, dist_zero_right] at hy4
 linarith
lemma UY (hd : d = 2 ∨ d = 3) [Qi P] (h : Ql P L)
  {C H κ : ℝ} (hC : 0 < C) (hH : 0 < H) (hκ : 1 <= κ)
  (hrep : ∀ t r : ℝ, 0 < t -> t <= r -> ∀ x : Qc d, 3 * r <= ‖x‖ -> Rep P L C r (H * (t / r) ^ ss d) x (YP L (t / κ) x)) :
  ∀ᵐ ω ∂P, ∃ m : ℝ, 0 <= m /\ PL L κ ω m := by
 have hκ0 : 0 < κ := by linarith
 have H' : ∀ᵐ ω ∂P, ∀ n : ℕ, ∃ m : ℝ, 0 <= m /\ Qq (fun s : ℝ =>
      Qj (s ^ (Qa d - 2)) * volume ({x : Qc d | YY L (1/s/κ) x ω} ∩ Qo 0 ((n:ℝ) + 2)))
      atTop (𝓝 (Qj m)) :=
  ae_all_iff.2 fun n => k7 hd h hκ0 (L2P hd h hC hH hκ (by positivity) hrep)
 filter_upwards [H', H2.Jc (show d <= 6 by omega) h] with ω hω hω'
 obtain ⟨n,hn⟩ := hω'
 obtain ⟨m,hm,hlim⟩ := hω n
 refine ⟨m,hm,hlim.congr' ?_⟩
 filter_upwards [Q7 (1 : ℝ)] with s hs
 have h1 : 1/s/κ <= 1 := by
  have hs0 : 0 < s := by linarith
  rw [div_div]
  exact (div_le_one (by positivity)).mpr (one_le_mul_of_one_le_of_one_le hs hκ)
 have h2 : {x : Qc d | YY L (1/s/κ) x ω} ⊆ Qo 0 ((n:ℝ) + 2) := fun x hx => U0 hn h1 hx
 rw [Zk h2]
end global
section ident
variable {B : Ω -> ℝ} {C m G H κ R r : ℝ}
def Rdy (P : QE Ω) (L : Ω -> Qc d -> ℝ) (C m G H κ : ℝ) : Prop :=
 0 < m /\ 0 < G /\ G <= C /\ 0 < H /\ H <= C /\ 1 <= κ /\ ∀ r : ℝ, 0 < r ->
   ∀ᵐ x ∂(volume : QE (Qc d)), 3*r <= ‖x‖ -> Rep P L C r G x (Mass.X L m r x) /\ Rep P L C r H x (YP L (r/κ) x)
lemma qh (hd : d = 2 ∨ d = 3) [Qi P] (h : Ql P L)
  (p : Rdy P L C m G H κ) (hR : 0 < R) :
  ∃ b : ℕ -> ℝ, Qq b atTop (𝓝[>] 0) /\
    ∀ᵐ ω ∂P, Qq (fun n => ∫ x in Qo 0 R, Zd (Mass.X L m (b n)) (YP L (b n/κ)) G H (b n) ω x) atTop (𝓝 0) := by
 obtain ⟨hm,hG,hGC,hH,hHC,hκ,hrep⟩ := p
 have hκ0 : 0 < κ := by linarith
 have hC : 0 < C := by linarith
 obtain ⟨K,b,hK,-,hb,he⟩ := zi hd h hR hC.le hH 3 (G := fun _ => G) (H := fun _ => H)
  (F := fun r => Mass.X L m r) (U := fun r => YP L (r/κ))
  (fun _ _ => ⟨hG.le,hGC,le_rfl,hHC⟩) (fun r _ => Mass.qG h m r)
  (fun r hr => Y9 h (div_pos hr hκ0)) (fun r hr => Mass.Xbd L hm hr)
  (fun r _ => Ua L (r/κ)) hrep
 have hd2 : (2:ℝ) <= d := by rcases hd with h|h <;> norm_num [h]
 have hl := (T15.XV (show 0 < (d:ℝ) - ss d by linarith [Jb hd])).comp hb
 have hl' := hl.const_mul ((K^d * (volume : QE (Qc d)).real (Qe 0 1)) * C)
 rw [mul_zero] at hl'
 refine ⟨b,hb,?_⟩
 filter_upwards [he] with ω hω
 have hz : Qq (fun n => (∫ x in Qo 0 R, Zd (Mass.X L m (b n)) (YP L (b n/κ)) G H (b n) ω x) -
      ∫ x in rng d K R (b n), Zd (Mass.X L m (b n)) (YP L (b n/κ)) G H (b n) ω x)
      atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => WM _) ?_ hl'
  filter_upwards [hb.eventually self_mem_nhdsWithin] with n hn
  have hn : 0 < b n := hn
  exact XI hn (by linarith) hG.le hGC hH.le hHC (Mass.qG h m (b n)) (Y9 h (div_pos hn hκ0)) (Mass.Xbd L hm hn) (Ua L (b n/κ)) ω
 have := hz.add hω
 simp only [sub_add_cancel,add_zero] at this
 exact this
lemma qm (h : Ql P L) (hm : 0 < m) (hκ : 1 <= κ) {n : ℕ} {ω : Ω}
  (hn : H4.occ L ω (Qo 0 ((n:ℝ) + 1))ᶜ = 0) (hr : 0 < r) (hr' : r <= 1) :
  (∫ x in Qo 0 ((n:ℝ)+2), Zd (Mass.X L m r) (YP L (r/κ)) G H r ω x) =
  H * (r^(-ss d) * ∫ x, Mass.X L m r x ω) -
    G * (r^(-ss d) * (volume {x : Qc d | YY L (r/κ) x ω}).toReal) := by
 have hκ0 : 0 < κ := by linarith
 have hrκ := div_pos hr hκ0
 have hrκ' : r/κ <= 1 := (div_le_one hκ0).mpr (hr'.trans hκ)
 set D := Qo (0 : Qc d) ((n:ℝ)+2)
 have hD : MeasurableSet D := measurableSet_closedBall
 have : IsFiniteMeasure (volume.restrict D) := ⟨by rw [WH]; exact measure_closedBall_lt_top⟩
 have a : Qv (fun x => Mass.X L m r x ω) (volume.restrict D) :=
  Integrable.of_bound ((Mass.qG h m r).comp We).aestronglyMeasurable
      (C := 1) (Eventually.of_forall fun x => (Qx (Mass.Xbd L hm hr x ω).1).trans_le (Mass.Xbd L hm hr x ω).2)
 have b : Qv (fun x => YP L (r/κ) x ω) (volume.restrict D) := Vl h hrκ _ ω
 have hx0 : ∫⁻ x in (Qo (0 : Qc d) ((n:ℝ)+1))ᶜ, Qj (L ω x) = 0 := by
  rw [<- WF _ measurableSet_closedBall.compl]
  exact hn
 have hx1 := (ae_restrict_iff' measurableSet_closedBall.compl).1 ((lintegral_eq_zero_iff ((h.1.comp We).ennreal_ofReal)).1 hx0)
 have ex : (∫ x in D, Mass.X L m r x ω) = (∫ x, Mass.X L m r x ω) := by
  rw [<- integral_indicator hD]
  refine WT ?_
  filter_upwards [hx1] with x hx
  by_cases hdx : x ∈ D
  · exact Wi hdx _
  have h0 : L ω x <= 0 := Kn.mp (hx fun hx' => hdx (mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hx'])))
  rw [QO hdx]
  simp [Mass.X,Mass.E,max_eq_right h0]
 have ey : (∫ x in D, YP L (r/κ) x ω) = (volume {x : Qc d | YY L (r/κ) x ω}).toReal := by
  have h2 : {x : Qc d | YY L (r/κ) x ω} ⊆ Qo 0 ((n:ℝ) + 2) := fun x hx => U0 hn hrκ' hx
  refine (qH h hrκ _ ω).trans ?_
  rw [Zk h2]
 unfold Zd
 rw [QC,WI (a.const_mul H) (b.const_mul G), QC,QC,ex,ey]
 ring
omit [MeasurableSpace Ω] in
lemma PL.seq {ω : Ω} {M : ℝ} (hl : PL L κ ω M) (hM : 0 <= M)
  {b : ℕ -> ℝ} (hb : Qq b atTop (𝓝[>] 0)) :
  Qq (fun n => b n ^ (-ss d) * (volume {x : Qc d | YY L (b n/κ) x ω}).toReal) atTop (𝓝 M) := by
 have h1 := (KN Ke).comp (hl.comp (tendsto_inv_nhdsGT_zero.comp hb))
 rw [Kd hM] at h1
 refine h1.congr' ?_
 filter_upwards [hb.eventually self_mem_nhdsWithin] with n hn
 change 0 < b n at hn
 dsimp only [Kc]
 rw [one_div,inv_inv,ZT,Kd (by positivity), Kl hn.le,QJ hn.le]
 rfl
lemma UW (hd : d = 2 ∨ d = 3) [Qi P] (h : Ql P L)
  (hB : Measurable B) (hc : Mass.Vi P L B) (p : Rdy P L C m G H κ)
  (hgl : ∀ᵐ ω ∂P, ∃ M : ℝ, 0 <= M /\ PL L κ ω M) (n : ℕ) :
  ∀ᵐ ω ∂P, H4.occ L ω (Qo 0 ((n:ℝ) + 1))ᶜ = 0 -> PL L κ ω (H * (Mass.cw d / m ^ Mass.YX d) / G * B ω) := by
 obtain ⟨b,hb,he⟩ := qh hd h p (show 0 < (n:ℝ)+2 by positivity)
 obtain ⟨j,hj,hx⟩ := Mass.zo hd h hB hc p.1 hb
 have ht := hb.comp hj.tendsto_atTop
 filter_upwards [he,hx,hgl] with ω he' hx' ho hn
 obtain ⟨M,hM,hl⟩ := ho
 have h1 := (hx'.const_mul H).sub ((hl.seq hM ht).const_mul G)
 have h2 : Qq (fun i => ∫ x in Qo 0 ((n:ℝ)+2),
      Zd (Mass.X L m (b (j i))) (YP L (b (j i)/κ)) G H (b (j i)) ω x) atTop
      (𝓝 (H * (Mass.cw d / m ^ Mass.YX d * B ω) - G * M)) := by
  refine h1.congr' ?_
  filter_upwards [ht.eventually self_mem_nhdsWithin, (tendsto_nhdsWithin_iff.mp ht).1.eventually_lt_const one_pos] with i hi hi'
  exact (qm h p.1 p.2.2.2.2.2.1 hn hi hi'.le).symm
 have eq := tendsto_nhds_unique h2 (he'.comp hj.tendsto_atTop)
 have heq : H * (Mass.cw d / m ^ Mass.YX d) / G * B ω = M := by
  rw [div_mul_eq_mul_div,div_eq_iff p.2.1.ne']
  linarith
 rw [heq]
 exact hl
end ident
universe u
theorem q4 (hd : d = 2 ∨ d = 3) :
  ∃ c : ℝ, 0 < c /\ ∀ (Ω : Type u) [MeasurableSpace Ω] (P : QE Ω)
    [Qi P] (L : Ω -> Qc d -> ℝ) (B : Ω -> ℝ),
    Ql P L -> Measurable B -> Mass.Vi P L B ->
    ∀ᵐ ω ∂P, Qq (fun s : ℝ => Qj (s ^ (Qa d - 2)) * boundaryNeighborhoodVolume (L ω) s) atTop (𝓝 (Qj (c * B ω))) := by
 by_cases hex : ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : QE Ω) (_ : Qi P) (L : Ω -> Qc d -> ℝ), Ql P L
 · obtain ⟨Ω₀,i,P₀,i',L₀,h₀⟩ := hex
   obtain ⟨C,m,G,b,J,v,w,hC,hm,hG,hb,hb',hJ,hp⟩ := Mass.kt hd h₀
   obtain ⟨D,H,κ,hD,hH,hκ,hY⟩ := U2.{u} hd
   have hw := Mass.zE d
   have hκ0 : 0 < κ := by linarith
   refine ⟨κ^ss d * (H * (Mass.cw d / m ^ Mass.YX d) / G),by positivity,?_⟩
   intro Ω _ P _ L B h hB hc
   have p : Rdy P L (2*C+D+G+H) m G H κ := by
    refine ⟨hm,hG,by linarith,hH,by linarith,hκ,?_⟩
    intro r hr
    filter_upwards [Mass.jQ h hm hr hb hb' hJ hp] with x hx hx'
    have hy := hY Ω P L h r r hr le_rfl x hx'
    rw [div_self hr.ne',WK,mul_one] at hy
    exact ⟨(VH hd h hC.le hr hx).widen hr (by linarith),hy.widen hr (by linarith)⟩
   have hgl := UY hd h hD hH hκ (hY Ω P L h)
   filter_upwards [H2.Jc (show d <= 6 by omega) h, ae_all_iff.mpr (UW hd h hB hc p hgl)] with ω hn hf
   obtain ⟨n,hn⟩ := hn
   have hl := (hf n hn).finish hd hκ0
   rw [<- QG] at hl
   exact hl
 · refine ⟨1,one_pos,?_⟩
   intro Ω i P i' L B h _ _
   exact (hex ⟨Ω,i,P,i',L,h⟩).elim
end N.Lim
theorem OMA.solution : type_of% @OMA.S_arxiv_2001_09137.main := by
 intro d hd
 obtain ⟨c,hc,H⟩ := N.Lim.q4 hd
 refine ⟨c,hc,?_⟩
 intro Ω _ P _ L B h hB ht
 exact H Ω P L B h hB ht
